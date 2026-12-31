package app.lune;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.HashSet;

/**
 * Exact, immutable set of host names for the block lists. The names sit packed in byte pages that belong to
 * each list's source and are shared by every index built from them; a match always compares the characters,
 * so a hash collision never changes a verdict.
 */
final class HostSet {
    private static final int PAGE_SIZE = 1 << 16;
    private static final int MAX_PAGES = 1 << 16;
    private static final int MAX_CAPACITY = 1 << 26;
    private static final int MAX_PROBES = 64;

    static final HostSet EMPTY = new HostSet();

    /** One list file, packed: each record is a length byte followed by that many Latin-1 characters. */
    static final class Source {
        private final byte[][] pages;
        /** Lines that don't fit a record (too long, or outside Latin-1). */
        private final String[] exceptional;
        private final long count;

        private Source(byte[][] pages, String[] exceptional, long count) {
            this.pages = pages;
            this.exceptional = exceptional;
            this.count = count;
        }
    }

    /** Single use: no writable page escapes after finish(). */
    static final class Builder {
        private final ArrayList<byte[]> pages = new ArrayList<>();
        private final ArrayList<String> exceptional = new ArrayList<>();
        private byte[] page;
        private int used;
        private long count;

        void add(String value) {
            int n = value.length();
            if (n == 0) {
                return;
            }
            if (n > 255 || !fitsLatin1(value)) {
                exceptional.add(value);
                return;
            }
            if (page == null || used + 1 + n > PAGE_SIZE) {
                page = new byte[PAGE_SIZE];
                pages.add(page);
                // Offset zero is reserved: in the index, zero means an empty slot.
                used = 1;
            }
            page[used++] = (byte) n;
            for (int i = 0; i < n; i++) {
                page[used++] = (byte) value.charAt(i);
            }
            count++;
        }

        private static boolean fitsLatin1(String value) {
            for (int i = 0; i < value.length(); i++) {
                if (value.charAt(i) > 255) {
                    return false;
                }
            }
            return true;
        }

        Source finish() {
            if (page != null) {
                // Small lists don't hold a whole page for a few names.
                pages.set(pages.size() - 1, java.util.Arrays.copyOf(page, used));
                page = null;
            }
            return new Source(pages.toArray(new byte[0][]), exceptional.toArray(new String[0]), count);
        }
    }

    private final byte[][] pages;
    /** Open addressing: page number in the high 16 bits, offset in the low 16. */
    private final int[] slots;
    private final HashSet<String> exceptional;
    private final int size;

    /** Union of the sources; null ones (lists turned off) are skipped. */
    HostSet(Source... sources) {
        long records = 0;
        int pageCount = 0;
        for (Source source : sources) {
            if (source != null) {
                records = Math.min(MAX_CAPACITY, records + source.count);
                pageCount = (int) Math.min(MAX_PAGES, (long) pageCount + source.pages.length);
            }
        }
        int capacity = 16;
        while (capacity < MAX_CAPACITY && 2L * capacity < 3L * records) {
            capacity <<= 1;
        }
        slots = new int[capacity];
        pages = new byte[pageCount][];
        exceptional = new HashSet<>();
        int pageIndex = 0;
        int indexed = 0;
        int limit = capacity / 3 * 2;
        for (Source source : sources) {
            if (source == null) {
                continue;
            }
            java.util.Collections.addAll(exceptional, source.exceptional);
            for (byte[] page : source.pages) {
                boolean addressable = pageIndex < pages.length;
                if (addressable) {
                    pages[pageIndex] = page;
                }
                int offset = 1;
                while (offset < page.length) {
                    int n = page[offset] & 255;
                    if (n == 0) {
                        break;
                    }
                    int start = offset + 1;
                    int hash = 0;
                    for (int i = 0; i < n; i++) {
                        hash = 31 * hash + (page[start + i] & 255);
                    }
                    int slot = probe(hash, page, null, start, n);
                    if (slot < 0 || slots[slot] == 0) {
                        if (slot >= 0 && addressable && indexed < limit) {
                            slots[slot] = (pageIndex << 16) | offset;
                            indexed++;
                        } else {
                            // Past the index's limits or the probe budget: still in the set, just not packed.
                            exceptional.add(new String(page, start, n, StandardCharsets.ISO_8859_1));
                        }
                    }
                    offset = start + n;
                }
                if (addressable) {
                    pageIndex++;
                }
            }
        }
        size = (int) Math.min(Integer.MAX_VALUE, (long) indexed + exceptional.size());
    }

    int size() {
        return size;
    }

    /** Whether the host or any domain above it is in the set. Hashes every suffix in one pass from the end, without substrings. */
    boolean containsHost(String host) {
        if (size == 0) {
            return false;
        }
        int hash = 0;
        int power = 1;
        for (int i = host.length() - 1; i >= 0; i--) {
            hash += host.charAt(i) * power;
            power *= 31;
            if ((i == 0 || host.charAt(i - 1) == '.') && matches(host, i, hash)) {
                return true;
            }
        }
        return false;
    }

    private boolean matches(String value, int start, int hash) {
        int n = value.length() - start;
        if (n <= 255) {
            int slot = probe(hash, null, value, start, n);
            if (slot >= 0 && slots[slot] != 0) {
                return true;
            }
        }
        return !exceptional.isEmpty() && exceptional.contains(value.substring(start));
    }

    /** The slot holding this name, the first empty slot, or -1 past the probe budget. The name comes from bytes or, when null, from value. */
    private int probe(int hash, byte[] bytes, String value, int start, int n) {
        int mixed = hash * 0x9e3779b9;
        mixed ^= mixed >>> 16;
        int mask = slots.length - 1;
        int slot = mixed & mask;
        int step = (mixed >>> 16) | 1;
        for (int attempt = 0; attempt < MAX_PROBES; attempt++) {
            int ref = slots[slot];
            if (ref == 0) {
                return slot;
            }
            byte[] page = pages[ref >>> 16];
            int offset = ref & 0xffff;
            if ((page[offset] & 255) == n) {
                int i = 0;
                while (i < n && (page[offset + 1 + i] & 255) == (bytes != null ? bytes[start + i] & 255 : value.charAt(start + i))) {
                    i++;
                }
                if (i == n) {
                    return slot;
                }
            }
            slot = (slot + step) & mask;
        }
        return -1;
    }
}
