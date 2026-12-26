import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;

/** Independent replay. Each representative is a complete heap index, root = 1. */
public final class audit8 {
    static final int N = 1 << 20;
    static final int[][] c = new int[9][47];
    static final long MULT = Long.parseUnsignedLong("11400714819323198485");
    static long[] leaf, before, after;
    static byte[] seed;
    static boolean[] reserved;
    static int m, bottom, scanIndex, automatic;

    static void require(boolean b) {
        if (!b) throw new AssertionError();
    }

    static int rank(long mask) {
        int value = 0;
        for (int j = 8; j >= 1; --j) {
            int high = 63 - Long.numberOfLeadingZeros(mask);
            value += c[j][high];
            mask ^= 1L << high;
        }
        require(mask == 0);
        return value;
    }

    static long[] prefix(int size) throws Exception {
        byte[] top = Files.readAllBytes(Path.of("lift_free_" + size + ".bin"));
        require(top.length == 255 && top[0] == size);
        if (size == 32) require(Arrays.equals(top, 0, 255, seed, 0, 255));
        long[] used = new long[2 * N];
        for (int v = 2; v < used.length; ++v) {
            int x = (v <= 255 ? top : seed)[v - 1];
            require(0 <= x && x < size && (used[v / 2] & (1L << x)) == 0);
            used[v] = used[v / 2] | (1L << x);
        }
        return used;
    }

    static void initialize() throws Exception {
        Arrays.fill(c[0], 1);
        for (int n = 1; n <= 46; ++n)
            for (int j = 1; j <= Math.min(n, 8); ++j)
                c[j][n] = (int)((long)c[j - 1][n] * (n - j + 1) / j);
        leaf = new long[c[8][46]];
        seed = Files.readAllBytes(Path.of("eight_free_32.bin"));
        require(seed.length == (1 << 25) - 1);
        before = prefix(32);
        // Start at the right end. Overwriting leaves the leftmost representative.
        for (int i = seed.length; i >= (1 << 24); --i) {
            long free = (1L << 32) - 1;
            for (int v = i; v > 1; v /= 2) {
                int x = seed[v - 1];
                require(0 <= x && x < 32 && (free & (1L << x)) != 0);
                free -= 1L << x;
            }
            leaf[rank(free)] = i;
        }
    }

    // Having length m-8 means that the leaf predates this step and is still unused.
    static void allocate(long old, long target, int key, int v) {
        require(!reserved[v] && (old & before[v]) == 0);
        long available = ((1L << m) | before[v] | old) ^ after[v];
        require(Long.bitCount(available) == 9 && Long.bitCount(available ^ target) == 1);
        require((target & after[v]) == 0 && target != old);
        int j = rank(old);
        long address = leaf[j];
        require((address >> bottom) == v && leaf[key] == 0);
        leaf[j] = 2 * address;
        leaf[key] = 2 * address + 1;
    }

    static void scan(int below, int k, long mask) {
        if (k > 0) {
            for (int b = k - 1; b < below; ++b)
                scan(b, k - 1, mask | (1L << b));
            return;
        }
        long target = mask | (1L << m);
        int key = scanIndex++;
        require(key == rank(target));
        if (leaf[key] != 0) return;
        int start = (int)Long.divideUnsigned(MULT * mask, 1L << 58) % m;
        for (int i = start; i < start + m; ++i) {
            long old = mask | (1L << (i % m));
            if (old == mask) continue;
            int v = (int)(leaf[rank(old)] >> bottom);
            if (v < N || v >= 2 * N || reserved[v] || before[v] != after[v]) continue;
            allocate(old, target, key, v);
            ++automatic;
            return;
        }
    }

    static int count(int size) {
        int actual = 0;
        for (int j = 0; j < c[8][size]; ++j) {
            if (leaf[j] == 0) continue;
            require((leaf[j] >> (size - 8)) == 1);
            ++actual;
        }
        int loss = 2 * (46 - size) + 4 * Math.max(0, 34 - size) + 8 * Math.max(0, 38 - size);
        require(actual == c[8][size] - c[6][size] - loss);
        return actual;
    }

    static void extend() throws Exception {
        after = prefix(m + 1);
        bottom = m - 28;
        for (int v = N; v < 2 * N; ++v)
            require((after[v] & ~before[v] & ~(1L << m)) == 0);
        reserved = new boolean[2 * N];
        int grafts = 0, donors = 0;
        for (String row : Files.readAllLines(Path.of("step" + (m + 1) + ".txt"))) {
            String[] fields = row.split(" ", -1);
            require(fields.length == 3);
            long target = Long.parseUnsignedLong(fields[1], 16);
            require(target >>> (m + 1) == 0 && Long.bitCount(target) == 8);
            int key = rank(target);
            require(leaf[key] == 0);
            if (fields[0].equals("G")) {
                int v = N + Integer.parseInt(fields[2]);
                require(donors == 0 && v >= N && v < 2 * N && !reserved[v]);
                require((after[v] & target) == 0);
                reserved[v] = true;
                leaf[key] = (2L * v + 1) << bottom;
                ++grafts;
            } else {
                require(fields[0].equals("D"));
                long old = Long.parseUnsignedLong(fields[2], 16);
                require(old >>> m == 0 && Long.bitCount(old) == 8);
                int v = (int)(leaf[rank(old)] >> bottom);
                require(v >= N && v < 2 * N);
                allocate(old, target, key, v);
                ++donors;
            }
        }
        automatic = 0;
        scanIndex = c[8][m];
        scan(m, 7, 0);
        require(scanIndex == c[8][m + 1]);
        for (int j = 0; j < c[8][m]; ++j) {
            long u = leaf[j], v = u >> bottom;
            if (v == 0 || v >= 2 * N) continue;
            require(v >= N);
            leaf[j] = reserved[(int)v] ? u + (v << bottom) : 2 * u;
        }
        before = after;
        System.out.printf("%d %d %d %d %d%n", m + 1, grafts, donors, automatic, count(m + 1));
    }

    // Enumerate every subset up to size 8 in [0,46). Two words encode 128 paths.
    static final long[] lo = new long[46], hi = new long[46];
    static int index, blocked;
    static void enumerate(int below, int k, long mask, long a, long b) {
        if (k != 0) {
            for (int x = k - 1; x < below; ++x)
                enumerate(x, k - 1, mask | (1L << x), a & lo[x], b & hi[x]);
            return;
        }
        if ((a | b) == 0) ++blocked;
        if (Long.bitCount(mask) == 8) {
            require(rank(mask) == index);
            long address = leaf[index];
            require((address == 0) == ((a | b) == 0));
            if (address != 0) require((before[(int)(address >> 18)] & mask) == 0);
        }
        ++index;
    }

    public static void main(String[] args) throws Exception {
        initialize();
        System.out.println("32 0 0 0 " + count(32));
        for (m = 32; m < 46; ++m) extend();
        for (int x = 0; x < 46; ++x)
            for (int p = 0; p < 128; ++p)
                if ((before[128 + p] & (1L << x)) == 0)
                    (p < 64 ? lo : hi)[x] |= 1L << (p % 64);
        for (int k = 0; k <= 8; ++k) {
            index = blocked = 0;
            enumerate(46, k, 0, -1, -1);
            require(index == c[k][46] && blocked == (k < 2 ? 0 : c[k - 2][46]));
            System.out.printf("k=%d masks=%d blocked=%d%n", k, index, blocked);
        }
    }
}
