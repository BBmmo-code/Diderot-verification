/** Exhaust every 8-mask in ascending order without using Replay's enumeration. */
public final class audit8Rank {
    static int expected;

    static void test(int ceiling, int remaining, long mask) {
        if (remaining == 0) {
            if (Replay.id(mask) != expected) throw new AssertionError(mask);
            ++expected;
            return;
        }
        for (int i = remaining - 1; i < ceiling; ++i)
            test(i, remaining - 1, mask + (1L << i));
    }

    public static void main(String[] args) {
        Replay.initialize();
        test(46, 8, 0);
        if (expected != 260932815) throw new AssertionError(expected);
        System.out.println("Replay.id OK for " + expected + " masks");
    }
}
