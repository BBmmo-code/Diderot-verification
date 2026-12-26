import java.nio.file.*;
import java.util.*;

/** Check the compact witnesses directly. No construction search or optimization required. */
public final class Replay {
    static final int L=20, N=1<<L;
    static final int[][] bin=new int[49][9];
    static final int[][][] table=new int[3][9][1<<16];
    static int[] location;
    static int total=0;
    static void check(boolean ok){if(!ok)throw new AssertionError();}
    static void initialize(){
        for(int n=0;n<=48;n++){
            bin[n][0]=1;
            for(int j=1;j<=8 && j<=n;j++)bin[n][j]=bin[n-1][j]+bin[n-1][j-1];
        }
        for(int part=0;part<3;part++)for(int offset=0;offset<=8;offset++)
            for(int b=1;b<65536;b++){
                int j=offset, x=b, v=0;
                if(Integer.bitCount(b)+offset>8)continue;
                while(x!=0){
                    v+=bin[part*16+Integer.numberOfTrailingZeros(x)][++j];
                    x&=x-1;
                }
                table[part][offset][b]=v;
            }
        location=new int[bin[46][8]];
        Arrays.fill(location,-1);
    }
    // Rank of an 8-set in increasing mask order.
    static int id(long d){
        int a=(int)d&65535,b=(int)(d>>16)&65535,c=(int)(d>>32);
        int r=Integer.bitCount(a);
        return table[0][0][a]+table[1][r][b]+table[2][r+Integer.bitCount(b)][c];
    }
    static int value(int n) {
        return bin[n][8]-bin[n][6]-2*Math.max(46-n,0)-4*Math.max(34-n,0)-8*Math.max(38-n,0);
    }
    static void readSeed(byte[] t,int i,long mask) {
        if(i!=1) {
            int x=t[i-1];
            check(x>=0 && x<32 && (mask&(1L<<x))==0);
            mask|=1L<<x;
        }
        if(i<1<<24) {
            readSeed(t,2*i,mask);readSeed(t,2*i+1,mask);
        } else {
            int z=id(mask^0xffffffffL);
            if(location[z]<0) {location[z]=(i>>4)-N;total++;}
        }
    }
    static long[] blocks(byte[] seed,int n)throws Exception {
        byte[] t=Files.readAllBytes(Path.of("lift_free_"+n+".bin"));
        check(t.length==255 && t[0]==n);
        if(n==32)check(Arrays.equals(t,Arrays.copyOf(seed,255)));
        long[] s=new long[N];
        for(int i=0;i<N;i++) {
            long v=0;
            for(int j=i+N;j>1;j>>=1){
                int x=j<256?t[j-1]:seed[j-1];
                check(0<=x && x<n);
                v|=1L<<x;
            }
            check(Long.bitCount(v)==L);
            s[i]=v;
        }
        return s;
    }
    static long set(String hex,long full) {
        long d=Long.parseLong(hex,16);
        check((d&~full)==0 && Long.bitCount(d)==8);
        return d;
    }
    static void step(int m,long[] before,long[] after)throws Exception {
        long t=1L<<m,full=2*t-1;
        boolean[] busy=new boolean[bin[m][8]],cut=new boolean[N];
        long[] free=new long[N];
        for(int i=0;i<N;i++){
            free[i]=(before[i]|t)^after[i];
            check(Long.bitCount(free[i])==1 && (free[i]&after[i])==0);
        }
        int graft=0,donor=0,ordinary=0;
        for(String line:Files.readAllLines(Path.of("step"+(m+1)+".txt"))){
            String[] a=line.split(" ");
            check(a.length==3);
            long d=set(a[1],full);
            int z=id(d),p;
            check(location[z]<0);
            if(a[0].equals("G")){
                check(donor==0);
                p=Integer.parseInt(a[2]);
                check(!cut[p] && (d&after[p])==0);
                cut[p]=true;graft++;
            }else{
                check(a[0].equals("D"));
                long old=set(a[2],t-1);
                int j=id(old); p=location[j];
                check(p>=0 && !busy[j] && !cut[p] && (old&before[p])==0);
                check((d&~(old|free[p]))==0 && (d&after[p])==0 && d!=old);
                busy[j]=true;donor++;
            }
            location[z]=p;
            if(d<t)busy[z]=true;
            total++;
        }
        for(long e=127;e<t;){
            int z=id(e|t);
            if(location[z]<0){
                int s=(int)((e*0x9E3779B97F4A7C15L)>>>58)%m;
                for(int i=0;i<m;i++){
                    long bit=1L<<((s+i)%m);
                    if((e&bit)!=0)continue;
                    int j=id(e|bit),p=location[j];
                    if(p<0 || busy[j] || cut[p] || free[p]!=t)continue;
                    check(((e|bit)&before[p])==0);
                    location[z]=p;busy[j]=true;ordinary++;total++;break;
                }
            }
            long a=e&-e,b=e+a;
            e=b+((b^e)/a/4);
        }
        System.out.printf("%d %d %d %d %d%n",m+1,graft,donor,ordinary,total);
        check(total==value(m+1));
    }
    public static void main(String[] args)throws Exception {
        initialize();
        byte[] seed=Files.readAllBytes(Path.of("eight_free_32.bin"));
        check(seed.length==(1<<25)-1);
        readSeed(seed,1,0);
        System.out.println("m grafts specified ordinary total");
        System.out.println("32 0 0 0 "+total);
        check(total==value(32));
        long[] prev=blocks(seed,32);
        for(int m=32;m<46;m++){
            long[] next=blocks(seed,m+1);
            step(m,prev,next);
            prev=next;
        }
    }
}
