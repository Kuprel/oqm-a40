// Integer screen over independent orientations of the same graph.
// Each lane of a vector carries a different low-order orientation mask.
#if defined(__AVX2__)
constexpr int lanes=8;
#else
constexpr int lanes=4;
#endif
using V=int __attribute__((vector_size(4*lanes)));
static inline V bigger(V a,V b){return a>b?a:b;}
static inline V smaller(V a,V b){return a<b?a:b;}
struct Screen {
    V x[limit],w[limit];
    int margin;
    void init(int L, const Q* base, const int* y) {
        int bsum=0;
        for(int j=0;j<L;j++) {
            int c=17*base[j].a+45*base[j].b;
            bsum+=abs(base[j].b);
            for(int i=0;i<lanes;i++)x[j][i]=__builtin_parity(i&y[j])?-c:c;
        }
        // 0 < 45-17 sqrt(7) < .023. |b| <= (1+sqrt(7))^12 / sqrt(7).
        margin=32*(23*bsum/1000+1);
    }
    int run(int L,int h,const int* y,const vector<Quartet>& qs) {
        for(int j=0;j<L;j++) {
            int mask=-__builtin_parity(h&y[j]);
            w[j]=(x[j]^mask)-mask;
        }
        int k=1;
        for(;4*k<=L;k*=4)
            for(int s=0;s<L;s+=4*k)
                for(int j=s;j<s+k;j++){
                    V a=w[j], b=w[j+k], c=w[j+2*k], d=w[j+3*k];
                    V ab=a+b, cd=c+d, p=a-b, q=c-d;
                    w[j]=ab+cd;w[j+k]=p+q;w[j+2*k]=ab-cd;w[j+3*k]=p-q;
                }
        if(k<L)for(int j=0;j<k;j++) {
            V a=w[j], b=w[j+k];w[j]=a+b;w[j+k]=a-b;
        }
        V suspicious{};
        for(const auto& q:qs) {
            V a=w[q.a],b=w[q.b],c=w[q.c],d=w[q.d];
            V M=bigger(bigger(a,b),bigger(c,d));
            V m=smaller(smaller(a,b),smaller(c,d));
            // 13M-3m < 4S implies both tests pass by Hull.batch_prefilter.
            suspicious |= (13*M-3*m+margin >= 4*((a+b)+(c+d)));
        }
        int flags=0;
        for(int i=0;i<lanes;i++)flags|=suspicious[i]&(1<<i);
        return flags;
    }
};
