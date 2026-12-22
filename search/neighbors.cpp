// All rank-two stabilizer codes obtained by retaining an index-two
// subgroup of the checks. See README.md for the graph update identities.
#define A40_COLUMNS_LIBRARY
#include "columns.cpp"
#include <complex>
#include <set>
#include <tuple>
using Complex = complex<double>;
struct Pair {
    string g;
    int h,l,q;
    void show(ostream &o=cout)const{o<<g<<' '<<h<<' '<<l<<' '<<q;}
};
static string encode(const vector<int> &A){
    int n=A.size();
    string g(1+(n*(n-1)/2+5)/6,63);g[0]=char(n+63);
    for(int j=1,t=0;j<n;j++)for(int i=0;i<j;i++,t++)
        if((A[j]>>i)&1)g[1+t/6]+=1<<(5-t%6);
    return g;
}
inline int par(int i){return __builtin_parity(i);}
inline Complex times_i(Complex x,int k) {
    if(k&2)x=-x;
    return k&1?Complex(-x.imag(),x.real()):x;
}
struct Move {
    // a=0 selects two labels i,j. Else alpha=i^i, beta=i^(i+2*j).
    int u=0,a=0,i=0,j=1;
};
struct Scores {
    double direct,hull,transverse,success;
    double get(int mode)const{return mode==0?direct:mode==1?hull:transverse;}
    double maxval()const{return max({direct,hull,transverse});}
};
inline Scores score(double x,double y,Complex z){
    double w=x+y,a=abs(2*z.real()),b=abs(2*z.imag()),c=abs(x-y);
    double t=a+b+c,u=min({a,b,c});
    if(a>b)swap(a,b);
    if(b>c)swap(b,c);
    return {s*t/(3*w),(t+(s-3)*u)/w,(c+sqrt(a*a+b*b))/w,w};
}
struct Step {
    Scores scores;
    Move move;
};
struct Table : Search {
    Pair seed;
    int v,p;
    vector<double> colR,colI,bandR,bandI;
    vector<unsigned> ok;
    u64 tested=0;
    // Logical Pauli (a | b<<2), where a is a flip on the two logical
    // bits and b fixes phases. This mask contains the allowed new checks.
    static unsigned admissible(int x,bool tooShort) {
        unsigned mask=0;
        for(int t=1;t<16;++t){
            bool anticommutes=par(((x>>2)&t)^((t>>2)&x));
            if(tooShort?anticommutes:(x!=0&&x!=t))mask|=1u<<t;
        }
        return mask;
    }
    void restrictWord(int flip,int phase,bool shortWord){
        int d=z[flip]^phase;
        int u=(d&p)?d^v:d;
        int a=(d&p?1:0)+(u?2:0), b=par(flip&v);
        if(u){
            int r=a+4*b+8*par(flip&u);
            ok[u]&=admissible(r,shortWord);
        } else {
            unsigned m0=admissible(a+4*b,shortWord),m1=admissible(a+4*b+8,shortWord);
            for(int j=1;j<L;++j)
                if(!(j&p))ok[j]&=(par(flip&j)?m1:m0);
        }
    }
    void walkWords(int i,int x,int z0,int left){
        if(!left)return;
        for(int j=i;j<n;++j)for(int k=1;k<=3;++k) {
            int a=x|((k&1)<<j),b=z0|((k>>1)<<j);
            restrictWord(a,b,left>1);
            walkWords(j+1,a,b,left-1);
        }
    }
    Scores init(const Pair& f,int distance) {
        seed=f;
        if(!prepare(f.g))throw runtime_error("no pair on this graph");
        int l=f.l,q=f.q,h=f.h;
        if(min({l,q,h})<0||max({l,q,h})>=L||l==q)throw runtime_error("invalid pair");
        v=l^q;p=v&-v;
        diagonal(h);
        column(h,l);
        colR.swap(re);colI.swap(im);re.resize(L);im.resize(L);
        column(h,q);
        bandR.resize(L);bandI.resize(L);
        double pw[22]={1};for(int j=1;j<=n;j++)pw[j]=pw[j-1]*s;
        for(int x=0;x<L;++x){
            int b=z[x]^v, yy=x&b;
            int k=wt(yy);
            double val=e[x]*sign((h&yy)^(v&x))*(1-(k&2))*pw[n-wt(x|b)];
            bandR[x]=(k&1)?0.:val;
            bandI[x]=(k&1)?val:0.;
        }
        walsh(L,bandR.data());walsh(L,bandI.data());
        if(abs(colR[q]/L-bandR[l])+abs(colI[q]/L-bandI[l])>1e-7*(d[l]+d[q]))
            throw runtime_error("band and column disagree");
        ok.assign(L,65534);
        if(distance>=2)walkWords(0,0,0,distance-1);
        return score(d[l],d[q],{bandR[l],bandI[l]});
    }
    // Convert a chosen check back to a graph with two basis labels.
    Pair update(Move m)const{
        int dx[]={0,v,m.u,m.u^v};
        int l=seed.l,h=seed.h;
        if(!m.a)return {g,l*0+h,l^dx[m.i],l^dx[m.j]};
        int delta=dx[m.a], r=dx[m.a==1?2:1];
        vector<int> b=A;
        if(m.i&1){
            for(int j=0;j<n;j++)if((delta>>j)&1)b[j]^=delta^(1<<j);
            int first=l^(delta&~h)^(m.i==3?delta:0);
            return {encode(b),h^delta,first,first^r^(m.j?delta:0)};
        }
        int pt=delta&-delta, t=bit(pt), D=delta^pt, nb=A[t];
        for(int j=0;j<n;j++)if(j!=t){
            b[j]&=~pt;
            if((D>>j)&1)b[j]^=nb|pt;
            if((nb>>j)&1)b[j]^=D;
        }
        b[t]=D;
        auto label=[&](int k,int eps){
            return (k&~pt)^(D&nb)^((k&pt)?D:0)^(eps?(pt|nb):0);
        };
        return {encode(b),h^pt,label(l,m.i/2),label(l^r,(m.i/2)^m.j)};
    }
    template<class F> void visit(F take) {
        int l=seed.l,q=seed.q;
        for(int u=1;u<L;++u)if(!(u&p)&&ok[u]){
            int j=l^u,k=q^u;
            double w[4]={d[l],d[q],d[j],d[k]};
            Complex mat[4][4];
            mat[1][0]={bandR[l],bandI[l]};mat[3][2]={bandR[j],bandI[j]};
            mat[2][0]={colR[j]/L,colI[j]/L};mat[3][0]={colR[k]/L,colI[k]/L};
            mat[2][1]={re[j]/L,im[j]/L};mat[3][1]={re[k]/L,im[k]/L};
            for(int i=0;i<4;++i)for(int z=0;z<i;++z)mat[z][i]=conj(mat[i][z]);
            for(int i=0;i<4;++i)for(int a=i+1;a<4;++a){
                int b=(i^a)==1?2:(i^a)==2?1:3;
                if(ok[u]&(1u<<(4*b))){
                    ++tested;
                    take(Step{score(w[i],w[a],mat[a][i]),{u,0,i,a}});
                }
            }
            for(int a=1;a<=3;++a){
                int r=a==1?2:1,t=r^a;
                for(int b=0;b<4;++b)if(ok[u]&(1u<<(a+4*b))){
                    int j0=par(b&r);
                    double sig=1-2*j0;
                    for(int f=par(a&b);f<4;f+=2){
                        double x=(w[0]+w[a])/2+times_i(mat[a][0],(-f)&3).real();
                        double y=(w[r]+w[t])/2+sig*times_i(mat[t][r],(-f)&3).real();
                        Complex z=(mat[r][0]+sig*mat[t][a]+times_i(mat[r][a],f)
                                    +sig*times_i(mat[t][0],(-f)&3))*0.5;
                        ++tested;
                        take(Step{score(x,y,z),{u,a,f,j0}});
                    }
                }
            }
        }
    }
};
#ifndef A40_NEIGHBORS_LIBRARY
struct Top {
    double value=-1;
    Pair pair;
    u64 tested=0;
    void put(double x,Pair a){value=x;pair=a;}
    void show(string name)const{
        if(value>=0){cout<<name<<' '<<value<<' ';pair.show();cout<<'\n';}
    }
};
int main(int argc,char **argv){
    try {
        if(argc<4 || argc>6) {
            cerr<<"Usage: neighbors min_extended rounds seed [mode [count]] < seeds\n"
                <<"Each seed: graph6 h l q. Mode 0=direct 1=hull 2=transverse 3=mixed 4=dump.\n";
            return 2;
        }
        int dist=stoi(argv[1]),rounds=stoi(argv[2]),mode=argc>4?stoi(argv[4]):0;
        int count=argc>5?stoi(argv[5]):1;
        if(dist<1||dist>6||rounds<1||mode<0||mode>4||count<=0)throw runtime_error("invalid search options");
        mt19937_64 rng(stoull(argv[3]));
        Table tab;Pair f;
        Top top[3],local;
        u64 steps=0,seeds=0,flags=0,ties=0;
        cout<<setprecision(16);
        while(cin>>f.g>>f.h>>f.l>>f.q){
            ++seeds;
            for(int j=0;j<count;++j){
                Pair cur=f;
                int goal=mode>=3?j%3:mode;
                local.value=-1;
                for(int rd=0;rd<rounds;++rd){
                    ++steps;
                    auto old=tab.init(cur,dist);
                    Step chosen{};
                    double best=-1;
                    // Greedy steps alternate with a random choice from the most
                    // promising alternatives. A fresh start explores a new path.
                    bool jump=rd>0&&(rd%5==1 || rd%5==2);
                    double temperature=jump?(rd%5==1?.030:.009):0.;
                    tab.visit([&](const Step &c){
                        auto &z=c.scores;
                        if(mode==4){
                            cout<<"move "<<c.move.u<<' '<<c.move.a<<' '<<c.move.i<<' '<<c.move.j<<' '
                                <<z.direct<<' '<<z.hull<<' '<<z.transverse<<' '<<z.success<<' ';
                            tab.update(c.move).show();cout<<'\n';
                        }
                        for(int i=0;i<3;++i)if(z.get(i)>top[i].value)top[i].put(z.get(i),tab.update(c.move));
                        if(z.maxval()>1+1e-9){
                            ++flags;cout<<"check "<<z.maxval()<<' ';tab.update(c.move).show();cout<<'\n';
                        }
                        if(abs(z.direct-1)<1e-10)++ties;
                        if(z.get(goal)>local.value)local.put(z.get(goal),tab.update(c.move));
                        if(!c.move.a&&!c.move.i&&c.move.j==1)return; // unchanged
                        double val=z.get(goal);
                        if(jump){
                            if(val<best-38*temperature)return;
                            double u=((rng()>>12)+.5)/4503599627370496.;
                            val-=temperature*log(-log(u));
                        }
                        if(val>best){best=val;chosen=c;}
                    });
                    if(best<0)break;
                    if(!jump&&rd>0&&rd%5==0&&local.value>old.get(goal)+1e-8)cur=local.pair;
                    else cur=tab.update(chosen.move);
                }
            }
            if(getenv("PROGRESS")&&seeds%100==0)cerr<<"seeds "<<seeds<<" steps "<<steps
                <<" tests "<<tab.tested<<" direct "<<top[0].value<<" hull "<<top[1].value<<" flags "<<flags<<'\n';
        }
        if(!cin.eof())throw runtime_error("bad seed");
        cout<<"seeds="<<seeds<<" steps="<<steps<<" tests="<<tab.tested<<" near_ties="<<ties<<" flags="<<flags<<'\n';
        top[0].show("direct");top[1].show("hull");top[2].show("transverse");
    }catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
}
#endif
