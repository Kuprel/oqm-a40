// Complete two-check neighborhoods of one n<=13 seed by integer arithmetic.
// Dense graph-basis bands followed by 315 signed 3-qubit stabilizer tests.
#define A40_COLUMNS_LIBRARY
#include "columns.cpp"
#include <tuple>
using i64=int64_t;
struct Q {
    i64 a=0,b=0;
    Q operator+(Q y)const{return {a+y.a,b+y.b};}
    Q operator-(Q y)const{return {a-y.a,b-y.b};}
    Q operator*(i64 y)const{return {a*y,b*y};}
    Q radical()const{return {7*b,a};}
    int signum() const {
        if(a==0)return (b>0)-(b<0);
        if(b==0 || (a>0)==(b>0))return a>0?1:-1;
        return ((__int128(a)*a>7*__int128(b)*b)==(a>0))?1:-1;
    }
    Q mag()const{return signum()<0?Q{-a,-b}:*this;}
    double val()const{return a+s*b;}
};
struct Packed {
    int a,b,c,d;
    Packed operator+(Packed p)const{return {a+p.a,b+p.b,c+p.c,d+p.d};}
    Packed operator-(Packed p)const{return {a-p.a,b-p.b,c-p.c,d-p.d};}
};
struct Dense : Search {
    vector<Packed> low;
    size_t index(int a,int b)const{return size_t(a)*(a+1)/2+b;}
    Packed entry(int a,int b)const{
        if(a>=b)return low[index(a,b)];
        Packed m=low[index(b,a)];
        return {m.a,m.b,-m.c,-m.d};
    }
    void build(const string &line,int h){
        if(!prepare(line)||n<3||n>13||h<0||h>=L)throw runtime_error("need 3..13 wires and valid orientation");
        low.resize(index(L-1,L-1)+1);
        vector<Packed> band(L);
        int power[14]={1,1};
        for(int j=2;j<=n;++j)power[j]=7*power[j-2];
        for(int v=0;v<L;++v){
            for(int x=0;x<L;++x){
                int b=z[x]^v,y0=x&b;
                int u=n-wt(x|b),k=wt(y0);
                int m=e[x]*sign((h&y0)^(x&v))*(1-(k&2))*power[u];
                band[x]={};
                if(k&1){if(u&1)band[x].d=m;else band[x].c=m;}
                else {if(u&1)band[x].b=m;else band[x].a=m;}
            }
            walsh(L,band.data());
            for(int j=0;j<L;++j){
                int i=j^v;
                auto t=band[j],u=band[i];
                if(t.a!=u.a||t.b!=u.b||t.c!=-u.c||t.d!=-u.d)throw runtime_error("band is not Hermitian");
                if(i>=j)low[index(i,j)]=t;
            }
        }
    }
    // Moments Tr(M P), with P=i^|x&z| X^x Z^z on the temporary 3 wires.
    void moments(int l,int v,int u,int w,Q *t)const{
        int ids[8]={l,l^v,l^u,l^v^u,l^w,l^v^w,l^u^w,l^v^u^w};
        for(int x=0;x<8;++x){
            Packed a[8];
            for(int j=0;j<8;++j)a[j]=entry(ids[j],ids[j^x]);
            walsh(8,a);
            for(int z0=0;z0<8;++z0){
                int k=wt(x&z0);
                auto p=a[z0];Q y;
                if(k&1){if(p.a||p.b)throw runtime_error("Pauli imaginary residual");y={p.c,p.d};}
                else {if(p.c||p.d)throw runtime_error("Pauli imaginary residual");y={p.a,p.b};}
                t[x+(z0<<3)]=y*(1-((k+1)&2));
            }
        }
    }
};
int phase(int u,int v) {
    int x=u&7,b=u>>3,y=v&7,c=v>>3;
    return (wt(x&b)+wt(y&c)-wt((x^y)&(b^c))+2*wt(b&y))&3;
}
struct Code {
    int p,q;
    int label[4][4],signs[4][4];
    Code(int a,int b):p(a),q(b){
        int c=a^b,x=0,z=0;
        for(int j=1;j<64;++j)if(j!=a&&j!=b&&j!=c&&!(phase(a,j)&1)&&!(phase(b,j)&1)){
            if(!x)x=j;
            else if(phase(x,j)&1){z=j;break;}
        }
        if(!z)throw runtime_error("missing logical axes");
        int gen[]={0,a,b,c},axes[]={0,x,z,x^z};
        for(int i=0;i<4;++i)for(int j=0;j<4;++j){
            label[i][j]=axes[i]^gen[j];
            int k=phase(axes[i],gen[j])+(j==3?phase(a,b):0);
            if(k&1)throw runtime_error("noncommuting label");
            signs[i][j]=1-(k&2);
        }
    }
    void apply(const Q *t,Q (&out)[4][4])const{
        for(int i=0;i<4;++i){
            for(int j=0;j<4;++j)out[i][j]=t[label[i][j]]*signs[i][j];
            walsh(4,out[i]);
        }
    }
};
struct Event {
    int u,w,p,q,sector;
    Q trace,x,y,z;
    void show()const{
        cout<<u<<' '<<w<<' '<<p<<' '<<q<<' '<<sector;
        for(Q t:{trace,x,y,z})cout<<' '<<t.a<<' '<<t.b;
        cout<<'\n';
    }
};
struct Log {
    u64 count=0,direct_ties=0,hull_ties=0,gains=0,outside=0,planes=0;
    double best=0;
    Event closest{};
    void test(int u,int w,const Code &c,int j,const Q (&a)[4][4]){
        Q t=a[0][j],x=a[1][j].mag(),y=a[2][j].mag(),z=a[3][j].mag();
        Q sum=x+y+z;
        Q least=(x-y).signum()<0?x:y;
        if((z-least).signum()<0)least=z;
        Q margin=sum.radical()-t*3,hull=sum+least.radical()-least*3-t;
        int direct=margin.signum(),facet=hull.signum();
        if(t.signum()<=0)throw runtime_error("nonpositive success");
        ++count;direct_ties+=direct==0;hull_ties+=facet==0;
        if(direct==0&&direct_ties==1){cout<<"tie ";Event{u,w,c.p,c.q,j,t,x,y,z}.show();}
        if(direct>0||facet>0){
            gains+=direct>0;outside+=facet>0;
            if(gains+outside<=30){cout<<"check ";Event{u,w,c.p,c.q,j,t,x,y,z}.show();}
        }
        if(direct<0&&s*sum.val()>3*best*t.val()){
            best=s*sum.val()/(3*t.val());closest={u,w,c.p,c.q,j,t,x,y,z};
        }
    }
};
int main(){
    try{
        string g;int h,l,q;
        vector<Code> codes;
        for(int a=1;a<64;++a)for(int b=a+1;b<64;++b)
            if((a^b)>b&&!(phase(a,b)&1))codes.emplace_back(a,b);
        if(codes.size()!=315)throw runtime_error("bad 3-qubit stabilizer count");
        cout<<setprecision(16);
        while(cin>>g>>h>>l>>q){
            Dense d;d.build(g,h);
            if(l<0||q<0||l>=d.L||q>=d.L||l==q)throw runtime_error("bad seed");
            int v=l^q,p=v&-v;
            Log log;
            cout<<"seed "<<g<<' '<<h<<' '<<l<<' '<<q<<'\n';
            for(int u=1;u<d.L;++u)if(!(u&p)){
                for(int w=u+1;w<d.L;++w)if(!(w&p)&&(u^w)>w){
                    Q t[64];d.moments(l,v,u,w,t);
                    ++log.planes;
                    for(const Code &c:codes){
                        Q a[4][4];
                        c.apply(t,a);
                        for(int j=0;j<4;++j)log.test(u,w,c,j,a);
                    }
                }
                if(getenv("PROGRESS")&&u%512<2)cerr<<u<<" of "<<d.L<<" tests "<<log.count<<" best "<<log.best<<" gains "<<log.gains<<'\n';
            }
            u64 m=d.L/2;
            if(log.planes!=(m-1)*(m-2)/6 || log.count!=1260*log.planes)throw runtime_error("incomplete");
            cout<<"planes="<<log.planes<<" tests="<<log.count<<" ties="<<log.direct_ties
                <<" hull_ties="<<log.hull_ties<<" gains="<<log.gains<<" outside="<<log.outside<<'\n';
            cout<<"near "<<log.best<<' ';log.closest.show();
            cout.flush();
        }
        if(!cin.eof())throw runtime_error("invalid seed line");
    }catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
}
