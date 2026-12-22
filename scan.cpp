// Reads connected graph6 representatives, one per line. See README.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using i64=int64_t;
struct Q {
    int a,b; // a+b sqrt(7)
    Q operator+(Q z)const{return {a+z.a,b+z.b};}
    Q operator-(Q z)const{return {a-z.a,b-z.b};}
    Q operator*(int k)const{return {a*k,b*k};}
    Q radical()const{return {7*b,a};}
    int sgn()const{
        if(!a) return (b>0)-(b<0);
        if(!b || (a>0)==(b>0)) return a>0 ? 1:-1;
        return (i64(a)*a>7*i64(b)*b)==(a>0) ? 1:-1;
    }
    double val()const{return a+b*sqrt(7.);}
};
inline int bit(int x){return __builtin_ctz(x);}
inline int wt(int x){return __builtin_popcount(x);}
constexpr int cap=12;
constexpr int limit=1<<cap;
struct Quartet {int a,b,c,d,r;};
#ifdef BATCH
#include "batch.h"
#endif
struct Result {
    i64 graphs=0, quartets=0, ties=0, violations=0, outside=0;
    double best=0;
    string graph;
    int h=0,l=0,r=0;
    void update(const string& g,int i,int j,int k,Q s,Q m) {
        double score=sqrt(7.)*(4*m.val()/s.val()-1);
        if(score>best){best=score; graph=g;h=i;l=j;r=k;}
    }
};
void graph(const string& g, Result &res, int mindist, bool histogram){
    const int n=g[0]-63;
    if(n<2||n>cap||int(g.size())!=1+(n*(n-1)/2+5)/6) abort();
    int A[cap]={};
    for(int j=1,t=0;j<n;j++)for(int i=0;i<j;i++,t++)
        if(((g[1+t/6]-63)>>(5-t%6))&1){ A[j]|=1<<i; A[i]|=1<<j; }
    const int L=1<<n;
    Q pow[cap+1]={{1,0}}, base[limit],w[limit];
    int fast[limit];
    int z[limit]={},e[limit]={},y[limit]={};
    for(int i=1;i<=n;i++)pow[i]=pow[i-1].radical();
    base[0]=pow[n];
    int bsum=0;
    int minword=n;
    for(int j=1;j<L;j++){
        int k=j&(j-1), a=A[bit(j)];
        z[j]=z[k]^a;
        e[j]=e[k]^__builtin_parity(k&a);
        y[j]=j&z[j];
        int d=wt(j|z[j]);
        minword=min(minword,d);
        if(d<mindist)return;
        bsum+=pow[n-d].b;
        base[j]=pow[n-d]*(((e[j]+wt(y[j])/2)&1)?-1:1);
    }
    // Histogram-only mode counts distance four for the 12-vertex file.
    if(mindist==4 && histogram){
        res.graphs+=(minword==4);
        if(minword==4 && getenv("FOUR_LIST"))cout<<g<<'\n';
        return;
    }
    if(mindist<0 && minword> -mindist)return;
    vector<Quartet> qs;
    for(int r=0;r<n;r++){
        if(!A[r])abort();
        int p=1<<r,q=A[r];
        for(int l=0;l<L;l++)if(!(l&p)&&!(l&(q&-q)))
            qs.push_back({l,l^p,l^q,l^p^q,r});
    }
    // Each W is a signed sum. The absolute coefficient sums are
    // bounded by (1+sqrt(7))^n because the graph word contains X support.
    // For n=12 this is below 5.52e6. Scale by 31 to keep 12 * fast
    // within int32. |31 sqrt(7)-82| < 19/1000.
    const int err=n<=11 ? 51000 : 22*(19*bsum/1000+1);
    res.graphs++;
    // Complementing h leaves the sign of every term unchanged (#Y is even).
    res.quartets+=i64(L/2)*qs.size();
#ifdef BATCH
    Screen screen;
    screen.init(L,base,y);
    int pending=(1<<lanes)-1;
#endif
    for(int h=0;h<L/2;h++){
#ifdef BATCH
        if(L>=2*lanes && (h&(lanes-1))==0)pending=screen.run(L,h,y,qs);
        if(!(pending&(1<<(h&(lanes-1)))))continue;
#endif
        for(int j=0;j<L;j++) w[j]=base[j]*(1-2*__builtin_parity(h&y[j]));
        for(int k=1;k<L;k*=2)
            for(int s=0;s<L;s+=2*k)
                for(int j=s;j<s+k;j++){
                    Q a=w[j],b=w[j+k]; w[j]=a+b;w[j+k]=a-b;
                }
        // |48 sqrt(7)-127| < 1/250. Since weight >= wt(x), each
        // coefficient b has |b| <= (1+sqrt(7))^11/sqrt(7) < 572000.
        // Thus the error on each 48 W is <2300. Neither inequality can
        // fail when 10 max W < 3 sum W. Keep near misses (>35%) too.
        if(n<=11) for(int j=0;j<L;j++) fast[j]=48*w[j].a+127*w[j].b;
        else for(int j=0;j<L;j++) fast[j]=31*w[j].a+82*w[j].b;
        for(auto t:qs){
            int x=fast[t.a], y1=fast[t.b], z1=fast[t.c], v1=fast[t.d];
            if(10*max(max(x,y1),max(z1,v1)) + err < 3*(x+y1+z1+v1))continue;
            Q a=w[t.a], b=w[t.b], c=w[t.c], d=w[t.d];
            Q sum=a+b+c+d;
            // max and min in Q(sqrt(7))
            int i=(a-b).sgn()>=0?t.a:t.b, j=(c-d).sgn()>=0?t.c:t.d;
            int u=i^t.a^t.b,v=j^t.c^t.d;
            int l=(w[i]-w[j]).sgn()>=0?i:j;
            Q m=w[l],lo=(w[u]-w[v]).sgn()<0?w[u]:w[v];
            // L1 target. The denominator is positive for full-rank inputs.
            Q test=m*14-sum*5;
            int sign=test.sgn();
            res.ties+=(sign==0);res.violations+=(sign>0);
            // Facets of the convex hull of stabilizer states and T inputs.
            Q dom=(m+lo)*14-sum*8-(m+lo*3-sum).radical()*2;
            res.outside+=dom.sgn()>0;
            if(sign>0 && res.violations<5)
                cerr<<"WITNESS "<<g<<" "<<h<<" "<<l<<" "<<t.r<<" test "<<test.a<<" + "<<test.b<<" sqrt(7)\n";
            if(sign<0 && (m*20-sum*7).sgn()>0)res.update(g,h,l,t.r,sum,m);
        }
    }
}
int main(int argc,char**argv){
    bool histogram=argc>1 && string(argv[1])=="--count-four";
    int dist=histogram?4:(argc>1?atoi(argv[1]):1);
    Result res; string g; int n=0;
    while(cin>>g){
        n++; graph(g,res,dist,histogram);
        if(!histogram && getenv("PROGRESS") && n%500==0)
            cerr<<n<<" "<<g<<" "<<res.ties<<" "<<res.violations<<" "<<res.outside<<"\n";
    }
    if(histogram){cout<<"read="<<n<<" minimum_four="<<res.graphs<<"\n";return 0;}
    cout.precision(14);
#ifdef BATCH
    cout<<"batched ";
#endif
    cout<<"read="<<n<<" scanned="<<res.graphs<<" quartets="<<res.quartets
        <<" ties="<<res.ties<<" improved="<<res.violations<<" outsideHull="<<res.outside

#ifdef BATCH
        <<" sampledNear="
#else
        <<" near="
#endif
        <<res.best<<" "<<res.graph<<" "<<res.h<<" "<<res.l<<" "<<res.r<<"\n";
}
