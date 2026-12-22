// Heuristic graph-basis columns. Recheck the records with certificate.py.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using u64 = uint64_t;
const double s = sqrt(7.);
inline int wt(int x) { return __builtin_popcount(x); }
inline int bit(int x) { return __builtin_ctz(x); }
inline int sign(int x) { return 1-2*__builtin_parity(x); }
using C = array<double,2>;
template<class T> void walsh(int L,T* a) {
    for(int k=1;k<L;k*=2)
        for(int i=0;i<L;i+=2*k) for(int j=i;j<i+k;++j) {
            T u=a[j],v=a[j+k]; a[j]=u+v; a[j+k]=u-v;
        }
}
struct Record {
    double value=-1;
    string graph;
    int h=0,l=0,q=0;
    void take(double z, const string &g, int i, int j, int k) {
        if(z>value) {value=z;graph=g;h=i;l=j;q=k;}
    }
    void show(const char *test) const {
        if(value>=0) cout<<test<<' '<<setprecision(16)<<value<<' '<<graph<<' '<<h<<' '<<l<<' '<<q<<'\n';
    }
};
struct Results {
    u64 read=0, graphs=0, bases=0, columns=0, pairs=0, flags=0;
    Record direct, transverse, hull, entry;
    void report() const {
        cout<<"read="<<read<<" graphs="<<graphs<<" bases="<<bases<<" columns="<<columns
            <<" pairs="<<pairs<<" flags="<<flags<<'\n';
        direct.show("direct"); transverse.show("transverse"); hull.show("hull");entry.show("entry");
        cout.flush();
    }
};
struct Search {
    int minbase=1, mind=1, n=0,L=0;
    vector<int> z,y,e,A,allowed,tests;
    vector<double> coef,d,re,im;
    vector<uint8_t> banned;
    string g;
    // Exclude a weight < mind word through the new vertex. Such a word has
    // support size 1+wt(x | (Gx ^ v)), where v is the new neighborhood.
    void forbid(int x,int v,int start,int budget) {
        banned[v]=1;
        if(budget>0) for(int j=start;j<n;++j)
            if(!(x>>j&1))forbid(x,v^(1<<j),j+1,budget-1);
    }
    bool prepare(const string &line) {
        g=line;if(g.empty())throw runtime_error("empty graph");
        n=g[0]-63;
        if(n<1||n>21||g.size()!=size_t(1+(n*(n-1)/2+5)/6))
            throw runtime_error("expected one short graph6 string, 1..21 vertices");
        for(char c:g)if(c<63||c>126)throw runtime_error("bad graph6 byte");
        A.assign(n,0); L=1<<n;
        for(int j=1,t=0;j<n;j++)for(int i=0;i<j;i++,t++)
            if(((g[1+t/6]-63)>>(5-t%6))&1){ A[j]|=1<<i; A[i]|=1<<j; }
        z.resize(L);e.resize(L);y.resize(L);coef.resize(L);
        double p[22]={1};
        for(int i=1;i<=n;++i)p[i]=s*p[i-1];
        z[0]=y[0]=0;e[0]=1;coef[0]=p[n];
        tests.clear();
        for(int j=1;j<L;j++){
            int k=j&(j-1), a=A[bit(j)];
            z[j]=z[k]^a;
            int w=wt(j|z[j]);
            if(w<minbase||w+1<mind)return false;
            if(w<mind)tests.push_back(j);
            e[j]=e[k]*sign(k&a);
            y[j]=j&z[j];
            coef[j]=e[j]*((wt(y[j])&2)?-1:1)*p[n-w];
        }
        banned.assign(L,0);banned[0]=1;
        if(mind>=2)for(int x=0;x<L;++x)if(wt(x)<=mind-2) {
            for(int u=x;;u=(u-1)&x){
                forbid(x,z[x]^u,0,mind-2-wt(x)); if(!u)break;
            }
        }
        allowed.clear();
        for(int v=1;v<L;++v)if(!banned[v]){
            bool valid=true;
            for(int x:tests)if(!__builtin_parity(x&v)){valid=false;break;}
            if(valid)allowed.push_back(v);else banned[v]=1;
        }
        d.resize(L);re.resize(L);im.resize(L);
        return !allowed.empty();
    }
    void diagonal(int h) {
        for(int j=0;j<L;++j)d[j]=coef[j]*sign(h&y[j]);
        walsh(L,d.data());
    }
    // M = H^n CZ (tensor_i (sqrt(7) I+X+(-1)^h_i Y+Z)) CZ H^n.
    // Compute M[:,l] by passing a signed Walsh column through the product.
    void column(int h,int l) {
        for(int x=0;x<L;++x){ re[x]=e[x]*sign(l&x); im[x]=0; }
        for(int k=1;k<L;k*=2){
            double u=h&k?-1:1;
            for(int i=0;i<L;i+=2*k)for(int j=i;j<i+k;++j){
                double a=re[j],b=im[j],c=re[j+k],f=im[j+k];
                re[j]=(s+1)*a+c+u*f; im[j]=(s+1)*b+f-u*c;
                re[j+k]=a-u*b+(s-1)*c; im[j+k]=b+u*a+(s-1)*f;
            }
        }
        for(int x=0;x<L;++x){ re[x]*=e[x];im[x]*=e[x]; }
        walsh(L,re.data()); walsh(L,im.data());
        if(d[l]<=0 || abs(re[l]/L-d[l])+abs(im[l]/L)>1e-7*d[l])
            throw runtime_error("inconsistent column and diagonal");
    }
    // All scores have boundary one. "hull" is a diagnostic only.
    int compare(Results &r,int h,int l,bool dump=false) {
        ++r.columns;
        r.pairs+=allowed.size();
        double top=-1;
        int next=-1;
        for(int v:allowed){
            int q=l^v;
            double a=2*abs(re[q])/L,b=2*abs(im[q])/L,c=abs(d[l]-d[q]),w=d[l]+d[q];
            double rho=sqrt(a*a+b*b)/(2*min(d[l],d[q]));
            double t=a+b+c,u=min({a,b,c});
            if(a>b)swap(a,b);
            if(b>c)swap(b,c);
            double dist=s*t/(3*w), tr=(c+sqrt(a*a+b*b))/w, hull=(t+(s-3)*u)/w;
            if(dump)cout<<"pair "<<l<<' '<<q<<' '<<setprecision(17)<<d[l]<<' '<<d[q]<<' '
                        <<re[q]/L<<' '<<im[q]/L<<'\n';
            if(max({dist,tr,hull})>1.000000001){
                ++r.flags;
                cout<<"check "<<setprecision(16)<<max({dist,tr,hull})<<' '<<g<<' '<<h<<' '<<l<<' '<<q<<'\n';
            }
            r.direct.take(dist,g,h,l,q);r.transverse.take(tr,g,h,l,q);
            r.entry.take(rho,g,h,l,q);r.hull.take(hull,g,h,l,q);
            if(hull>top){top=hull;next=q;}
        }
        return next;
    }
};
#ifndef A40_COLUMNS_LIBRARY
int main(int argc,char **argv) {
    try {
        if(argc<5 || argc>7) {
            cerr<<"Usage: columns min_base min_extended orientations columns [seed [progress]] < graph6\n"
                <<"Use 0 for all orientations and/or columns. For a unit test use columns dump h l 0.\n";
            return 2;
        }
        Results r;
        Search a;
        bool dump=string(argv[1])=="dump";
        int H=1,K=1;
        if(!dump){
            a.minbase=stoi(argv[1]); a.mind=stoi(argv[2]); H=stoi(argv[3]); K=stoi(argv[4]);
            if(min({H,K,a.mind,a.minbase})<0||a.mind>7)throw runtime_error("bad limits");
        }
        mt19937_64 rng(argc>=6?stoull(argv[5]):40);
        int progress=argc>=7?stoi(argv[6]):0;
        string g;
        while(cin>>g){
            ++r.read;
            if(!a.prepare(g))continue;
            ++r.graphs;
            int L=a.L, step=int(rng()&(L/2-1))|1;
            int nh=H?min(H,L/2):L/2,nk=K?min(K,L):L;
            for(int b=0;b<nh;++b){
                int h=dump?stoi(argv[2]):(nh==L/2?b:int((u64(b)*step)&(L/2-1)));
                if(h<0||h>=L)throw runtime_error("bad orientation");
                ++r.bases; a.diagonal(h);
                auto mm=minmax_element(a.d.begin(),a.d.end());
                int seeds[]={int(mm.first-a.d.begin()),int(mm.second-a.d.begin()),0};
                int start=int(rng()&(L-1)),stride=int(rng()&(L-1))|1;
                vector<bool> seen(L,false);
                int follow=-1;
                for(int j=0,done=0;done<nk;++j){
                    int l=dump?stoi(argv[3]):(nk==L?j:(j<3?seeds[j]:(j%2&&follow>=0&&!seen[follow]?follow:int((start+u64(stride)*((j-3)/2))&(L-1)))));
                    if(l<0||l>=L)throw runtime_error("bad column");
                    if(seen[l])continue;
                    seen[l]=true;++done;
                    a.column(h,l);follow=a.compare(r,h,l,dump);
                }
            }
            if(progress>0&&r.graphs%progress==0)cerr<<"read "<<r.read<<", kept "<<r.graphs<<", pairs "<<r.pairs<<", direct "<<r.direct.value<<", hull "<<r.hull.value<<", flags "<<r.flags<<'\n';
        }
        r.report();
    } catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
}
#endif
