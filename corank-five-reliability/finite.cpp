// Pointwise optimum structure in corank five: all finite exceptional sizes.
// Compile: c++ -std=c++17 -O2 finite.cpp -o finite && ./finite
// The compiler must support signed 128-bit integers. No floating-point arithmetic.
// See README.md for the proof of the tangent bound used by search().

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Build with assertions enabled."
#endif

using std::array;
using std::clamp;
using std::max;
using std::min;
using std::pair;
using std::vector;

using Z = __int128_t;
using Vec = array<int,12>;
using Edge = pair<int,int>;
using Core = array<Edge,12>;
using Monomial = array<int,5>;

constexpr int Q = 512;
constexpr Vec first_excluded = {7,6,7,7,13,7,7,6,1,6,5,4};
constexpr Vec selected = {0,256,1280,1792,3840,3841,3849,3877,3925,3931,3951,3967};
constexpr array<int,7> contracted = {31,846,367,1006,2014,3951,3967};

array<Core,4> make_cores() {
    array<Core,4> G{};
    for (int i=0;i<8;i++) G[0][i]={i,(i+1)%8};
    for (int i=0;i<4;i++) G[0][8+i]={i,i+4};
    int t=0;
    for (int d:{1,2,4}) for (int i=0;i<8;i++)
        if (i<(i^d)) G[1][t++]={i,i^d};
    assert(t==12);
    G[2]={Edge{1,3},{1,4},{1,5},{2,3},{2,4},{2,5},
              {3,0},{4,6},{5,7},{0,6},{6,7},{7,0}};
    G[3]={Edge{1,4},{2,5},{1,2},{3,4},{4,5},{5,3},
              {3,0},{1,6},{2,7},{0,6},{6,7},{7,0}};
    return G;
}

Z power(Z x,int k) {
    Z t=1;
    while (k-->0) t*=x;
    return t;
}

struct Value {
    Z f=0;
    array<Z,12> g{}; // gradient
};

struct Polynomial {
    int k;
    vector<Monomial> terms;
    vector<Monomial> mixed_terms[12][12];

    Polynomial(const Core& G,int degree): k(degree) {
        assert(3<=k && k<=5);
        for (int x=0;x<4096;x++) {
            if (__builtin_popcount(x)!=k) continue;
            // Seven full edge sweeps suffice for every distance in an 8-vertex core.
            int seen=1;
            for (int t=0;t<7;t++) for (int i=0;i<12;i++) if (!(x>>i&1)) {
                auto [u,v]=G[i];
                if ((seen>>u&1)||(seen>>v&1)) seen|=(1<<u)|(1<<v);
            }
            if (seen!=255) continue;
            Monomial u{};
            int t=0;
            for (int i=0;i<12;i++) if (x>>i&1) u[t++]=i;
            terms.push_back(u);
            for (int a=0;a<k;a++) for (int b=0;b<k;b++) if (a!=b) {
                Monomial v{};
                int j=0;
                for (int h=0;h<k;h++) if (h!=a && h!=b) v[j++]=u[h];
                mixed_terms[u[a]][u[b]].push_back(v);
            }
        }
    }

    Value evaluate(const Vec& z) const {
        Value v;
        for (const auto& u:terms) {
            Z prefix[6]={1},suffix=1;
            for (int j=0;j<k;j++) prefix[j+1]=prefix[j]*z[u[j]];
            v.f+=prefix[k];
            for (int j=k-1;j>=0;j--) {
                v.g[u[j]]+=prefix[j]*suffix;
                suffix*=z[u[j]];
            }
        }
        return v;
    }

    Z mixed(const Vec& z,int i,int j) const {
        Z t=0;
        for (const auto& u:mixed_terms[i][j]) {
            Z v=1;
            for (int a=0;a<k-2;a++) v*=z[u[a]];
            t+=v;
        }
        return t;
    }
};

struct Certificate {
    const Polynomial& P;
    int m, U;  // U is rail total, or -1 for all edges in one group
    Z target;
    long long nodes=0, evaluations=0;
    bool search(Vec lo,Vec hi,Vec z) {
        nodes++;
        int ends[3]={0,(U<0?12:8),12}, totals[2]={(U<0?m:U),m-U};
        int groups=(U<0?1:2);
        for(int c=0;c<groups;c++){
            int l=ends[c],r=ends[c+1],s=totals[c];
            int L=0,H=0;
            for (int i=l;i<r;i++) { if(lo[i]>hi[i])return true; L+=lo[i];H+=hi[i]; }
            if (L>s||H<s)return true;
            int rest=s*Q;
            for(int i=l;i<r;i++){
                int low=lo[i],high=hi[i];
                lo[i]=max(low,s-H+high);hi[i]=min(high,s-L+low);
                assert(lo[i]<=hi[i]);
                z[i]=clamp(z[i],lo[i]*Q,hi[i]*Q);
                rest-=z[i];
            }
            for(int i=l;i<r && rest!=0;i++){
                int d=clamp(rest,lo[i]*Q-z[i],hi[i]*Q-z[i]);
                z[i]+=d;rest-=d;
            }
            assert(rest==0);
        }
        for(int it=0;;it++){
            const Value v=P.evaluate(z);
            evaluations++;
            if(v.f==0)break;
            Z gap=0,trend=0;
            int a=-1,b=-1;
            for(int c=0;c<groups;c++){
                int l=ends[c],r=ends[c+1];
                int h=-1,j=-1;
                for(int i=l;i<r;i++){
                    if(z[i]<hi[i]*Q && (h==-1 || v.g[i]>v.g[h])) h=i;
                    if(z[i]>lo[i]*Q && (j==-1 || v.g[i]<v.g[j])) j=i;
                }
                if(h==-1||j==-1||v.g[h]<=v.g[j])continue;
                for(int i=l;i<r;i++)
                    gap+=min(Z(0),v.g[i]-v.g[h])*(lo[i]*Q-z[i]);
                if(v.g[h]-v.g[j]>trend){
                    a=h; b=j; trend=v.g[h]-v.g[j];
                }
            }
            if(2*gap<=v.f && v.f+2*gap<=target)return true;
            if(a==-1 || it>=45)break;
            int d=min(hi[a]*Q-z[a],z[b]-lo[b]*Q);
            Z B=P.mixed(z,a,b);
            if(B>0)d=int(min(Z(d),(trend+B)/(2*B)));
            if(!d)break;
            z[a]+=d;z[b]-=d;
        }
        int split=-1,best=-1;
        for(int i=0;i<12;i++)if(lo[i]!=hi[i]){
            int d=z[i]%Q,merit=min(d,Q-d);
            if(merit>best){split=i;best=merit;}
        }
        if(best==0||split<0){
            evaluations++;
            for(int t:z)assert(t%Q==0);
            if(P.evaluate(z).f>target){
                std::cerr<<"Strictly better at m="<<m<<" U="<<U<<" k="<<P.k<<":";
                for(int t:z)std::cerr<<" "<<t/Q;
                std::cerr<<"\n";
                return false;
            }
            if(split==-1)return true;
        }
        int i=split,s=clamp(z[i]/Q,lo[i],hi[i]-1);
        Vec h=hi,l=lo;
        h[i]=s;l[i]=s+1;
        return search(lo,h,z)&&search(l,hi,z);
    }
};

long long roots=0,nodes=0,evals=0;
bool check(const Polynomial& P,int m,int U,Z target,Vec lo,Vec hi){
    Vec z;
    for(int i=0;i<12;i++)
        z[i]=(U<0?m*Q/12:(i<8?U*Q/8:(m-U)*Q/4));
    Certificate c{P,m,U,target*power(Q,P.k)};
    bool ok=c.search(lo,hi,z);
    roots++;nodes+=c.nodes;evals+=c.evaluations;
    return ok;
}
constexpr array<int,32> rounding={0,1,9,37,45,91,111,127,256,258,292,293,358,359,367,383,1280,772,836,838,846,877,1006,1007,1792,1796,1864,1865,1996,1901,2014,2015};
int main(){
    auto G=make_cores();
    int sizecount=0,splits=0,failed=0;
    for(int m=12;m<132;m++){
        const int q=m/12, r=m%12;
        if(q<first_excluded[r])continue;
        sizecount++;
        Vec x;
        for(int i=0;i<12;i++)x[i]=q+(selected[r]>>i&1);
        Polynomial F3(G[0],3),F4(G[0],4),F5(G[0],5);
        for(auto F:{&F3,&F4,&F5}){
            Z T=F->evaluate(x).f;
            for(int j=0;j<5;j++){
                Vec lo{},hi;hi.fill(m);
                if(j<2)hi[8*j]=0;
                Polynomial P(G[j<2?0:j-1],F->k);
                if(!check(P,m,-1,T,lo,hi)){std::cerr<<"core case "<<j<<"\n";failed++;}
            }
        }
        for(int U=8;U<=m-4;U++){
            int V=m-U;
            Vec y;
            for(int i=0;i<12;i++)y[i]=(i<8?U:2*V);
            if(F4.evaluate(y).f<=power(8,4)*F4.evaluate(x).f &&
               F5.evaluate(y).f<=power(8,5)*F5.evaluate(x).f)continue;
            splits++;
            int mask=rounding[U%8+8*(V%4)];
            assert(__builtin_popcount(mask&255)==U%8&&__builtin_popcount(mask>>8)==V%4);
            for(int i=0;i<12;i++)y[i]=(i<8?U/8:V/4)+(mask>>i&1);
            for(auto F:{&F3,&F4,&F5}){
                Z T=F->evaluate(y).f;
                for(int j:{0,8})for(int high:{0,1}){
                    Vec lo,hi;lo.fill(1);hi.fill(m);
                    int s=(j==0?U:V),b=(j==0?8:4);
                    if(high)lo[j]=(s+b-1)/b+1;
                    else hi[j]=s/b-1;
                    if(!check(*F,m,U,T,lo,hi)){std::cerr<<"mask "<<mask<<"\n";failed++;}
                }
            }
        }
    }
    std::cout<<"sizes "<<sizecount<<" splits "<<splits<<" roots "<<roots<<" nodes "<<nodes<<" evals "<<evals<<" failures "<<failed<<"\n";
    return failed>0;
}
