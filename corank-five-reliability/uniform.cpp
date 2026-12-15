// Uniform all-terminal reliability, excess four: sufficient cases.
// Compile: c++ -std=c++17 -O2 uniform.cpp -o uniform && ./uniform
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
    int m;
    Z target; // F(witness) times Q^k
    long long nodes=0, evaluations=0;

    // Returns true iff all integral vectors x in [lo,hi], sum x_i=m,
    // satisfy F(Q*x) <= target. At entry z is only an initial guess.
    bool search(Vec lo,Vec hi,Vec z) {
        nodes++;
        int low=0,high=0;
        for (int i=0;i<12;i++) {
            low+=lo[i]; high+=hi[i];
        }
        if (low>m || high<m) return true;
        for (int i=0;i<12;i++) {
            int L=lo[i],H=hi[i];
            lo[i]=max(L,m-high+H);
            hi[i]=min(H,m-low+L);
            assert(lo[i]<=hi[i]);
        }

        // Move to the scaled box with sum m*Q.
        int rest=m*Q;
        for (int i=0;i<12;i++) {
            z[i]=clamp(z[i],lo[i]*Q,hi[i]*Q);
            rest-=z[i];
        }
        for (int i=0;i<12 && rest!=0;i++) {
            int d=clamp(rest,lo[i]*Q-z[i],hi[i]*Q-z[i]);
            z[i]+=d; rest-=d;
        }
        assert(rest==0);

        for (int iteration=0;;iteration++) {
            const Value v=P.evaluate(z);
            evaluations++;
            if (v.f==0) break; // No log-tangent here. Split instead.
            int a=-1,b=-1;
            for (int j=0;j<12;j++) {
                if (z[j]<hi[j]*Q && (a==-1 || v.g[j]>v.g[a])) a=j;
                if (z[j]>lo[j]*Q && (b==-1 || v.g[j]<v.g[b])) b=j;
            }
            // At a stationary point the linearized gain is nonpositive.
            if (a==-1 || b==-1 || v.g[a]<=v.g[b]) {
                if (v.f<=target) return true;
                break;
            }
            if (v.f<=target) {
                Z gap=0;
                for (int j=0;j<12;j++)
                    gap+=min(Z(0),v.g[j]-v.g[a])*(lo[j]*Q-z[j]);
                assert(gap>=0);
                if (2*gap<=v.f && v.f+2*gap<=target) return true;
            }
            // Optional acceleration: search for a better tangent by exchanging
            // two coordinates. Correctness does not require convergence.
            if (iteration>=45) break;
            int d=min(hi[a]*Q-z[a],z[b]-lo[b]*Q);
            Z B=P.mixed(z,a,b), A=v.g[a]-v.g[b];
            if (B>0) d=int(min(Z(d),(A+B)/(2*B)));
            if (!d) break;
            z[a]+=d; z[b]-=d;
        }

        // Split at the most fractional unfixed coordinate.
        int split=-1,best=-1;
        for (int i=0;i<12;i++) if (lo[i]!=hi[i]) {
            int d=z[i]%Q,merit=min(d,Q-d);
            if (merit>best) { split=i; best=merit; }
        }
        if (best==0 || split<0) {
            evaluations++;
            for (int i=0;i<12;i++) assert(z[i]%Q==0);
            if (P.evaluate(z).f>target) {
                std::cerr<<"Strictly better vector at m="<<m<<" k="<<P.k<<":";
                for (int t:z) std::cerr<<" "<<t/Q;
                std::cerr<<"\n";
                return false;
            }
            if (split==-1) return true;
        }
        const int i=split,s=clamp(z[i]/Q,lo[i],hi[i]-1);
        Vec h=hi, l=lo;
        h[i]=s; l[i]=s+1;
        return search(lo,h,z) && search(l,hi,z);
    }
};

int main() {
    const auto cores=make_cores();
    long long cases=0,roots=0,nodes=0,evaluations=0;
    for (int r=0;r<12;r++) for (int q=0;q<first_excluded[r];q++) {
        int m=12*q+r;
        if (m<5) continue;
        assert(m<=148);
        cases++;
        int mask=(q?selected[r]:contracted[m-5]);
        Vec x;
        for (int i=0;i<12;i++) x[i]=q+(mask>>i&1);
        for (int k=3;k<=5;k++) {
            Z target=Polynomial(cores[0],k).evaluate(x).f*power(Q,k);
            for (int g=0;g<4;g++) {
                Polynomial P(cores[g],k);
                Certificate c{P,m,target};
                Vec lo{},hi,z;
                hi.fill(m); z.fill(m*Q/12);
                if (!c.search(lo,hi,z)) {
                    std::cerr<<"core="<<g<<"\n";
                    return 1;
                }
                roots++;
                nodes+=c.nodes;
                evaluations+=c.evaluations;
            }
        }
    }
    assert(cases==71 && roots==852);
    std::cout<<"All upper bounds passed. Sizes: "<<cases<<"; roots: "<<roots
             <<"; boxes: "<<nodes<<"; evaluations: "<<evaluations<<".\n";
}
