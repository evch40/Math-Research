// HeavyLetter.cpp
// Exclude a frequency >= 6 at length 5, size 29, with pair-injectivity
// and all windows of size <= 13.  No input files or third-party libraries.
// g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror HeavyLetter.cpp -o HeavyLetter
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

namespace {
using namespace std;
using Count = uint64_t;
constexpr int N = 7*7*7*7;
using Set = bitset<N>;
using Digits = array<int,4>;
using Anchor = array<int,4>;
Set nearByPI[N], farByPI[N], sameLetter[N];
[[noreturn]] void fail(const char *reason) {
    cerr << "FAIL: " << reason << endl;
    exit(1);
}
bool contact(int u,int v) { return abs(u-v)==1 || abs(u-v)==6; }

void initialize() {
    array<Digits,N> digit{};
    for (int x=0;x<N;++x)
        for (int j=3,k=x;j>=0;--j,k/=7) digit[x][j]=k%7;
    for (int x=0;x<N;++x) for (int y=0;y<x;++y) {
        int hits=0, equal=0;
        for (int j=0;j<4;++j) {
            hits+=contact(digit[x][j],digit[y][j]);
            equal+=digit[x][j]==digit[y][j];
        }
        if (equal>1) continue;
        nearByPI[x].set(y); nearByPI[y].set(x);
        if (!hits) continue;
        farByPI[x].set(y); farByPI[y].set(x);
        if (!equal) { sameLetter[x].set(y); sameLetter[y].set(x); }
    }
}

// The anchor S is the class at pivot letter 0, of size m = 6 or 7.
// In each suffix coordinate its letters are injective. Omitting 6 if m=6,
// they induce either a Hamiltonian path on six or a cycle on seven.
template<int m>
struct Covers {
    using Ordering = array<int,m>; // row index -> suffix digit
    struct Pattern { Ordering order; int graph; };
    static constexpr int iso=(m==6?2:14);
    static constexpr int complete=(1<<(m*(m-1)/2))-1;
    map<int,int> number;
    vector<Pattern> pattern;
    vector<array<array<int,360>,iso>> relabel;
    set<Anchor> atlas;
    Count raw=0;

    static int encode(const Ordering &p) {
        int key=0;
        for (int i=0;i<m;++i)
            for (int j=0;j<i;++j) key=2*key+contact(p[i],p[j]);
        return key;
    }
    static int image(int k,int letter) {
        if constexpr (m==6) return k ? 5-letter : letter;
        else return (k+(k<7?letter:-letter))%7;
    }
    Anchor canonical(Anchor h) const {
        Anchor best=h;
        for (int i:h) for (int k=0;k<iso;++k) {
            Anchor a{};
            for (int j=0;j<4;++j) a[j]=relabel[i][k][h[j]];
            sort(a.begin(),a.end());
            best=min(best,a);
        }
        return best;
    }
    void build() {
        Ordering p{};
        iota(p.begin(),p.end(),0);
        do {
            int key=encode(p);
            if (!number.count(key)) {
                number[key]=int(pattern.size());
                pattern.push_back({p,key});
            }
        } while (next_permutation(p.begin(),p.end()));
        if (pattern.size()!=360) fail("unexpected number of paths or cycles");
        relabel.resize(360);
        for (int i=0;i<360;++i) for (int k=0;k<iso;++k)
            for (int j=0;j<360;++j) {
                for (int z=0;z<m;++z)
                    p[image(k,pattern[i].order[z])]=pattern[j].order[z];
                relabel[i][k][j]=number.at(encode(p));
            }
        // Fix the first Pattern as 0 by permuting rows; sort the other three.
        for (int i=0;i<360;++i) for (int j=i;j<360;++j)
            for (int k=j;k<360;++k)
                if ((pattern[0].graph|pattern[i].graph|pattern[j].graph|
                     pattern[k].graph)==complete) {
                    ++raw;
                    atlas.insert(canonical({0,i,j,k}));
                }
    }
};

// The suffix pool for letters 2,3,4,5 is small; guard the bit-width.
using Mask=__uint128_t;
int weight(Mask t) {
    return popcount(uint64_t(t))+popcount(uint64_t(t>>64));
}
int first(Mask t) {
    return uint64_t(t) ? countr_zero(uint64_t(t)) :
        64+countr_zero(uint64_t(t>>64));
}
struct Search {
    Set nearPool;
    int farId[128]{}, maxWidth=0;
    Mask all=0, weak[128]{}, strong[128]{}, inside[128]{};
    Count tuples=0, tested=0, calls=0;
    void prepare(const vector<int> &anchor) {
        Set farPool;
        nearPool.set(); farPool.set();
        for (int x:anchor) { nearPool&=nearByPI[x]; farPool&=farByPI[x]; }
        int size=int(farPool.count());
        if (size>=128) fail("pool width");
        maxWidth=max(maxWidth,size);
        int n=0;
        for (int v=farPool._Find_first();v<N;v=farPool._Find_next(v))
            farId[n++]=v;
        all=(Mask(1)<<n)-1;
        for (int i=0;i<n;++i) {
            weak[i]=strong[i]=inside[i]=0;
            int a=farId[i];
            for (int j=0;j<n;++j) {
                int b=farId[j];
                if (nearByPI[a][b]) weak[i]|=Mask(1)<<j;
                if (farByPI[a][b]) strong[i]|=Mask(1)<<j;
                if (sameLetter[a][b]) inside[i]|=Mask(1)<<j;
            }
        }
    }
    Mask meet(Mask t,const Mask *neighbors) const {
        Mask out=all;
        for (;t;t&=t-1) out&=neighbors[first(t)];
        return out;
    }
    template<int k,class Fn>
    void choose(Mask pool,Fn&& fn,Mask chosen=0) const {
        if constexpr (k==1) {
            for (;pool;pool&=pool-1) fn(chosen|(pool&-pool));
        } else {
            while (weight(pool)>=k) {
                int i=first(pool);
                Mask bit=pool&-pool;
                pool&=pool-1;
                choose<k-1>(pool&inside[i],fn,chosen|bit);
            }
        }
    }

    // Relaxed last step. The two remaining pivot letters differ by two:
    // same-class pairs require no suffix agreement and separation;
    // cross-class pairs allow one agreement, still requiring separation.
    bool finish(Set p,Set q,int need) {
        ++calls;
        if (need<=0) return true;
        if (int((p|q).count())<need) return false;
        if (p.count()>q.count()) swap(p,q);
        if (p.none()) {
            if (need>7) return false;
            for (int i=q._Find_first();i<N;i=q._Find_next(i)) {
                q.reset(i);
                if (finish(p,q&sameLetter[i],need-1)) return true;
            }
            return false;
        }
        int i=p._Find_first();
        p.reset(i);
        return finish(p&sameLetter[i],q&farByPI[i],need-1) ||
            finish(p,q,need);
    }
    template<int m>
    void test(Mask A,Mask B,Mask C,Mask D) {
        ++tuples;
        Mask chosen=A|B|C|D;
        Set p=nearPool,q=nearPool;
        for (Mask t=chosen;t;t&=t-1) {
            int x=farId[first(t)];
            p&=(A&(t&-t))?nearByPI[x]:farByPI[x];
            q&=(D&(t&-t))?nearByPI[x]:farByPI[x];
        }
        int need=29-m-weight(chosen);
        if (int((p|q).count())<need || p.count()<3 || q.count()<3) return;
        ++tested;
        if (finish(p,q,need)) fail("a completion survives");
    }

    // Actual pivot letters 0,1,2,3,4,5,6 support S,P,A,B,C,D,Q.
    // Required strong cross pairs within A,B,C,D: AC, AD, BD.
    void seven() {
        choose<3>(all,[&](Mask A) {
            Mask ac=meet(A,strong);
            choose<3>(ac,[&](Mask D) {
                if (D>A) return; // reflection
                Mask poolC=ac&meet(D,weak);
                choose<3>(meet(A,weak)&meet(D,strong),[&](Mask B) {
                    choose<3>(poolC&meet(B,weak),[&](Mask C) {
                        test<7>(A,B,C,D);
                    });
                });
            });
        });
    }
    void six() {
        // After reflection the far sizes are 4333,4433,3433,3443.
        choose<4>(all,[&](Mask A) {
            Mask ac=meet(A,strong);
            choose<3>(ac,[&](Mask D) {
                Mask poolB=meet(A,weak)&meet(D,strong);
                choose<3>(ac&meet(D,weak),[&](Mask C) {
                    Mask b=poolB&meet(C,weak);
                    choose<3>(b,[&](Mask B){ test<6>(A,B,C,D); });
                    choose<4>(b,[&](Mask B){ test<6>(A,B,C,D); });
                });
            });
        });
        choose<4>(all,[&](Mask B) {
            Mask ab=meet(B,weak);
            choose<3>(meet(B,strong),[&](Mask D) {
                Mask poolC=ab&meet(D,weak);
                choose<3>(ab&meet(D,strong),[&](Mask A) {
                    Mask c=poolC&meet(A,strong);
                    choose<3>(c,[&](Mask C){ test<6>(A,B,C,D); });
                    choose<4>(c,[&](Mask C) {
                        if (B>C) test<6>(A,B,C,D); // reflection
                    });
                });
            });
        });
    }

    template<int m>
    void run() {
        Covers<m> covers;
        covers.build();
        for (auto h:covers.atlas) {
            vector<int> anchor(m);
            for (int j=0;j<m;++j)
                for (int i:h) anchor[j]=anchor[j]*7+covers.pattern[i].order[j];
            prepare(anchor);
            if constexpr (m==6) six(); else seven();
        }
        cout<<"frequency "<<m<<": raw "<<covers.raw
            <<"; anchors "<<covers.atlas.size()<<"; max pool "<<maxWidth
            <<"; far tuples "<<tuples<<"; near tests "<<tested
            <<"; recursion calls "<<calls<<endl;
    }
};
} // namespace

int main() {
    initialize();
    Search{}.run<7>();
    Search{}.run<6>();
    cout<<"PASS: no heavy letter"<<endl;
}

