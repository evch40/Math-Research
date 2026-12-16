// Exclusion at 29 words when all windows have size at most 13
// and all single-letter counts are bounded by 5.
// GNU C++20. Run without command-line arguments.
// Final two-label recursion follows the companion HeavyLetter.cpp.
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


// Anchor S has five rows. In each of the four suffix columns, the pair of
// omitted residues may be normalized to {0,h}, h = 1,2,3. Its stabilizer
// is x -> h-x. Keep actual digit patterns modulo this stabilizer: when
// h=3 the abstract separation graph has extra symmetries not induced by it.
struct Covers {
    using Column = array<int,5>;
    map<Column,int> labels;
    vector<Column> letters;
    vector<int> graphs;
    int relabel[120][180]{};
    vector<Anchor> atlas;
    int normal(Column p,int h) {
        Column q;
        for(int j=0;j<5;++j) q[j]=(h+7-p[j])%7;
        return labels.at(min(p,q));
    }
    void build() {
        for(int h=1;h<=3;++h) {
            Column p{};
            int i=0;
            for(int a=1;a<7;++a) if(a!=h) p[i++]=a;
            do {
                Column q;
                for(int j=0;j<5;++j) q[j]=(h+7-p[j])%7;
                if(q<p) continue;
                labels[p]=int(letters.size());
                letters.push_back(p);
                int graph=0;
                for(int a=0;a<5;++a) for(int b=0;b<a;++b)
                    graph=2*graph+contact(p[a],p[b]);
                graphs.push_back(graph);
            } while(next_permutation(p.begin(),p.end()));
        }
        if(letters.size()!=180) fail("wrong column count");
        Column p={0,1,2,3,4};
        int row=0;
        do {
            for(int c=0;c<180;++c) {
                Column q;
                for(int j=0;j<5;++j) q[j]=letters[c][p[j]];
                relabel[row][c]=normal(q,1+c/60);
            }
            ++row;
        } while(next_permutation(p.begin(),p.end()));
        scan(0,0,{});
    }
    void scan(int d,int edges,Anchor a) {
        if(d==4) {atlas.push_back(a); return;}
        for(int i=d?a[d-1]:0;i<180;++i) {
            int e=edges|graphs[i];
            if(d==3 && e!=1023) continue;
            a[d]=i;
            bool minimal=true;
            for(auto &r:relabel) {
                Anchor y{};
                for(int j=0;j<=d;++j) {
                    int k=j,v=r[a[j]];
                    while(k && y[k-1]>v) {y[k]=y[k-1]; --k;}
                    y[k]=v;
                }
                if(lexicographical_compare(y.begin(),y.begin()+d+1,a.begin(),a.begin()+d+1)) {
                    minimal=false; break;
                }
            }
            if(minimal) scan(d+1,e,a);
        }
    }
};

constexpr int cap=320;
using Mask=bitset<cap>;
struct Search {
    Set nearPool;
    int farId[cap]{}, maxWidth=0;
    Mask all, weak[cap], strong[cap], inside[cap];
    Count tuples=0,tested=0,calls=0, roots=0, wings=0, splits=0;
    void prepare(const array<int,5>&anchor) {
        Set farPool;
        nearPool.set();farPool.set();
        for(int x:anchor) {nearPool&=nearByPI[x];farPool&=farByPI[x];}
        int size=int(farPool.count());
        if(size>cap) fail("pool width");
        maxWidth=max(maxWidth,size);
        int n=0;
        for(int v=farPool._Find_first();v<N;v=farPool._Find_next(v))
            farId[n++]=v;
        all.reset();
        for(int i=0;i<n;++i) {
            all.set(i);weak[i].reset();strong[i].reset();inside[i].reset();
            int a=farId[i];
            for(int j=0;j<n;++j) {
                int b=farId[j];
                weak[i][j]=nearByPI[a][b];
                strong[i][j]=farByPI[a][b];
                inside[i][j]=sameLetter[a][b];
            }
        }
    }
    Mask meet(const Mask &t,const Mask *neighbors)const{
        Mask out=all;
        for(int j=t._Find_first();j<cap;j=t._Find_next(j)) out&=neighbors[j];
        return out;
    }
    template<int k,class Fn>
    void choose(Mask pool,Fn&& fn, Mask chosen={}) const {
        while (int(pool.count())>=k) {
            int i=pool._Find_first();
            pool.reset(i);chosen.set(i);
            if constexpr(k==1) fn(chosen);
            else choose<k-1>(pool&inside[i],fn,chosen);
            chosen.reset(i);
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
    void test(const Mask&A,const Mask&B,const Mask&C,const Mask&D) {
        ++tuples;
        Mask chosen=A|B|C|D;
        Set p=nearPool,q=nearPool;
        for(int i=chosen._Find_first();i<cap;i=chosen._Find_next(i)) {
            int x=farId[i];
            p&=A[i]?nearByPI[x]:farByPI[x];
            q&=D[i]?nearByPI[x]:farByPI[x];
        }
        int need=24-int(chosen.count());
        if(int((p|q).count())<need || p.count()<3 || q.count()<3) return;
        ++tested;
        if(finish(p,q,need)) fail("a completion survives");
    }
    // Pivot classes 0,1,2,3,4,5,6 = S,P,A,B,C,D,Q as in HeavyLetter.
    // Profiles on A,B,C,D are 4444,4434,4543,5533,5433.
    // We need strong pairs AC, AD and BD, weak for all other pairs.

    // In every case the chosen A must admit two further classes C and D,
    // each with at least 3 rows. Assign the larger first, calling it U.
    // For a=4 it is of size 4; for a=5 it is of size 3.
    template<int a>
    void split(const Mask &A,const Mask &X) {
        ++roots;
        constexpr int r=8-a;          // size of U
        const Mask close=meet(A,weak);
        choose<r>(X,[&](const Mask&U){
            ++wings;
            Mask support=X&meet(U,weak);
            if(support.count()<3) return;
            choose<3>(support,[&](const Mask&V){
                ++splits;
                Mask base=close&meet(U,weak)&meet(V,weak);
                Mask b=base&meet(U,strong);
                choose<4>(b,[&](const Mask&B){test(A,B,V,U);});
                if constexpr(a==5) {
                    choose<5>(b,[&](const Mask&B){test(A,B,V,U);});
                } else {
                    choose<5>(base&meet(V,strong),[&](const Mask&B){test(A,B,U,V);});
                    // C of size 4, with V its last three rows. 
                    Mask extra=support&meet(V,inside);
                    for(int j=extra._Find_first();j<int(V._Find_first());j=extra._Find_next(j)) {
                        Mask C=V;C.set(j);
                        choose<4>(b&weak[j],[&](const Mask&B){test(A,B,C,U);});
                    }
                }
            });
        });
    }
    // Delete any vertex of X that cannot be one of C,D.  Each survivor
    // must be weakly compatible with every other member of C union D and
    // internally compatible with at least two.
    template<int a>
    void filter(const Mask &A,Mask X) {
        constexpr int total=11-a;
        if(X.count()<total) return;
        int large=0;
        for(int j=X._Find_first();j<cap;j=X._Find_next(j)) {
            int deg=(X&inside[j]).count();
            if(deg<2 || (X&weak[j]).count()<total-1) {
                X.reset(j);
                if(X.count()<total) return;
            } else large+=deg>=3;
        }
        if(a==4 && large<4) return;
        split<a>(A,X);
    }
    template<int d>
    void branch(Mask available,Mask X,Mask A) {
        if constexpr (d==4) {
            filter<4>(A,X);
            for(int j=available._Find_first();j<cap;j=available._Find_next(j)) {
                A.set(j); filter<5>(A,X&strong[j]); A.reset(j);
            }
        } else {
            while(available.count()>=4-d) {
                int j=available._Find_first();
                available.reset(j);
                Mask support=X&strong[j];
                // The unchosen members of A and all of C and D lie in support.
                // Together with the prefix these give at least eleven rows.
                if(support.count()<10-d) continue;
                A.set(j);
                branch<d+1>(available&inside[j],support,A);
                A.reset(j);
            }
        }
    }
    void run() {
        Covers covers;
        covers.build();
        cerr<<"Anchors "<<covers.atlas.size()<<endl;
        int progress=0;
        for(auto h:covers.atlas) {
            array<int,5> anchor{};
            for(int j=0;j<5;++j)
                for(int i:h) anchor[j]=anchor[j]*7+covers.letters[i][j];
            prepare(anchor);
            branch<0>(all,all,{});
            ++progress;
            if(progress%500==0) cerr<<progress<<" roots "<<roots<<" wings "<<wings<<" splits "<<splits<<" tuples "<<tuples<<endl;
        }
        cout<<"anchors "<<progress<<" max pool "<<maxWidth<<" roots "<<roots
            <<" wings "<<wings<<" splits "<<splits<<" tuples "<<tuples
            <<" near tests "<<tested<<" calls "<<calls<<endl;
    }
};
} // namespace

int main(){
    initialize();
    Search{}.run();
    cout<<"PASS: no five-letter pivot"<<endl;
}

