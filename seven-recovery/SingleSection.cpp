// No pair-injective four-coordinate section in a 39-word, length-five code.
// Compile with g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror.
// No arguments: check all seven representatives.  Argument i in 1..7: that row.
// The seven-representative theorem is a separate input to this proof.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

using Count = uint64_t;
using Mask = uint32_t;
using Code = array<int,17>;
using Point = array<int,4>;
using Perm = array<Mask,17>;
using Hist = array<int,28>;
using WindowCounts = array<signed char,28>;
using Set = bitset<2401>;
using Splits = bitset<462>;
using Bits = bitset<128>;
constexpr Mask FULL = (1u<<17)-1;
constexpr int ALL = 2401;
const char *representative[] = {
    "0000 0111 0236 0362 1056 1335 1604 2150 2301 2426 3041 3123 4460 5210 6255 6542 6616",
    "0000 0112 0236 1344 1422 1503 1651 2046 2133 2624 3363 3441 4015 4643 5210 6554 6632",
    "0000 0112 0236 1344 1422 1503 1651 2046 2153 2624 3363 3441 4015 4643 5210 6554 6632",
    "0000 0112 0236 1344 1422 1505 1651 2046 2133 2624 3363 3441 4015 4643 5210 6554 6632",
    "0000 0112 0236 1344 1422 1505 1651 2046 2153 2624 3363 3441 4015 4643 5210 6554 6632",
    "0000 0112 0264 0625 1044 1405 1550 1662 2124 2206 3056 3604 4331 5065 5613 6463 6545",
    "0000 0122 0246 1424 1541 1665 2143 2260 2312 3510 3634 4351 4436 5031 5653 6455 6502",
};
[[noreturn]] void fail(const char *msg) {
    cerr << "FAIL: " << msg << endl;
    exit(1);
}

// A word is a four-digit base-seven number. col[x][j]=7*j+x_j.
Point digits[ALL], col[ALL];
Set sep[ALL], letter[28];
WindowCounts shadows[ALL];
bool edge(int a,int b) { return abs(a-b)==1 || abs(a-b)==6; }
void init() {
    for (int i=0;i<ALL;i++) {
        for (int j=3,x=i;j>=0;--j,x/=7) {
            int u=x%7;
            digits[i][j]=u;
            col[i][j]=7*j+u;
            letter[7*j+u].set(i);
            for (int v:{0,2,4}) shadows[i][7*j+(u+7-v)%7]=1;
        }
    }
    for (int i=0;i<ALL;i++) for (int j=0;j<ALL;j++)
        for (int k=0;k<4;k++) if (edge(digits[i][k],digits[j][k])) {
            sep[i].set(j);
            break;
        }
}
Code read(int index) {
    istringstream fi(representative[index]);
    string word;
    Code S{};
    for (auto &v:S) {
        if (!(fi>>word) || word.size()!=4) fail("bad input");
        for (char c:word) {
            if (c<'0'||c>'6') fail("not a base-seven word");
            v=7*v+(c-'0');
        }
    }
    if (fi>>word || S[0]!=0 || !is_sorted(S.begin(),S.end())) fail("atlas ordering");
    for (int i=0;i<17;i++) for (int j=0;j<i;j++) {
        int equal=0;
        for (int k=0;k<4;k++) equal+=digits[S[i]][k]==digits[S[j]][k];
        if (equal>1 || !sep[S[i]][S[j]]) fail("representative");
    }
    return S;
}
vector<Perm> stabilizer(const Code &S) {
    vector<Perm> G;
    Point p={0,1,2,3};
    do {
        for (int mask=0;mask<16;mask++) for (int origin:S) {
            Perm g{};
            for (int i=0;i<17;i++) {
                int v=0;
                for (int j=0;j<4;j++) {
                    int a=digits[S[i]][p[j]]-digits[origin][p[j]];
                    v=7*v+((mask>>j&1 ? -a : a)+7)%7;
                }
                auto it=lower_bound(S.begin(),S.end(),v);
                if (it==S.end() || *it!=v) break;
                g[i]=1u<<(it-S.begin());
            }
            if (g[16]) G.push_back(g);
        }
    } while (next_permutation(p.begin(),p.end()));
    return G;
}
Mask image(const Perm &p,Mask a) {
    Mask b=0;
    for (;a;a&=a-1) b|=p[countr_zero(a)];
    return b;
}

// Shared data for each of the seven sections S.
Code S;
Set outside,common[1<<17];
Mask conflicts[ALL],triple[28],A,P;
Hist nS,nA;
WindowCounts wS;
Count score[1<<17];
int D[6];
struct Cache { Mask P; Set live; };
Cache cached[2][1<<17];
// Return the union of N(P - J) over all size-(5+t) supersets J of forced in P.
const Set &eligible(int t,Mask forced) {
    if (popcount(forced)==5+t) return common[P^forced];
    Cache &h=cached[t][forced];
    if (h.P!=P) {
        h.P=P;
        h.live.reset();
        for (Mask v=P^forced;v;v&=v-1)
            h.live|=eligible(t,forced|(v&-v));
    }
    return h.live;
}
void loadSection(int id) {
    S=read(id);
    outside.set();
    nS.fill(0);
    wS.fill(0);
    for (int x:S) {
        outside.reset(x);
        for (int k:col[x]) nS[k]++;
        for (int k=0;k<28;k++) wS[k]+=shadows[x][k];
    }
    for (int v=0;v<ALL;v++) {
        conflicts[v]=0;
        for (int i=0;i<17;i++) if (!sep[S[i]][v]) conflicts[v]|=1u<<i;
        if (!conflicts[v]) fail("non-maximal section");
    }
    for (int j=0;j<28;j++) {
        triple[j]=0;
        for (int i=0;i<17;i++) if (shadows[S[i]][j]) triple[j]|=1u<<i;
    }
    common[0].set();
    for (Mask i=1;i<=FULL;i++) common[i]=common[i&(i-1)]&sep[S[countr_zero(i)]];
    fill(score,score+(1<<17),0);
    for (auto &list:cached) for (auto &entry:list) entry.P=0;
}

// In the 6,5,6 case the eleven positions of P can be partitioned as B,C
// in 462 ways. Index subsets of P by their compact, increasing masks.
struct Roles { Splits onlyB, onlyC, both, hitsC; };
Roles role[2048];
Splits missing[28], start;
Mask splitC[462], local[1<<17], foot[ALL];
void buildRoles() {
    int k=0;
    for (Mask c=0;c<2048;c++) if (popcount(c)==6) {
        for (Mask m=0;m<2048;m++) {
            role[m].onlyB.set(k,!(m&c));
            role[m].onlyC.set(k,(m&c)==m);
            role[m].both.set(k,(m&c) && (m&c)!=m);
            role[m].hitsC.set(k,(m&c)!=0);
        }
        k++;
    }
    if (k!=462) fail("split count");
}
bool startSplits(bool orient) {
    start.reset();
    int k=0;
    Mask s=0;
    for (Mask m=0;m<2048;m++) {
        local[s]=m;
        if (popcount(s)==6) {
            if (!orient || score[s]>=score[A]) start.set(k);
            splitC[k++]=s;
        }
        s=(s-P)&P;
    }
    if (k!=462) fail("local coordinate count");
    if (start.none()) return false;
    for (int j=0;j<28;j++) missing[j]=~role[local[triple[j]&P]].both;
    for (int v=0;v<ALL;v++) foot[v]=local[conflicts[v]&P];
    return true;
}

// The cases are coded by 10*a + d, after reversing the pivot if needed.
// 55: endpoint of size five; 66: d=6; 65: d=h=5 in the 6,5,6 case.
template<int mode>
struct Solver {
    static constexpr int a=mode/10, d=mode%10, goal=22-d;
    static constexpr int xMax=a==5?7:11-d;
    static constexpr int yMax=a==5?7:d;
    static constexpr int zMax=a==5?7:6;
    Set X,Y,Z,baseX,baseY,baseZ;
    Set quota[48];
    int need[48]{}, nq=0;
    Hist hi{},hiX{},hiY{};
    Count roots=0,accepted=0,levels[18]{};
    int pool[128]{};
    Bits forward[128];

    void require(const Set &q,int bound) {
        if (nq>=48) fail("quota bound");
        quota[nq]=q;
        need[nq++]=bound;
    }
    // Branch on the smallest supply for a positive lower quota.
    // Removing earlier alternatives from live makes the chosen witness
    // the least available member of the required intersection.
    void complete(Set live,int level,Mask b,Mask c,int nx,int ny,int nz,const Splits &options) {
        levels[level]++;
        int left=goal-level;
        int sizeB=popcount(b), sizeC=popcount(c);
        if constexpr (mode==55) {
            int lb=max({5,sizeB,nx}), lc=max({5,sizeC,ny});
            if (lb+lc>12) return;
            if (sizeB==7) live&=~X|common[P^b];
            if (sizeC==7) live&=~Y|common[P^c];
            if (nx>=12-lc) live&=~X;
            if (ny>=12-lb) live&=~Y;
        } else {
            if (nx==xMax) live&=~X;
            if (ny==yMax) live&=~Y;
        }
        if (nz==zMax) live&=~Z;
        int best=-1, width=int(live.count()), req=left;
        if (width<left) return;
        for (int j=28;j<nq;j++) if (need[j]>0) {
            int n=(live&quota[j]).count();
            if (n<need[j]) return;
            if (n<width) { width=n; best=j; req=need[j]; }
        }
        for (int i=0;i<28;i+=7) {
            int sum=0;
            for (int j=i;j<i+7;j++) if (need[j]>0) {
                sum+=need[j];
                if (sum>left) return;
                int n=(live&quota[j]).count();
                if (n<need[j]) return;
                if (n<width) { width=n; best=j; req=need[j]; }
            }
        }
        if (!left) fail("a completion survives");
        Set choices=best<0 ? live : live&quota[best];
        for (int x=choices._Find_first();x<ALL && width>=req;x=choices._Find_next(x)) {
            live.reset(x);
            width--;
            bool ex=X[x],hy=Y[x],fz=Z[x];
            Mask m=conflicts[x]&P;
            Mask bb=ex ? b|m : b, cc=hy ? c|m : c;
            if (bb&cc) continue;
            Splits rest;
            if constexpr (mode!=55) {
                if (popcount(bb)>5 || popcount(cc)>6) continue;
                const auto &r=role[foot[x]];
                rest=options & (ex?r.onlyB:hy?r.onlyC:mode==65?r.both:r.hitsC);
                if (rest.none()) continue;
            }
            Set next=live&sep[x];
            if (b!=bb) {
                next&=~Y|common[bb];
                if constexpr (mode!=55) {
                    next&=~X|eligible(0,bb);
                    next&=~Z|~common[P^bb];
                }
            }
            if (c!=cc) {
                next&=~X|common[cc];
                if constexpr (mode!=55) next&=~Y|eligible(1,cc);
                if constexpr (mode==65) next&=~Z|~common[P^cc];
            }
            for (int i:col[x]) {
                if (ex && hiX[i]==1) next&=~(quota[i]&X);
                if (hy && hiY[i]==1) next&=~(quota[i]&Y);
                if (hi[i]==1) next&=~quota[i];
            }
            if (int(next.count())<left-1) continue;
            for (int j:col[x]) { need[j]--; hi[j]--; hiX[j]-=ex; hiY[j]-=hy; }
            for (int j=28;j<nq;j++) need[j]-=quota[j][x];
            complete(next,level+1,bb,cc,nx+ex,ny+hy,nz+fz,rest);
            for (int j=28;j<nq;j++) need[j]+=quota[j][x];
            for (int j:col[x]) { need[j]++; hi[j]++; hiX[j]+=ex; hiY[j]+=hy; }
        }
    }

    // Each suffix axis has seven triple deficits with sum two.  A triple
    // attaining 17 at that axis must see both B and C, since two other
    // pivot windows cover the complement of any one pivot letter.
    bool quotas(const WindowCounts &r,Splits &opts,Set &domain) {
        Hist aggregate=nS;
        Set ND;
        ND.set();
        for (int i=0;i<d;i++) {
            for (int j:col[D[i]]) aggregate[j]++;
            ND&=sep[D[i]];
        }
        for (int j=0;j<28;j+=7) {
            int f[7]{},slack=2;
            for (int k=0;k<7;k++) {
                f[k]=max(0,9-r[j+k]);
                slack-=f[k];
            }
            if (slack<0) return false;
            if constexpr (a==6) {
                // Filter masks failing more than slack uncharged windows.
                Splits zero=opts,one=opts,two=opts;
                for (int k=j;k<j+7;k++) if (r[k]>=9) {
                    two&=~missing[k]|one;
                    one&=~missing[k]|zero;
                    zero&=~missing[k];
                }
                opts=slack==0?zero:slack==1?one:two;
                if (opts.none()) return false;
            }
            int total=0;
            for (int k=0;k<7;k++) {
                int v=5-aggregate[j+k]+f[(k+1)%7]+f[(k+2)%7];
                hi[j+k]=v+slack;
                need[j+k]=max(goal==17?1:0,v);
                if (hi[j+k]<need[j+k]) return false;
                total+=need[j+k];
            }
            if (total>goal) return false;
        }
        if constexpr (mode==55) {
            X=ND&~common[A];
            Y=common[A]&~ND;
            Z=common[A]&ND;
        } else {
            X=ND&baseX;
            Y=~ND&baseY;
            Z=ND&baseZ;
            // With few possible partitions, filter all three pools immediately.
            if (opts.count()<=6) {
                Set sx,sy,sz;
                for (int i=opts._Find_first();i<462;i=opts._Find_next(i)) {
                    Mask c=splitC[i],b=P^c;
                    sx|=common[c];
                    sy|=common[b];
                    if constexpr (mode==65) sz|=~common[c]&~common[b];
                    else sz|=~common[c];
                }
                X&=sx;
                Y&=sy;
                Z&=sz;
            }
        }
        for (int j=0;j<28;j++) {
            hiX[j]=hiY[j]=goal;
            // A+Y+Z, and in mode 65 also D+X+Z, have length 17.
            if constexpr (a==6) hiX[j]=hi[j]+nA[j]-1;
            if constexpr (mode==65) hiY[j]=hi[j]+aggregate[j]-nS[j]-1;
            if (hiX[j]<0 || hiY[j]<0) return false;
            if (!hiX[j]) X&=~letter[j];
            if (!hiY[j]) Y&=~letter[j];
        }
        nq=28;
        require(X,mode==65?6:5);
        require(Y,5);
        require(Z,mode==65?6:5);
        if constexpr (goal==17) {
            for (Mask z=A;z;z&=z-1) require(X&~sep[S[countr_zero(z)]],1);
            for (int i=0;i<d;i++) require(Y&~sep[D[i]],1);
        } else {
            for (Mask z=P;z;z&=z-1) require((Y|Z)&~sep[S[countr_zero(z)]],1);
        }
        domain=X|Y|Z;
        for (int j=0;j<28;j++) if (!hi[j]) domain&=~letter[j];
        return true;
    }

    // Enumerate a d-clique in the vertices outside S separated from all of P.
    template<bool countOnly>
    void chooseD(Bits live,int depth,WindowCounts r,Mask covered) {
        if (depth==d) {
            if (covered!=A) return;
            for (int j=0;j<28;j+=7) {
                int sum=0;
                for (int k=j;k<j+7;k++) sum+=max(0,9-r[k]);
                if (sum>2) return;
            }
            if constexpr (countOnly) {
                score[A]++;
                return;
            }
            roots++;
            Set domain;
            Splits opts=start;
            if (!quotas(r,opts,domain)) return;
            accepted++;
            complete(domain,0,0,0,0,0,0,opts);
            return;
        }
        while (int(live.count())>=d-depth) {
            int v=live._Find_first();
            live.reset(v);
            int x=pool[v];
            D[depth]=x;
            auto next=r;
            for (int k=0;k<28;k++) next[k]+=shadows[x][k];
            chooseD<countOnly>(live&forward[v],depth+1,next,covered|conflicts[x]);
        }
    }
    template<bool countOnly>
    void assign(Mask aMask) {
        A=aMask;
        P=FULL^A;
        Set possible=outside&common[P];
        if (int(possible.count())<d) return;
        if constexpr (a==6 && !countOnly) {
            if (mode==65 && !score[A]) return;
            if (!startSplits(mode==65)) return;
            nA.fill(0);
            for (Mask b=A;b;b&=b-1)
                for (int j:col[S[countr_zero(b)]]) nA[j]++;
            baseX.reset(); baseY.reset(); baseZ.reset();
            for (int v=0;v<ALL;v++) if (outside[v]) {
                int k=popcount(conflicts[v]&P);
                if (!k) continue;
                if (conflicts[v]&A) {
                    if (k<=5) baseX.set(v);
                } else {
                    if (k<=6) baseY.set(v);
                    if (mode==66 || k>=2) baseZ.set(v);
                }
            }
        }
        int n=0;
        for (int x=possible._Find_first();x<ALL;x=possible._Find_next(x)) {
            if (n>=128) fail("clique pool width");
            pool[n++]=x;
        }
        Bits free;
        for (int i=0;i<n;i++) {
            free.set(i);
            forward[i].reset();
            for (int j=i+1;j<n;j++) if (sep[pool[i]][pool[j]]) forward[i].set(j);
        }
        chooseD<countOnly>(free,0,wS,0);
    }
    void run(const vector<Perm> &G) {
        for (int i=0;i<28;i++) quota[i]=letter[i];
        vector<Mask> masks;
        for (Mask i=1;i<=FULL;i++) if (popcount(i)==a) {
            bool least=true;
            for (const auto &p:G) if (image(p,i)<i) { least=false; break; }
            if (least) masks.push_back(i);
        }
        // Reversal exchanges the pairs (A,D) and (C,H) when d=h=5.
        // The objective score depends only on a section and its six-set.
        if constexpr (mode==65) for (Mask m:masks) {
            assign<true>(m);
            for (const auto &p:G) score[image(p,m)]=score[m];
        }
        for (Mask m:masks) assign<false>(m);
        cout << "mode " << mode << ": " << roots << " roots, "
             << accepted << " retained. Levels:";
        for (auto v:levels) cout << ' ' << v;
        cout << endl;
    }
};

int main(int argc,char **argv) {
    int index=0;
    if (argc>1) {
        if (argc!=2 || string(argv[1]).size()!=1 ||
            argv[1][0]<'1' || argv[1][0]>'7') fail("argument must be in 1..7");
        index=argv[1][0]-'0';
    }
    init();
    buildRoles();
    for (int i=1;i<=7;i++) if (!index || i==index) {
        loadSection(i-1);
        auto G=stabilizer(S);
        if (G.size()!=(i>=6?8:1)) fail("stabilizer size");
        cout << "Section " << i << endl;
        Solver<55>{}.run(G);
        Solver<66>{}.run(G);
        Solver<65>{}.run(G);
    }
    cout << (index ? "PASS for indicated section" : "PASS for all seven sections") << endl;
}

