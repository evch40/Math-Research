// Pair-injective four-dimensional code classification and all two-window tests.
// GNU C++20. No inputs or generated files; run without command-line arguments.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using namespace std;
using Count = uint64_t;
using Code = array<int,17>;
using Point = array<int,4>;
using Symbols = bitset<2401>;
using Triples = bitset<343>;

[[noreturn]] void fail(const char *why) {
    cerr << "FAIL: " << why << endl;
    exit(1);
}
bool edge(int a, int b) { return abs(a-b)==1 || abs(a-b)==6; }
Point digit[2401];
Symbols sep[2401];
set<Code> atlas;

// Fixed-width base-seven representation, and all 4-coordinate separations.
void init() {
    for (int i=0;i<2401;i++)
        for (int j=3,x=i;j>=0;--j,x/=7) digit[i][j]=x%7;
    for (int i=0;i<2401;i++) for (int j=0;j<2401;j++)
        for (int k=0;k<4;k++) if (edge(digit[i][k],digit[j][k])) {
            sep[i].set(j);
            break;
        }
}
int add(int i, int j) {
    int r=0;
    for (int k=0;k<4;k++) r=7*r+(digit[i][k]+digit[j][k])%7;
    return r;
}
int sub(int i, int j) {
    int r=0;
    for (int k=0;k<4;k++) r=7*r+(digit[i][k]+7-digit[j][k])%7;
    return r;
}
template<class F>
void signedPerms(const Code &c, F run) {
    Point p={0,1,2,3};
    do {
        for (int m=0;m<16;m++) {
            Code b{};
            for (int j=0;j<17;j++) for (int k=0;k<4;k++) {
                int t=digit[c[j]][p[k]];
                b[j]=7*b[j]+((m>>k)&1 ? (7-t)%7 : t);
            }
            run(b);
        }
    } while (next_permutation(p.begin(),p.end()));
}
Code canonical(const Code &c) {
    Code best=c;
    signedPerms(c,[&](const Code &b) {
        for (int a:b) {
            Code d;
            for (int j=0;j<17;j++) d[j]=sub(b[j],a);
            sort(d.begin(),d.end());
            best=min(best,d);
        }
    });
    return best;
}
void insertCode(Code c) {
    for (int i=0;i<17;i++) for (int j=0;j<i;j++) {
        int same=0;
        for (int k=0;k<4;k++) same+=int(digit[c[i]][k]==digit[c[j]][k]);
        if (same>1 || !sep[c[i]][c[j]]) fail("invalid four-dimensional code");
    }
    atlas.insert(canonical(c));
}

// Count label profiles on the leading coordinate, and extend a triple-window
// anchor. The low three digits encode the residual triple.
namespace extension {
using Profile = array<int,7>;
vector<Profile> profiles;
int agree[343][343], rule[7][7], word[17], label[17];
constexpr int extra[4]={1,3,5,6};
Triples neigh[4][343],pool[10][4];
Profile active{};
Count anchors,assignments,tests,hits;

void init() {
    for (int u=0;u<343;u++) for (int v=0;v<343;v++) {
        bool meet=false;
        for (int j=1;j<4;j++) {
            agree[u][v]+=int(digit[u][j]==digit[v][j]);
            meet|=edge(digit[u][j],digit[v][j]);
        }
        // Bit 1: leading letters equal. Bit 0: leading letters separate.
        for (int z=0;z<4;z++)
            if (agree[u][v]+(z>>1)<=1 && (meet || (z&1))) neigh[z][u].set(v);
    }
    for (int i=0;i<7;i++) for (int j=0;j<7;j++)
        rule[i][j]=2*int(i==j)+int(edge(i,j));
    Profile f;
    auto visit=[&](auto&& self,int j,int free)->void {
        if (j<7) {
            for (int t=1;t<=6&&t<=free;t++) {
                f[j]=t;
                self(self,j+1,free-t);
            }
            return;
        }
        if (free || f[0]+f[2]+f[4]!=8) return;
        for (int t=0;t<7;t++) if (f[t]+f[(t+2)%7]+f[(t+4)%7]>8) return;
        for (int t=0;t<7;t++) for (int s:{1,6}) {
            Profile g;
            for (int k=0;k<7;k++) g[k]=f[(t+s*k)%7];
            if (g[0]+g[2]+g[4]==8 && f<g) return;
        }
        profiles.push_back(f);
    };
    visit(visit,0,17);
}

void complete(int d, array<int,4> need) {
    if (d==9) {
        Code c;
        for (int k=0;k<17;k++) c[k]=343*label[k]+word[k];
        insertCode(c);
        hits++;
        return;
    }
    int p=-1,best=344;
    for (int k=0;k<4;k++) if (need[k]) {
        int q=pool[d][k].count();
        if (q<need[k]) return;
        if (q<best) { best=q; p=k; }
    }
    if (p<0) fail("empty profile");
    auto candidates=pool[d][p];
    need[p]--;
    while (int(candidates.count())>need[p]) {
        int x=candidates._Find_first();
        candidates.reset(x);
        word[8+d]=x;
        label[8+d]=extra[p];
        bool ok=true;
        for (int j=0;j<4;j++) if (need[j]) {
            auto &s=pool[d+1][j];
            s=(j==p ? candidates : pool[d][j]) & neigh[rule[extra[p]][extra[j]]][x];
            if (int(s.count())<need[j]) { ok=false; break; }
        }
        if (ok) complete(d+1,need);
    }
}
void assign(int d) {
    if (d==8) {
        assignments++;
        for (int k=0;k<4;k++) {
            pool[0][k].set();
            for (int j=0;j<8;j++) pool[0][k]&=neigh[rule[extra[k]][label[j]]][word[j]];
        }
        for (auto f:profiles)
            if (f[0]==active[0] && f[2]==active[2] && f[4]==active[4]) {
                tests++;
                complete(0,{f[1],f[3],f[5],f[6]});
            }
        return;
    }
    for (int k:{0,2,4}) {
        bool ok=true;
        for (int j=0;j<d;j++) if (label[j]==k && agree[word[j]][word[d]]) ok=false;
        if (!ok) continue;
        label[d]=k;
        active[k]++;
        assign(d+1);
        active[k]--;
    }
}
void extend(const array<int,8> &a) {
    anchors++;
    copy(a.begin(),a.end(),word);
    assign(0);
}
}

// Generate 8-row three-coordinate anchors. Each sorted prefix must already
// be least under translations and signed permutations of its coordinates.
namespace triples {
Triples adj[343];
uint16_t images[343][48][343];
int smallest[343][343];
array<int,8> rows{};
void init() {
    for (int i=0;i<343;i++) for (int j=0;j<343;j++) {
        if (sep[i][j] && extension::agree[i][j]<=1) adj[i].set(j);
        array<int,3> p={1,2,3};
        int t=0;
        smallest[i][j]=343;
        do {
            for (int m=0;m<8;m++) {
                int v=0;
                for (int k=0;k<3;k++) {
                    int a=digit[j][p[k]]-digit[i][p[k]];
                    v=7*v+((m>>k&1 ? -a : a)+7)%7;
                }
                images[i][t++][j]=v;
                smallest[i][j]=min(smallest[i][j],v);
            }
        } while (next_permutation(p.begin(),p.end()));
    }
}
bool minimal(int n) {
    // A smaller normalized pair already rules out the prefix.
    for (int i=0;i<n-1;i++) if (smallest[rows[i]][rows[n-1]]<rows[1]) return false;
    for (int i=0;i<n;i++) for (int g=0;g<48;g++) {
        const auto &im=images[rows[i]][g];
        bool tie=false;
        for (int j=0;j<n;j++) tie|=im[rows[j]]==rows[1];
        if (!tie) continue;
        int y[8];
        for (int j=0;j<n;j++) {
            int x=im[rows[j]],p=j;
            while (p && y[p-1]>x) { y[p]=y[p-1]; --p; }
            y[p]=x;
        }
        if (lexicographical_compare(y,y+n,rows.begin(),rows.begin()+n)) return false;
    }
    return true;
}
void scan(int d, Triples free) {
    if (d==8) {
        extension::extend(rows);
        return;
    }
    while (int(free.count())>=8-d) {
        int v=free._Find_first();
        free.reset(v);
        rows[d]=v;
        if (minimal(d+1)) scan(d+1,free&adj[v]);
    }
}
}

// Two 17-word sections on consecutive windows after writing the coordinate
// letters in the order 0,2,4,6,1,3,5. Suffix classes are A,B,C,D,E,F,H.
namespace lift {
Count pairs,partitions,states[18];
Symbols quota[34];
int due[34],base[2401][4];
int goal;

void init() {
    for (int v=0;v<2401;v++) for (int j=0;j<4;j++) {
        int t=7*j+digit[v][j];
        quota[t].set(v);
        base[v][j]=t;
    }
}
// Required 4-coordinate clique on the remaining E,F,H.
// Quotas only relax the original constraints; no successful branch expected.
void search(Symbols live, int depth) {
    states[depth]++;
    int left=goal-depth;
    if (int(live.count())<left) return;
    int best=-1,width=2402;
    for (int i=0;i<28;i+=7) {
        int lower=0;
        for (int j=i;j<i+7;j++) if (due[j]>0) {
            lower+=due[j];
            int n=(live&quota[j]).count();
            if (n<due[j]) return;
            if (n<width) { best=j; width=n; }
        }
        if (lower>left) return;
    }
    for (int j=28;j<34;j++) if (due[j]>0) {
        int n=(live&quota[j]).count();
        if (n<due[j]) return;
        if (n<width) { best=j; width=n; }
    }
    if (!left) fail("remaining clique meets all quotas");
    Symbols choices=best<0 ? live : live&quota[best];
    for (int v=choices._Find_first();v<2401;v=choices._Find_next(v)) {
        live.reset(v);
        Symbols next=live&sep[v];
        if (int(next.count())<left-1) continue;
        for (int j:base[v]) due[j]--;
        for (int j=28;j<34;j++) due[j]-=int(quota[j][v]);
        search(next,depth+1);
        for (int j=28;j<34;j++) due[j]+=int(quota[j][v]);
        for (int j:base[v]) due[j]++;
    }
}
void test(const Symbols &X,const Symbols &Y,const Symbols &Z,int b,int c) {
    partitions++;
    quota[28]=X; quota[29]=Y; quota[30]=Z;
    quota[31]=X|Y; quota[32]=X|Z; quota[33]=Y|Z;
    due[28]=due[29]=due[30]=5;
    due[31]=goal-c; due[32]=10; due[33]=goal-b;
    search(X|Y|Z,0);
}
void split(const Code &s,const Code &t) {
    pairs++;
    vector<int> a,d,joint;
    set_difference(s.begin(),s.end(),t.begin(),t.end(),back_inserter(a));
    set_difference(t.begin(),t.end(),s.begin(),s.end(),back_inserter(d));
    set_intersection(s.begin(),s.end(),t.begin(),t.end(),back_inserter(joint));
    if (joint.size()<10 || joint.size()>12 || a.size()!=d.size()) fail("overlap");
    Symbols A0,D0;
    A0.set(); D0.set();
    for (int x:a) A0&=sep[x];
    for (int x:d) D0&=sep[x];

    unsigned limit=1u<<joint.size();
    for (unsigned p=0;p<limit;p++) {
        int na=int(a.size())+popcount(p);
        if (na>7) continue;
        goal=22-na;
        Symbols NA=A0,ND=D0;
        fill(due,due+28,5);
        for (int x:s) for (int j:base[x]) due[j]--;
        for (int x:d) for (int j:base[x]) due[j]--;
        for (unsigned r=p;r;r&=r-1) {
            int v=joint[countr_zero(r)];
            NA&=sep[v]; ND&=sep[v];
            for (int j:base[v]) due[j]--;
        }
        unsigned rest=(limit-1)^p;
        Symbols Y=NA&ND;
        for (unsigned b=rest;b;b=(b-1)&rest) {
            unsigned c=rest^b;
            if (popcount(b)<5 || popcount(c)<5) continue;
            Symbols X=ND,Z=NA;
            for (unsigned r=c;r;r&=r-1) X&=sep[joint[countr_zero(r)]];
            for (unsigned r=b;r;r&=r-1) Z&=sep[joint[countr_zero(r)]];
            test(X,Y,Z,popcount(b),popcount(c));
        }
    }
}

void run() {
    for (const Code &s:atlas) {
        set<Code> positions;
        for (const Code &v:atlas) signedPerms(v,[&](const Code &b) {
            // The multiplicity of an offset is exactly the intersection size.
            int off[2401]{};
            for (int u:s) for (int x:b) off[sub(u,x)]++;
            for (int k=0;k<2401;k++) if (10<=off[k] && off[k]<=12) {
                Code t;
                for (int j=0;j<17;j++) t[j]=add(b[j],k);
                sort(t.begin(),t.end());
                positions.insert(t);
            }
        });
        for (const Code &t:positions) split(s,t);
    }
}
}

// Offset two: A,B,C versus C,D,E. Choose B and D off the shared suffixes.
namespace two {
using Mask=unsigned;
Count positioned, masks,cut;
void split(const Code &s,const Code &t) {
    positioned++;
    vector<int> a,d,joint;
    set_difference(s.begin(),s.end(),t.begin(),t.end(),back_inserter(a));
    set_difference(t.begin(),t.end(),s.begin(),s.end(),back_inserter(d));
    set_intersection(s.begin(),s.end(),t.begin(),t.end(),back_inserter(joint));
    int n=a.size(), m=joint.size();
    if (m<5 || m>9 || n!=int(d.size())) fail("offset two intersection");
    Mask full=(1u<<n)-1;
    Mask near[12]{};
    Symbols NA,ND;
    NA.set();ND.set();
    for (int i=0;i<n;i++) {
        NA&=sep[a[i]];
        ND&=sep[d[i]];
        for (int j=0;j<n;j++) if (sep[a[i]][d[j]]) near[i]|=1u<<j;
    }
    for (Mask b=1;b<=full;b++) if (popcount(b)>=3 && popcount(b)<=7) {
        Mask allowed=full;
        for (Mask r=b;r;r&=r-1) allowed&=near[countr_zero(r)];
        if (popcount(allowed)<3) continue;
        Symbols X=ND;
        for (Mask r=full^b;r;r&=r-1) X&=sep[a[countr_zero(r)]];
        if (X.count()<5) continue;
        for (Mask y=allowed;y;y=(y-1)&allowed) if (popcount(y)>=3 && popcount(y)<=7) {
            masks++;
            Symbols Y=NA;
            for (Mask r=full^y;r;r&=r-1) Y&=sep[d[countr_zero(r)]];
            if (Y.count()<5) continue;
            for (Mask p=0;p<(1u<<m);p++) if (popcount(p)<=2) {
                int z=popcount(p), c=m-z;
                if(c<5 || c>7) continue;
                int u=popcount(b),v=popcount(y);
                if (min({u,v,n-u,n-v})<5-z || max({u,v,n-u,n-v})>7) continue;
                Symbols U=X,V=Y;
                for (Mask r=p;r;r&=r-1) {
                    int x=joint[countr_zero(r)];
                    U&=sep[x];
                    V&=sep[x];
                }
                if (U.count()<5 || V.count()<5 || int((U|V).count())<5+c) continue;
                auto &due=lift::due;
                auto &quota=lift::quota;
                fill(due,due+28,5);
                for (int x:s) for(int j:lift::base[x]) due[j]--;
                for (int x:d) for(int j:lift::base[x]) due[j]--;
                for (Mask r=p;r;r&=r-1) for(int j:lift::base[joint[countr_zero(r)]]) due[j]--;
                quota[28]=U;quota[29]=V;
                due[28]=due[29]=5;
                fill(due+30,due+34,0);
                lift::goal=5+c;
                cut++;
                lift::search(U|V,0);
            }
        }
    }
}
void run() {
    fill(lift::states,lift::states+18,0);
    for (const Code &s:atlas) {
        set<Code> positions;
        for (const Code &v:atlas) signedPerms(v,[&](const Code &b) {
            int off[2401]{};
            for (int u:s) for (int x:b) off[sub(u,x)]++;
            for (int k=0;k<2401;k++) if (5<=off[k] && off[k]<=9) {
                Code t;
                for (int j=0;j<17;j++) t[j]=add(b[j],k);
                sort(t.begin(),t.end());
                positions.insert(t);
            }
        });
        for (const Code &t:positions) split(s,t);
    }
}
}

// Disjoint leading windows: far relation excludes cross paths of length 1 and 3.
namespace three {
using Mask=unsigned;
constexpr Mask all=(1u<<17)-1;
Count positions,candidates,disjoint,rectangles,checks;

Mask near[17], far[17];
Code S,T;

bool seen[1<<17];
vector<Mask> history;
void test(Mask L,Mask R) {
    rectangles++;

    Symbols live;
    live.set();
    for (Mask r=all^L;r;r&=r-1) live&=sep[S[countr_zero(r)]];
    for (Mask r=all^R;r;r&=r-1) live&=sep[T[countr_zero(r)]];
    if (live.count()<5) return;
    checks++;
    auto &due=lift::due;
    fill(due,due+28,5);
    fill(due+28,due+34,0);
    for (int x:S) for(int j:lift::base[x]) due[j]--;
    for (int x:T) for(int j:lift::base[x]) due[j]--;
    lift::goal=5;
    lift::search(live,0);
}
void choose(Mask live,Mask right,int k) {
    if(!k) {
        if(seen[right])return;
        seen[right]=true;
        history.push_back(right);
        Mask left=0;
        for(int i=0;i<17;i++)if(!(right&~far[i]))left|=1u<<i;
        test(left,right);
        return;
    }
    while(popcount(live)>=k){
        int j=countr_zero(live);live&=live-1;
        Mask next=right&far[j];
        if(popcount(next)>=5)choose(live,next,k-1);
    }
}
void split() {
    candidates++;
    Mask rev[17]{};
    int shared=0;
    for(int i=0;i<17;i++){
        Mask m=0;
        for(int j=0;j<17;j++) if(!sep[S[i]][T[j]]){
            m|=1u<<j;
            rev[j]|=1u<<i;
            shared+=S[i]==T[j];
        }
        near[i]=m;
    }
    if(shared>2)return;
    disjoint++;
    Mask live=0;
    for(int i=0;i<17;i++){
        Mask b=0,close=near[i];
        for(Mask q=near[i];q;q&=q-1)b|=rev[countr_zero(q)];
        for(Mask q=b;q;q&=q-1)close|=near[countr_zero(q)];
        far[i]=all^close;
        if(popcount(far[i])>=5)live|=1u<<i;
    }
    if(popcount(live)<5)return;
    for (int k:{5,6,7}) choose(live,all,k);
    for(Mask r:history)seen[r]=false;
    history.clear();
}

using Axis=array<int,7>;
void run() {
    fill(lift::states,lift::states+18,0);
    for(const Code &s:atlas){
        S=s;
        Axis f[4]{};
        for(int v:s)for(int j=0;j<4;j++)f[j][digit[v][j]]++;
        for(const Code &t:atlas) signedPerms(t,[&](const Code &b){
            Axis g[4]{};
            for(int v:b)for(int j=0;j<4;j++)g[j][digit[v][j]]++;
            vector<int> ok[4];
            for(int j=0;j<4;j++) for(int l=0;l<7;l++){
                bool good=true;
                int total=0;
                for(int k=0;k<7;k++){
                    int h=g[j][k]+f[j][(k+l)%7];
                    total+=max(0,5-h);
                    if(h>7)good=false;
                }
                if(good&&total<=5)ok[j].push_back(l);
            }
            positions+=2401;
            for(int x:ok[0])for(int y:ok[1])for(int z:ok[2])for(int r:ok[3]){
                int d=((x*7+y)*7+z)*7+r;
                for(int i=0;i<17;i++)T[i]=add(b[i],d);
                split();
            }
        });
    }
}
}

// Different axes: top slices align by a three-coordinate isometry.
// Outside the two windows, each pair of leading indices belongs to {3,...,6}^2.
namespace cross {
using Mask=unsigned;
using Wing=array<int,343>;
struct Layer {
    Wing tag;
    vector<int> inner, outer;
};
Layer make(const Wing &tag) {
    Layer L;
    L.tag=tag;
    for(int i=0;i<343;i++)if(tag[i]>=0) {
        if(tag[i]<3)L.inner.push_back(i);
        else L.outer.push_back(i);
    }
    if(L.inner.size()<5||L.inner.size()>8||L.outer.size()+L.inner.size()!=17) fail("cross size");
    return L;
}
vector<Layer> inventory;
void inventoryBuild() {
    set<Wing> raw;
    for(const Code &c:atlas) for(int j=0;j<4;j++) for(int t=0;t<7;t++){
        Wing tag;
        tag.fill(-1);
        for(int x:c) {
            int v=0;
            for(int k=0;k<4;k++)if(k!=j)v=7*v+digit[x][k];
            if(tag[v]>=0)fail("repeated triple");
            tag[v]=(digit[x][j]+7-t)*4%7;
        }
        raw.insert(tag);
    }
    for(const auto &u:raw)inventory.push_back(make(u));
}
bool prior(int x,int y) {
    return abs(x-y)==3||abs(x-y)==4; 
}
Mask allow[7];
Layer S,T;
int n[2][3];
Count aligns,complete;
int bars[2][18][17][3];
constexpr int N=16*343;
using Remaining=bitset<N>;
Remaining okMask[7][7][343];
Remaining edgeR[N], labels[35];
int key[N][5];
int lower[35],upper[35],shape[35];
int goal=0;
Count press[14],viable[14];
Remaining basePool;
void build(){
    for(int s=0;s<N;s++){
        int x=s/343/4+3,y=s/343%4+3,w=s%343;
        key[s][0]=x;key[s][1]=7+y;
        for(int j=1;j<=3;j++)key[s][1+j]=7*(1+j)+digit[w][j];
        for(int j:key[s])labels[j].set(s);
        for(int p=0;p<7;p++) for(int q=0;q<7;q++)for(int v=0;v<343;v++)
            if(prior(x,p)||prior(y,q)||sep[w][v])okMask[p][q][v].set(s);
    }
    for(int s=0;s<N;s++)edgeR[s]=okMask[3+s/343/4][3+s/343%4][s%343];
}
bool initSuffix(){
    basePool.set();
    goal=5+int(S.inner.size());
    fill(shape,shape+35,0);
    for(int v:S.inner) {
        basePool&=okMask[T.tag[v]][S.tag[v]][v];
        for(int j=1;j<=3;j++)shape[(j+1)*7+digit[v][j]]++;
    }
    for(int v:S.outer) {
        shape[7+S.tag[v]]++;
        for(int j=1;j<=3;j++)shape[(j+1)*7+digit[v][j]]++;
    }
    for(int v:T.outer){
        shape[T.tag[v]]++;
        for(int j=1;j<=3;j++)shape[(j+1)*7+digit[v][j]]++;
    }
    for(int j=14;j<35;j+=7) {
        int req=0;
        for(int k=j;k<j+7;k++){
            lower[k]=5-shape[k];
            upper[k]=7-shape[k];
            if(upper[k]<0)return false;
            if(!upper[k])basePool&=~labels[k];
            req+=max(0,lower[k]);
        }
        if(req>goal)return false;
    }
    for(int j:{0,7})for(int k=j+3;k<j+7;k++){
        lower[k]=5-shape[k];
        upper[k]=7-shape[k];
    }
    return true;
}
void completeRest(Remaining live,int d) {
    press[d]++;
    int left=goal-d;
    int best=-1, width=int(live.count()), req=left;
    if(width<left)return;
    for(int j=0;j<35;j+=7) {
        int minrows=0;
        for(int r=(j>=14?j:j+3);r<j+7;r++)if(lower[r]>0) {
            minrows+=lower[r];
            if(minrows>left)return;
            int available=(live&labels[r]).count();
            if(available<lower[r])return;
            if(available<width){
                width=available;
                best=r;
                req=lower[r];
            }
        }
    }
    viable[d]++;
    if(!left)fail("cross candidate passes basic constraints");
    Remaining choices=best<0?live:live&labels[best];
    for(int v=choices._Find_first();v<N && width>=req;v=choices._Find_next(v)){
        live.reset(v);width--;
        Remaining next=live&edgeR[v];
        if(int(next.count())<left-1)continue;
        for(int i:key[v]){
            lower[i]--;
            if(!--upper[i])next&=~labels[i];
        }
        completeRest(next,d+1);
        for(int i:key[v]){upper[i]++;lower[i]++;}
    }
}
void solve(int h,Mask active[2],Mask domain[2][18],const Remaining&live) {

    int best=4,side=-1,id=-1;
    for(int a=0;a<2;a++) {
        int possible[3]{},forced[3]{};
        for(Mask x=active[a];x;x&=x-1) {
            int i=countr_zero(x);
            Mask d=domain[a][i];
            if(!d)return;
            int width=popcount(d);
            if(width<best)best=width,side=a,id=i;
            for(int c=0;c<3;c++)if(d>>c&1) {
                possible[c]++;
                if(width==1)forced[c]++;
            }
        }
        for(int c=0;c<3;c++)if(possible[c]+n[a][c]<5||forced[c]+n[a][c]>7)return;
    }
    if(side<0) {
        complete++;
        completeRest(live,0);
        return;
    }
    active[side]^=1u<<id;
    for(Mask m=domain[side][id];m;m&=m-1) {
        int c=countr_zero(m);

        ++n[side][c];
        Mask h2[2][18];
        bool ok=true;
        for(int a=0;a<2;a++) {
            for(Mask r=active[a];r;r&=r-1) {
                int j=countr_zero(r);
                Mask v=domain[a][j];
                if(a==side){
                    if(n[a][c]==7)v&=~(1u<<c);
                } else v&=bars[side][id][j][c];
                if (!v){ok=false;break;}
                h2[a][j]=v;
            }
            if(!ok)break;
        }
        if(ok){
            int x=side?T.outer[id]:S.outer[id];
            const auto &f=side?okMask[T.tag[x]][c][x]:okMask[c][S.tag[x]][x];
            Remaining next=live&f;
            solve(h+1,active,h2,next);
        }
        --n[side][c];
    }
    active[side]|=1u<<id;
}
void check() {
    aligns++;
    fill(n[0],n[0]+3,0);fill(n[1],n[1]+3,0);
    int m=S.outer.size();
    Mask domains[2][18]{};
    for(int v:S.inner){
        n[0][T.tag[v]]++;
        n[1][S.tag[v]]++;
    }
    for(int j=0;j<m;j++){
        domains[0][j]=domains[1][j]=7;
        for(int c=0;c<3;c++) {
            if(n[0][c]==7)domains[0][j]&=~(1u<<c);
            if(n[1][c]==7)domains[1][j]&=~(1u<<c);
        }
        int x=S.outer[j],y=T.outer[j];
        for(int i=0;i<m;i++)for(int c=0;c<3;c++) {
            int u=T.outer[i],v=S.outer[i];
            bars[0][j][i][c]= (sep[x][u]||prior(c,T.tag[u])) ? 7: allow[S.tag[x]];
            bars[1][j][i][c]= (sep[y][v]||prior(c,S.tag[v])) ? 7: allow[T.tag[y]];
        }
    }
    Mask active[2]={(1u<<m)-1,(1u<<m)-1};
    if(initSuffix())solve(0,active,domains,basePool);
}
void run() {
    inventoryBuild();build();
    for(int i=3;i<7;i++)for(int c=0;c<3;c++)if(prior(i,c))allow[i]|=1u<<c;
    for(size_t j=0;j<inventory.size();j++) {
        S=inventory[j];
        set<Wing> seen;
        for(size_t l=0;l<=j;l++) {
            const auto &q=inventory[l];
            if(q.inner.size()!=S.inner.size())continue;
            int w=q.inner[0];
            for(int v:S.inner)for(int g=0;g<48;g++){
                const auto &a=triples::images[w][g];
                bool good=true;
                for(int t:q.inner) {
                    int x=add(a[t],v);
                    if(S.tag[x]<0||S.tag[x]>=3){good=false;break;}
                }
                if(!good)continue;
                Wing tag;
                tag.fill(-1);
                for(int t:q.inner)tag[add(a[t],v)]=q.tag[t];
                for(int t:q.outer)tag[add(a[t],v)]=q.tag[t];
                if(!seen.insert(tag).second)continue;
                T=make(tag);
                check();
            }
        }
    }
}
}

// Check the lower endpoint and the order-eight cases without relying on a search.
void lower() {
    const char *r[]={"00000","11630","25210","63420"}, *g="01123";
    int w[28][5];
    for (int i=0;i<28;i++) for(int j=0;j<5;j++)
        w[i][j]=(r[i/7][j]-'0'+(i%7)*(g[j]-'0'))%7;
    for (int i=0;i<28;i++) for(int j=0;j<i;j++) {
        int agree=0;
        bool hit=false;
        for(int k=0;k<5;k++) {
            hit|=edge(w[i][k],w[j][k]);
            agree+=w[i][k]==w[j][k];
        }
        if(agree>1 || !hit) fail("invalid 28 code");
    }
}
void noExtra(const Code &c) {
    for(int x=0;x<2401;x++) {
        bool ok=true;
        for(int y:c) {
            int same=0;
            for(int j=0;j<4;j++) same+=digit[x][j]==digit[y][j];
            if(same>1 || !sep[x][y]) {ok=false;break;}
        }
        if(ok) fail("extra fourth-power row");
    }
}
void checkGroup(const Code &c,int &size,bool &order8) {
    signedPerms(c,[&](const Code &v) {
        for (int a:v) {
            Code d;
            for (int i=0;i<17;i++) d[i]=sub(v[i],a);
            Code e=d;
            sort(e.begin(),e.end());
            if (e!=c) continue;
            size++;
            Code pi;
            for (int i=0;i<17;i++) pi[i]=lower_bound(c.begin(),c.end(),d[i])-c.begin();
            int fixed=0, eight=0;
            for (int i=0;i<17;i++) {
                int j=i,period=0;
                do { j=pi[j]; period++; } while (j!=i);
                fixed+=period==1;
                eight+=period==8;
            }
            if (fixed==1 && eight==16) order8=true;
        }
    });
}

int main() {
    lower();
    init(); extension::init(); triples::init(); lift::init();
    triples::scan(1,triples::adj[0]);
    cout << "profiles " << extension::profiles.size() << ", anchors " << extension::anchors
         << ", assignments " << extension::assignments << ", tests " << extension::tests
         << ", leaves " << extension::hits << ", classes " << atlas.size() << endl;
    if (extension::profiles.size()!=38 || extension::anchors!=6223 ||
        extension::assignments!=377442 || extension::tests!=868416 ||
        extension::hits!=25 || atlas.size()!=7) fail("inventory count");
    int cyclic=0;
    for (const Code &c:atlas) {
        int stabilizer=0;
        bool order8=false;
        noExtra(c);
        checkGroup(c,stabilizer,order8);
        if (stabilizer==8 && order8) cyclic++;
        else if (stabilizer!=1) fail("unexpected stabilizer");
        cout << "stabilizer " << stabilizer << ":";
        for (int x:c) {
            cout << " ";
            for (int t:digit[x]) cout << t;
        }
        cout << endl;
    }
    if (cyclic!=2) fail("cyclic classes");
    lift::run();
    cout << "offset one: " << lift::pairs << " positions, " << lift::partitions << " partitions; levels";
    for (auto n:lift::states) cout << " " << n;
    cout << endl;
    if (lift::pairs!=70 || lift::partitions!=750456) fail("offset one count");
    two::run();
    cout << "offset two: " << two::positioned << " positions, " << two::masks
         << " splits, " << two::cut << " retained; levels";
    for (auto n:lift::states) cout << " " << n;
    cout << endl;
    if (two::positioned!=2383 || two::masks!=21303598 || two::cut!=15197144)
        fail("offset two count");
    three::run();
    cout << "offset three: " << three::positions << " placements, " << three::candidates
         << " histogram survivors, " << three::disjoint << " after overlap bound, "
         << three::rectangles << " rectangles, " << three::checks << " live" << endl;
    if (three::positions!=45177216 || three::candidates!=27968000 ||
        three::disjoint!=27940151 || three::rectangles!=72913 || three::checks)
        fail("offset three count");
    cross::run();
    cout << "distinct axes: " << cross::inventory.size() << " layers, " << cross::aligns
         << " placements, " << cross::complete << " outer assignments; levels";
    for(auto x:cross::press) cout << " " << x;
    cout << endl;
    if (cross::inventory.size()!=196 || cross::aligns!=399 || cross::complete!=12672752)
        fail("cross count");
    cout << "PASS" << endl;
}

