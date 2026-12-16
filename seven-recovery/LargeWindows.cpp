// Exclusion of 29 pair-injective words with a window of size 14 to 17.
// Three-coloring of one maximum window and two-sided extension.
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

namespace extension {
int agree[343][343];
Triples neigh[4][343];
void init() {
    for (int u=0;u<343;u++) for (int v=0;v<343;v++) {
        for (int j=1;j<4;j++) agree[u][v]+=int(digit[u][j]==digit[v][j]);
        for (int z=0;z<4;z++)
            if (agree[u][v]+(z>>1)<=1 && (sep[u][v] || (z&1))) neigh[z][u].set(v);
    }
}
}
// Generate 6- through 8-row three-coordinate anchors. Each sorted prefix must already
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
array<vector<array<int,8>>,9> anchors;
void scan(int d, Triples free) {
    if (d>=6) anchors[d].push_back(rows);
    if (d==8) return;
    while (int(free.count())>=max(1,6-d)) {
        int v=free._Find_first();
        free.reset(v);
        rows[d]=v;
        if (minimal(d+1)) scan(d+1,free&adj[v]);
    }
}
}

namespace wings {
using Quota=array<int,4>;
using Perm=array<int,3>;
struct Layout {
    Perm p;
    vector<Quota> quotas;
};
vector<Layout> list[8][8][8];
Symbols allowed[4][2401];
Symbols pool[30][4];
int rel[4][4], adj[7][7];
int solution[30], tags[30], used;
int mark, sizeN;
Count counts[30],branches,matched,timed;
void init() {
    for(int x=0;x<2401;x++)for(int y=0;y<2401;y++){
        int e=0;
        for(int i=0;i<4;i++)e+=digit[x][i]==digit[y][i];
        for (int z=0;z<4;z++)if(e+(z>>1)<=1 && (sep[x][y] || (z&1)))allowed[z][x].set(y);
    }
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)
        adj[i][j]=2*int(i==j)+int(abs(i-j)==3||abs(i-j)==4);
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)rel[i][j]=adj[i+3][j+3];
}
void prepare(int t,int N) {
    mark=t;
    sizeN=N;
    fill(counts,counts+30,0);
    branches=matched=0;
    for(int a=0;a<=7;a++)for(int b=0;b<=7;b++)for(int c=0;c<=7;c++) {
        auto &L=list[a][b][c];L.clear();
        if(a+b+c!=t)continue;
        Perm p{0,1,2};
        int r[3]={a,b,c};
        do {
            if(p[0]>p[2])continue;
            Layout g{p,{}};
            for(int d=0;d<=7;d++)for(int e=0;e<=7;e++)for(int f=0;f<=7;f++){
                int h=N-t-d-e-f;
                if(h<0||h>7)continue;
                int v[7]={r[p[0]],r[p[1]],r[p[2]],d,e,f,h};
                bool ok=true;
                for(int i=0;i<7;i++)if(v[i]+v[(i+1)%7]+v[(i+2)%7]>t)ok=false;
                if(ok)g.quotas.push_back({d,e,f,h});
            }
            if(!g.quotas.empty())L.push_back(g);
        } while(next_permutation(p.begin(),p.end()));
    }
}
bool extend(int d,Quota due) {
    counts[d]++;
    if (mark+d==sizeN) return true;
    int j=-1,best=99999;
    for(int i=0;i<4;i++)if(due[i]){
        int q=pool[d][i].count();
        if(q<due[i])return false;
        if(q-due[i]<best)best=q-due[i],j=i;
    }
    if(j<0)fail("no outstanding quota");
    auto live=pool[d][j];due[j]--;
    tags[d]=3+j;
    while(int(live.count())>due[j]){
        int x=live._Find_first();
        live.reset(x);
        solution[d]=x;
        bool ok=true;
        for(int i=0;i<4;i++)if(due[i]){
            pool[d+1][i]=(i==j?live:pool[d][i])&allowed[rel[i][j]][x];
            if(int(pool[d+1][i].count())<due[i]){ok=false;break;}
        }
        if(ok&&extend(d+1,due))return true;
    }
    return false;
}
void check(const array<int,21> &cell) {
    int r[3]={};
    for(int i=0;i<21;i++)r[i/7]+=cell[i]>=0;
    const auto &options=list[r[0]][r[1]][r[2]];
    if(options.empty())return;
    timed++;
    Symbols eq;
    eq.set();
    Symbols meet[3];for(auto &v:meet)v.set();
    for(int i=0;i<21;i++)if(cell[i]>=0){
        int x=(i%7)*343+cell[i];
        eq&=allowed[1][x];
        meet[i/7]&=sep[x];
    }
    for(auto &v:meet)v&=eq;
    for(const Layout &f:options){
        auto [a,b,c]=f.p;
        pool[0][0]=meet[b]&meet[c];
        pool[0][1]=meet[c];
        pool[0][2]=meet[a];
        pool[0][3]=meet[a]&meet[b];
        if(int(pool[0][0].count())<sizeN-2*mark||int(pool[0][3].count())<sizeN-2*mark)continue;
        branches++;
        for(auto q:f.quotas) {
            if(extend(0,q)) {
                matched++;
                cout<<"witness";
                auto put=[&](int t,int x){cout<<" "<<(2*t)%7;for(int u:digit[x])cout<<u;};
                for(int t=0;t<3;t++)for(int j=0;j<7;j++)if(cell[f.p[t]*7+j]>=0)put(t,343*j+cell[f.p[t]*7+j]);
                for(int t=0;t<sizeN-mark;t++)put(tags[t],solution[t]);
                cout<<endl;
                exit(2);
            }
        }
    }
}
void report(){
    cerr<<"t="<<mark<<" n="<<sizeN<<" tested "<<timed<<" routes "<<branches<<" levels";
    for(auto n:counts)cerr<<" "<<n;
    cerr<<endl;
}
}

namespace grid {
using Rows=array<int,3>;
using Columns=array<int,7>;
using Map=array<int,21>;
using Mask=unsigned;
int t,k;
int previous[21];
Map cell;
int mode[21][21], pos[8];
vector<Mask> cases;
Triples pool[12][21];
array<Count,11> levels;
Count assignments,patterns,hits,accepted;
bool dump;
int N;
Triples mismatch[4][7];
int cap[4][7];
void init() {
    for (int i=0;i<21;i++) for (int j=0;j<21;j++)
        mode[i][j]=2*int(i/7==j/7 || i%7==j%7)+int(edge(i%7,j%7));
    cell.fill(-1);
    for (int j=1;j<=3;j++) for (int u=0;u<7;u++)
        for (int v=0;v<343;v++) mismatch[j][u][v]=digit[v][j]!=u;
}
bool max_k() {
    for (int j=1;j<=3;j++) {
        int f[7]{};
        for (int v:cell) if (v>=0) f[digit[v][j]]++;
        for (int i=0;i<7;i++) if (f[i]+f[(i+2)%7]+f[(i+4)%7]>k) return false;
    }
    return true;
}
void record() {
    hits++;
    if (!max_k()) return;
    accepted++;
    wings::check(cell);
    if (dump) {
        for (int x:cell) cout << x << " ";
        cout << "\n";
    }
}
void extend(int depth, Mask active) {
    levels[depth]++;
    if (!active) {
        record();
        return;
    }
    int id=-1, best=344;
    for (Mask a=active;a;a&=a-1) {
        int i=countr_zero(a);
        int s=pool[depth][i].count();
        if (s<best) {
            id=i;
            best=s;
        }
    }
    active^=1u<<id;
    auto &v=pool[depth][id];
    for (int x=v._Find_first();x<343;x=v._Find_next(x)) {
        cell[id]=x;
        Triples remain;
        if (k==6 && t==14) {
            remain.set();
            for (int j=1;j<=3;j++) {
                int u=digit[x][j];
                if (++cap[j][u]==2) remain&=mismatch[j][u];
            }
        }
        Mask a;
        for (a=active;a;a&=a-1) {
            int i=countr_zero(a);
            auto &q=pool[depth+1][i];
            q=pool[depth][i]&extension::neigh[mode[id][i]][x];
            if (k==6 && t==14) q&=remain;
            if (q.none()) break;
        }
        if (!a) extend(depth+1,active);
        if (k==6 && t==14)
            for (int j=1;j<=3;j++) --cap[j][digit[x][j]];
    }
    cell[id]=-1;
}
void finish() {
    assignments++;
    Triples initial;
    initial.set();
    if (k==6 && t==14)
        for (int j=1;j<=3;j++) for (int u=0;u<7;u++)
            if (cap[j][u]==2) initial&=mismatch[j][u];
    Mask live=0;
    for (int j:{1,3,5,6}) for (int i=j;i<21;i+=7) {
        auto &q=pool[0][i];
        q=initial;
        for (int h=0;h<k;h++) q&=extension::neigh[mode[pos[h]][i]][cell[pos[h]]];
        if (q.any()) live|=1u<<i;
    }
    if (popcount(live)<t-k) return;
    for (Mask y:cases) if (!(y&~live)) {
        patterns++;
        extend(0,y);
    }
}
void assign(const array<int,8> &a,int depth,Mask left) {
    if (depth==k) {
        finish();
        return;
    }
    int i=pos[depth];
    for (Mask m=left;m;m&=m-1) {
        int u=countr_zero(m), v=a[u];
        if (previous[i]>=0 && v<cell[previous[i]]) continue;
        bool ok=true;
        for (int h=0;h<depth;h++) {
            int j=pos[h];
            if (mode[i][j]>=2 && extension::agree[v][cell[j]]) { ok=false; break; }
        }
        if (!ok) continue;
        cell[i]=v;
        assign(a,depth+1,left^(1u<<u));
        cell[i]=-1;
    }
}
bool profile(Mask complete) {
    Columns f{};
    Rows a{};
    for (Mask b=complete;b;b&=b-1) {
        int i=countr_zero(b);
        f[i%7]++;
        a[i/7]++;
    }
    if (*min_element(a.begin(),a.end())<N-2*t) return false;
    for (int i=0;i<7;i++) {
        if (f[i]+f[(i+2)%7]+f[(i+4)%7]>k) return false;
        for (int s:{1,6}) {
            Columns g;
            for (int j=0;j<7;j++) g[j]=f[(i+s*j)%7];
            if (g[0]+g[2]+g[4]==k && f<g) return false;
        }
    }
    return true;
}
void run(int target,int anchor) {
    t=target;
    k=anchor;
    levels.fill(0);
    wings::prepare(t,N);
    wings::timed=0;
    assignments=patterns=hits=accepted=0;
    Mask outer=0;
    for (int j:{1,3,5,6}) for (int i=j;i<21;i+=7) outer|=1u<<i;
    Mask inner=((1u<<21)-1)^outer;
    for (Mask b=inner;b;b=(b-1)&inner) if (popcount(b)==k) {
        int z0=b&127, z1=(b>>7)&127, z2=b>>14;
        if (z0<z1 || z1<z2) continue;
        cases.clear();
        for (Mask c=outer;c;c=(c-1)&outer)
            if (popcount(c)==t-k && profile(b|c)) cases.push_back(c);
        if (cases.empty()) continue;
        int n=0;
        for (Mask m=b;m;m&=m-1) pos[n++]=countr_zero(m);
        fill(previous,previous+21,-1);
        for (int i=0;i<7;i++) if (z0==z1 && (z0>>i&1)) { previous[7+i]=i; break; }
        for (int i=0;i<7;i++) if (z1==z2 && (z1>>i&1)) { previous[14+i]=7+i; break; }
        for (const auto &a:triples::anchors[k]) {
            if (k==6 && t==14) {
                bool ok=true;
                for (int j=1;j<=3;j++) {
                    fill(cap[j],cap[j]+7,0);
                    for (int i=0;i<k;i++) if (++cap[j][digit[a[i]][j]]>2) ok=false;
                }
                if (!ok) continue;
            }
            assign(a,0,(1u<<k)-1);
        }
    }
    wings::report();
    cerr << "t " << t << " k " << k << " anchors " << triples::anchors[k].size()
         << " assignments " << assignments << " patterns " << patterns
         << " hits " << hits << " accepted " << accepted << " levels";
    for (auto v:levels) cerr << " " << v;
    cerr << endl;
}
}

int main() {
    init(); extension::init(); triples::init(); wings::init(); grid::init();
    triples::scan(1,triples::adj[0]);
    grid::dump=false;
    grid::N=29;
    for(int t=17;t>=14;--t)
        for (int k=8;k>=(3*t+6)/7;--k) grid::run(t,k);
    cout << "no extension" << endl;
    return 0;
}
