// C++17.  Compile at -O3 and run with weights.txt on standard input.
#include <algorithm>
#include <cstdlib>
#include <iostream>
using namespace std;
using I = long long;
constexpr int m=12, q=3, M=m*q;
constexpr I budget=1000000000;
I W[m][M][M], count_profiles=0, maximum=0;
int x[m];
void require(bool c) { if (!c) { cerr<<"check failed\n"; exit(1); } }
int cost(int d,int a,int b) {
    const int s=min(d*q-abs(a-b),(m-d)*q-abs(a+b-M+1));
    return s<0 ? 0 : (s==0 ? 1 : 2);
}
void fill_weight(int d,int a,int b,I w) {
    I &u=W[d][a][b];
    require(u==0 || u==w);
    u=w;
}
// The smallest symbol in the doubled word sits at x[0].
void visit(int i,I score) {
    if(i==m) {
        ++count_profiles;
        maximum=max(maximum,score);
        return;
    }
    int end=M-1-x[0];
    int lo=max({x[0],x[i-1]-q,end-(m-i)*q});
    int hi=min(end,x[i-1]+q);
    for(int a=lo;a<=hi;++a) {
        x[i]=a;
        I next=score;
        for(int j=0;j<i;++j) next+=W[i-j][x[j]][a];
        visit(i+1,next);
    }
}
int main() {
    int d,a,b; I w;
    for(int l=0;l<440;++l) {
        require(bool(cin>>d>>a>>b>>w));
        require(1<=d && d<m && 0<=a && a<M && 0<=b && b<M);
        require(0<w && w<=budget && cost(d,a,b)>0);
        for(int pass=0;pass<2;++pass) {
            fill_weight(d,a,b,w); fill_weight(d,b,a,w);
            fill_weight(d,M-1-a,M-1-b,w); fill_weight(d,M-1-b,M-1-a,w);
            d=m-d; b=M-1-b;
        }
    }
    cin>>ws; require(cin.eof());
    I T=0;
    for(d=1;d<m;++d) for(a=0;a<M;++a) for(b=0;b<M;++b) {
        require(W[d][a][b]==W[m-d][b][M-1-a]);
        T+=(m-d)*cost(d,a,b)*W[d][a][b];
    }
    for(x[0]=0; x[0]<M/2; ++x[0]) visit(1,0);
    cout<<"profiles "<<count_profiles<<"\nmaximum "<<maximum<<"\nT "<<T<<"\n";
    require(maximum<=budget && 7*T>8*budget*M*M);
}
