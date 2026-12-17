#include <algorithm>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
// Numerical search helper, not part of the exact certificate.
// Input: number of candidate probes, budget, number of covering rows,
// then one line per row giving its length and the candidate indices it accepts.
// Use a random violated row and exchange a selected probe for a member of
// that row, guided by weighted gains, losses and a short tabu list.
int main(){
  mt19937 rng(141532);
  int m,k,n;
  cin>>m>>k>>n;
  vector<vector<int>> R(n),C(m);
  for(int i=0;i<n;i++){
    int l; cin>>l;
    for(int j=0;j<l;j++){int v;cin>>v;R[i].push_back(v);C[v].push_back(i);}
  }
  vector<int>S(m); for(int i=0;i<m;i++) S[i]=i;
  int best=n;
  for(int trial=0;trial<15;trial++){
    shuffle(S.begin(),S.end(),rng);
    vector<int> count(n),owner(n),w(n,1),pos(m),tabu(m),bad;
    vector<vector<int>> loss(m,vector<int>(k));
    auto set=[&](int id,int x){
      for(int i:C[id]) {count[i]+=x;owner[i]^=id;}
    };
    for(int i=0;i<k;i++){set(S[i],1);pos[S[i]]=i;}
    for(int t=0;t<10000;t++){
      bad.clear();
      for(int i=0;i<n;i++)if(count[i]==0)bad.push_back(i);
      if((int)bad.size()<best){
        best=bad.size(); cerr<<trial<<" "<<t<<" "<<best<<endl;
        if(!best){for(int j=0;j<k;j++)cout<<S[j]<<" "; cout<<endl;return 0;}
      }
      int p=bad[rng()%bad.size()];
      for(int z=0;z<2;z++){int r=bad[rng()%bad.size()];if(R[r].size()<R[p].size())p=r;}
      vector<int> lr(k);
      for(int j=0;j<k;j++)for(int i:C[S[j]])if(count[i]==1)lr[j]+=w[i];
      int a=-1,b=-1,top=-100000000;
      for(int v:R[p]){
        if(tabu[v]>t && R[p].size()>2)continue;
        int gn=0;auto &marg=loss[v];copy(lr.begin(),lr.end(),marg.begin());
        for(int i:C[v]){
          if(count[i]==0)gn+=w[i];
          else if(count[i]==1)marg[pos[owner[i]]]-=w[i];
        }
        for(int j=0;j<k;j++){
          int test=(gn-marg[j])*256+int(rng()%256);
          if(test>top){top=test;a=v;b=j;}
        }
      }
      if(top<0)for(int i:bad)w[i]++;
      if(a<0 || rng()%40==0){a=R[p][rng()%R[p].size()];b=rng()%k;}
      int back=find(S.begin()+k,S.end(),a)-S.begin();
      set(S[b],-1);tabu[S[b]]=t+2+rng()%7;set(a,1);swap(S[b],S[back]);pos[a]=b;
    }
  }
  return 2;
}
