// Enumerate Hamilton decompositions of simple quartics in short graph6.
// Pass connected quartics only. Restrict statistics to degree-cut quartics. Counts are over vertices, not automorphism orbits.
#include <iostream>
#include <algorithm>
#include <cassert>
#include <string>
using namespace std;
using Mask=unsigned;
int n,adj[16][4],other[32][16],act[16];
Mask star[16],hit[16];
long long hist[17][4],graphs[17],allgood[17],degcut[17],baddeg[17],covered[17];
bool complete;
long long misses[17],patches[17],hdfull[17];
bool connected(int root,Mask removed);
// Traverse Hamilton cycles containing label zero. A complementary
// 2-factor is Hamiltonian iff its component at vertex zero has size n.
void visit(int v,Mask seen,Mask path){
 for(int i=0;i<4;i++){
  int e=adj[v][i],u=other[e][v];
  if(seen>>u&1){
   if(u||seen!=(1u<<n)-1) continue;
   Mask C=path|(1u<<e);
   int x=0,k=0;
   Mask used=C;
   do{
    int a=__builtin_ctz(star[x]&~used);
    used|=1u<<a;
    x=other[a][x];
    k++;
   }while(x);
   if(k!=n)continue;
   assert(__builtin_popcount(C)==n);
   for(int z=0;z<n;z++)assert(__builtin_popcount(star[z]&C)==2);
   complete=true;
   for(int j=0;j<n;j++){
    Mask pair=star[j]&((C>>adj[j][0]&1)?C:~C);
    hit[j]|=pair^(1u<<adj[j][0]);
    if(__builtin_popcount(hit[j])<3)complete=false;
   }
   if(complete)return;
  }else{
   visit(u,seen|(1u<<u),path|(1u<<e));
   if(complete)return;
  }
 }
}
bool connected(int root, Mask removed){
 Mask seen=0,front=1u<<(root?0:1);
 while(front){
  int v=__builtin_ctz(front);
  seen|=1u<<v;
  front&=front-1;
  for(Mask edges=star[v]&~removed;edges;edges&=edges-1){
   int w=other[__builtin_ctz(edges)][v];
   if(w!=root&&!(seen>>w&1))front|=1u<<w;
  }
 }
 return __builtin_popcount(seen)==n-1;
}
// Fix colours 0 and 1 at the root and require multiplicities (2,2,0)
// in some order at each remaining vertex. Try the most constrained first.
Mask part[3];int ct[16][3];
bool extend(int root,int done){
 if(done==2*n){
  for(int j=0;j<3;j++)if(!connected(root,part[j]))return false;
  return true;
 }
 int best=-1,v=-1;
 for(int i=0;i<n;i++){
  int sum=ct[i][0]+ct[i][1]+ct[i][2];
  if(sum<4&&sum>best){best=sum;v=i;}
 }
 Mask free=star[v]&~(part[0]|part[1]|part[2]);
 int e=__builtin_ctz(free),w=other[e][v];
 for(int j=0;j<3;j++){
  if(ct[v][j]>=2||ct[w][j]>=2)continue;
  if(best==3&&ct[v][j]!=1)continue;
  int k=(j+1)%3,l=(j+2)%3;
  if(ct[v][k]&&ct[v][l])continue;
  if(ct[w][k]&&ct[w][l])continue;
  ct[v][j]++;ct[w][j]++;part[j]|=1u<<e;
  if(extend(root,done+1))return true;
  ct[v][j]--;ct[w][j]--;part[j]^=1u<<e;
 }
 return false;
}
bool triple(int v,int partner){
 for(int i=0;i<n;i++)for(int j=0;j<3;j++)ct[i][j]=0;
 part[0]=part[1]=part[2]=0;
 for(int i=0;i<4;i++){
  int e=adj[v][i],j=(i==0||i==partner)?0:1;
  part[j]|=1u<<e;ct[v][j]++;ct[other[e][v]][j]++;
 }
 return extend(v,4);
}

int main(){
 string s;
 while(cin>>s){
  n=s[0]-63;assert(n>=5&&n<=16);
  for(int i=0;i<n;i++)star[i]=hit[i]=act[i]=0;
  int m=0,t=0;
  for(int v=1;v<n;v++)for(int u=0;u<v;u++,t++)if(((s[1+t/6]-63)>>(5-t%6))&1){
   for(int a:{u,v}){
    assert(act[a]<4);adj[a][act[a]++]=m;star[a]|=1u<<m;other[m][a]=u+v-a;
   }
   ++m;
  }
  assert(m==2*n);for(int i=0;i<n;i++)assert(act[i]==4);
  bool large=true,ok=true;
  Mask cut=0;
  for(Mask i=1;i<(1u<<(n-1));i++){
   cut^=star[__builtin_ctz(i)];
   int k=__builtin_popcount(cut);
   if(k<4){ok=false;break;}
   if(k==4){
    int r=__builtin_popcount(i^(i>>1));if(r!=1&&r!=n-1)large=false;
   }
  }
  if(!ok||!large)continue;
  graphs[n]++;degcut[n]+=large;
  complete=false;visit(other[0][0],1u|(1u<<other[0][0]),1);
  int least=3; bool full=true;
  for(int j=0;j<n;j++){
   int a=__builtin_popcount(hit[j]);least=min(least,a);
   hist[n][a]++;if(large&&a<3)full=false;
   if(a<3){
    int good=0;
    for(int b=1;b<=3;b++)if(!(hit[j]>>adj[j][b]&1)&&triple(j,b)){
     // Recheck the masks without relying on the partially filled counts.
     assert((part[0]|part[1]|part[2])==(m==32?~0u:(1u<<m)-1));
     assert(!(part[0]&part[1])&&!(part[1]&part[2])&&!(part[0]&part[2]));
     assert((part[0]&star[j])==((1u<<adj[j][0])|(1u<<adj[j][b])));
     assert(!(part[2]&star[j]));
     for(int k=0;k<3;k++){
      for(int x=0;x<n;x++){
       int d=__builtin_popcount(part[k]&star[x]);assert(d==0||d==2);
      }
      assert(connected(j,part[k]));
     }
     good++;patches[n]++;
     cout<<"patch "<<s<<" "<<j<<" "<<part[0]<<" "<<part[1]<<" "<<part[2]<<endl;

    }
    if(good+a!=3)cerr<<"FAIL "<<s<<endl;
    if(good+a<3)misses[n]++;
    if(good+a<3)cerr<<"incomplete "<<s<<" "<<j<<" "<<a<<" "<<good<<" "<<large<<endl;
   }
   if(a<2&&hist[n][a]==1)cerr<<"first "<<n<<" "<<a<<" "<<s<<" "<<j<<endl;
  }
  hdfull[n]+=large&&full;allgood[n]+=least>=2;covered[n]+=least>=1;baddeg[n]+=large&&least<2;
 }
 for(int i=5;i<=16;i++)if(graphs[i]){
  cout<<i<<" "<<graphs[i]<<" "<<covered[i]<<" "<<allgood[i]<<" "<<degcut[i]<<" "<<baddeg[i];
  for(auto k:hist[i])cout<<" "<<k;
  cout<<" "<<patches[i]<<" "<<misses[i]<<" "<<hdfull[i]<<endl;
 }
}
