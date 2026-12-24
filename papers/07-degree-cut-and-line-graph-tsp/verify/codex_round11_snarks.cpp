// Construct catalogues by local moves, for comparison with published counts.
// Compile with nauty 2.8.9 single-word (32 bit).
#include <iostream>
#include <set>
#include <string>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include "nauty.h"
using namespace std;
using Edge=pair<int,int>;
using Edges=vector<Edge>;
using Mask=unsigned;
int n; Mask adj[32],used[32];
std::set<string> found;
vector<Edges> queue11;
bool color(Mask rem){
 if(!rem)return true;
 int s=-1,b=4;
 for(Mask x=rem;x;x&=x-1){
  int v=__builtin_ctz(x),k=__builtin_popcount(adj[v]&~used[v]);
  if(!k)continue;
  if(k<b){b=k;s=v;if(k==1)break;}
 }
 if(s<0)return true;
 int w=__builtin_ctz(adj[s]&~used[s]);
 Mask free=7&~(used[s]>>28)&~(used[w]>>28);
 while(free){
  Mask f=(free&-free)<<28; free&=free-1;
  used[s]^=f|(1u<<w);used[w]^=f|(1u<<s);
  bool ok=color(rem&~(b==1?1u<<s:0));
  used[s]^=f|(1u<<w);used[w]^=f|(1u<<s);
  if(ok)return true;
  if(!used[s]&&!used[w]&&rem==(1u<<n)-1)break;
 }
 return false;
}
bool cyclic(const Edges &E){
 // Any cut of size at most 3 leaves a bridge after deleting at most two
 // edges (or leaves a disconnected graph). Detect nonsingleton shores.
 for(int i=0;i<(int)E.size();i++)for(int j=0;j<i;j++){
  int t=0,pre[32]={},low[32];
  auto dfs=[&](auto&&self,int v,int p)->bool{
   low[v]=pre[v]=++t;
   for(Mask x=adj[v];x;x&=x-1){
    int w=__builtin_ctz(x);
    if(w==p||minmax(v,w)==minmax(E[i].first,E[i].second)||
       minmax(v,w)==minmax(E[j].first,E[j].second))continue;
    if(pre[w])low[v]=min(low[v],pre[w]);
    else{
     if(!self(self,w,v))return false;
     int sz=t-pre[w]+1;
     if(low[w]>pre[v]&&sz>1&&sz<n-1)return false;
     low[v]=min(low[v],low[w]);
    }
   }
   return true;
  };
  if(!dfs(dfs,0,-1)||t<n)return false;
 }
 return true;
}
void test(const Edges &E){
 fill(adj,adj+n,0);
 for(auto [a,b]:E){
  if(a==b||(adj[a]>>b&1)||(adj[a]&adj[b]))return;
  adj[a]|=1u<<b;adj[b]|=1u<<a;
 }
 if(color((1u<<n)-1))return;
 graph g[32]={},h[32];int lab[32],ptn[32],orb[32];statsblk st;
 static DEFAULTOPTIONS_GRAPH(opt);opt.getcanon=TRUE;
 for(auto [a,b]:E){ADDELEMENT(g+a,b);ADDELEMENT(g+b,a);}
 densenauty(g,lab,ptn,orb,&opt,&st,1,n,h);
 string s(1+(n*(n-1)/2+5)/6,63);s[0]+=n;
 int k=0;
 for(int b=1;b<n;b++)for(int a=0;a<b;a++,k++)if(ISELEMENT(h+b,a))s[1+k/6]+=1<<(5-k%6);
 if(found.count(s)||!cyclic(E))return;
 found.insert(s);queue11.push_back(E);cout<<s<<endl;
}
void explore(Edges E,bool expand){
 for(int i=0;i<(int)E.size();i++)for(int j=0;j<i;j++){
  auto [a,b]=E[i];auto[c,d]=E[j];
  if(a==c||a==d||b==c||b==d)continue;
  if(expand){
   E[i]={a,n-2};E[j]={c,n-1};E.push_back({b,n-2});E.push_back({d,n-1});E.push_back({n-2,n-1});
   test(E);E.resize(E.size()-3);
  }else{
   E[i]={a,c};E[j]={b,d};test(E);
   E[i]={a,d};E[j]={b,c};test(E);
  }
  E[i]={a,b};E[j]={c,d};
 }
}
int main(int argc,char**argv){
 n=atoi(argv[1]);assert(n<=26);string s;
 while(cin>>s){
  Edges E;int k=0;
  for(int b=1;b<s[0]-63;b++)for(int a=0;a<b;a++,k++)
   if((s[1+k/6]-63)>>(5-k%6)&1)E.emplace_back(a,b);
  if(s[0]-63==n)test(E);
  else {assert(s[0]-63==n-2);explore(E,true);}
 }
 cerr<<n<<" seeds "<<found.size()<<endl;
 for(size_t i=0;i<queue11.size();i++)explore(queue11[i],false);
 cerr<<n<<" found "<<found.size()<<endl;
}
