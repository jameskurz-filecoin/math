// Input ordinary graph6 (one or four byte order). Positive answers only:
// internally replay each certificate directly on the labelled line graph.
#include <iostream>
#include <string>
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
constexpr int N=256,L=N*3/2;
struct DS{
 int p[L];
 void init(int n){for(int i=0;i<n;i++)p[i]=i;}
 int get(int a){while(a!=p[a])a=p[a]=p[p[a]];return a;}
 void join(int a,int b){p[get(a)]=get(b);}
};
int n,m,A[L],B[L],inc[N][3],deg[N],mate[N],phase[L],hit[L],needed;
int other(int e,int v){return A[e]+B[e]-v;}
bool three(){
 // G-v biconnected for each v, via lowpoint dfs
 for(int r=0;r<n;r++){
  int tin[N]={},lo[N],t=0;
  auto dfs=[&](auto&& self,int v,int p)->bool{
   tin[v]=lo[v]=++t; int kids=0;
   for(int e:inc[v]){
    int w=other(e,v);if(w==r||w==p)continue;
    if(tin[w])lo[v]=min(lo[v],tin[w]);
    else{
     kids++;
     if(!self(self,w,v)||(p>=0&&lo[w]>=tin[v]))return false;
     lo[v]=min(lo[v],lo[w]);
    }
   }
   return p>=0||kids==1;
  };
  if(!dfs(dfs,!r,-1)||t!=n-1)return false;
 }
 return true;
}
int col[N][3]; // opposite inc[v][j], colours 1,2,3
bool dump=false, truncation=false;
void certify(int r){
 int seen[4]={},u[4],p=0;
 for(int v:{A[r],B[r]})for(int j=0;j<3;j++)if(inc[v][j]!=r){
  u[p++]=col[v][j];seen[col[v][j]]++;
 }
 assert(p==4&&seen[u[0]]==2&&seen[u[1]]==2&&seen[u[2]]==2);
 int k=u[0]==u[1]?0:u[0]==u[2]?1:2;
 if(hit[r]>>k&1)return;
 DS d[4]; int counts[L]={};
 for(int i=1;i<=3;i++)d[i].init(m);
 for(int v=0;v<n;v++)for(int j=0;j<3;j++){
  int a=inc[v][(j+1)%3],b=inc[v][(j+2)%3],c=col[v][j];
  assert(1<=c&&c<=3);
  counts[a]+=1<<(3*c);counts[b]+=1<<(3*c);
  if(a!=r&&b!=r)for(int i=1;i<=3;i++)if(i!=c)d[i].join(a,b);
 }
 for(int e=0;e<m;e++){
  assert(counts[e]==16+128||counts[e]==16+1024||counts[e]==128+1024);
  if(e!=r)for(int i=1;i<=3;i++)assert(d[i].get(e)==d[i].get(!r));
 }
 if(dump){
  cout<<r<<" "<<k<<" ";
  for(int v=0;v<n;v++)for(int c:col[v])cout<<c;
  cout<<'\n';
 }
 hit[r]|=1<<k;needed--;
}
int comp[N],q,links[L],nl;
void useFlow(int target){
 // F carries bit 1. Extend bit 2 by solving the parity equations along F.
 bool done[N]={};
 for(int s=0;s<n;s++)if(!done[s]){
  int v=s,x=1;
  do{
   done[v]=true;x^=phase[mate[v]];
   int next=-1;
   for(int e:inc[v])if(e!=mate[v]&&!phase[e]){next=e;break;}
   assert(next>=0);
   phase[next]=x;v=other(next,v);
  }while(v!=s);
  assert(x==1);
 }
 for(int v=0;v<n;v++){
  int h=mate[v],x=0;
  if(!phase[h]){
   int a=inc[v][0]==h?inc[v][1]:inc[v][0];
   x=A[h]==v?2:(phase[a]^2);
  }
  for(int j=0;j<3;j++){
   int e=inc[v][j];col[v][j]=phase[h]?phase[e]:x^phase[e];
   // For a pair, opposite h must get the other colour.
   if(!phase[h])col[v][j]=x^phase[inc[v][0]==h?inc[v][1]:inc[v][0]]^phase[e];
  }
 }
 for(int r=0;r<m;r++){
  if(target>=0&&r!=target)continue;
  if(!phase[r]){if(!(hit[r]&1))certify(r);}
  else if((phase[r]&1)&&!phase[mate[A[r]]]&&!phase[mate[B[r]]]&&(hit[r]&6)!=6){
   certify(r);
   int h=mate[A[r]];
   for(int v:{A[h],B[h]}){
    int a=inc[v][0]==h?inc[v][1]:inc[v][0];
    for(int &c:col[v])c^=phase[a];
   }
   certify(r);
   assert((hit[r]&6)==6);
  }
 }
 for(int i=0;i<m;i++)if(mate[A[i]]!=i)phase[i]=0;
}
bool want(int t){return t<0?needed==0:(hit[t]&(mate[A[t]]==t?1:6))!=0;}
bool subsets(int j,int target){
 if(j<nl){
  int e=links[j];
  if(subsets(j+1,target))return true;
  phase[e]=2;
  bool ans=subsets(j+1,target);phase[e]=0;
  return ans;
 }
 DS d; d.init(q);bool odd[N]={};
 for(int i=0;i<nl;i++)if(phase[links[i]]){
  int x=comp[A[links[i]]],y=comp[B[links[i]]];
  d.join(x,y);odd[x]^=1;odd[y]^=1;
 }
 for(int i=0;i<q;i++)if(odd[i]||d.get(i)!=d.get(0))return false;
 useFlow(target);
 return want(target);
}
bool matchDFS(int t){
 int s=-1,best=4;
 for(int v=0;v<n;v++)if(mate[v]<0){
  int c=0;for(int e:inc[v])c+=mate[other(e,v)]<0;
  if(!c)return false;
  if(c<best){best=c;s=v;if(c==1)break;}
 }
 if(s>=0){
  for(int e:inc[s]){
   int w=other(e,s);if(mate[w]>=0)continue;
   mate[s]=mate[w]=e;
   bool skip=false;
   // Truncated graphs have consecutive triples. Search lifts only.
   if(truncation)for(int x:{s,w}){
    int a=x-x%3;
    if(mate[a]>=0&&mate[a+1]>=0&&mate[a+2]>=0&&
       mate[a]!=mate[a+1]&&mate[a]!=mate[a+2]&&mate[a+1]!=mate[a+2])skip=true;
   }
   bool ok=!skip&&matchDFS(t);mate[s]=mate[w]=-1;
   if(ok)return true;
  }
  return false;
 }
 DS d;d.init(n);
 for(int i=0;i<m;i++)if(mate[A[i]]!=i)d.join(A[i],B[i]);
 q=nl=0;
 for(int i=0;i<n;i++)if(d.get(i)==i)comp[i]=q++;
 for(int i=0;i<n;i++)comp[i]=comp[d.get(i)];
 for(int i=0;i<m;i++)if(mate[A[i]]==i&&comp[A[i]]!=comp[B[i]]){
  if(t>=0&&(i==mate[A[t]]||i==mate[B[t]]))continue;
  links[nl++]=i;
 }
 return subsets(0,t);
}
int main(int argc,char**argv){
 for(int i=1;i<argc;i++){dump|=string(argv[i])=="dump";truncation|=string(argv[i])=="trunc";}
 long long all[N]={},pass[N]={},pairs[N]={};string s;
 while(cin>>s){
  int k=1;n=s[0]-63;
  if(n==63){n=(s[2]-63)*64+s[3]-63;k=4;}
  assert(n>=4&&n<N);
  all[n]++;
  fill(deg,deg+n,0);fill(mate,mate+n,-1);m=0;int z=0;
  for(int b=1;b<n;b++)for(int a=0;a<b;a++,z++)
   if((s.at(k+z/6)-63)>>(5-z%6)&1){
    assert(deg[a]<3&&deg[b]<3);inc[a][deg[a]++]=inc[b][deg[b]++]=m;
    A[m]=a;B[m]=b;hit[m]=phase[m]=0;m++;
   }
  assert(2*m==3*n);
  if(truncation)assert(n%3==0);
  if(!three())continue;
  if(dump)cout<<"G "<<s<<'\n';
  needed=3*m;
  if(n<=26)matchDFS(-1);
  else for(int r=0;r<m;r++)for(int e:inc[A[r]]){
   if(hit[r]&(e==r?1:6))continue;
   mate[A[e]]=mate[B[e]]=e;
   matchDFS(r);mate[A[e]]=mate[B[e]]=-1;
  }
  if(needed){cerr<<"UNRESOLVED "<<s<<" "<<needed<<endl;return 1;}
  pass[n]++;pairs[n]+=3*m;
 }
 for(int i=0;i<N;i++)if(all[i])cerr<<i<<" "<<all[i]<<" "<<pass[i]<<" "<<pairs[i]<<endl;
}
