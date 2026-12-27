#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
int n; int id[24][24]; u128 used; 
/* exact cover completions: lexicographically first uncovered pair */
static unsigned adj[24]; /* uncovered nbr masks */
u64 cnt;
static void rec(int x){
  while(x<n && !adj[x]) x++;
  if(x==n){cnt++;return;}
  int y=__builtin_ctz(adj[x]); unsigned c=adj[x]&adj[y];
  while(c){int z=__builtin_ctz(c);c&=c-1;
    adj[x]^=(1u<<y)|(1u<<z);adj[y]^=(1u<<x)|(1u<<z);adj[z]^=(1u<<x)|(1u<<y);
    rec(x);
    adj[x]^=(1u<<y)|(1u<<z);adj[y]^=(1u<<x)|(1u<<z);adj[z]^=(1u<<x)|(1u<<y);}
}
static void blk(int x,int y,int z){adj[x]&=~((1u<<y)|(1u<<z));adj[y]&=~((1u<<x)|(1u<<z));adj[z]&=~((1u<<y)|(1u<<x));}
static void full(){for(int i=0;i<n;i++)adj[i]=((1u<<n)-1)&~(1u<<i);}
/* packings by size */
int T; int tr[200][3]; u64 lev[40];
static void pack(int s,int k,u64 us,u64*tm){ lev[k]++; for(int i=s;i<T;i++) if(!(us&tm[i])) pack(i+1,k+1,us|tm[i],tm);}
int main(int c,char**v){
  if(!strcmp(v[1],"sts")){ n=atoi(v[2]); full(); for(int i=1;i+1<n;i+=2)blk(0,i,i+1); cnt=0;rec(0); printf("%llu\n",cnt);}
  if(!strcmp(v[1],"sts15")){ n=15; int types[4][4]={{12},{8,4},{6,6},{4,4,4}};
    /* 0: link {1,2},{3,4},...; block 0 1 2; link of 1 on 3..14: second matching forming cycles */
    for(int t=0;t<4;t++){ full(); for(int i=1;i+1<n;i+=2)blk(0,i,i+1); int p=3;
      for(int j=0;j<4&&types[t][j];j++){int L=types[t][j]; for(int q=0;q<L;q+=2){int a=p+q+1,b=p+(q+2)%L; blk(1,a,b);} p+=L;}
      cnt=0;rec(0); printf("%d %llu\n",t,cnt);} }
  if(!strcmp(v[1],"pack")){ n=atoi(v[2]); int q=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)id[i][j]=q++; u64 tm[200];T=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)tm[T++]=(1ull<<id[i][j])|(1ull<<id[i][k])|(1ull<<id[j][k]);
    pack(0,0,0,tm); for(int i=0;i<40&&lev[i];i++)printf("%llu ",lev[i]); puts("");}
}
