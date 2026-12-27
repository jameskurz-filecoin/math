// Pair-disjoint k-sets on n<=10 points, counted as cliques in a compatibility graph.
// Fix one block by symmetry. Each rooted count times C(n,k)/j is the j-block count.
#include <array>
#include <bitset>
#include <iostream>
#include <vector>
#include <cassert>
using Bits=std::bitset<256>;
std::array<Bits,256> adj;
std::array<unsigned long long,10> rooted;
int cap, limit;
void extend(Bits options,int level) {
    rooted[level+1]+=options.count();
    if(level+1==limit) return;
    for(int v=1;v<cap && options.any();++v) if(options.test(v)) {
        options.reset(v);
        extend(options & adj[v],level+1);
    }
}
int main(){
    for(int k:{3,4}) for(int n=0;n<=10;++n) {
        std::vector<unsigned> blocks;
        for(unsigned a=0;a<(1u<<n);++a)
            if(__builtin_popcount(a)==k) blocks.push_back(a);
        cap=blocks.size();
        limit=(k==3?8:4);
        rooted.fill(0);
        for(int i=0;i<cap;++i) {
            adj[i].reset();
            for(int j=0;j<cap;++j) if(__builtin_popcount(blocks[i]&blocks[j])<2)
                adj[i].set(j);
        }
        if(cap){rooted[1]=1;extend(adj[0],1);}
        std::cout<<k<<" "<<n<<" 1";
        for(int j=1;j<=limit;++j) {
            assert((rooted[j]*cap)%j==0);
            std::cout<<" "<<rooted[j]*cap/j;
        }
        std::cout<<"\n";
    }
}
