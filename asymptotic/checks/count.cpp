// Count lifts without storing any points. See README.md for column definitions.
#include <cstdio>
#include <vector>
#include <cassert>
using namespace std;
int main(){
 for (int p:{11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,101,151,1009,2003,3001,5003,10007,15013}){
   for (int h=2;h*h<=p;h++)assert(p%h);
   int r=p/11,n=p+2*r+1;
   auto M=[&](int t){t%=p;return t<0?t+p:t;};
   vector<int> inv(p),sq(p);
   for(int t=1;t<p;t++){inv[t]=t==1?1:p-(p/t)*inv[p%t]%p;sq[M(t*t)]=1;}
   int K=1;while(sq[K])K++;
   auto b=[&](int t){return M(t+r)<=2*r;};
   auto drop=[&](int x,int y,int z){
     int m=b(x)+b(y)+b(z),u=b(x-y)+b(y-z)+b(z-x);
     return m==0?u>=2:(m==1&&u==3);
   };
   long long base=0,chain=0,both=0;
   for(int x=0;x<p;x++)for(int y=0;y<p;y++){
     int t=M(2*(x+y));if(!t)continue;
     int z=M(M(K+4*x*y)*inv[t]);
     int m=b(x)+b(y)+b(z),u=b(x-y)+b(x-z)+b(y-z);
     for(int a:{1,3}){
       auto nearq=[&](int v,int t){return -r<=4*v-t*p && 4*v-t*p<=r;};
       if(nearq(x,a)&&nearq(y,a)&&nearq(z,4-a))both++;
     }
     if(drop(x,y,z))continue;
     base+=1+(m!=0);
     if(m==3){base++; chain+=u<3;}
     if(m!=2)continue;
     if(!b(x)) base+=drop(x,x-z,x-y)+drop(x,z-3*x,y+3*x);
     if(!b(y)) base+=drop(y-z,y,y-x)+drop(z-3*y,y,x+3*y);
     if(!b(z)) base+=drop(z-y,z-x,z);
   }
   long long total=base+chain+both;
   printf("%d %d %d %d %lld %lld %lld %lld %.10f\n",p,r,K,n,base,chain,both,total,total*1./n/n);
   fflush(stdout);
 }
}
