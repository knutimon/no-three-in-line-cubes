// Check every triple in a headerless CSV file, even after finding an error.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <tuple>
#include <algorithm>
struct Point { long long x,y,z; };
int main(int argc,char **argv) {
 if(argc!=3) return 2;
 long long n=atoll(argv[1]);
 if(n<1||n>1000000)return 2;
 FILE *f=fopen(argv[2],"r"); if(!f)return 2;
 std::vector<Point> a;
 std::set<std::tuple<long long,long long,long long>> seen;
 Point q; int rc;
 while((rc=fscanf(f," %lld,%lld,%lld",&q.x,&q.y,&q.z))!=EOF){
  if(rc!=3 || std::min({q.x,q.y,q.z})<0 || std::max({q.x,q.y,q.z})>=n ||
     !seen.emplace(q.x,q.y,q.z).second){puts("Invalid row or duplicate");return 2;}
  a.push_back(q);
 }
 fclose(f);
 long long m=a.size(),tr=0,err=0;
 if(m<3 || m>1000000) return 2;
 for(long long i=0;i<m;i++)for(long long j=i+1;j<m;j++){
  auto u=a[j].x-a[i].x, v=a[j].y-a[i].y, w=a[j].z-a[i].z;
  for(long long k=j+1;k<m;k++){
   auto s=a[k].x-a[i].x,t=a[k].y-a[i].y,b=a[k].z-a[i].z;
   tr++;
   if(u*t==s*v && u*b==s*w && v*b==t*w){
    if(!err)printf("First collinear triple in rows %lld, %lld, %lld. ",i+1,j+1,k+1);
    err++;
   }
  }
 }
 printf("n=%lld points=%lld triples=%lld errors=%lld\n",n,m,tr,err);
 if(tr!=m*(m-1)*(m-2)/6)return 2;
 return err?1:0;
}
