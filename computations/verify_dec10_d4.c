/* gcc -O3 -march=native -std=c11 verify_dec10_d4.c -o ./shore4
   ./shore4 K SECONDS [D=4] [DEGREE_CAP=0] [FIRST_ROOT_BRANCH=-1]
   Separate metric graph H+st and real graph H. Only a CLOSED search proves a claim.
   Optional FIRST_ROOT_BRANCH restricts to one numbered child of the root.
   Optional following arguments SPLIT_DEPTH SHARDS RANK cover just one residue class of a deterministic frontier. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <limits.h>
typedef uint64_t M;
enum { N=60 };
#ifndef REVERSE_AT
#define REVERSE_AT 1000000000
#endif
#define B(i) (UINT64_C(1)<<(i))
#define FOR(i,mask) for(M _m##i=(mask); _m##i; _m##i&=_m##i-1) for(int i=__builtin_ctzll(_m##i),_once##i=1;_once##i;_once##i=0)
typedef struct {M e[N];int n;} G;
typedef struct {G *v;int n,cap;} Set;
typedef struct {G g,f;unsigned char d[N][N],s[N],t[N];M ends[N][16], cached;
                int pat[6],ext[6]; Set out; int lim;} State;
static int k,diam,seconds,dc,branch=-1,largest,rootN;
static long long nodes,frontier;
static int splitDepth=-1,shards=1,rank;
static time_t start;
static void abort_run(const char *why) {printf("UNDECIDED %s k=%d D=%d dc=%d branch=%d nodes=%lld maxN=%d time=%.0f\n",why,k,diam,dc,branch,nodes,largest,difftime(time(NULL),start));exit(1);}
static void edge(G *g,int a,int b){g->e[a]|=B(b);g->e[b]|=B(a);}
static int deg(const G *g,int a){return __builtin_popcountll(g->e[a]);}
static void distances(const G *g,int a,unsigned char *ds){
 memset(ds,99,g->n);M front=B(a),seen=front;
 for(int d=0;front;d++){M nxt=0;FOR(i,front){ds[i]=d;nxt|=g->e[i];}front=nxt&~seen;seen|=front;}
}
static void paths(State *z,int r,int v,M used,int l){
 z->ends[r][l]|=B(v);if(l==(diam==4?15:7))return;
 FOR(w,z->g.e[v]&~used)paths(z,r,w,used|B(w),l+1);
}
static int validEar(State *z,int a,int b,int l){
 if((int)z->s[a]+l+z->t[b]<k||(int)z->s[b]+l+z->t[a]<k)return 0;
 if(z->cached&B(b)){int swap=a;a=b;b=swap;}
 if(!(z->cached&B(a))){paths(z,a,a,B(a),0);z->cached|=B(a);}
 for(int c=4;c<=(diam==4?16:8);c*=2)if(c>l&&(z->ends[a][c-l]&B(b)))return 0;
 return 1;
}
static int closes(const G *g,int v,int t,M used,int l){
 if((g->e[v]&B(t))&&(l==2||l==6||(diam==4&&l==14)))return 1;
 if(l>=((diam==4&&g->n>=16)?14:(g->n>=8)?6:2))return 0;
 FOR(w,g->e[v]&~used&~B(t)){if(closes(g,w,t,used|B(w),l+1))return 1;}return 0;
}
static int same(const G *a,const G *b){return a->n==b->n&&!memcmp(a->e,b->e,a->n*sizeof(M));}
static void put(State *z,G *h){
 for(int i=0;i<z->out.n;i++)if(same(z->out.v+i,h))return;
 if(z->out.n==z->out.cap){z->out.cap=2*z->out.cap+4;z->out.v=realloc(z->out.v,z->out.cap*sizeof(G));if(!z->out.v)abort_run("allocation");}
 z->out.v[z->out.n++]=*h;
}
static void extension(State *z,int b,int l,int j,int fresh,M used,int ears){
 int p=z->pat[j-1],n=z->g.n;
 for(int i=(j==l?b:0),last=(j==l?b:n);i<=last&&z->out.n<z->lim;i++){
  int w=i<n?i:n+fresh;
  if((j==l)!=(w==b)||(used&B(w)))continue;
  int extra=w>=n||p>=n||!(z->f.e[p]&B(w));
  z->ext[j]=z->ext[j-1]+extra;
  if(extra&&dc&&((p<n&&deg(&z->g,p)>=dc)||(w<n&&deg(&z->g,w)>=dc)))continue;
  int newEars=ears;
  if(w<n){
   int first=1,ok=1;
   if(z->d[w][b]<l-j)continue;
   for(int h=j-1;h>=0;h--)if(z->pat[h]<n){
    int a=z->pat[h],di=z->d[a][w],len=j-h,out=z->ext[j]>z->ext[h];
    if(di<len||(di==len&&out)){ok=0;break;}
    if(first&&out){newEars++;if(!validEar(z,a,w,len)){ok=0;break;}}first=0;
   }
   if(!ok)continue;
  }
  z->pat[j]=w;
  if(j<l){extension(z,b,l,j+1,fresh+(i==n),used|B(w),newEars);continue;}
  G h=z->g;h.n+=fresh;int ok=1;
  for(int x=1;x<=l;x++){
   int a=z->pat[x-1],v=z->pat[x];
   if((a==0&&v==k)||(v==0&&a==k))continue;
   if(h.e[a]&B(v))continue;
   if((dc&&(deg(&h,a)>=dc||deg(&h,v)>=dc))||
      (newEars>1&&h.e[a]&&h.e[v]&&closes(&h,a,v,B(a),0))){ok=0;break;}
   edge(&h,a,v);
  }
  if(!ok)continue;
  if(newEars>1){unsigned char d[N];distances(&h,0,d);if(d[k]<k)continue;}
  put(z,&h);
 }
}
static void better(State *z,Set *best){
 if(z->out.n<z->lim){Set tmp=*best;*best=z->out;z->out=tmp;z->lim=best->n;}z->out.n=0;
}
static void search(const G *g,int depth,int choices){
 if(choices==splitDepth){++choices;if((frontier++ % shards)!=rank)return;}
 if(g->n>N-4)abort_run("representation cutoff");
 if((nodes++&255)==0 && difftime(time(NULL),start)>=seconds)abort_run("time cutoff");
 if(g->n>largest)largest=g->n;
 State z;z.g=*g;z.f=*g;edge(&z.f,0,k);
 z.cached=0;memset(z.ends,0,sizeof(z.ends));z.out=(Set){0};z.lim=INT_MAX;
 distances(g,0,z.s);distances(g,k,z.t);
 int n=g->n;for(int a=0;a<n;a++)distances(&z.f,a,z.d[a]);
 Set best={0};int maxd=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(z.d[a][b]>maxd)maxd=z.d[a][b];
 for(int a=0;maxd<=diam&&a<n&&z.lim;a++)if(deg(g,a)<((a==0||a==k)?2:3)){
  for(int b=0;b<=n&&z.out.n<z.lim;b++){
   if(b==a||(z.f.e[a]&B(b)))continue;
   if(b<n&&((dc&&deg(g,b)>=dc)||!validEar(&z,a,b,1)))continue;
   G h=*g;h.n+=(b==n);edge(&h,a,b);put(&z,&h);
  }
  better(&z,&best);
 }
 // Longest unsatisfied distances first.
 
 for(int d=maxd;d>diam&&z.lim;d--)for(int u=0;u<n&&z.lim;u++)for(int v=u+1;v<n&&z.lim;v++){
  int a=choices>=REVERSE_AT?n-1-v:u,b=choices>=REVERSE_AT?n-1-u:v;if(z.d[a][b]!=d)continue;
  z.pat[0]=a;z.ext[0]=0;
  for(int l=1;l<=diam&&z.out.n<z.lim;l++)extension(&z,b,l,1,0,B(a),0);
  better(&z,&best);
 }
 free(z.out.v);
 if(z.lim==INT_MAX)abort_run("candidate graph");
 if(!depth){rootN=best.n;if(branch>=rootN)abort_run("invalid root child");}
 for(int i=0;i<best.n;i++)if(depth||branch<0||i==branch)search(best.v+i,depth+1,choices+(best.n>1));
 free(best.v);
}
int main(int argc,char **argv){
 if(argc<3)return 2;
 k=atoi(argv[1]);seconds=atoi(argv[2]);diam=argc>3?atoi(argv[3]):4;dc=argc>4?atoi(argv[4]):0;branch=argc>5?atoi(argv[5]):-1;
 if(k<1||k>2*diam||(diam!=4&&diam!=3)||seconds<1||dc<0||branch< -1)return 2;
 if(argc>6){if(argc!=9||branch!=-1)return 2;splitDepth=atoi(argv[6]);shards=atoi(argv[7]);rank=atoi(argv[8]);if(splitDepth<0||shards<1||rank<0||rank>=shards)return 2;}
 G g={0};g.n=k+1;for(int i=0;i<k;i++)edge(&g,i,i+1);
 start=time(NULL);search(&g,0,0);if(shards>1)printf("SHARD[%d/%d;frontier=%lld] ",rank,shards,frontier);printf("CLOSED k=%d D=%d dc=%d rootChildren=%d branch=%d nodes=%lld maxN=%d time=%.0f\n",k,diam,dc,rootN,branch,nodes,largest,difftime(time(NULL),start));
}
