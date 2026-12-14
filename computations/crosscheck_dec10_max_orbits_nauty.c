/* Independent unlabelled check for orders 2 through 15, using nauty 2.9.3.
   From the unpacked nauty directory (after ./configure if needed):
   gcc -O3 -std=gnu11 -DMAXN=32 -DWORDSIZE=32 -DUSE_TLS -I. \
       -DPRUNE=fd_prune -DOUTPROC=fd_output -DSUMMARY=fd_summary \
       crosscheck_dec10_max_orbits_nauty.c \
       geng.c gtools.c nauty.c nautil.c naugraph.c schreier.c naurng.c -o gengfd
   Run ./gengfd -cf N for each requested N.  Do not add -u (it suppresses OUTPROC).
   The letter f in -cf tells geng to exclude every four-cycle, with or without chords.
*/
#include "gtools.h"
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
typedef unsigned mask;
static mask row[16], cf[16], cd[16];
static unsigned long long counted, passed;
static int order;
static inline int first(mask s) { return __builtin_ctz(s); }
static inline mask vbit(int v) { return 1u<<v; }
static void unpack(graph *g,int n)
{
    for(int i=0;i<n;i++)
    {
        row[i]=0;
        for(int j=0;j<n;j++) if(ISELEMENT1(&g[i],j)) row[i]|=vbit(j);
    }
}
/* Every proper generated ancestor has already passed PRUNE. A new 8-cycle
   must use vertex n-1.  Enumerate the remaining seven edges of a path. */
static int cycle8(int start,int v,mask seen,int steps)
{
    if(steps==7) return (row[v]&vbit(start))!=0;
    for(mask a=row[v]&~seen;a;a&=a-1)
    {
        int w=first(a);
        if(cycle8(start,w,seen|vbit(w),steps+1)) return 1;
    }
    return 0;
}
int fd_prune(graph *g,int n,int maxn)
{
    if(maxn>15 || maxn<2){fprintf(stderr,"requires 2 <= order <= 15\n");exit(2);}
    if(n<8) return 0;
    unpack(g,n);
    return cycle8(n-1,n-1,vbit(n-1),0);
}
/* Build two pair-conflict graphs on just the vertices of degree <=2. */
static void paths(int s,int v,mask seen,int len,mask eligible)
{
    if(eligible&vbit(v))
    {
        if(len==1 || len==3 || len==7) cf[s]|=vbit(v);
        if(len==2 || len==6 || len==14) cd[s]|=vbit(v);
    }
    if(len==14) return;
    for(mask a=row[v]&~seen;a;a&=a-1)
    {
        int w=first(a);
        paths(s,w,seen|vbit(w),len+1,eligible);
    }
}
/* All leaves get both labels.  Each degree-two vertex needs exactly one
   label since deleting extra labels always preserves admissibility. */
static int assign(mask todo,mask f,mask d,mask *outf,mask *outd)
{
    if(!todo) { *outf=f; *outd=d; return 1; }
    int x=first(todo);todo^=vbit(x);
    return (!(cf[x]&f) && assign(todo,f|vbit(x),d,outf,outd))
        || (!(cd[x]&d) && assign(todo,f,d|vbit(x),outf,outd));
}
void fd_output(FILE *file,graph *g,int n)
{
    (void)file; order=n; ++counted; unpack(g,n);
    mask leaf=0,two=0,f=0,d=0;
    for(int i=0;i<n;i++)
    {
        int k=__builtin_popcount(row[i]);
        if(k==0) return;
        if(k==1) leaf|=vbit(i);
        if(k==2) two|=vbit(i);
        cf[i]=cd[i]=0;
    }
    for(mask a=leaf|two;a;a&=a-1)
    {
        int i=first(a);
        paths(i,i,vbit(i),0,leaf|two);
        if((leaf&vbit(i)) && ((cf[i]|cd[i])&leaf))return;
    }
    if(!assign(two,leaf,leaf,&f,&d))return;
    ++passed;
    if(passed<=8)
    {
        printf("WITNESS n=%d Fmask=%u Dmask=%u edges",n,f,d);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(row[i]&vbit(j)) printf(" %d-%d",i,j);
        printf("\n"); fflush(stdout);
    }
}
void fd_summary(nauty_counter total,double cpu)
{
    assert(counted==(unsigned long long)total);
    fprintf(stderr,"FD n=%d connected_without_C4_or_C8=%llu feasible=%llu cpu=%.2fs\n",
            order,counted,passed,cpu);
}
