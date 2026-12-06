/* Exact-cover search. Each row has four bit planes, one per open atom. */
typedef unsigned long long word;
enum {DIM=52, MAX_TILES=256, MAX_DEPTH=24};
typedef struct {
    int id, w, h, ex[4], ey[4], atoms[4];
    int vx[3],vy[3],sector[3];
    int dir[3],at[3],edge[3];
    word rows[DIM][4];
} tile;
typedef struct {int shape, x, y;} move;
static tile tiles[MAX_TILES];
static int length, nt, ndepth, solution[3*MAX_DEPTH];
static int first_variant[64],variant_count[64];
static word board[DIM][4], full, nodes;
static int choices[4][4][MAX_TILES], choice_count[4][4];
static move best_by_depth[MAX_DEPTH][MAX_TILES], current[MAX_TILES];
static int vx_stack[MAX_DEPTH*3+4],vy_stack[MAX_DEPTH*3+4];
typedef struct {int tile,vertex;} option;
static option options[8][4][MAX_TILES*3];
static int option_count[8][4];
static int balance[4][2*DIM+1], demand[4][DIM+1], avail[2][DIM+1];
static int need_lines[4], need_length[4], single[4];
static int supply_count[2],supply_length[2], side_len[64][2], side_count[64][2];
static int mag(int n){return n<0?-n:n;}
static int min_int(int a,int b){return a<b?a:b;}

static void change_line(int d,int k,int increment){
    int old=balance[d][k],now=old+increment;
    int a=mag(old),b=mag(now),f=d/2;
    balance[d][k]=now;
    if(a){
        single[d]-=demand[d][a]<=avail[f][a];
        --demand[d][a];--need_lines[d];need_length[d]-=a;
    }
    if(b){
        ++demand[d][b];
        single[d]+=demand[d][b]<=avail[f][b];
        ++need_lines[d];need_length[d]+=b;
    }
}

static void change_supply(int id,int inc){
    for(int f=0;f<2;++f){
        int z=side_len[id][f],n=side_count[id][f],old=avail[f][z],now=old+inc;
        for(int d=2*f;d<2*f+2;++d)
            single[d]+=min_int(demand[d][z],now)-min_int(demand[d][z],old);
        avail[f][z]=now;
        supply_count[f]+=inc*n;supply_length[f]+=inc*n*z;
    }
}

static int line_ok(int remaining){
    for(int f=0;f<2;++f){
        int a=2*f,b=a+1;
        int na=2*need_lines[a]-single[a],nb=2*need_lines[b]-single[b];
        if(na>remaining||nb>remaining||na+nb>supply_count[f])return 0;
        if(need_length[a]+need_length[b]>supply_length[f])return 0;
    }
    return 1;
}
static const int ddx[8]={0,0,-1,-1,-1,-1,0,0};
static const int ddy[8]={0,0,0,0,-1,-1,-1,-1};
static const int atom[8]={0,3,1,0,2,1,3,2};
static int local_sector(word rows[DIM][4],int w,int h,int x,int y){
    int mask=0;
    for(int k=0;k<8;++k){
        int a=x+ddx[k],b=y+ddy[k];
        if(a>=0&&a<w&&b>=0&&b<h&&((rows[b][atom[k]]>>a)&1))mask|=1<<k;
    }
    return mask;
}
typedef struct {word a,b;} sums;
enum {CACHE=131072};
static word sum_key[CACHE];
static sums sum_value[CACHE];
typedef struct {word any,all;} family;
static word masks64[64], including[64], family_key[32768];
static unsigned family_version[32768], epoch;
static family family_value[32768];
static family collect(word f){
    unsigned i=(unsigned)((f*11400714819323198485ULL)>>(64-15));
    if(family_version[i]==epoch&&family_key[i]==f)return family_value[i];
    family v={0,~0ULL};
    for(word w=f;w;w&=w-1){word s=masks64[__builtin_ctzll(w)];v.any|=s;v.all&=s;}
    family_version[i]=epoch;family_key[i]=f;family_value[i]=v;return v;
}
static sums subset_sums(word left){
    if(!left)return (sums){1,1};
    unsigned i=(unsigned)((left*11400714819323198485ULL)>>(64-17));
    if(sum_key[i]==left)return sum_value[i];
    int j=__builtin_ctzll(left);
    sums v=subset_sums(left&(left-1));
    v.a |= v.a<<side_len[j][0];
    v.b |= v.b<<side_len[j][1];
    sum_key[i]=left;sum_value[i]=v;return v;
}
static const int step_x[8]={1,1,0,-1,-1,-1,0,1};
static const int step_y[8]={0,1,1,1,0,-1,-1,-1};
static int free_sector(int x,int y,int k){
    x+=ddx[k];y+=ddy[k];
    return x>=0&&y>=0&&x<length&&y<length&&!((board[y][atom[k]]>>x)&1);
}
/* A complete boundary interval starts at this convex vertex, follows an
   occupied edge, and ends when its free side is obstructed. Return zero if
   the edge opens into the unoccupied region before it is bounded. */
static int closed_run(int x,int y,int ray,int free_k,int blocked_k){
    for(int n=1;n<=length;++n){
        x+=step_x[ray];y+=step_y[ray];
        if(!free_sector(x,y,free_k))return n;
        if(free_sector(x,y,blocked_k))return 0;
    }
    return 0;
}

static int first(word x){return __builtin_ctzll(x);}
static int last(word x){return 63-__builtin_clzll(x);}

void begin_board(int side){
    length=side; nt=0; full=(1ULL<<side)-1;
    for(int i=0;i<CACHE;++i)sum_key[i]=0;
    for(int i=0;i<64;++i)variant_count[i]=0;
    for(int c=0;c<4;++c)for(int t=0;t<4;++t) choice_count[c][t]=0;
    for(int y=0;y<side;++y)for(int t=0;t<4;++t)board[y][t]=0;
    for(int k=0;k<8;++k)for(int l=0;l<4;++l)option_count[k][l]=0;
    for(int j=0;j<4;++j){vx_stack[j]=(j&1)?side:0;vy_stack[j]=(j&2)?side:0;}
}

int add_tile(int id,int w,int h,const word *rows,const int *vertices){
    if(nt>=MAX_TILES || id>=64 || length>=DIM || h>DIM)return -1;
    tile *p=&tiles[nt];p->id=id;p->w=w;p->h=h;
    if(!variant_count[id])first_variant[id]=nt;
    ++variant_count[id];
    for(int y=0;y<h;++y)for(int t=0;t<4;++t)p->rows[y][t]=rows[4*y+t];
    for(int j=0;j<3;++j){
        int x=vertices[2*j],y=vertices[2*j+1];
        p->vx[j]=x;p->vy[j]=y;
        int nx=vertices[2*((j+1)%3)],ny=vertices[2*((j+1)%3)+1];
        int dx=nx-x,dy=ny-y;
        int d=dy==0?0:dx==0?1:dx==dy?2:3;
        p->dir[j]=d;p->edge[j]=d==1?dy:dx;
        p->at[j]=d==0?y:d==1?x:d==2?y-x+DIM:y+x;
        side_len[id][d/2]=mag(p->edge[j]);
        int m=local_sector(p->rows,w,h,x,y);
        p->sector[j]=m;
        for(int k=0;k<8;++k){
            int span=0;
            for(int l=1;l<=3;++l){
                span|=1<<((k+l-1)%8);
                if((m&~span)==0 && (m&(1<<k)))
                    options[k][l][option_count[k][l]++]=(option){nt,j};
            }
        }
    }
    int m=0;for(int j=0;j<3;++j)m+=p->dir[j]<2;
    side_count[id][0]=m;side_count[id][1]=3-m;
    for(int c=0;c<4;++c){
        int y=c&2?h-1:0;
        word cover=p->rows[y][0]|p->rows[y][1]|p->rows[y][2]|p->rows[y][3];
        if(!cover)return -1;
        int x=c&1?last(cover):first(cover);
        p->ex[c]=x;p->ey[c]=y;
        for(int t=0;t<4;++t)if((p->rows[y][t]>>x)&1)
            choices[c][t][choice_count[c][t]++]=nt;
    }
    return nt++;
}

static int fits(const tile *p,int x,int y){
    for(int i=0;i<p->h;++i){
        const word *r=p->rows[i], *b=board[y+i];
        if(((r[0]<<x)&b[0])|((r[1]<<x)&b[1])|((r[2]<<x)&b[2])|((r[3]<<x)&b[3]))return 0;
    }
    return 1;
}
static void toggle(const tile *p,int x,int y){
    for(int i=0;i<p->h;++i)for(int t=0;t<4;++t)board[y+i][t]^=p->rows[i][t]<<x;
}

static int visit(word left,word subfamilies,int depth){
    ++nodes;
    if(!left)return depth==ndepth;
    if(!line_ok(ndepth-depth))return 0;
    sums possible=subset_sums(left);
    move *best=best_by_depth[depth];
    int best_n=MAX_TILES;
    for(int i=3*depth+3;i>=0;--i){
        int x=vx_stack[i],y=vy_stack[i];
        int empty=0;
        for(int k=0;k<8;++k){
            int a=x+ddx[k],b=y+ddy[k];
            if(a>=0&&a<length&&b>=0&&b<length&&!((board[b][atom[k]]>>a)&1))empty|=1<<k;
        }
        if(!empty || empty==255)continue;
        for(int k=0;k<8;++k){
            if(!(empty&(1<<k)) || (empty&(1<<((k+7)%8))))continue;
            int l=1;
            while(l<=3 && (empty&(1<<((k+l)%8))))++l;
            if(l>3)continue;
            int far=(k+l)%8;
            int gap=closed_run(x,y,k,k,(k+7)%8);
            int other=closed_run(x,y,far,(far+7)%8,far);
            word sizes=k&1?possible.b:possible.a;
            word sizes2=far&1?possible.b:possible.a;
            if(!(sizes&(1ULL<<gap)) || !(sizes2&(1ULL<<other)))return 0;
            int count=0;
            for(int j=0;j<option_count[k][l];++j){
                option op=options[k][l][j];
                int z=op.tile;tile *p=&tiles[z];
                if(!(left&(1ULL<<p->id)))continue;
                if(gap){
                    int rest=gap-side_len[p->id][k&1];
                    if(rest<0)continue;
                    sums without=subset_sums(left^(1ULL<<p->id));
                    if(!((k&1?without.b:without.a)&(1ULL<<rest)))continue;
                }
                int ox=x-p->vx[op.vertex],oy=y-p->vy[op.vertex];
                if(ox<0||oy<0||ox+p->w>length||oy+p->h>length||!fits(p,ox,oy))continue;
                current[count++]=(move){z,ox,oy};
                if(count>=best_n)break;
            }
            if(!count)return 0;
            if(count<best_n){best_n=count;for(int j=0;j<count;++j)best[j]=current[j];}
        }
    }
    if(best_n==MAX_TILES)return 0;
    /* An unused size must fit somewhere. When it has few placements, branch
       on those placements directly. The early cutoff preserves completeness. */
    word inspect=collect(subfamilies).all&left;
    for(int i=0;i<2&&inspect;++i){
        int id=last(inspect), count=0;
        inspect^=1ULL<<id;
        for(int z=first_variant[id];z<first_variant[id]+variant_count[id]&&count<best_n;++z){
            tile *p=&tiles[z];
            for(int y=0;y+p->h<=length&&count<best_n;++y)
                for(int x=0;x+p->w<=length&&count<best_n;++x)
                    if(fits(p,x,y))current[count++]=(move){z,x,y};
        }
        if(!count)return 0;
        if(count<best_n){best_n=count;for(int j=0;j<count;++j)best[j]=current[j];}
    }
    for(int j=0;j<best_n;++j){
        move m=best[j];tile *p=&tiles[m.shape];
        for(int a=0;a<3;++a){vx_stack[4+3*depth+a]=m.x+p->vx[a];vy_stack[4+3*depth+a]=m.y+p->vy[a];}
        int offset[4]={m.y,m.x,m.y-m.x,m.x+m.y};
        word group=subfamilies&including[p->id];
        word next=(left^(1ULL<<p->id))&collect(group).any;
        word dropped=left&~next;
        for(word w=dropped;w;w&=w-1)change_supply(first(w),-1);
        for(int a=0;a<3;++a)change_line(p->dir[a],p->at[a]+offset[p->dir[a]],p->edge[a]);
        toggle(p,m.x,m.y);
        int yes=visit(next,group,depth+1);
        toggle(p,m.x,m.y);
        for(int a=0;a<3;++a)change_line(p->dir[a],p->at[a]+offset[p->dir[a]],-p->edge[a]);
        for(word w=dropped;w;w&=w-1)change_supply(first(w),1);
        if(yes){
            solution[3*depth]=m.shape;solution[3*depth+1]=m.x;solution[3*depth+2]=m.y;return 1;
        }
    }
    return 0;
}

word pack_group(const word *sets,int groups,int n,int *out){
    if(n>=MAX_DEPTH||groups<=0||groups>64)return 0;
    ++epoch;
    for(int i=0;i<64;++i)including[i]=0;
    for(int i=0;i<groups;++i){
        masks64[i]=sets[i];
        for(word w=sets[i];w;w&=w-1)including[first(w)]|=1ULL<<i;
    }
    word filter=groups==64?~0ULL:(1ULL<<groups)-1, allowed=collect(filter).any;
    ndepth=n;nodes=0;
    for(int f=0;f<2;++f){
        supply_count[f]=supply_length[f]=0;
        for(int j=0;j<=DIM;++j)avail[f][j]=0;
    }
    for(int d=0;d<4;++d){
        need_length[d]=need_lines[d]=single[d]=0;
        for(int j=0;j<=2*DIM;++j)balance[d][j]=0;
        for(int j=0;j<=DIM;++j)demand[d][j]=0;
    }
    for(word w=allowed;w;w&=w-1)change_supply(first(w),1);
    change_line(0,0,-length);change_line(0,length,length);
    change_line(1,0,length);change_line(1,length,-length);
    int yes=visit(allowed,filter,0);
    for(int j=0;j<3*n;++j)out[j]=yes?solution[j]:-1;
    return nodes;
}
