/* Sieve candidate even sums in a single arithmetic progression. */
typedef unsigned long long U;
typedef unsigned int I;
enum {BLOCK=65536};
static unsigned char live[BLOCK];
static int allowed_fail(I m,I last,int k){
    if(!(m&last))return 1;
    int n=0;
    while(m){m&=m-1;++n;}
    return n<k;
}
I survivors(U start,I len,I step,I mask,int k,const I *q,I nq,
            const I *sieve,I ns,U *out){
    if(len>BLOCK||nq>31||nq==0)return BLOCK+1;
    for(I i=0;i<len;++i)live[i]=1;
    I last=1U<<(nq-1);
    for(I j=0;j<ns;++j){
        I s=sieve[j],base=(I)(start%s),inc=step%s,inv=1;
        while(inv*inc%s!=1)++inv;
        for(I t=0;t<nq;++t)if((mask>>t)&1U){
            /* s exceeds the wheel cutoff but may divide q_i-q_j. */
            I killed=0;
            for(I h=0;h<nq;++h)if(q[h]%s==q[t]%s)killed|=1U<<h;
            if(!allowed_fail(mask&~killed,last,k))continue;
            I at=((q[t]%s+s-base)%s)*inv%s;
            for(I i=at;i<len;i+=s)live[i]=0;
        }
    }
    I n=0;
    for(I i=0;i<len;++i)if(live[i])out[n++]=start+(U)i*step;
    return n;
}
