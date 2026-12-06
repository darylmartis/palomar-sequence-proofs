/* Exact prime and semiprime ranks, and a segmented factor-count sieve.
   All public inputs in this certificate are at most 10^12. */
typedef unsigned long long U;
typedef unsigned int I;
enum {LIMIT=5000000, NP=350000, WIDTH=65536, ROWS=96, CACHE=1<<19, BLOCK=500000};
static I pi_small[LIMIT+1], primes[NP], np;
static unsigned short phi_small[ROWS][WIDTH];
static U keys[CACHE], values[CACHE], remainders[BLOCK];
static unsigned char omega[BLOCK];

void init(void){
    for(I i=2;i<=LIMIT;++i){
        if(!pi_small[i]){
            primes[np++]=i;
            if(i<=LIMIT/i)for(I j=i*i;j<=LIMIT;j+=i)pi_small[j]=1;
        }
    }
    I j=0;
    for(I i=0;i<=LIMIT;++i){
        if(j<np && primes[j]==i)++j;
        pi_small[i]=j;
    }
    for(I i=0;i<WIDTH;++i)phi_small[0][i]=(unsigned short)i;
    for(I s=1;s<ROWS;++s)for(I i=0;i<WIDTH;++i)
        phi_small[s][i]=phi_small[s-1][i]-phi_small[s-1][i/primes[s-1]];
}
static I root(U x,int power){
    I lo=0,hi=power==2?1000001:10001;
    while(hi-lo>1){
        I mid=(lo+hi)/2;
        U v=(U)mid*mid;
        if(power==3)v*=mid;
        if(v<=x)lo=mid;else hi=mid;
    }
    return lo;
}
static U phi(U x,I s){
    if(!s)return x;
    if(x<WIDTH && s<ROWS)return phi_small[s][x];
    I p=primes[s-1];
    if(x<=p)return x?1:0;
    if(x<=LIMIT && (U)p*p>=x)return pi_small[x]-s+1;
    return phi(x,s-1)-phi(x/p,s-1);
}
U prime_count(U x){
    if(x<=LIMIT)return pi_small[x];
    I slot=(I)((x*11400714819323198485ULL)>>(64-19));
    if(keys[slot]==x)return values[slot];
    I r=root(x,2),a=pi_small[root(r,2)],b=pi_small[r],c=pi_small[root(x,3)];
    U sum=phi(x,a)+(U)(b+a-2)*(b-a+1)/2;
    for(I i=a;i<b;++i){
        U w=x/primes[i];
        sum-=prime_count(w);
        if(i<c){
            I limit=pi_small[root(w,2)];
            for(I j=i;j<limit;++j)sum-=prime_count(w/primes[j])-j;
        }
    }
    keys[slot]=x;values[slot]=sum;
    return sum;
}
U semi_count(U x){
    I r=pi_small[root(x,2)];
    U total=0;
    for(I j=0;j<r;++j)total+=prime_count(x/primes[j])-j;
    return total;
}
/* Separate direct factorization for the intervals around possible crossings. */
I scan(U lo,U hi,U *rank,U *hits,I cap){
    I len=(I)(hi-lo+1);
    if(!lo||len>BLOCK)return cap+1;
    for(I i=0;i<len;++i){remainders[i]=lo+i;omega[i]=0;}
    for(I j=0;j<np && (U)primes[j]*primes[j]<=hi;++j){
        I p=primes[j],first=(I)((p-lo%p)%p);
        for(I i=first;i<len;i+=p){
            do {remainders[i]/=p;++omega[i];} while(remainders[i]%p==0);
        }
    }
    I count=0;
    for(I i=0;i<len;++i)if(omega[i]+(remainders[i]>1)==2){
        ++*rank;
        if((lo+i)%*rank==0){if(count==cap)return cap+1;hits[count++]=lo+i;}
    }
    return count;
}
