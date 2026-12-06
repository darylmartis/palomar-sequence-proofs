/* Fixed-point enclosures of the primitive quadratic L(1) values.
   All arrays are caller-owned. No floating-point operations are used. */
typedef long long i64;

static int jacobi(int a, int n) {
    int sign = 1;
    a %= n;
    while (a) {
        while (!(a & 1)) {
            a >>= 1;
            if ((n & 7) == 3 || (n & 7) == 5) sign = -sign;
        }
        if ((a & 3) == 3 && (n & 3) == 3) sign = -sign;
        int tmp = a;
        a = n % a;
        n = tmp;
    }
    return n == 1 ? sign : 0;
}

/* Row m tabulates (D/m) using D = 5 mod 8. The odd part depends only on D mod m. */
void characters(int stride, signed char *table) {
    for (int m=1; m<stride; ++m) {
        int odd=m, sign=1;
        while (!(odd & 1)) { odd >>= 1; sign=-sign; }
        for (int r=0; r<m; ++r)
            table[(i64)m*stride+r] = (signed char)(sign*jacobi(r,odd));
    }
}

void bounds(int maxD, int scaleGrid, int stride, const signed char *table,
            const i64 *erfcLo, const i64 *erfcHi, const i64 *e1Lo, const i64 *e1Hi,
            i64 *outLo, i64 *outHi) {
    for (int s=2; s*s<=maxD; ++s) {
        int first=s*s + (5 - (s*s % 8) + 8) % 8;
        int last=(s+1)*(s+1)-1;
        if (last>maxD) last=maxD;
        if (first>last) continue;
        int start=(first-5)/8, end=(last-5)/8;
        for (int i=start; i<=end; ++i) {outLo[i]=-1;outHi[i]=1;}
        for (int m=1; m<=4*(s+1); ++m) {
            int l=(m*scaleGrid)/(s+1), r=(m*scaleGrid+s-1)/s;
            i64 low=erfcLo[r]/m + e1Lo[r]/(s+1);
            i64 high=(erfcHi[l]+m-1)/m + (e1Hi[l]+s-1)/s;
            const signed char *row=table+(i64)m*stride;
            int residue=first%m, inc=8%m;
            for (int i=start; i<=end; ++i) {
                int ch=row[residue];
                if (ch>0) {outLo[i]+=low; outHi[i]+=high;}
                if (ch<0) {outLo[i]-=high; outHi[i]-=low;}
                residue+=inc;
                if (residue>=m) residue-=m;
            }
        }
    }
}
