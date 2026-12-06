/* Enumerate all translated ideal multigrades of a given diameter and
   constant. Call once for each eligible positive absolute constant.
   The caller is sequential; the working arrays are reused between calls. */
typedef long long integer;
typedef unsigned long long bits;
typedef void (*solution_callback)(int, const int *, const int *);
typedef struct { bits low, high; } mask;
static int count, width, factors[9], xs[9];
static integer constant, powers[100][10];
static mask compatible[100];
static solution_callback output;

static int popcount(bits x) {
    x -= (x >> 1) & 0x5555555555555555ULL;
    x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
    return (int)((((x+(x>>4)) & 0x0f0f0f0f0f0f0f0fULL)*0x0101010101010101ULL)>>56);
}

/* Divide Q(t)-Q(0) by (t-x) repeatedly, retaining all multiplicities. */
static void check_roots(mask active) {
    __int128 poly[10] = {1}, quotient[10];
    for (int i = 0; i < count; ++i) {
        for (int j = i+1; j >= 1; --j)
            poly[j] = poly[j-1] - factors[i]*poly[j];
        poly[0] *= -factors[i];
    }
    poly[0] = 0;
    int degree = count;
    for (int x = 0; x <= width && degree > 0; ++x) {
        if (!((x < 64 ? active.low : active.high) & (1ULL << (x%64)))) continue;
        while (degree > 0) {
            quotient[degree-1] = poly[degree];
            for (int j = degree-1; j > 0; --j)
                quotient[j-1] = x*quotient[j] + poly[j];
            if (x*quotient[0] + poly[0] != 0) break;
            xs[count-degree] = x;
            for (int j = 0; j < degree; ++j) poly[j] = quotient[j];
            --degree;
        }
    }
    if (degree == 0) output(count, xs, factors);
}

static void choose_factors(int pos, int least, integer residual, mask active) {
    int left = count-pos;
    if (left == 1) {
        if (residual < least || residual > width) return;
        int y = (int)residual;
        if (pos >= 2 && y == factors[pos-2]) return;
        factors[pos] = y;
        active.low &= compatible[y].low;
        active.high &= compatible[y].high;
        if (2*(popcount(active.low)+popcount(active.high)) >= count) check_roots(active);
        return;
    }
    for (int y = least; y <= width && powers[y][left] <= residual; ++y) {
        if (pos >= 2 && y == factors[pos-2]) continue;
        if (y*powers[width][left-1] < residual || residual % y != 0) continue;
        mask next = {active.low & compatible[y].low, active.high & compatible[y].high};
        if (2*(popcount(next.low)+popcount(next.high)) < count) continue;
        factors[pos] = y;
        choose_factors(pos+1, y, residual/y, next);
    }
}

int enumerate_constant(int s, int w, integer c, solution_callback report) {
    if (s < 2 || s > 8 || w < 1 || w > 96 || c <= 0) return -1;
    count=s; width=w; constant=c; output=report;
    for (int y=1; y<=w; ++y) {
        compatible[y].low=compatible[y].high=0;
        powers[y][0]=1;
        for (int k=1; k<=s; ++k) powers[y][k]=powers[y][k-1]*y;
        for (int x=0; x<=w; ++x) {
            int d=x-y;
            if (d && constant%d == 0) {
                if (x<64) compatible[y].low |= 1ULL<<x;
                else compatible[y].high |= 1ULL<<(x-64);
            }
        }
    }
    mask all = {~0ULL, ~0ULL};
    choose_factors(0,1,c,all);
    return 0;
}
