/* Streaming integer decoder. Compile under GNU C11 with signed __int128.
   rom must point to the exact 11308-byte image certified by NineCheck.py.
   No assumption of host endianness, alignment, or signed right shifts.
*/
#include <stdint.h>

typedef __int128 wide;
enum { NINE_ROM = 11308, NINE_HEALTHY = -1, NINE_INVALID = -2 };

static unsigned u16(const uint8_t *p) {
    return p[0] + 256u*p[1];
}
static int coeff(const uint8_t *rom, unsigned row, unsigned j) {
    int v = (int)u16(rom+4+16*row+2*j);
    return v<32768 ? v : v-65536;
}
static int trans(unsigned j) {
    return ((0xabu >> j)&1u) ? -1 : 1;
}
static int rotate(unsigned j) {
    return ((0x66u >> j)&1u) ? -1 : 1;
}

/* Zero sums before each scan. Call once per boundary site 32*y+x with
   integer nV including all offsets and noise. -2 means not on boundary. */
int nine_sample(const uint8_t rom[NINE_ROM], int64_t sums[9],
                unsigned site, int32_t nv) {
    unsigned x = site%32, y = site/32;
    unsigned side = y!=0 && y!=31;
    if (y>31 || (side && x!=0 && x!=31)) return NINE_INVALID;
    int d = (x==31)-(x==0)+(y==31)-(y==0);
    sums[0] += (int64_t)d*nv;
    unsigned row = side ? y : x;
    unsigned top = (side ? x : y)!=0;
    if (top) row = 31-row;
    for (unsigned j=0; j<8; ++j) {
        int a = coeff(rom,row,j);
        if (side) a *= trans(j);
        if (top) a *= -rotate(j);
        sums[j+1] += (int64_t)a*nv;
    }
    return 0;
}
static wide eval(const uint8_t *rom, unsigned row, const wide z[8], int rot) {
    wide total = 0;
    for (unsigned j=0; j<8; ++j)
        total += coeff(rom,row,j)*(rot ? rotate(j) : 1)*z[j];
    return total;
}

/* Inputs must be two nine_sample accumulators from complete scans.
   Returns -1 for healthy, else bond index 0..1983.
   Basic format guards are not physical validity checks. */
int nine_locate(const uint8_t rom[NINE_ROM],
                const int64_t pre[9], const int64_t post[9]) {
    wide z[8], r = pre[0], t = post[0];
    if (u16(rom)!=457 || u16(rom+2)!=866 || r<=0) return NINE_INVALID;
    for (unsigned j=0; j<8; ++j)
        z[j] = r*post[j+1]-t*pre[j+1];
    if ((z[0]<0 ? -z[0] : z[0]) <= r*5000*32*7000) return NINE_HEALTHY;
    int vertical = z[0]<0;
    if (vertical)
        for (unsigned j=0; j<8; ++j) z[j] *= trans(j);
    int fold = eval(rom,32,z,0)<0;
    unsigned i = 992;
    for (unsigned depth=0; i>=992; ++depth) {
        if (depth>=13 || i>=992+866) return NINE_INVALID;
        const uint8_t *p = rom+4+16*(33+457)+4*(i-992);
        uint32_t code = u16(p) + ((uint32_t)u16(p+2)<<16);
        unsigned k = code & 1023u;
        if (k%512>=457) return NINE_INVALID;
        int neg = eval(rom,33+k%512,z,fold^(k>=512))<0;
        i = (code>>(neg ? 10 : 21)) & 2047u;
    }
    if (fold) i = 991-i;
    if (vertical) i = 992+32*(i%31)+i/31;
    return (int)i;
}

