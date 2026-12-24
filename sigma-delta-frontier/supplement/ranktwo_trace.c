/* Accumulate first-order state and quantized bit recursively, without Bessels. */
#include <math.h>
#include <stdint.h>
long double ranktwo_trace(int64_t n, long double R, long double mu, long double A, double *state){
  long double v=0.31719L, certified=1.0L, tau=2*acosl(-1.L);
  for(int64_t j=0;j<n;++j){long double x=mu+A*cosl(tau*j/R+0.571L), y=v+x;
    long double d=fabsl(y-1); if(d<certified) certified=d;
    int bit=y>=1; v=y-bit; state[j]=(double)(2*v-1);}
  return certified;
}
