/* fibstat: fiber-size statistics of the Alpoge-Fable map F over F_p.
   F = (sP, y+3xP, x(2-3u-x^2 z)),  u = xy, s = 1+u, P = s^2 z + y^2(4+3u).
   Hand results: deg F = 3, monodromy S3, resolvent cubic
     L x^3 + (4-3bg) x - 2g,  L = a m^2 + b m A2 + 3 A2^2, m = 3bg-4, A2 = b(1-bg)+3ag.
   Chebotarev prediction for fiber sizes over uniform F_p targets:
   {0,1,3} with densities {1/3, 1/2, 1/6}; size 2 only from special loci, O(1/p). */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv){
  long long p = argc > 1 ? atoll(argv[1]) : 101;
  long long p3 = p*p*p;
  unsigned short *cnt = (unsigned short*)calloc((size_t)p3, sizeof(unsigned short));
  if(!cnt){ puts("alloc fail"); return 1; }
  for(long long x = 0; x < p; x++){
    long long x3 = x*x % p * x % p;
    long long tx = 3*x % p;
    for(long long y = 0; y < p; y++){
      long long u  = x*y % p;
      long long s  = (1+u) % p;
      long long s2 = s*s % p;
      long long w  = y*y % p * ((4+3*u) % p) % p;   /* y^2 (4+3u) */
      long long e  = ((2-3*u) % p + p) % p * x % p; /* x (2-3u)   */
      for(long long z = 0; z < p; z++){
        long long P  = (s2*z + w) % p;
        long long f1 = s*P % p;
        long long f2 = (y + tx*P) % p;
        long long f3 = ((e - x3*z) % p + p) % p;
        cnt[(f1*p + f2)*p + f3]++;
      }
    }
  }
  static long long hist[65536];
  for(long long i = 0; i < p3; i++) hist[cnt[i]]++;
  printf("p=%lld  targets=%lld\n", p, p3);
  double avg = 0;
  for(int c = 0; c < 65536; c++) if(hist[c]){
    printf("  fiber size %d: %lld  (%.5f)\n", c, hist[c], (double)hist[c]/p3);
    avg += (double)c * hist[c];
  }
  printf("mean fiber size %.6f (exact: 1)\n", avg/p3);
  printf("S3/Chebotarev: size0 0.33333  size1 0.50000  size3 0.16667  (size2 ~ O(1/p))\n");
  return 0;
}
