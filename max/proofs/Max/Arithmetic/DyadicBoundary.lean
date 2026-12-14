import Max.Arithmetic.DyadicFrontier

/-!. The six residual rows of the quadratic graph at slope 81. -/

namespace Max.Arithmetic.DyadicBoundary

set_option autoImplicit false

/-- Subtract the linear rows of order below n in the quadratic sector.
The four columns in each sector are successive binomial coefficients,
starting at orders n, n - 2, n - 4 respectively. The last four rows
retain the factor 2 from the second difference in the perturbation. -/
def matrix (n : ℤ) : Matrix (Fin 6) (Fin 12) ℤ :=
  !![40*n*(n-1), 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0;
     n*(80*n-79), 40*n*(n+1), 0, 0, 0, 256, 0, 0, 0, 0, 0, 0;
     -1600*n*(n-3)*(n-2)*(n-1), 0, 0, 0, 0, 0, 0, 0, 131072, 0, 0, 0;
     -80*n*(n-2)*(n-1)*(80*n-159), -1600*n*(n-2)*(n-1)*(n+1),
       0, 0, 0, 0, 0, 0, 0, 131072, 0, 0;
     -n*(n-1)*(6400*n^2-25440*n+32321), 6400*n*(n-1)*(n+1),
       1600*n*(n-1)*(n+1)*(n+2), 0, 0, 0, 20480*n*(n-1), 0, 0, 0, 131072, 0;
     5*n*(16*n-67)*(80*n-79), n*(n+1)*(6400*n^2+160*n-13439),
       80*n*(n+1)*(n+2)*(80*n+1), 1600*n*(n+1)*(n+2)*(n+3),
       0, 0, 512*n*(80*n-79), 20480*n*(n+1), 0, 0, 0, 131072]

end Max.Arithmetic.DyadicBoundary
