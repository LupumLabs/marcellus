import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Generic

/-! # Simple events for a fixed charge vector

`FixedFolds.ae_simple` keeps every strength fixed and translates only
the path of positions. With six or more active sites, the generic
translated path has only simple events. No affine rank condition is
needed for this conclusion.

The obstruction to submersivity would put every site at a stationary
point of one of two scalar functions. At each such point the Hessian
is nonzero, symmetric and trace-free. Two coordinate rows therefore
have independent derivatives in the position variables. An unused
displacement still changes the force, and the normalized kernel vector
gives one more equation. At least fourteen derivatives are independent in
the joint space including translations. Each fiber has thirteen
variables including time.
-/
