import Max.Hypotheses.PolyMax.Lift.Coordinates

/-! # The square polynomial system with one inverse distance per site -/

namespace Max.Hypotheses.PolyMax.Witness

open Lift

set_option autoImplicit false

/-- The physical branch has positive auxiliary coordinates. The same
degree-four equations work over exact rational and real arithmetic. -/
def system {ι R : Type*} [Fintype ι] [CommRing R] (p : ι → Fin 3 → R) (q : ι → R)
    (z : Coord ι → R) : Coord ι → R :=
  Sum.elim (fun j => ∑ i, q i * (z (.inr i)) ^ 3 * (z (.inl j) - p i j))
    (fun i => (z (.inr i)) ^ 2 * (∑ j, (z (.inl j) - p i j) ^ 2) - 1)

end Max.Hypotheses.PolyMax.Witness
