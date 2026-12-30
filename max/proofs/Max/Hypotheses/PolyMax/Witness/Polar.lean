import Max.Hypotheses.PolyMax.Witness.System

/-! # Polarizing the derivative of the lifted equations

The three position slots are separately affine. On the diagonal we
recover the derivative applied to the last argument.
-/

namespace Max.Hypotheses.PolyMax.Witness

open Lift

set_option autoImplicit false

variable {ι R : Type*} [Fintype ι] [CommRing R]

def polar (p : ι → Fin 3 → R) (q : ι → R) (a b c d : Coord ι → R) : Coord ι → R :=
  Sum.elim (fun j => ∑ i, q i * (3 * d (.inr i) * a (.inr i) * b (.inr i) *
    (c (.inl j) - p i j) + a (.inr i) * b (.inr i) * c (.inr i) * d (.inl j)))
    (fun i => ∑ j, (2 * d (.inr i) * a (.inr i) * (b (.inl j) - p i j) * (c (.inl j) - p i j) +
      2 * a (.inr i) * b (.inr i) * (c (.inl j) - p i j) * d (.inl j)))

def mix {E : Type*} [Add E] [SMul R E] (t : R) (x y : E) : E :=
  t • x + (1 - t) • y

variable (p : ι → Fin 3 → R) (q : ι → R) (a b c d y : Coord ι → R) (t : R)

theorem polar_first :
    polar p q (mix t a y) b c d = mix t (polar p q a b c d) (polar p q y b c d) := by
  funext i
  cases i <;> simp only [polar, mix, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

theorem polar_second :
    polar p q a (mix t b y) c d = mix t (polar p q a b c d) (polar p q a y c d) := by
  funext i
  cases i <;> simp only [polar, mix, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

theorem polar_third :
    polar p q a b (mix t c y) d = mix t (polar p q a b c d) (polar p q a b y d) := by
  funext i
  cases i <;> simp only [polar, mix, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

end Max.Hypotheses.PolyMax.Witness
