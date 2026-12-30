import Max.Hypotheses.PolyMax.Annulus.WeakCore.Sum

/-! # Linear growth at fixed core size -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics Sheet Finset
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {o : Fin n} {M : ℝ} {T : Finset (Fin n)}
  {q : Fin n → ℝ}

/-- Outside the core, follow the anchor sign. This picks one family of
relative signs on the tail. The original strengths may already be signed. -/
def patch (ho : o ∈ T) (s : T → Bool) : Signs n :=
  fun i => if h : i ∈ T then s ⟨i,h⟩ else s ⟨o,ho⟩

/-- The entire family of 2^m signings shares one budget, including any
repeated charge vectors caused by zero entries. -/
theorem aggregate (scale : Scale p o M) (gap : Gap q o T (2*M)) :
    (∑ s : T → Bool, (isolatedLocus p (charges q (patch gap.anchor s))).ncard) ≤
      budget n T.card := by
  apply sum_bound scale gap
  · intro f g e
    funext i
    simpa only [patch,dif_pos i.property] using congrFun e i.val
  · intro s i hi
    simp [patch,hi,gap.anchor]

/-- A signing and its negative have identical equilibria. -/
theorem twice (scale : Scale p o M) (gap : Gap q o T (2*M)) :
    2 * (isolatedLocus p q).ncard ≤ budget n T.card := by
  let s := fun b : Bool => fun _ : Fin n => b
  have inj : Function.Injective s := fun _ _ e => congrFun e o
  have single := sum_bound scale gap inj (fun _ _ _ => rfl)
  have keep : charges q (s true) = q := by ext; simp [charges,polarity,s]
  have rev : charges q (s false) = -q := by ext; simp [charges,polarity,s]
  rwa [Fintype.sum_bool,keep,rev,reverse_eq,← two_mul] at single

/-- The power gap is exponential in the core size only. The geometric
scale is doubled to accommodate perturbations of the anchor. -/
theorem bound (scale : Scale p o M) (gap : Gap q o T (2*M)) :
    (isolatedLocus p q).encard ≤ (budget n T.card / 2 : ℕ) := by
  apply Set.encard_le_coe_iff_finite_ncard_le.mpr
  refine ⟨(isolated_equilibria_finite p q).1,?_⟩
  have le := twice scale gap
  omega

theorem linear (scale : Scale p o M) (gap : Gap q o T (2*M)) :
    2 * (isolatedLocus p q).ncard ≤ n * ComplexDegree.degree (T.card+14) := by
  apply (twice scale gap).trans
  unfold budget order
  have pos := card_pos.mpr (show T.Nonempty from ⟨o,gap.anchor⟩)
  have size : T.card ≤ n := T.card_le_univ.trans (by simp)
  exact Nat.mul_le_mul_right _ (by omega : n - T.card + 1 ≤ n)

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
