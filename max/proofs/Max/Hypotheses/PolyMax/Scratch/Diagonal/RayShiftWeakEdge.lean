import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakRadius

/-! # The physical field equation pays for the separated pair

At every equilibrium the displaced edge is bought by the residual
field and the change of denominator. No asymptotic description of
individual roots, including the one born at the split, enters the estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakEdge

open Electrostatics Challenge.Record RayShiftWeakBalance RayShiftWeakSpectators
open RayShiftWeakRadius RayMomentField
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {i j : Fin n} {δ : ℝ}

theorem displacement (ne : i ≠ j) (root : Equilibrium p q x) :
    |q j| / dist x (p i)^3 * dist (p j) (p i) ≤
      ‖field p (rest q i j) x‖ +
      |q j / dist x (p j)^3 - q j / dist x (p i)^3| * dist x (p j) := by
  have r := RaySignedPlan.forces p (rest q i j) (edge q i j) x
  rw [add_eq q ne,root.2,zero_sub] at r
  simp only [edge,Fin.sum_univ_one,Conditioned.WeakSite.source,← dist_eq_norm] at r
  have eq : (q j / dist x (p i)^3) • (p j - p i) =
      field p (rest q i j) x +
      (q j / dist x (p j)^3 - q j / dist x (p i)^3) • (x-p j) := by
    rw [neg_eq_iff_eq_neg.mp r,sub_smul,
      show p j - p i = (x-p i)-(x-p j) by abel,smul_sub]
    abel
  have le := congrArg norm eq
  have bound := le.trans_le (norm_add_le ..)
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity :
    0 ≤ dist x (p i)^3),← dist_eq_norm,norm_smul,Real.norm_eq_abs,← dist_eq_norm] at bound
  exact bound

theorem bound (hp : 0 < δ) (hd : δ ≤ 1/2) (pair : Pair δ p q x i j)
    (tiny : RayShiftWeakBalance.Small δ q i j) (root : Equilibrium p q x)
    (near : dist x (p i) ≤ dist x (p j)) :
    edges p (edge q i j) x 3 ≤ (n+4:ℝ) * δ * load p q x i := by
  have ne : i ≠ j := by
    rintro rfl
    exact pair.opposite.not_ge (mul_self_nonneg _)
  have le := displacement ne root
  have val := rest_force hp pair tiny root.1
  have pay := mul_le_mul (difference pair tiny root.1 near) (twice hd pair tiny root.1)
    dist_nonneg (by unfold load; positivity)
  have rp := dist_pos.mpr (root.1 i)
  simp only [edges,edge,Fin.sum_univ_one,RaySignedPair.radius,min_eq_right near]
  rw [show |q j| * dist (p j) (p i) / dist x (p i) ^ (3+1) =
    |q j| / dist x (p i)^3 * dist (p j) (p i) / dist x (p i) by field_simp,
    div_le_iff₀ rp]
  exact (le.trans (add_le_add val pay)).trans_eq (by ring)

theorem relative (hp : 0 < δ) (hd : δ ≤ 1/2) (pair : Pair δ p q x i j)
    (tiny : RayShiftWeakBalance.Small δ q i j) (root : Equilibrium p q x)
    (near : dist x (p i) ≤ dist x (p j)) :
    Conditioned.slope p (rest q i j) x + edges p (edge q i j) x 3 ≤
      (2*n+4:ℝ) * δ * Conditioned.slope p q x := by
  apply (add_le_add (rest_slope hp pair tiny) (bound hp hd pair tiny root near)).trans
  exact (show _ = (2*n+4:ℝ)*δ * load p q x i by ring).trans_le
    (mul_le_mul_of_nonneg_left (total ..) (by positivity))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakEdge
