import Max.Hypotheses.PolyMax.Annulus.WeakCore.Scale
import Max.Hypotheses.PolyMax.ComplexRoots.Joint
import Max.Hypotheses.PolyMax.Annulus.Family

/-! # Controlling distance ratios on a small coefficient disc -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift Finset

variable {n D : ℕ} {p : Fin n → Space} {o : Fin n} {M R : ℝ}
  {a b c : Fin n → ℂ} {z : Point n} {h : Bounded (system p) D}

private theorem disc {u v m t : ℂ} (big : 1 < R)
    (start : ‖u-m‖ ≤ 1/(8*R)) (finish : ‖v-m‖ ≤ 1/(8*R))
    (ht : ‖t‖ < R) : ‖u + t * (v-u) - m‖ ≤ 1/2 := by
  have pr : 0 < R := zero_lt_one.trans big
  have gap : ‖v-u‖ ≤ 1/(8*R) + 1/(8*R) := by
    rw [← sub_add_sub_cancel v m u]
    exact (norm_add_le _ _).trans (add_le_add finish (by rwa [norm_sub_rev]))
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have price : 1/(8*R) ≤ (1:ℝ)/8 := by gcongr; linarith
  refine (add_le_add (start.trans price) (mul_le_mul ht.le gap (norm_nonneg _) pr.le)).trans ?_
  field_simp
  linarith

private theorem along (scale : Scale p o M) (big : 1 < R)
    (peak : ‖c o‖ = 1) (cap : ∀ i, ‖c i‖ ≤ 1)
    (start : ∀ i, ‖a i - c i‖ ≤ 1/(8*R)) (finish : ∀ i, ‖b i - c i‖ ≤ 1/(8*R))
    (t : ℂ) (ht : ‖t‖ < R) (w) (hw : Simple (system p (a + t • (b-a))) w) (i : Fin n) :
    ‖ratio o i w‖ ≤ M^100 := by
  let u := fun t : ℂ => a + t • (b-a)
  have close (j) : ‖u t j - c j‖ ≤ 1/2 := disc big (start j) (finish j) ht
  have low := norm_le_norm_sub_add (c o) (u t o)
  rw [peak,norm_sub_rev] at low
  apply scale.bound hw.root _ _ i
  · linarith only [low,close o]
  · intro j
    linarith only [norm_le_norm_sub_add (u t j) (c j),close j,cap j]

/-- One reference lift approximates all the chosen signed ratios together. -/
theorem joint {I : Type} [Fintype I] [Nonempty I] (label : I → Fin n)
    (scale : Scale p o M) (big : 1 < R)
    (peak : ‖c o‖ = 1) (cap : ∀ i, ‖c i‖ ≤ 1)
    (start : ∀ i, ‖a i - c i‖ ≤ 1/(8*R)) (finish : ∀ i, ‖b i - c i‖ ≤ 1/(8*R))
    (root : Simple (system p a) z) (ref : b ∈ h.good) {δ : ℝ}
    (pos : 0 < δ) (small : δ ≤ Fintype.card I * (2*M^100))
    (radius : 1/R < (δ/(Fintype.card I * (2*M^100)))^D) :
    ∃ w ∈ h.fiber b, ∀ i, ‖ratio o (label i) w - ratio o (label i) z‖ < δ := by
  let u := fun t : ℂ => a + t • (b-a)
  have zero : u 0 = a := by simp [u]
  have one : u 1 = b := by simp [u]
  have result := Bounded.near_values (h := h) (u := u) (f := fun i => ratio o (label i))
    (line p a (b-a)) big (by rwa [one]) (show Simple (system p (u 0)) z by rwa [zero])
    (fun i _ _ hw => analytic_ratio hw.root o (label i)) pos small radius
    (fun i t ht w hw => along scale big peak cap start finish t ht w hw (label i))
  rwa [one] at result

/-- Preserve the projected product, counting repeated values separately.
The starting fiber may have fewer simple solutions than the reference. -/
theorem projection (scale : Scale p o M) (big : 1 < R)
    (peak : ‖c o‖ = 1) (cap : ∀ i, ‖c i‖ ≤ 1)
    (start : ∀ i, ‖a i - c i‖ ≤ 1/(8*R)) (finish : ∀ i, ‖b i - c i‖ ≤ 1/(8*R))
    (root : Simple (system p a) z) (ref : b ∈ h.good) (i : Fin n) :
    (∏ w ∈ h.fiber b, abs (|(ratio o i z).re| - |(ratio o i w).re|)) ≤
      (2*M^100)^(h.fiber b).card * (1/R) := by
  let u := fun t : ℂ => a + t • (b-a)
  have zero : u 0 = a := by simp [u]
  have one : u 1 = b := by simp [u]
  have bound (t : ℂ) (ht : ‖t‖ < R) (w) (hw : Simple (system p (u t)) w) :
      ‖ratio o i w‖ ≤ M^100 := by
    exact along scale big peak cap start finish t ht w hw i
  let B : ℝ := 2*M^100
  have pb : 0 < B := mul_pos two_pos (pow_pos scale.pos _)
  let f := fun w => (ratio o i w - ratio o i z) / (B:ℂ)
  have value (w) : ‖f w‖ = ‖ratio o i w - ratio o i z‖ / B := by
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pb]
  have first : Simple (system p (u 0)) z := zero.symm ▸ root
  have fit (t : ℂ) (ht : ‖t‖ < R) (w) (hw : Simple (system p (u t)) w) : ‖f w‖ ≤ 1 := by
    rw [value,div_le_iff₀ pb,one_mul]
    unfold B
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bound t ht w hw)
      (bound 0 (by simpa using zero_lt_one.trans big) _ first))
  have le := Bounded.product_decay (u := u) (f := f) (h := h) (line p a (b-a)) big
    (by rwa [one]) first (fun t w hw =>
      ((analytic_ratio hw.root o i).sub analyticAt_const).div_const) fit (by simp [f])
  rw [one,norm_prod] at le
  calc
    _ ≤ ∏ w ∈ h.fiber b, B * ‖f w‖ := by
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro w _
      rw [value,mul_div_cancel₀ _ pb.ne',norm_sub_rev]
      apply (abs_abs_sub_abs_le_abs_sub ..).trans
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const]
      exact mul_le_mul_of_nonneg_left le (pow_nonneg pb.le _)

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
