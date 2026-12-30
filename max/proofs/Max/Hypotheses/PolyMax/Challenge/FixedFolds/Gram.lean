import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram.Frame
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram.Asymmetric

/-! # Gram data at a pair of critical points

After normalizing one direction, five scalar products specify the shape.
Three coordinates locate the origin and three pin down the frame. The
last frame coordinate follows the second direction if the axis is parallel
to the first.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram

open Set

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace

private def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem axis_known (K : IntermediateField ℚ ℝ) (i : Fin 3) :
    Known K (axis i) := by
  intro j
  by_cases h : j = i <;> simp [axis,h]

private theorem one_axis (v : Space) (one : ‖v‖ ^ 2 = 1) :
    ∃ i, areaSq v (axis i) ≠ 0 := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  simp [areaSq,one,axis,EuclideanSpace.inner_single_right] at h0 h1
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at one
  nlinarith [sq_nonneg (v 2)]

private theorem unit_known (K : IntermediateField ℚ ℝ)
    (closed : ∀ a : ℝ, IsAlgebraic K a → a ∈ K) (v : Space) (one : ‖v‖ ^ 2 = 1)
    (h0 : v 0 ∈ K) (h1 : v 1 ∈ K) : Known K v := by
  have two : v 2 ^ 2 = 1 - v 0 ^ 2 - v 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at one
    linarith
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact root_mem closed (show v 2 ^ 2 ∈ K by
      rw [two]; exact K.sub_mem (K.sub_mem K.one_mem (K.pow_mem h0 2)) (K.pow_mem h1 2))

/-- The five Gram parameters are independent whenever the four sites
are algebraic over the two base points and two directions with the first normalized. -/
theorem independent {p : Fin 4 → Space} {s : Set (Fin 4 × Fin 3)} (hs : 11 ≤ s.ncard)
    (ind : AlgebraicIndependent ℚ (fun i : s => p i.val.1 i.val.2))
    (x e v w : Space) (hv : ‖v‖ ^ 2 = 1) (he : e ≠ 0)
    (alg : ∀ K : IntermediateField ℚ ℝ, (∀ i, x i ∈ K) → (∀ i, e i ∈ K) →
      (∀ i, v i ∈ K) → (∀ i, w i ∈ K) → ∀ i j, IsAlgebraic K (p i j)) :
    AlgebraicIndependent ℚ ![‖e‖^2 * ‖v‖^2,‖e‖^2 * ‖w‖^2,‖e‖^2 * ⟪v,w⟫,⟪e,v⟫,⟪e,w⟫] := by
  obtain ⟨i,hi⟩ := one_axis v hv
  let last := if areaSq v e = 0 then ⟪axis i,w⟫ else ⟪axis i,e⟫
  apply five hs ind _ ![x 0,x 1,x 2,v 0,v 1,last]
  intro K hg hb closed
  have hx : Known K x := by
    intro j
    fin_cases j
    · exact hb 0
    · exact hb 1
    · exact hb 2
  have kv := unit_known K closed v hv (hb 3) (hb 4)
  have kl : last ∈ K := hb 5
  have ee : ‖e‖^2 * ‖v‖^2 ∈ K := hg 0
  rw [hv,mul_one] at ee
  have cancel (z : ℝ) (h : ‖e‖^2 * z ∈ K) : z ∈ K := by
    have hz : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr he)
    exact (mul_div_cancel_left₀ z hz) ▸ K.div_mem h ee
  have ww : ‖w‖ ^ 2 ∈ K := cancel _ (hg 1)
  have vw : ⟪v,w⟫ ∈ K := cancel _ (hg 2)
  have ve : ⟪v,e⟫ ∈ K := by rw [real_inner_comm]; exact hg 3
  by_cases h : areaSq v e = 0
  · rw [show last = ⟪axis i,w⟫ from if_pos h] at kl
    have ke : Known K e := by
      have eq := kv.smul _ ve
      rwa [← parallel hv h] at eq
    exact alg K hx ke kv (reconstruct closed kv (axis_known K i) hi vw kl ww)
  rw [show last = ⟪axis i,e⟫ from if_neg h] at kl
  have ke := reconstruct closed kv (axis_known K i) hi ve kl ee
  exact alg K hx ke kv (reconstruct closed kv ke h vw (hg 4) ww)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram
