import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbSeed
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbBall
import Max.Hypotheses.PolyMax.Offplane.Side.Unit

/-! # One configuration with two moving positive poles

The first two labels are new. The original labels and charges are unchanged
under the double successor embedding. Both perturbed neighbourhoods refer
to exactly the same potential, regardless of which pole is listed first.
The field at the first displaced centre divided by t tends to zero. This
includes the contribution of the second moving pole.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbSources

open Electrostatics Challenge Offplane.Side PerturbSeed PerturbBall Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x y z : Space} {b t : ℝ}
  (A : Seed p q v x) (B : Seed p q v y)

/-- Displaced centre with first-order field cancellation. -/
def centre (t : ℝ) := x + t • A.d

/-- Proposed position of the correcting pole. -/
def pole (t : ℝ) := centre A t + t • A.u

/-- The two new positions followed by all the original ones. -/
def sites (t : ℝ) : Fin (n + 2) → Space := Fin.cons (pole A t) (Fin.cons (pole B t) p)

/-- The two strengths vanish cubically. -/
def strengths (t : ℝ) : Fin (n + 2) → ℝ := Fin.cons (A.c * t ^ 3) (Fin.cons (B.c * t ^ 3) q)

theorem centre_level (hx : ⟪v, x⟫ = b) (t : ℝ) : ⟪v, centre A t⟫ = b := by
  simp [centre, inner_add_right, real_inner_smul_right, A.flat, hx]

theorem pole_level (hx : ⟪v, x⟫ = b) (t : ℝ) : ⟪v, pole A t⟫ = b := by
  simp [pole, centre_level A hx, inner_add_right, real_inner_smul_right, A.tangent]

theorem sites_level (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (t : ℝ) (j) : ⟪v, sites A B t j⟫ = b := by
  refine Fin.cases (pole_level A hx t) (fun i => ?_) j
  exact Fin.cases (pole_level B hy t) (fun k => level k) i

theorem off_iff : (∀ j, z ≠ sites A B t j) ↔
    z ≠ pole A t ∧ z ≠ pole B t ∧ ∀ j, z ≠ p j := by
  simp [sites, Fin.forall_fin_succ]

theorem field_eq (t : ℝ) (z : Space) :
    field (sites A B t) (strengths A B t) z =
      (A.c * t ^ 3 / dist z (pole A t) ^ 3) • (z - pole A t) +
      ((B.c * t ^ 3 / dist z (pole B t) ^ 3) • (z - pole B t) + field p q z) := by
  simp only [field, weight, sites, strengths, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem swap (t : ℝ) (h : Peak (sites B A t) (strengths B A t) v b z) :
    Peak (sites A B t) (strengths A B t) v b z := by
  obtain ⟨eq, plane, mx, down⟩ := h
  have same : potential (strengths B A t) (sites B A t) =
      potential (strengths A B t) (sites A B t) := by
    ext w
    rw [potential_eq_sum, potential_eq_sum]
    simp only [sites, strengths, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact add_left_comm ..
  rw [same] at mx down
  refine ⟨mem_iff.mpr ⟨?_, ?_⟩, plane, mx, down⟩
  · obtain ⟨hy, hx, hp⟩ := (off_iff B A).mp (mem_iff.mp eq).1
    exact (off_iff A B).mpr ⟨hx, hy, hp⟩
  · have he := (mem_iff.mp eq).2
    rw [field_eq] at he ⊢
    exact (add_left_comm ..).trans he

theorem centre_zero : centre A 0 = x := by simp [centre]

theorem pole_zero : pole A 0 = x := by simp [pole, centre_zero]

theorem centre_tendsto : Tendsto (centre A) (𝓝 0) (𝓝 x) := by
  simpa only [centre_zero] using
    ((show Continuous (centre A) by unfold centre; fun_prop).tendsto 0)

theorem pole_tendsto : Tendsto (pole A) (𝓝 0) (𝓝 x) := by
  simpa only [pole_zero] using
    ((show Continuous (pole A) by unfold pole centre; fun_prop).tendsto 0)

private theorem first_field (ht : 0 < t) :
    (A.c * t ^ 3 / dist (centre A t) (pole A t) ^ 3) • (centre A t - pole A t) =
      -(t • (A.c • A.u)) := by
  rw [pole, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, A.unit, mul_one, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne'),
    smul_neg, smul_comm]

/-- Field per unit displacement. The second pole contributes a term of order t². -/
def residual (t : ℝ) : Space :=
  t⁻¹ • field p q (centre A t) - A.c • A.u +
    (B.c * t ^ 2 / dist (centre A t) (pole B t) ^ 3) • (centre A t - pole B t)

theorem scaled_field (ht : 0 < t) :
    t⁻¹ • field (sites A B t) (strengths A B t) (centre A t) = residual A B t := by
  rw [field_eq, first_field A ht, smul_add, smul_neg, inv_smul_smul₀ ht.ne', smul_add,
    smul_smul]
  have h : t⁻¹ * (B.c * t ^ 3 / dist (centre A t) (pole B t) ^ 3) =
      B.c * t ^ 2 / dist (centre A t) (pole B t) ^ 3 := by
    rw [← mul_div_assoc]
    congr 1
    field_simp
  rw [h, residual]
  abel

theorem residual_tendsto (ne : x ≠ y) :
    Tendsto (residual A B) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (field p q ∘ centre A) (A.c • A.u) 0 := by
    have c : HasDerivAt (centre A) A.d 0 := Local.along ..
    rw [← A.cancel]
    have h := (analyticAt_field (mem_iff.mp A.eq).1 q).differentiableAt.hasFDerivAt
    have h' : HasFDerivAt (field p q) (fderiv ℝ (field p q) x) (centre A 0) := by
      rwa [centre_zero]
    exact h'.comp_hasDerivAt 0 c
  have main : Tendsto (fun t : ℝ => t⁻¹ • field p q (centre A t)) (𝓝[>] 0)
      (𝓝 (A.c • A.u)) := by
    have sub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ ht => ne_of_gt ht
    have h := hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 sub)
    simpa only [Function.comp_apply, zero_add, centre_zero, (mem_iff.mp A.eq).2, sub_zero] using h
  have cross : Tendsto (fun t : ℝ =>
      (B.c * t ^ 2 / dist (centre A t) (pole B t) ^ 3) • (centre A t - pole B t))
      (𝓝 0) (𝓝 0) := by
    have c := centre_tendsto A
    have d := pole_tendsto B
    have g := ((tendsto_const_nhds (x := B.c)).mul
      ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).pow 2)).div ((c.dist d).pow 3)
        (pow_ne_zero _ (dist_ne_zero.mpr ne))
    simpa using g.smul (c.sub d)
  have h := (main.sub (tendsto_const_nhds (x := A.c • A.u))).add
    (cross.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  simpa only [sub_self, add_zero] using! h

theorem centre_bound (ne : x ≠ y) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖field (sites A B t) (strengths A B t) (centre A t)‖ < δ * (t * ε) := by
  filter_upwards [self_mem_nhdsWithin, (residual_tendsto A B ne).eventually
    (Metric.ball_mem_nhds _ (mul_pos hd he))] with t ht h
  have tp : 0 < t := ht
  rw [dist_zero_right, ← scaled_field A B tp, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h
  field_simp at h
  linarith only [h]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbSources
