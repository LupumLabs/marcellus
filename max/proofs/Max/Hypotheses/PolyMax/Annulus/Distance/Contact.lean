import Max.Hypotheses.PolyMax.Annulus.Distance.Scale

/-! # Pairing with two null directions

Both polar forms are small on combinations of near-contact columns.
On the span of the graph lift and its conjugate they detect the two
coefficients separately. -/

namespace Max.Hypotheses.PolyMax.Annulus.Distance

open Filter Topology Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {M : ℝ}

variable {x : Fin 3 → ℂ} {R : ℝ} {c : Fin n → ℂ} {s : Finset (Fin n)}

/-- Pointwise size and transversality at a complex contact. -/
structure Contact (M : ℝ) (x : Fin 3 → ℂ) : Prop where
  size : ‖lift x‖ ≤ M ^ 10 * scale x
  polar : scale x ^ 2 ≤ M^17 * ‖gap x (lift (mirror x))‖

def combine (p : Fin n → Space) (s : Finset (Fin n)) (c : Fin n → ℂ) : Ambient :=
  ∑ i ∈ s, c i • lift (coords (p i))

theorem sum_estimate {E : Type*} [NormedAddCommGroup E]
    (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M) {u : Fin n → E} (hr : 0 ≤ R)
    (tiny : ∀ i ∈ s, M^90 * ‖u i‖ ≤ R) :
    M^89 * ‖∑ i ∈ s, u i‖ ≤ R := by
  have mp : 0 < M := by linarith
  have hc : (s.card : ℝ) ≤ M := by
    refine le_trans ?_ hn
    exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin n)
  apply le_of_mul_le_mul_left _ mp
  rw [← mul_assoc, ← pow_succ']
  calc
    _ ≤ M ^ 90 * (∑ i ∈ s, ‖u i‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ i ∈ s, M ^ 90 * ‖u i‖ := Finset.mul_sum ..
    _ ≤ ∑ _i ∈ s, R := sum_le_sum tiny
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr

theorem gaps_small (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M) (hr : 0 ≤ R)
    (tiny : ∀ i ∈ s, M^90 * (‖c i‖ * ‖square x (p i)‖) ≤ R * scale x) :
    M^89 * ‖gap x (combine p s c)‖ ≤ R * scale x ∧
    M^89 * ‖gap (mirror x) (combine p s c)‖ ≤ R * scale x := by
  have h := mul_nonneg hr (scale_pos x).le
  constructor
  · rw [combine, map_sum]
    apply sum_estimate hM hn h
    intro i hi
    rw [map_smul, smul_eq_mul, norm_mul, gap_site]
    exact tiny i hi
  rw [combine, map_sum]
  apply sum_estimate hM hn h
  intro i hi
  rw [map_smul, smul_eq_mul, norm_mul, gap_site_mirror, RCLike.norm_conj]
  exact tiny i hi

theorem Contact.coefficient (ctx : Contact M x) (hM : 2 ≤ M) {z : ℂ}
    (h : M^89 * (‖z‖ * ‖gap x (lift (mirror x))‖) ≤ 2 * (R * scale x)) :
    4 * M * (‖z‖ * ‖lift x‖) ≤ R := by
  have u := scale_pos x
  have mp : 0 < M := by linarith
  have hp : 8 * M^28 ≤ M^89 := by
    have h3 : (2:ℝ)^3 ≤ M^3 := by gcongr
    norm_num at h3
    exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans
      ((pow_add M 3 28).symm.le.trans (pow_le_pow_right₀ (by linarith) (by decide)))
  apply le_of_mul_le_mul_right _ (show 0 < 2 * scale x by positivity)
  calc
    _ ≤ 4 * M * (‖z‖ * (M^10 * scale x)) * (2 * scale x) := by
      have := ctx.size
      gcongr
    _ = (8 * M^11 * ‖z‖) * scale x ^ 2 := by ring
    _ ≤ (8 * M^11 * ‖z‖) * (M^17 * ‖gap x (lift (mirror x))‖) :=
      mul_le_mul_of_nonneg_left ctx.polar (by positivity)
    _ = 8 * M^28 * (‖z‖ * ‖gap x (lift (mirror x))‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hp (by positivity)).trans (h.trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Annulus.Distance
