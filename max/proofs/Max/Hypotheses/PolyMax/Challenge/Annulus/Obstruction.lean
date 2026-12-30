import Max.Hypotheses.PolyMax.Challenge.Annulus.Grid

/-! # A necessary height or strength imbalance for exponential growth -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

namespace Grid

variable {n : ℕ}

open scoped Classical in
/-- Labels smaller than some other strength by a factor greater than H. -/
def weak (q : Fin n → ℝ) (H : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∃ i, H * |q j| < |q i|

private theorem sub {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ} {H : ℝ}
    (hn : 4 ≤ n) (gp : GeneralPosition (latticeSite ∘ b)) (size : (n:ℝ) ≤ H)
    (coords : ∀ i j, |(b i j : ℝ)| ≤ H) (active : ∀ j, q j ≠ 0) :
    Annulus.bad (latticeSite ∘ b) q (H^50) ⊆ weak q H := by
  classical
  have hH : 2 ≤ H := (by exact_mod_cast (show 2 ≤ n by omega) : (2:ℝ) ≤ n).trans size
  have le : H ≤ H^50 := le_self_pow₀ (by linarith) (by decide)
  intro j hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  by_contra! ok
  exact (Finset.mem_filter.mp hj).2 ⟨(margin hn gp hH coords).marked j,active j,
    fun i => (ok i).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))⟩

private theorem large_scale {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ Real.exp (δ*(n:ℝ)^((1:ℝ)/3)) := by
  have le := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).bound pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually le,eventually_gt_atTop 0]
    with n h hn
  rw [← Real.log_le_iff_le_exp (by positivity)]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h
  exact (le_abs_self _).trans h

/-- With real strengths, a small general-position grid forces a linear
number of extremely weak labels at any positive exponential rate. -/
theorem obstruction {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      let H := Real.exp (δ * (n:ℝ)^((1:ℝ)/3))
      ∀ (b : Fin n → Fin 3 → ℤ) (q : Fin n → ℝ),
        Function.Injective b → (∀ j, q j ≠ 0) → GeneralPosition (latticeSite ∘ b) →
        (⌊Real.exp (ε*n)⌋₊ : ℕ∞) < (isolatedLocus (latticeSite ∘ b) q).encard →
        (∃ i j, H < |(b i j : ℝ)|) ∨ δ*n < ((weak q H).card : ℝ) := by
  obtain ⟨η,pos,test⟩ := Annulus.many_bad hε
  let δ := η/50
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [large_scale hd,eventually_ge_atTop 4] with n hn four
  intro H b q inj active gp many
  by_cases coords : ∀ i j, |(b i j : ℝ)| ≤ H
  · right
    have big : 2 ≤ H := (by exact_mod_cast (show 2 ≤ n by omega) : (2:ℝ) ≤ n).trans hn
    have le : H ≤ H^50 := le_self_pow₀ (by linarith) (by decide)
    have scale : Real.log (H^50) ≤ η * (n:ℝ)^((1:ℝ)/3) := by
      unfold H δ
      rw [Real.log_pow,Real.log_exp]
      push_cast
      exact le_of_eq (by ring)
    have bad := test (by omega : 0 < n) (latticeSite_injective.comp inj) (big.trans le)
      (hn.trans le) (fun i => (Annulus.Integer.site_norm big coords i).trans
        (pow_le_pow_right₀ (by linarith) (by decide))) scale many
    exact ((mul_le_mul_of_nonneg_right (show δ ≤ η by unfold δ; linarith) (Nat.cast_nonneg n)).trans_lt
      bad).trans_le (Nat.cast_le.mpr (Finset.card_le_card (sub four gp hn coords active)))
  left
  push Not at coords
  exact coords

end Grid

end
end Max.Hypotheses.PolyMax.Challenge
