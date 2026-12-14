import Max.BackwardEuler.ImplicitEulerLossRelative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-! # Backward Euler as a mixture of two exact-flow maps

On at most two distinct positive eigenvalues, a single nonnegative time and a
single weight match both resolvent multipliers. The identity supplies the other
endpoint. The positive time lies below twice the backward Euler duration. All
three maps fix every zero eigendirection.
-/

namespace Max.LossRelative

open Set Matrix
open scoped Matrix NNReal

set_option autoImplicit false
noncomputable section

private theorem chord_parameters {a b ρ lower : ℝ} (hlower : lower ≤ a) (ha₁ : a < 1)
    (hρ : 0 < ρ) (hab : a ^ ρ ≤ b)
    (hclip : (1 - lower ^ ρ) / (1 - lower) < (1 - b) / (1 - a)) :
    ∃ s θ : ℝ, lower < s ∧ s ≤ a ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      a = (1 - θ) + θ * s ∧ b = (1 - θ) + θ * s ^ ρ := by
  let F : ℝ → ℝ := fun s => (1 - s ^ ρ) / (1 - s)
  have hF : ContinuousOn F (Icc lower a) := by
    refine ((continuous_const.sub (Real.continuous_rpow_const hρ.le)).continuousOn).div
      (continuous_const.sub continuous_id).continuousOn ?_
    intro x hx
    have hxa := hx.2
    change 1 - x ≠ 0
    linarith
  let target := (1 - b) / (1 - a)
  have haPos : 0 < 1 - a := by linarith
  have ht₁ : target ≤ F a :=
    (div_le_div_iff_of_pos_right haPos).2 (by linarith)
  obtain ⟨s, hs, hst⟩ := (intermediate_value_Icc hlower hF)
    (show target ∈ Icc (F lower) (F a) from ⟨hclip.le, ht₁⟩)
  have hs₀ : lower < s := by
    apply lt_of_le_of_ne hs.1
    rintro rfl
    exact hclip.ne hst
  have hsPos : 0 < 1 - s := by linarith [hs.2]
  have hsCross : (1 - s ^ ρ) * (1 - a) = (1 - b) * (1 - s) :=
    (div_eq_div_iff hsPos.ne' haPos.ne').mp hst
  refine ⟨s, (1 - a) / (1 - s), hs₀, hs.2, div_nonneg haPos.le hsPos.le, ?_, ?_, ?_⟩
  · exact (div_le_one hsPos).2 (by linarith [hs.2])
  · field_simp
    ring
  · field_simp
    linear_combination hsCross

private def rateComparison (x : ℝ) : ℝ := (1 + x) * (1 - Real.exp (-(2 * x))) / x

private theorem hasDerivAt_rateComparison {x : ℝ} (hx : 0 < x) :
    HasDerivAt rateComparison (((1 + 2 * x + 2 * x ^ 2) * Real.exp (-(2 * x)) - 1) / x ^ 2) x := by
  have hexp := (((hasDerivAt_id x).const_mul (2 : ℝ)).neg).exp
  have hnum := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).mul
    ((hasDerivAt_const x (1 : ℝ)).sub hexp)
  unfold rateComparison
  refine (hnum.div (hasDerivAt_id x) hx.ne').congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, id_eq]
  ring

/-- Comparing the two rates at horizon two puts the desired chord crossing
strictly inside that horizon. -/
private theorem rateComparison_strictAntiOn : StrictAntiOn rateComparison (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ hx => (hasDerivAt_rateComparison hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi, mem_Ioi] at hx
  rw [(hasDerivAt_rateComparison hx).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hx.ne')
  have hTaylor := Real.sum_le_exp_of_nonneg (x := 2 * x) (by positivity) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hTaylor
  have hlt : 1 + 2 * x + 2 * x ^ 2 < Real.exp (2 * x) := by
    nlinarith only [hTaylor, pow_pos hx 3]
  have hm := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-(2 * x)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  exact sub_neg.mpr hm

private theorem rateComparison_eq {x : ℝ} (hx : 0 < x) :
    rateComparison x = (1 - Real.exp (-(2 * x))) / (1 - (1 + x)⁻¹) := by
  have hx₁ : 0 < 1 + x := by positivity
  rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring, div_div_eq_mul_div]
  unfold rateComparison
  ring

private theorem resolvent_chord {u ρ : ℝ} (hu : 0 < u) (hρ : 1 < ρ) :
    ∃ s θ : ℝ, Real.exp (-(2 * u)) < s ∧ s ≤ (1 + u)⁻¹ ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      (1 + u)⁻¹ = (1 - θ) + θ * s ∧
      (1 + ρ * u)⁻¹ = (1 - θ) + θ * s ^ ρ := by
  let v := ρ * u
  have huv : u < v := by
    have hd := mul_pos (sub_pos.mpr hρ) hu
    dsimp [v]
    linarith only [hd]
  have hv := hu.trans huv
  have hu₁ : 0 < 1 + u := by positivity
  have hv₁ : 0 < 1 + v := by positivity
  have ha : (1 + u)⁻¹ < 1 := (inv_lt_one₀ hu₁).2 (by linarith)
  have hb : (1 + v)⁻¹ < 1 := (inv_lt_one₀ hv₁).2 (by linarith)
  have hlower : Real.exp (-(2 * u)) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hu₁]
    linarith only [Real.add_one_le_exp (2 * u), hu]
  refine chord_parameters (b := (1 + v)⁻¹) hlower ha (by linarith) ?_ ?_
  · rw [Real.inv_rpow hu₁.le]
    exact inv_anti₀ hv₁ (by simpa only [v, mul_comm] using
      (one_add_mul_self_le_rpow_one_add (s := u) (by linarith) hρ.le))
  · have hcomp := rateComparison_strictAntiOn hu hv huv
    rw [rateComparison_eq hv, rateComparison_eq hu,
      div_lt_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)] at hcomp
    have hbase : (Real.exp (-(2 * u))) ^ ρ = Real.exp (-(2 * v)) := by
      rw [← Real.exp_mul]
      congr 1
      dsimp [v]
      ring
    rw [hbase, div_lt_div_iff₀ (sub_pos.mpr (hlower.trans_lt ha)) (sub_pos.mpr ha)]
    simpa only [mul_comm (1 - Real.exp (-(2 * u)))] using hcomp

private theorem two_rate_durations {h μ₁ μ₂ : ℝ} (hh : 0 ≤ h) (hμ : 0 < μ₁)
    (horder : μ₁ ≤ μ₂) :
    ∃ t θ : ℝ, 0 ≤ t ∧ t ≤ 2 * h ∧ (0 < h → t < 2 * h) ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      (1 + h * μ₁)⁻¹ = (1 - θ) + θ * Real.exp (-(t * μ₁)) ∧
      (1 + h * μ₂)⁻¹ = (1 - θ) + θ * Real.exp (-(t * μ₂)) := by
  rcases eq_or_lt_of_le hh with rfl | hh
  · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  rcases eq_or_lt_of_le horder with rfl | hlt
  · let t := Real.log (1 + h * μ₁) / μ₁
    have hpos : 0 < 1 + h * μ₁ := by positivity
    have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by nlinarith only [mul_pos hh hμ])) hμ.le
    have ht₂ : t < 2 * h := by
      have ht₁ : t ≤ h := (div_le_iff₀ hμ).2 (by linarith only [Real.log_le_sub_one_of_pos hpos])
      exact ht₁.trans_lt (by linarith)
    have he : Real.exp (-(t * μ₁)) = (1 + h * μ₁)⁻¹ := by
      rw [show -(t * μ₁) = -Real.log (1 + h * μ₁) by dsimp [t]; field_simp,
        Real.exp_neg, Real.exp_log hpos]
    exact ⟨t, 1, ht, ht₂.le, fun _ => ht₂, zero_le_one, le_rfl, by simp [he], by simp [he]⟩
  · have hratio : 1 < μ₂ / μ₁ := (lt_div_iff₀ hμ).2 (by simpa only [one_mul] using hlt)
    have hu := mul_pos hh hμ
    obtain ⟨s, θ, hs_lower, hs, hθ₀, hθ₁, hm₁, hm₂⟩ := resolvent_chord hu hratio
    have hs₀ := (Real.exp_pos _).trans hs_lower
    have hs₁ : s ≤ 1 := hs.trans
      ((inv_lt_one₀ (show 0 < 1 + h * μ₁ by positivity)).2 (by linarith)).le
    let t := -(Real.log s) / μ₁
    have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hs₀.le hs₁)) hμ.le
    have ht₂ : t < 2 * h := by
      have hlog := Real.log_lt_log (Real.exp_pos _) hs_lower
      rw [Real.log_exp] at hlog
      exact (div_lt_iff₀ hμ).2 (by nlinarith only [hlog])
    have he₁ : Real.exp (-(t * μ₁)) = s := by
      rw [show -(t * μ₁) = Real.log s by dsimp [t]; field_simp, Real.exp_log hs₀]
    have he₂ : Real.exp (-(t * μ₂)) = s ^ (μ₂ / μ₁) := by
      rw [Real.rpow_def_of_pos hs₀]
      congr 1
      dsimp [t]
      ring
    have hmul : μ₂ / μ₁ * (h * μ₁) = h * μ₂ := by field_simp
    exact ⟨t, θ, ht, ht₂.le, fun _ => ht₂, hθ₀, hθ₁, by simpa only [he₁] using hm₁,
      by simpa only [he₂, hmul] using hm₂⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}

/-- If every positive eigenvalue equals one of two prescribed rates, a backward
Euler step is a mixture of the identity and a flow of duration at most `2*h`.
For positive `h`, the flow duration is strictly below `2*h`. The prescribed
rates may coincide and have arbitrary multiplicity. -/
theorem implicitEuler_eq_mix_exactFlow_of_two_rates_within_twice_step (hL : L.PosSemidef) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (cover : ∀ i, hL.isHermitian.eigenvalues i = 0 ∨
      hL.isHermitian.eigenvalues i = a ∨ hL.isHermitian.eigenvalues i = b) (h : ℝ≥0) :
    ∃ (t : ℝ≥0) (θ : ℝ), t ≤ 2 * h ∧ (0 < h → t < 2 * h) ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      implicitEuler L h = θ • exactFlow L t + (1 - θ) • 1 := by
  obtain ⟨t, θ, ht, ht₂, ht₂', hθ, hθ₁, matchA, matchB⟩ := two_rate_durations h.coe_nonneg ha hab
  let time : ℝ≥0 := ⟨t, ht⟩
  have hle : time ≤ 2 * h := by exact_mod_cast ht₂
  have hlt (hh : 0 < h) : time < 2 * h := by exact_mod_cast ht₂' (by exact_mod_cast hh)
  refine ⟨time, θ, hle, hlt, hθ, hθ₁, hL.isHermitian.eigenvectorBasis.toBasis.ext ?_⟩
  intro i
  have eig : L.toEuclideanLin (hL.isHermitian.eigenvectorBasis i) =
      hL.isHermitian.eigenvalues i • hL.isHermitian.eigenvectorBasis i :=
    WithLp.ofLp_injective 2 (hL.isHermitian.mulVec_eigenvectorBasis i)
  simp only [OrthonormalBasis.coe_toBasis, implicitEuler_apply_of_eigen hL h
    (hL.eigenvalues_nonneg i) eig, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    exactFlow_apply_of_eigen _ eig, smul_smul, ← add_smul]
  congr 1
  rw [add_comm (θ * _) (1 - θ)]
  rcases cover i with hi | hi | hi
  · simp [hi]
  · rw [hi]
    exact matchA
  · rw [hi]
    exact matchB

/-- If every positive eigenvalue equals one of two prescribed rates, the backward
Euler step lies on the segment joining the identity to a flow of the same generator. -/
theorem implicitEuler_eq_mix_exactFlow_of_two_rates (hL : L.PosSemidef) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (cover : ∀ i, hL.isHermitian.eigenvalues i = 0 ∨
      hL.isHermitian.eigenvalues i = a ∨ hL.isHermitian.eigenvalues i = b) (h : ℝ≥0) :
    ∃ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧
      implicitEuler L h = θ • exactFlow L t + (1 - θ) • 1 := by
  obtain ⟨t, θ, _, _, hθ, hθ₁, mix⟩ :=
    implicitEuler_eq_mix_exactFlow_of_two_rates_within_twice_step hL ha hab cover h
  exact ⟨t, θ, hθ, hθ₁, mix⟩

/-- The backward Euler step belongs to the convex hull of the exact flows of
durations in `[0,2*h]` when the spectrum has at most two positive rates. -/
theorem implicitEuler_mem_convexHull_exactFlow_within_twice_step (hL : L.PosSemidef) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (cover : ∀ i, hL.isHermitian.eigenvalues i = 0 ∨
      hL.isHermitian.eigenvalues i = a ∨ hL.isHermitian.eigenvalues i = b) (h : ℝ≥0) :
    implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Iic (2 * h)) := by
  obtain ⟨t, θ, ht, _, hθ, hθ₁, mix⟩ :=
    implicitEuler_eq_mix_exactFlow_of_two_rates_within_twice_step hL ha hab cover h
  have hmem (s : ℝ≥0) (hs : s ≤ 2 * h) : exactFlow L s ∈
      convexHull ℝ (exactFlow L '' Iic (2 * h)) :=
    subset_convexHull ℝ _ (mem_image_of_mem _ hs)
  rw [mix, ← exactFlow_zero L]
  exact (convex_convexHull ℝ _) (hmem t ht) (hmem 0 zero_le) hθ (sub_nonneg.mpr hθ₁) (by ring)

private theorem two_rates_of_rank (hL : L.PosSemidef) (rank : L.rank ≤ 2) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ i, hL.isHermitian.eigenvalues i = 0 ∨
      hL.isHermitian.eigenvalues i = a ∨ hL.isHermitian.eigenvalues i = b := by
  classical
  let μ := hL.isHermitian.eigenvalues
  let indices := Finset.univ.filter fun i => μ i ≠ 0
  have mem (i : ι) : i ∈ indices ↔ μ i ≠ 0 := by simp [indices]
  have pos (i : ι) (hi : i ∈ indices) : 0 < μ i :=
    lt_of_le_of_ne (hL.eigenvalues_nonneg i) ((mem i).mp hi).symm
  rw [hL.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at rank
  have bound : indices.card ≤ 2 := rank
  rcases (show indices.card = 0 ∨ indices.card = 1 ∨ indices.card = 2 by omega) with he | he | he
  · have empty := Finset.card_eq_zero.mp he
    refine ⟨1, 1, zero_lt_one, le_rfl, fun i => Or.inl ?_⟩
    by_contra hn
    have m := (mem i).2 hn
    simp [empty] at m
  · obtain ⟨i, single⟩ := Finset.card_eq_one.mp he
    refine ⟨μ i, μ i, pos i (by simp [single]), le_rfl, ?_⟩
    intro j
    by_cases hj : μ j = 0
    · exact Or.inl hj
    have eq : j = i := by simpa [single] using (mem j).2 hj
    exact Or.inr (Or.inl (congrArg μ eq))
  · obtain ⟨i, j, _, pair⟩ := Finset.card_eq_two.mp he
    have covers (k : ι) : μ k = 0 ∨ μ k = μ i ∨ μ k = μ j := by
      by_cases hk : μ k = 0
      · exact Or.inl hk
      have eq : k = i ∨ k = j := by simpa [pair] using (mem k).2 hk
      exact Or.inr (eq.imp (congrArg μ) (congrArg μ))
    rcases le_total (μ i) (μ j) with hij | hji
    · exact ⟨μ i, μ j, pos i (by simp [pair]), hij, covers⟩
    · exact ⟨μ j, μ i, pos j (by simp [pair]), hji, fun k => (covers k).imp_right Or.symm⟩

/-- Every positive semidefinite generator of rank at most two has a two-endpoint
mixture on `[0,2*h]`, with the upper endpoint excluded when `h > 0`. -/
theorem implicitEuler_eq_mix_exactFlow_of_rank_le_two_within_twice_step
    (hL : L.PosSemidef) (rank : L.rank ≤ 2) (h : ℝ≥0) :
    ∃ (t : ℝ≥0) (θ : ℝ), t ≤ 2 * h ∧ (0 < h → t < 2 * h) ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      implicitEuler L h = θ • exactFlow L t + (1 - θ) • 1 := by
  obtain ⟨a, b, ha, hab, cover⟩ := two_rates_of_rank hL rank
  exact implicitEuler_eq_mix_exactFlow_of_two_rates_within_twice_step hL ha hab cover h

/-- Every positive semidefinite generator of rank at most two has an exact
two-endpoint representation at every nonnegative backward Euler duration. -/
theorem implicitEuler_eq_mix_exactFlow_of_rank_le_two (hL : L.PosSemidef) (rank : L.rank ≤ 2)
    (h : ℝ≥0) : ∃ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧
      implicitEuler L h = θ • exactFlow L t + (1 - θ) • 1 := by
  obtain ⟨t, θ, _, _, hθ, hθ₁, mix⟩ :=
    implicitEuler_eq_mix_exactFlow_of_rank_le_two_within_twice_step hL rank h
  exact ⟨t, θ, hθ, hθ₁, mix⟩

/-- A rank bound also supplies the two-rate convex hull for a closed window. -/
theorem implicitEuler_mem_convexHull_exactFlow_of_rank_le_two_within_twice_step
    (hL : L.PosSemidef) (rank : L.rank ≤ 2) (h : ℝ≥0) :
    implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Iic (2 * h)) := by
  obtain ⟨a, b, ha, hab, cover⟩ := two_rates_of_rank hL rank
  exact implicitEuler_mem_convexHull_exactFlow_within_twice_step hL ha hab cover h

/-- info: 'Max.LossRelative.implicitEuler_mem_convexHull_exactFlow_within_twice_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_mem_convexHull_exactFlow_within_twice_step

/-- info: 'Max.LossRelative.implicitEuler_eq_mix_exactFlow_of_rank_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_eq_mix_exactFlow_of_rank_le_two

end

end Max.LossRelative
