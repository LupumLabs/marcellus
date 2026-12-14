import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! # Disk interpolation for the represented kernel

Reflect the interior zeros of the second factor across the circle.
This preserves its boundary norm and can only increase its norm at one.
A Cayley transform and Schwarz's lemma give the Harnack bound for
the logarithm of the resulting norm on the open disk. Boundary zeros
require no limiting argument.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Complex InnerProductSpace Metric Filter
open scoped ComplexConjugate Topology

set_option autoImplicit false
noncomputable section

private abbrev disk := ball (0 : ℂ) 2
private abbrev closedDisk := closedBall (0 : ℂ) 2

private theorem zero_mem : 0 ∈ disk := by norm_num [disk]
private theorem one_mem : 1 ∈ disk := by norm_num [disk, mem_ball]

private theorem harnack {u : ℂ → ℝ} (hu : HarmonicOnNhd u disk)
    (hpos : ∀ z ∈ disk, 0 ≤ u z) : u 0 ≤ 3 * u 1 := by
  obtain ⟨f, hf, hre⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hzero : (f 0).re = u 0 := hre zero_mem
  have hone : (f 1).re = u 1 := hre one_mem
  rcases le_or_gt (u 0) 0 with h | h
  · linarith [hpos 1 one_mem]
  let g (z : ℂ) := (f z - f 0) / (f z + conj (f 0))
  have g0 : g 0 = 0 := by simp [g]
  have den (z : ℂ) (hz : z ∈ disk) : f z + conj (f 0) ≠ 0 := by
    have h₁ : 0 ≤ (f z).re := (hpos z hz).trans_eq (hre hz).symm
    intro he
    have := congrArg Complex.re he
    simp only [add_re, conj_re, zero_re] at this
    linarith
  have hg : DifferentiableOn ℂ g disk :=
    (hf.differentiableOn.sub_const _).div (hf.differentiableOn.add_const _) den
  have hmap : Set.MapsTo g disk (closedBall (g 0) 1) := by
    intro z hz
    rw [g0, mem_closedBall_zero_iff]
    unfold g
    rw [norm_div]
    apply div_le_one_of_le₀ _ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    have h₁ : 0 ≤ (f z).re := (hpos z hz).trans_eq (hre hz).symm
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, conj_re, conj_im]
    nlinarith [mul_nonneg h₁ (show 0 ≤ (f 0).re by linarith)]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hmap one_mem
  rw [g0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hs
  unfold g at hs
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (den 1 one_mem))] at hs
  have ht : ‖f 1 + conj (f 0)‖ ≤ 2 * u 1 + ‖f 1 - f 0‖ := by
    calc
      _ = ‖f 1 + conj (f 1) - conj (f 1 - f 0)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans_eq (by
        rw [Complex.add_conj, norm_real, Real.norm_eq_abs, hone,
          abs_of_nonneg (mul_nonneg zero_le_two (hpos 1 one_mem)), norm_conj])
  have h₁ := Complex.re_le_norm (f 0 - f 1)
  rw [sub_re, norm_sub_rev, hzero, hone] at h₁
  linarith

private theorem bound {f : ℂ → ℂ} {M : ℝ} (hf : AnalyticOnNhd ℂ f closedDisk)
    (hM : ∀ z : ℂ, ‖z‖ = 2 → ‖f z‖ ≤ M) (z : ℂ) (hz : z ∈ disk) : ‖f z‖ ≤ M := by
  have hd : DifferentiableOn ℂ f (closure disk) :=
    hf.differentiableOn.mono closure_ball_subset_closedBall
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl ?_
    (subset_closure hz)
  rw [frontier_ball _ (by norm_num)]
  exact fun z hz => hM z (mem_sphere_zero_iff_norm.mp hz)

private theorem zero_free {f : ℂ → ℂ} {M : ℝ} (hf : AnalyticOnNhd ℂ f closedDisk)
    (hn : ∀ z ∈ disk, f z ≠ 0) (hM : ∀ z : ℂ, ‖z‖ = 2 → ‖f z‖ ≤ M) :
    ‖f 1‖ ^ 3 ≤ ‖f 0‖ * M ^ 2 := by
  have hp (z : ℂ) (hz : z ∈ disk) : 0 < ‖f z‖ := norm_pos_iff.mpr (hn z hz)
  have hpos : 0 < M := (hp 1 one_mem).trans_le (bound hf hM 1 one_mem)
  have hu : HarmonicOnNhd (fun z => Real.log M - Real.log ‖f z‖) disk := fun z hz =>
    (harmonicAt_const _).sub ((hf z (ball_subset_closedBall hz)).harmonicAt_log_norm (hn z hz))
  have hh := harnack hu fun z hz => sub_nonneg.mpr (Real.log_le_log (hp z hz) (bound hf hM z hz))
  have h₀ := hp 0 zero_mem
  have h₁ := hp 1 one_mem
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul h₀.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  norm_num
  linarith

private def reflected (w z : ℂ) : ℂ := (4 - conj w * z) / 2

private theorem reflection_identity (w z : ℂ) :
    ‖reflected w z‖ ^ 2 - ‖z - w‖ ^ 2 = (4 - ‖w‖ ^ 2) * (4 - ‖z‖ ^ 2) / 4 := by
  simp only [reflected, norm_div, norm_ofNat, div_pow, Complex.sq_norm, normSq_apply, sub_re, sub_im,
    re_ofNat, im_ofNat, mul_re, mul_im, conj_re, conj_im]
  ring

private theorem reflect_zero {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f closedDisk)
    (h₁ : f 1 ≠ 0) {w : ℂ} (hw : w ∈ disk) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g closedDisk ∧ (∀ z : ℂ, ‖z‖ = 2 → ‖g z‖ = ‖f z‖) ∧
      ‖f 1‖ ≤ ‖g 1‖ ∧ g w ≠ 0 ∧ ∀ z ∈ disk, z ≠ w → (g z = 0 ↔ f z = 0) := by
  have hw' := ball_subset_closedBall hw
  obtain ⟨n, a, ha, han, he⟩ := (hf w hw').exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by
    intro he
    exact h₁ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall _ _).isPreconnected hw' he (ball_subset_closedBall one_mem)))
  let b (z : ℂ) := if z = w then a w else f z / (z - w) ^ n
  have hb : AnalyticOnNhd ℂ b closedDisk := by
    intro z hz
    by_cases h : z = w
    · subst z
      apply ha.congr
      filter_upwards [he] with y hy
      by_cases h : y = w
      · simp [b, h]
      simp [b, h, hy, mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.mpr h))]
    apply AnalyticAt.congr ((hf z hz).div ((analyticAt_id.sub analyticAt_const).pow n)
      (pow_ne_zero n (sub_ne_zero.mpr h)))
    filter_upwards [eventually_ne_nhds h] with y hy
    simp [b, hy]
  have fac (z : ℂ) : f z = (z - w) ^ n * b z := by
    by_cases h : z = w
    · subst z
      simpa only [b, if_true, smul_eq_mul] using he.self_of_nhds
    simp [b, h, mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.mpr h))]
  have lt (z : ℂ) (hz : z ∈ disk) : ‖z - w‖ < ‖reflected w z‖ := by
    have h (y : ℂ) (hy : y ∈ disk) : 0 < 4 - ‖y‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_pos, reflection_identity]
    exact div_pos (mul_pos (h w hw) (h z hz)) (by norm_num)
  have hn (z : ℂ) (hz : z ∈ disk) : reflected w z ^ n ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp ((norm_nonneg _).trans_lt (lt z hz)))
  refine ⟨fun z => reflected w z ^ n * b z, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact AnalyticAt.mul (by unfold reflected; fun_prop) (hb z hz)
  · intro z hz
    have heq : ‖reflected w z‖ = ‖z - w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_eq_zero, reflection_identity, hz]
      ring
    rw [fac, norm_mul, norm_mul, norm_pow, norm_pow, heq]
  · rw [fac, norm_mul, norm_mul, norm_pow, norm_pow]
    gcongr
    exact (lt _ one_mem).le
  · exact mul_ne_zero (hn _ hw) (by simpa [b] using han)
  · intro z hz h
    rw [fac, mul_eq_zero, mul_eq_zero, or_iff_right (hn z hz),
      or_iff_right (pow_ne_zero n (sub_ne_zero.mpr h))]

private theorem remove_zeros {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f closedDisk) (h₁ : f 1 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g closedDisk ∧ (∀ z : ℂ, ‖z‖ = 2 → ‖g z‖ = ‖f z‖) ∧
      ‖f 1‖ ≤ ‖g 1‖ ∧ ∀ z ∈ disk, g z ≠ 0 := by
  have fin : {z ∈ disk | f z = 0}.Finite := by
    have hc : IsConnected closedDisk :=
      ⟨⟨1, ball_subset_closedBall one_mem⟩, (convex_closedBall _ _).isPreconnected⟩
    have h := hf.preimage_zero_mem_codiscreteWithin h₁ (ball_subset_closedBall one_mem) hc
    refine ((isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin h).subset ?_
    exact fun z hz => ⟨ball_subset_closedBall hz.1, by simp [hz.2]⟩
  generalize hs : {z ∈ disk | f z = 0} = s at fin
  induction s, fin using Set.Finite.induction_on generalizing f with
  | empty =>
    refine ⟨f, hf, fun _ _ => rfl, le_rfl, fun z hz h => ?_⟩
    exact Set.notMem_empty z (hs ▸ (show z ∈ {x ∈ disk | f x = 0} from ⟨hz, h⟩))
  | @insert w s hw _ ih =>
    have hmem (z : ℂ) : z ∈ disk ∧ f z = 0 ↔ z = w ∨ z ∈ s :=
      Set.ext_iff.mp hs z
    obtain ⟨g, hg, hb, hi, hn, hz⟩ := reflect_zero hf h₁ ((hmem w).mpr (.inl rfl)).1
    have hg₁ := norm_pos_iff.mp ((norm_pos_iff.mpr h₁).trans_le hi)
    have he : {z ∈ disk | g z = 0} = s := by
      ext z
      constructor
      · rintro ⟨hd, he⟩
        have h : z ≠ w := by rintro rfl; exact hn he
        exact ((hmem z).mp ⟨hd, (hz z hd h).mp he⟩).resolve_left h
      · intro hzs
        obtain ⟨hd, he⟩ := (hmem z).mpr (.inr hzs)
        exact ⟨hd, (hz z hd (by rintro rfl; exact hw hzs)).mpr he⟩
    obtain ⟨k, hk, heq, hle, hkz⟩ := ih hg hg₁ he
    exact ⟨k, hk, fun z h => (heq z h).trans (hb z h), hi.trans hle, hkz⟩

/-- Interpolation for two possibly vanishing analytic factors. Only the
product and the second factor need upper bounds on the circle. -/
theorem disk_interpolation_product {F H : ℂ → ℂ} {P M : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 2)) (hH : AnalyticOnNhd ℂ H (closedBall 0 2))
    (hP : ∀ z : ℂ, ‖z‖ = 2 → ‖F z * H z‖ ≤ P) (hM : ∀ z : ℂ, ‖z‖ = 2 → ‖H z‖ ≤ M) :
    ‖F 0‖ * ‖H 1‖ ^ 3 ≤ P * M ^ 2 := by
  by_cases h : H 1 = 0
  · have hpos : 0 ≤ P := (norm_nonneg _).trans (hP 2 (by norm_num))
    rw [h, norm_zero, zero_pow (by decide : 3 ≠ 0), mul_zero]
    exact mul_nonneg hpos (sq_nonneg _)
  obtain ⟨G, hG, hb, hi, hn⟩ := remove_zeros hH h
  have h0 : ‖F 0‖ * ‖G 0‖ ≤ P := by
    rw [← norm_mul]
    refine bound (f := fun z => F z * G z) (hF.mul hG) ?_ _ zero_mem
    intro z hz
    rw [norm_mul, hb z hz, ← norm_mul]
    exact hP z hz
  have h1 : ‖G 1‖ ^ 3 ≤ ‖G 0‖ * M ^ 2 :=
    zero_free hG hn fun z hz => (hb z hz).trans_le (hM z hz)
  calc
    _ ≤ ‖F 0‖ * ‖G 1‖ ^ 3 := by gcongr
    _ ≤ ‖F 0‖ * (‖G 0‖ * M ^ 2) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr

/-- The cubed estimate for a normalized first factor at the center. -/
theorem disk_interpolation {F H : ℂ → ℂ} {P M : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 2)) (hH : AnalyticOnNhd ℂ H (closedBall 0 2))
    (h0 : ‖F 0‖ ≤ 1) (hP : ∀ z : ℂ, ‖z‖ = 2 → ‖F z * H z‖ ≤ P)
    (hM : ∀ z : ℂ, ‖z‖ = 2 → ‖H z‖ ≤ M) :
    ‖F 0 * H 1‖ ^ 3 ≤ P * M ^ 2 := by
  rw [norm_mul, mul_pow]
  refine le_trans ?_ (disk_interpolation_product hF hH hP hM)
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (norm_nonneg _) h0 (by decide)) (by positivity)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
