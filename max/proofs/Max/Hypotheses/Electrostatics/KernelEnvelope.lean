import Max.Hypotheses.Electrostatics.KernelEnvelopeFamily
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # L² control of an ordered exponential family on a polydisc

A nonnegative majorant is built by expanding one exponential at a time.
The same summable scalar bound controls each series at every point and
controls its series of L² norms. Thus no exceptional set is needed in
the polydisc inequality.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open NormedSpace MeasureTheory Rotation

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {R N : ℝ}

/-- Apply the scalar exponential majorant in an arbitrary Banach space. -/
private theorem series_growth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {B : E →L[ℝ] E} (hB : ‖B‖ ≤ N) (hR : 0 ≤ R)
    (v : E) {K : ℝ} (hK : 0 ≤ K) (g : ℕ → Y)
    (hg : ∀ n, ‖g n‖ ≤ K * ‖(B ^ n) v‖) :
    Summable (fun n : ℕ => ‖(R ^ n / n.factorial) • g n‖) ∧
    ‖∑' n : ℕ, (R ^ n / n.factorial) • g n‖ ≤
      Real.exp (R * N) * (K * ‖v‖) := by
  have hN := (norm_nonneg B).trans hB
  have hp (n : ℕ) : ‖(B ^ n) v‖ ≤ N ^ n * ‖v‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (B.le_of_opNorm_le hB _).trans (mul_le_mul_of_nonneg_left ih hN)
  have he : HasSum (fun n : ℕ => (R * N) ^ n / n.factorial * (K * ‖v‖))
      (Real.exp (R * N) * (K * ‖v‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (expSeries_div_hasSum_exp (R * N)).mul_right (K * ‖v‖)
  have h (n : ℕ) : ‖(R ^ n / n.factorial) • g n‖ ≤
      (R * N) ^ n / n.factorial * (K * ‖v‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ R ^ n / n.factorial * (K * (N ^ n * ‖v‖)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hg n).trans (mul_le_mul_of_nonneg_left (hp n) hK)
      _ = _ := by rw [mul_pow]; ring
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h he.summable
  exact ⟨hs, hs.of_norm.hasSum.norm_le_of_bounded he h⟩

private theorem sqrt_sq_integral (g : Lp ℝ 2 μ) {f : X → ℝ} (hf : ⇑g =ᵐ[μ] f) :
    Real.sqrt (∫ x, f x ^ 2 ∂μ) = ‖g‖ := by
  have h : (∫ x, f x ^ 2 ∂μ) = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    simp [hx, Real.norm_eq_abs]
  rw [h, Real.sqrt_sq (norm_nonneg _)]

private theorem series_growth_L2 {B : E →L[ℝ] E} (hB : ‖B‖ ≤ N) (hR : 0 ≤ R)
    (v : E) {K : ℝ} (hK : 0 ≤ K) (g : ℕ → X → ℝ) (hm : ∀ n, MemLp (g n) 2 μ)
    (hg : ∀ n, Real.sqrt (∫ x, g n x ^ 2 ∂μ) ≤ K * ‖(B ^ n) v‖) :
    MemLp (fun x => ∑' n : ℕ, (R ^ n / n.factorial) • g n x) 2 μ ∧
    Real.sqrt (∫ x, (∑' n : ℕ, (R ^ n / n.factorial) • g n x) ^ 2 ∂μ) ≤
      Real.exp (R * N) * (K * ‖v‖) := by
  let G (n : ℕ) := (hm n).toLp _
  have hG (n : ℕ) : ‖G n‖ ≤ K * ‖(B ^ n) v‖ := by
    rw [← sqrt_sq_integral (G n) (hm n).coeFn_toLp]
    exact hg n
  obtain ⟨hs, hbound⟩ := series_growth hB hR v hK G hG
  let S (n : ℕ) := (R ^ n / n.factorial) • G n
  have hS : ⇑(∑' n, S n) =ᵐ[μ] fun x => ∑' n : ℕ, (R ^ n / n.factorial) • g n x := by
    refine (Lp.coeFn_tsum (f := S) (tsum_enorm_ne_top_iff_summable_norm.mpr hs)).trans ?_
    have ht : ∀ᵐ x ∂μ, ∀ n : ℕ, S n x = (R ^ n / n.factorial) • g n x := by
      apply ae_all_iff.mpr
      intro n
      filter_upwards [Lp.coeFn_smul (R ^ n / n.factorial) (G n),
        (hm n).coeFn_toLp] with x hx hx'
      exact hx.trans (congrArg ((R ^ n / n.factorial) • ·) hx')
    filter_upwards [ht] with x hx
    exact tsum_congr hx
  exact ⟨MemLp.ae_eq hS (Lp.memLp _), (sqrt_sq_integral _ hS).trans_le hbound⟩

variable {a : ℕ} (ev : X → E →L[ℝ] ℝ)
    (hL2 : ∀ f, MemLp (fun x => ev x f) 2 μ ∧
      Real.sqrt (∫ x, (ev x f) ^ 2 ∂μ) ≤ ‖f‖)
    (A : Fin a → E →L[ℝ] E) (hN : ∀ i, ‖A i‖ ≤ N) (hR : 0 ≤ R)

include hL2 hN hR in
private theorem run_envelope (l : List (Fin a)) (f : E) :
    ∃ M : X → ℝ, (∀ x z, (∀ i, ‖z i‖ ≤ R) → ‖run (ev x) A l z f‖ ≤ M x) ∧
      (∀ x, ‖M x‖ ≤ Real.exp (l.length * R * N) * ‖ev x‖ * ‖f‖) ∧
      MemLp M 2 μ ∧ Real.sqrt (∫ x, M x ^ 2 ∂μ) ≤ Real.exp (l.length * R * N) * ‖f‖ := by
  induction l using List.reverseRecOn generalizing f with
  | nil =>
    refine ⟨fun x => ‖ev x f‖, ?_, ?_, (hL2 f).1.norm, ?_⟩
    · intro x z _
      simp [run_nil]
    · intro x
      simpa using (ev x).le_opNorm f
    · simpa [Real.norm_eq_abs] using (hL2 f).2
  | append_singleton l i ih =>
    choose M hM hm hmem hbound using fun n : ℕ => ih ((A i ^ n) f)
    let S (x : X) := ∑' n : ℕ, (R ^ n / n.factorial) • M n x
    have hseries (x : X) := series_growth (hN i) hR f
      (by positivity : 0 ≤ Real.exp (l.length * R * N) * ‖ev x‖)
      (fun n => M n x) (fun n => hm n x)
    have hstep : Real.exp ((l ++ [i]).length * R * N) =
        Real.exp (R * N) * Real.exp (l.length * R * N) := by
      rw [← Real.exp_add]
      congr 1
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    rw [hstep]
    obtain ⟨hs, hs'⟩ := series_growth_L2 (hN i) hR f (Real.exp_pos _).le M hmem hbound
    refine ⟨S, ?_, ?_, hs, ?_⟩
    · intro x z hz
      rw [run_snoc]
      refine (hasSum_step _ _ _ _).norm_le_of_bounded
        (hseries x).1.of_norm.hasSum ?_
      intro n
      rw [norm_mul, norm_div, Complex.norm_pow, Complex.norm_natCast, smul_eq_mul]
      exact mul_le_mul (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hz i) n) (by positivity)) (hM n x z hz)
        (norm_nonneg _) (by positivity)
    · intro x
      simpa only [S, mul_assoc] using (hseries x).2
    · simpa only [S, mul_assoc] using hs'

include hL2 hN hR in
/-- A common pointwise envelope on the closed complex polydisc, with
exponential growth in the word length and operator norm bound. -/
theorem family_envelope (f : E) :
    ∃ M : X → ℝ, (∀ x z, (∀ i, ‖z i‖ ≤ R) → ‖family (ev x) A f z‖ ≤ M x) ∧
      MemLp M 2 μ ∧ Real.sqrt (∫ x, M x ^ 2 ∂μ) ≤ Real.exp (a * R * N) * ‖f‖ := by
  obtain ⟨M, hM, _, hm, h⟩ := run_envelope ev hL2 A hN hR (List.finRange a) f
  exact ⟨M, hM, hm, by simpa using h⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
