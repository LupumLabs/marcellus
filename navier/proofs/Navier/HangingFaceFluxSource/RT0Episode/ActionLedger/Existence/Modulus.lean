import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

/-! # Square-root modulus of finite-action paths

For `a ≤ b` and `f` absolutely continuous on `[a, b]` with `f'²` integrable there and
`∫ f'² = C`, Cauchy and Schwarz on a finite disjoint family of intervals of total length `ℓ` give
`(∑ |Δf|)² ≤ C ℓ`. The bound is a finite inequality, so it passes to pointwise limits, and for
`C ≥ 0` it gives absolute continuity back with `δ = ε² / (C + 1)`. For `G` elliptic on `K` with
constant `λ`, an admissible path of action at most `E` has both coordinates with the modulus
`C = E / λ`.
-/

open MeasureTheory Set Filter Topology
open AbsolutelyContinuousOnInterval (disjWithin)

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

/-- `(∑ |Δf|)² ≤ C ∑ |Δt|` on every finite disjoint family of intervals in `[a, b]`. -/
def SqrtModulus (f : ℝ → ℝ) (a b C : ℝ) : Prop :=
  ∀ E ∈ disjWithin a b, (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) ^ 2 ≤
    C * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2

/-- Cauchy and Schwarz on a set of finite measure, for `g` and `g²` integrable there. -/
theorem sq_setIntegral_le {g : ℝ → ℝ} {U : Set ℝ} (hU : volume U ≠ ⊤)
    (hg : IntegrableOn g U) (hg2 : IntegrableOn (fun t => g t ^ 2) U) :
    (∫ t in U, g t) ^ 2 ≤ volume.real U * ∫ t in U, g t ^ 2 := by
  have key : ∀ x : ℝ, 0 ≤ volume.real U * (x * x) + (-2 * ∫ t in U, g t) * x +
      ∫ t in U, g t ^ 2 := by
    intro x
    have hc : IntegrableOn (fun _ => x * x) U := integrableOn_const hU
    have e : ∫ t in U, (g t - x) ^ 2 =
        volume.real U * (x * x) + (-2 * ∫ t in U, g t) * x + ∫ t in U, g t ^ 2 := by
      have f : (fun t => (g t - x) ^ 2) = fun t => (g t ^ 2 - 2 * x * g t) + x * x := by
        funext t
        ring
      have i₁ : IntegrableOn (fun t => g t ^ 2 - 2 * x * g t) U := hg2.sub (hg.const_mul (2 * x))
      have i₂ : IntegrableOn (fun t => 2 * x * g t) U := hg.const_mul (2 * x)
      rw [f, integral_add i₁ hc, integral_sub hg2 i₂,
        integral_const_mul, setIntegral_const, smul_eq_mul]
      ring
    rw [← e]
    exact integral_nonneg fun t => sq_nonneg _
  have := discrim_le_zero key
  simp only [discrim] at this
  nlinarith

theorem SqrtModulus.mono {f : ℝ → ℝ} {a b C C' : ℝ} (h : SqrtModulus f a b C) (hC : C ≤ C') :
    SqrtModulus f a b C' := fun E hE =>
  (h E hE).trans (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ => dist_nonneg))

/-- For `a ≤ b`, an `f` absolutely continuous on `[a, b]` with `f'²` integrable there has the
modulus `C = ∫ₐᵇ f'²`. -/
theorem sqrtModulus_of_ac {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hsq : IntervalIntegrable (fun t => deriv f t ^ 2) volume a b) :
    SqrtModulus f a b (∫ t in a..b, deriv f t ^ 2) := by
  rintro ⟨n, I⟩ hE
  obtain ⟨hmem, hdisj⟩ := hE
  simp only at hmem hdisj ⊢
  set U := ⋃ i ∈ Finset.range n, uIoc (I i).1 (I i).2 with hUdef
  have hd : IntegrableOn (deriv f) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf.intervalIntegrable_deriv
  have hsqI : IntegrableOn (fun t => deriv f t ^ 2) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hsq
  have sub : ∀ i ∈ Finset.range n, uIoc (I i).1 (I i).2 ⊆ Ioc a b := fun i hi => by
    have := AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin
      (show (n, I) ∈ disjWithin a b from ⟨hmem, hdisj⟩) (Finset.mem_range.1 hi)
    rwa [uIoc_of_le hab] at this
  have Usub : U ⊆ Ioc a b := iUnion₂_subset sub
  have term : ∀ i ∈ Finset.range n,
      dist (f (I i).1) (f (I i).2) ≤ ∫ t in uIoc (I i).1 (I i).2, |deriv f t| := by
    intro i hi
    have hsubI : uIcc (I i).1 (I i).2 ⊆ uIcc a b := uIcc_subset_uIcc (hmem i hi).1 (hmem i hi).2
    have ftc := (hf.mono hsubI).integral_deriv_eq_sub
    rw [Real.dist_eq, abs_sub_comm, ← ftc, ← Real.norm_eq_abs,
      intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Real.norm_eq_abs])
  have sumEq : ∑ i ∈ Finset.range n, ∫ t in uIoc (I i).1 (I i).2, |deriv f t| =
      ∫ t in U, |deriv f t| :=
    (integral_biUnion_finset _ (fun i _ => measurableSet_uIoc) hdisj
      fun i hi => (hd.mono_set (sub i hi)).abs).symm
  have volLe : volume U ≤ ENNReal.ofReal (∑ i ∈ Finset.range n, dist (I i).1 (I i).2) := by
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.volume_uIoc, Real.dist_eq, abs_sub_comm]
  have volFin : volume U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top volLe
  have volReal : volume.real U ≤ ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 :=
    ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun _ _ => dist_nonneg) volLe
  have cs := sq_setIntegral_le (g := fun t => |deriv f t|) volFin (hd.mono_set Usub).abs
    (by simpa only [sq_abs] using hsqI.mono_set Usub)
  simp only [sq_abs] at cs
  have inner : ∫ t in U, deriv f t ^ 2 ≤ ∫ t in a..b, deriv f t ^ 2 := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hsqI (ae_of_all _ fun t => sq_nonneg _) (ae_of_all _ Usub)
  have s0 : 0 ≤ ∑ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2) :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  have i0 : 0 ≤ ∫ t in U, deriv f t ^ 2 := integral_nonneg fun t => sq_nonneg _
  calc (∑ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2)) ^ 2
      ≤ (∫ t in U, |deriv f t|) ^ 2 := by
        rw [← sumEq]
        exact pow_le_pow_left₀ s0 (Finset.sum_le_sum term) 2
    _ ≤ volume.real U * ∫ t in U, deriv f t ^ 2 := cs
    _ ≤ (∑ i ∈ Finset.range n, dist (I i).1 (I i).2) * ∫ t in a..b, deriv f t ^ 2 :=
        mul_le_mul volReal inner i0 (Finset.sum_nonneg fun _ _ => dist_nonneg)
    _ = _ := mul_comm _ _

/-- With `C ≥ 0` the modulus gives absolute continuity in the sense of Mathlib, with
`δ = ε² / (C + 1)`. -/
theorem SqrtModulus.ac {f : ℝ → ℝ} {a b C : ℝ} (h : SqrtModulus f a b C) (hC : 0 ≤ C) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  refine ⟨ε ^ 2 / (C + 1), by positivity, fun E hE hlen => ?_⟩
  have key := h E hE
  have s0 : 0 ≤ ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  have l0 : 0 ≤ ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  have lt : (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) ^ 2 < ε ^ 2 :=
    calc _ ≤ C * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := key
      _ ≤ (C + 1) * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by nlinarith
      _ < (C + 1) * (ε ^ 2 / (C + 1)) := mul_lt_mul_of_pos_left hlen (by linarith)
      _ = ε ^ 2 := by field_simp
  by_contra hge
  nlinarith [not_lt.1 hge]

/-- The modulus passes to pointwise limits on `uIcc a b`. -/
theorem SqrtModulus.of_tendsto {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b C : ℝ}
    (h : ∀ n, SqrtModulus (fs n) a b C)
    (lim : ∀ t ∈ uIcc a b, Tendsto (fun n => fs n t) atTop (𝓝 (f t))) :
    SqrtModulus f a b C := by
  intro E hE
  have tend : Tendsto (fun n => (∑ i ∈ Finset.range E.1,
      dist (fs n (E.2 i).1) (fs n (E.2 i).2)) ^ 2) atTop
      (𝓝 ((∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) ^ 2)) :=
    (tendsto_finsetSum _ fun i hi =>
      (lim _ (hE.1 i hi).1).dist (lim _ (hE.1 i hi).2)).pow 2
  exact le_of_tendsto' tend fun n => h n E hE

/-- The modulus on one interval. -/
theorem SqrtModulus.dist_sq_le {f : ℝ → ℝ} {a b C : ℝ} (h : SqrtModulus f a b C) {s t : ℝ}
    (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) : dist (f s) (f t) ^ 2 ≤ C * dist s t := by
  have hE : ((1 : ℕ), fun _ : ℕ => (s, t)) ∈ disjWithin a b := by
    refine ⟨fun _ _ => ⟨hs, ht⟩, ?_⟩
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio, Nat.lt_one_iff] at hi hj
    exact absurd (hi.trans hj.symm) hij
  simpa using h _ hE

/-- If both coordinates have the modulus `C`, then `dist (r s) (r t) ≤ √(C |s - t|)` for `s, t`
in `uIcc a b`. -/
theorem dist_le_sqrt {r : ℝ → Coord} {a b C : ℝ} (h₁ : SqrtModulus (fun t => (r t).1) a b C)
    (h₂ : SqrtModulus (fun t => (r t).2) a b C) {s t : ℝ} (hs : s ∈ uIcc a b)
    (ht : t ∈ uIcc a b) : dist (r s) (r t) ≤ Real.sqrt (C * dist s t) := by
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [Real.dist_eq]
    exact Real.abs_le_sqrt (by simpa only [Real.dist_eq, sq_abs] using h₁.dist_sq_le hs ht)
  · rw [Real.dist_eq]
    exact Real.abs_le_sqrt (by simpa only [Real.dist_eq, sq_abs] using h₂.dist_sq_le hs ht)

/-- For `G` elliptic on `K` with constant `λ`, an admissible path has `∫ |r'|² ≤ action / λ`. -/
theorem integral_rate_sq_le {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G K lam Lam) {r : ℝ → Coord} {a b : ℝ} (hr : Admissible G K a b r) :
    ∫ t in a..b, sqNorm (rate r t) ≤ G.action r a b / lam := by
  have hab := hr.ordered
  obtain ⟨sq₁, sq₂⟩ := hr.rate_sq hG hab
  rw [le_div_iff₀ hG.pos, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab ((sq₁.add sq₂).mul_const _)
    (energy_intervalIntegrable hab hr) fun t ht => ?_
  rw [mul_comm]
  exact hG.lower _ (hr.mem t (Ioo_subset_Icc_self ht)) _

/-- For `G` elliptic on `K` with constant `λ`, an admissible path of action at most `E` has both
coordinates with the modulus `E / λ`. -/
theorem modulus_of_admissible {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G K lam Lam) {r : ℝ → Coord} {a b : ℝ} (hr : Admissible G K a b r) {E : ℝ}
    (hE : G.action r a b ≤ E) :
    SqrtModulus (fun t => (r t).1) a b (E / lam) ∧
      SqrtModulus (fun t => (r t).2) a b (E / lam) := by
  have hab := hr.ordered
  obtain ⟨sq₁, sq₂⟩ := hr.rate_sq hG hab
  have tot := integral_rate_sq_le hG hr
  have split : ∫ t in a..b, sqNorm (rate r t) =
      (∫ t in a..b, (rate r t).1 ^ 2) + ∫ t in a..b, (rate r t).2 ^ 2 := by
    simp only [sqNorm]
    exact intervalIntegral.integral_add sq₁ sq₂
  have n₁ : 0 ≤ ∫ t in a..b, (rate r t).1 ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have n₂ : 0 ≤ ∫ t in a..b, (rate r t).2 ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have scale : G.action r a b / lam ≤ E / lam := div_le_div_of_nonneg_right hE hG.pos.le
  exact ⟨(sqrtModulus_of_ac hab hr.ac.first sq₁).mono
      (by change ∫ t in a..b, (rate r t).1 ^ 2 ≤ E / lam; linarith),
    (sqrtModulus_of_ac hab hr.ac.second sq₂).mono
      (by change ∫ t in a..b, (rate r t).2 ^ 2 ≤ E / lam; linarith)⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
