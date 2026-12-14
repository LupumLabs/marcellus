import Mhd.Hall.NativeHallGuide
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Signed Hall exchange from a resolved path

A bound on the symmetric quadratic form and a true-current tail control the
discarded part of the native rate. Integrating this estimate uses the current
budget on the whole window. The measured resolved rate has its own time enclosure.
-/

namespace Mhd.HallTerminalObservation

open MeasureTheory Set

section Projection

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Each difference term has one omitted-mode factor. `size` can be the
physical volume norm even when it differs from the type's ambient norm. -/
theorem projection_tail_le (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (size : E → ℝ)
    {z low : E} {L F j K : ℝ} (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hsize : ∀ v, 0 ≤ size v) (hB : ∀ u v, |B u v| ≤ L * size u * size v)
    (hlow : size low ≤ size z) (hz : size z ≤ F) (htail : size (z - low) ≤ j / K) :
    |B z z - B low low| ≤ (2 * L * F / K) * j := by
  have hdiag : B z z - B low low = B z (z - low) + B (z - low) low := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  have hz' := mul_le_mul_of_nonneg_left hz hL
  have hlow' := mul_le_mul_of_nonneg_left (hlow.trans hz) hL
  rw [hdiag]
  calc
    _ ≤ |B z (z - low)| + |B (z - low) low| := abs_add_le ..
    _ ≤ L * size z * size (z - low) + L * size (z - low) * size low :=
      add_le_add (hB _ _) (hB _ _)
    _ ≤ (L * F) * size (z - low) + (L * F) * size (z - low) := by
      rw [show L * size (z - low) * size low = (L * size low) * size (z - low) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_right hz' (hsize _))
        (mul_le_mul_of_nonneg_right hlow' (hsize _))
    _ = (2 * L * F) * size (z - low) := by ring
    _ ≤ (2 * L * F) * (j / K) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring

end Projection

/-- Cauchy–Schwarz against the constant function on the physical time window. -/
theorem integral_current_le {a b J₂ : ℝ} (hab : a ≤ b) (hJ₂ : 0 ≤ J₂) {j : ℝ → ℝ}
    (hj : IntervalIntegrable j volume a b)
    (hj₂ : IntervalIntegrable (fun t => j t ^ 2) volume a b)
    (hbudget : (∫ t in a..b, j t ^ 2) ≤ J₂ ^ 2) :
    (∫ t in a..b, j t) ≤ Real.sqrt (b - a) * J₂ := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let T := b - a
  let m := ∫ t in a..b, j t
  have hT : 0 < T := sub_pos.mpr hab
  have hn : 0 ≤ ∫ t in a..b, T ^ 2 * j t ^ 2 - (2 * T * m) * j t + m ^ 2 := by
    apply intervalIntegral.integral_nonneg_of_forall hab.le
    intro t
    nlinarith only [sq_nonneg (T * j t - m)]
  rw [intervalIntegral.integral_add ((hj₂.const_mul _).sub (hj.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (hj₂.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hn
  have hfactor : 0 ≤ T * (T * (∫ t in a..b, j t ^ 2) - m ^ 2) := by
    change 0 ≤ T ^ 2 * (∫ t in a..b, j t ^ 2) - (2 * T * m) * m + T * m ^ 2 at hn
    convert hn using 1
    ring
  have hsq : m ^ 2 ≤ (Real.sqrt T * J₂) ^ 2 := by
    calc
      _ ≤ T * (∫ t in a..b, j t ^ 2) := sub_nonneg.mp (nonneg_of_mul_nonneg_right hfactor hT)
      _ ≤ T * J₂ ^ 2 := mul_le_mul_of_nonneg_left hbudget hT.le
      _ = _ := by rw [mul_pow, Real.sq_sqrt hT.le]
  exact (abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))).2

/-- The pointwise tail lifts to the signed full-window rate integral. -/
theorem integral_tail_le {a b c J₂ : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hJ₂ : 0 ≤ J₂)
    {full resolved j : ℝ → ℝ}
    (hfull : IntervalIntegrable full volume a b)
    (hresolved : IntervalIntegrable resolved volume a b)
    (hj : IntervalIntegrable j volume a b)
    (hj₂ : IntervalIntegrable (fun t => j t ^ 2) volume a b)
    (hbudget : (∫ t in a..b, j t ^ 2) ≤ J₂ ^ 2)
    (htail : ∀ t ∈ Icc a b, |full t - resolved t| ≤ c * j t) :
    |(∫ t in a..b, full t) - (∫ t in a..b, resolved t)| ≤ c * Real.sqrt (b - a) * J₂ := by
  rw [← intervalIntegral.integral_sub hfull hresolved]
  calc
    _ ≤ ∫ t in a..b, |full t - resolved t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, c * j t :=
      intervalIntegral.integral_mono_on hab (hfull.sub hresolved).abs (hj.const_mul _) htail
    _ = c * (∫ t in a..b, j t) := intervalIntegral.integral_const_mul _ _
    _ ≤ c * (Real.sqrt (b - a) * J₂) :=
      mul_le_mul_of_nonneg_left (integral_current_le hab hJ₂ hj hj₂ hbudget) hc
    _ = _ := by ring

/-- A quadrature enclosure follows from integrable lower and upper functions
covering the resolved rate throughout the window. -/
theorem integral_mem_enclosure {a b : ℝ} (hab : a ≤ b) {lo rate hi : ℝ → ℝ}
    (hlo : IntervalIntegrable lo volume a b) (hrate : IntervalIntegrable rate volume a b)
    (hhi : IntervalIntegrable hi volume a b)
    (hcover : ∀ t ∈ Icc a b, rate t ∈ Icc (lo t) (hi t)) :
    (∫ t in a..b, rate t) ∈ Icc (∫ t in a..b, lo t) (∫ t in a..b, hi t) :=
  ⟨intervalIntegral.integral_mono_on hab hlo hrate (fun t ht => (hcover t ht).1),
   intervalIntegral.integral_mono_on hab hrate hhi (fun t ht => (hcover t ht).2)⟩

/-- Subtract the two independently covered resolved integrals and add the
rate-tail radii. Each measurement can be on its own native grid. -/
theorem signed_difference_mem_enclosure
    {fine coarse fineResolved coarseResolved fineLo fineHi coarseLo coarseHi fineTail coarseTail : ℝ}
    (hf : fineResolved ∈ Icc fineLo fineHi)
    (hc : coarseResolved ∈ Icc coarseLo coarseHi)
    (hft : |fine - fineResolved| ≤ fineTail)
    (hct : |coarse - coarseResolved| ≤ coarseTail) :
    fine - coarse ∈ Icc (fineLo - coarseHi - (fineTail + coarseTail))
      (fineHi - coarseLo + (fineTail + coarseTail)) := by
  obtain ⟨hfl, hfu⟩ := hf
  obtain ⟨hcl, hcu⟩ := hc
  obtain ⟨hftl, hftu⟩ := abs_le.mp hft
  obtain ⟨hctl, hctu⟩ := abs_le.mp hct
  constructor <;> linarith

section Native

open Mhd.HallAdjoint (Triple dot hallCross)
open Mhd.HallAdjoint.Periodic (Field)
open Mhd.NativeHallGuide

variable {Site : Type*} [Fintype Site]

private def cellGuideForm (k : ℝ) (guide : Triple) : Triple →ₗ[ℝ] Triple →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => dot (hallCross k u v) guide)
    (by intros; simp [dot, hallCross]; ring)
    (by intros; simp [dot, hallCross]; ring)
    (by intros; simp [dot, hallCross]; ring)
    (by intros; simp [dot, hallCross]; ring)

private noncomputable def rawGuideForm (grid : Grid Site) (k : Site → ℝ) (guide : Triple) :
    Density Site →ₗ[ℝ] Density Site →ₗ[ℝ] ℝ :=
  let U := (gatherEdges grid).comp (current grid)
  let W := (gatherEdges grid).comp (pairing grid)
  (2 * grid.volume) • ∑ q, (cellGuideForm (k q) guide).compl₁₂
    ((LinearMap.proj q).comp U) ((LinearMap.proj q).comp W)

/-- Symmetric polarization of the signed native quadratic rate. -/
noncomputable def nativeGuideForm (grid : Grid Site) (k : Site → ℝ) (guide : Triple) :
    Density Site →ₗ[ℝ] Density Site →ₗ[ℝ] ℝ :=
  let raw := rawGuideForm grid k guide
  (1 / 2 : ℝ) • (raw + raw.flip)

/-- Signed guide exchange rate of the full field, expressed using its fluctuation. -/
noncomputable def nativeGuideRate (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (z : Density Site) : ℝ :=
  2 * wedge grid (electricField grid k (z + constant guide)) (constant guide)

private theorem rawGuideForm_eq_rate (grid : Grid Site) (k : Site → ℝ)
    (guide : Triple) (z : Density Site) :
    rawGuideForm grid k guide z z = nativeGuideRate grid k guide z := by
  have hscatter : scatter grid (constant guide) = constant guide := by
    funext q
    simp [scatter, constant, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z]
  have hpair : pairing grid (constant guide) = constant guide := by
    simpa only [pairing, LinearMap.comp_apply, gatherFaces_constant] using hscatter
  have hcross (q : Site) :
      dot (hallCross (k q) (gatherEdges grid (current grid z) q)
        (gatherEdges grid (pairing grid z) q + guide)) guide =
      dot (hallCross (k q) (gatherEdges grid (current grid z) q)
        (gatherEdges grid (pairing grid z) q)) guide := by
    change cellGuideForm (k q) guide _ (_ + guide) = cellGuideForm (k q) guide _ _
    rw [map_add, add_eq_left]
    change dot (hallCross (k q) _ guide) guide = 0
    rw [show dot (hallCross (k q) (gatherEdges grid (current grid z) q) guide) guide =
      dot guide (hallCross (k q) (gatherEdges grid (current grid z) q) guide) by
        simp [dot, mul_comm]]
    simp
  rw [nativeGuideRate, wedge_guide, electricField, componentSums_scatter]
  simp only [map_add, current_constant, hpair, add_zero, gatherEdges_constant, Pi.add_apply,
    constant]
  simp only [componentSums, dot, Field.x, Field.y, Field.z, Finset.sum_mul, ← Finset.sum_add_distrib]
  change _ = 2 * (grid.volume * ∑ q, dot (hallCross (k q) (gatherEdges grid (current grid z) q)
    (gatherEdges grid (pairing grid z) q + guide)) guide)
  simp only [hcross, rawGuideForm, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.proj_apply, cellGuideForm,
    LinearMap.mk₂_apply, smul_eq_mul]
  ring

/-- The form averages the two native current and paired-field contractions. -/
theorem nativeGuideForm_apply (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (u v : Density Site) :
    nativeGuideForm grid k guide u v = grid.volume *
      ((∑ q, dot (hallCross (k q) (gatherEdges grid (current grid u) q)
        (gatherEdges grid (pairing grid v) q)) guide) +
       (∑ q, dot (hallCross (k q) (gatherEdges grid (current grid v) q)
        (gatherEdges grid (pairing grid u) q)) guide)) := by
  simp only [nativeGuideForm, rawGuideForm, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.flip_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, cellGuideForm, LinearMap.mk₂_apply, smul_eq_mul]
  ring

theorem nativeGuideForm_eq_rate (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (z : Density Site) :
    nativeGuideForm grid k guide z z = nativeGuideRate grid k guide z := by
  simp only [nativeGuideForm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply,
    smul_eq_mul, rawGuideForm_eq_rate]
  ring

/-- Physical norm of face or edge densities, using the same cell volume metric. -/
noncomputable def nativeSize (grid : Grid Site) (z : Density Site) : ℝ :=
  Real.sqrt (metricPair grid z z)

/-- Whole-window native allowance. `V` is the admitted fluctuation sector.
`hform` supplies the commutator bound there, and the tail uses the ungathered
edge current. For the physical cutoff the commutator witness supplies
`L = C_R * d_h`. A signed increment is connected to the native rate by `hbalance`. -/
theorem native_window_tail (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (V : Submodule ℝ (Density Site)) (P : V →ₗ[ℝ] V) (z : ℝ → V)
    {a b L F K J₂ increment : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hK : 0 < K) (hJ₂ : 0 ≤ J₂)
    (hform : ∀ u v : V, |nativeGuideForm grid k guide u v| ≤ L * nativeSize grid u * nativeSize grid v)
    (hprojection : ∀ v : V, nativeSize grid (P v) ≤ nativeSize grid v)
    (hcap : ∀ t ∈ Icc a b, nativeSize grid (z t) ≤ F)
    (htail : ∀ t ∈ Icc a b,
      nativeSize grid ((z t - P (z t) : V) : Density Site) ≤ nativeSize grid (current grid (z t)) / K)
    (hfull : IntervalIntegrable (fun t => nativeGuideRate grid k guide (z t)) volume a b)
    (hresolved : IntervalIntegrable (fun t => nativeGuideRate grid k guide (P (z t))) volume a b)
    (hj : IntervalIntegrable (fun t => nativeSize grid (current grid (z t))) volume a b)
    (hj₂ : IntervalIntegrable (fun t => nativeSize grid (current grid (z t)) ^ 2) volume a b)
    (hbudget : (∫ t in a..b, nativeSize grid (current grid (z t)) ^ 2) ≤ J₂ ^ 2)
    (hbalance : increment = ∫ t in a..b, nativeGuideRate grid k guide (z t)) :
    |increment - (∫ t in a..b, nativeGuideRate grid k guide (P (z t)))| ≤
      2 * L * F * Real.sqrt (b - a) * J₂ / K := by
  rw [hbalance]
  refine (integral_tail_le hab (c := 2 * L * F / K) (by positivity) hJ₂
    hfull hresolved hj hj₂ hbudget ?_).trans_eq (by ring)
  intro t ht
  simpa only [LinearMap.compl₁₂_apply, Submodule.subtype_apply, nativeGuideForm_eq_rate] using
    projection_tail_le ((nativeGuideForm grid k guide).compl₁₂ V.subtype V.subtype)
      (fun v : V => nativeSize grid v) hL hF (fun _ => Real.sqrt_nonneg _) hform
      (hprojection (z t)) (hcap t ht) (htail t ht)

end Native

/-- Exact whole-window controls with opposite signed intervals. The first
ordering reaches the upper endpoint, and the reverse reaches the lower. -/
theorem covered_signed_controls :
    (6 : ℝ) ∈ Icc 2 6 ∧ (-6 : ℝ) ∈ Icc (-6) (-2) := by
  have hmeasure (r : ℝ) : (∫ _ in (0 : ℝ)..1, r) ∈ Icc r r := by
    have h := integral_mem_enclosure (a := 0) (b := 1) (by norm_num)
      (lo := fun _ => r) (rate := fun _ => r) (hi := fun _ => r)
      intervalIntegrable_const intervalIntegrable_const intervalIntegrable_const
      (fun _ _ => ⟨le_rfl, le_rfl⟩)
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h
  have htail (r δ : ℝ) (hδ : |δ| ≤ 1) :
      |(∫ _ in (0 : ℝ)..1, r + δ) - (∫ _ in (0 : ℝ)..1, r)| ≤ 1 := by
    have h := integral_tail_le (a := 0) (b := 1) (c := 1) (J₂ := 1)
      (full := fun _ => r + δ) (resolved := fun _ => r) (j := fun _ => 1)
      (by norm_num) (by norm_num) (by norm_num)
      intervalIntegrable_const intervalIntegrable_const intervalIntegrable_const
      intervalIntegrable_const (by norm_num) (by intro t ht; simpa using hδ)
    simpa using h
  have hp := signed_difference_mem_enclosure (hmeasure 3) (hmeasure (-1))
    (htail 3 1 (by norm_num)) (htail (-1) (-1) (by norm_num))
  have hn := signed_difference_mem_enclosure (hmeasure (-1)) (hmeasure 3)
    (htail (-1) (-1) (by norm_num)) (htail 3 1 (by norm_num))
  constructor
  · convert hp using 1 <;> norm_num
  · convert hn using 1 <;> norm_num

/-- Even complete resolved-state snapshots at arbitrary finitely many times
can agree for continuous paths with opposite signed quadratic integrals. -/
theorem finite_snapshots_do_not_determine_quadratic_integral (samples : Finset ℝ) :
    ∃ x y : ℝ → ℝ × ℝ, Continuous x ∧ Continuous y ∧
      (∀ t ∈ samples, x t = y t) ∧
      (∫ t in (0 : ℝ)..1, (x t).1 * (x t).2) = 1 ∧
      (∫ t in (0 : ℝ)..1, (y t).1 * (y t).2) = -1 := by
  classical
  let p (t : ℝ) := ∏ s ∈ samples, (t - s)
  have hcont : Continuous p :=
    continuous_finsetProd _ (fun _ _ => continuous_id.sub continuous_const)
  obtain ⟨t, ht, hnot⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finset samples
  have hp : p t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun s hs => sub_ne_zero.mpr (fun he => hnot (he.symm ▸ hs)))
  let mass := ∫ t in (0 : ℝ)..1, p t ^ 2
  have hm : 0 < mass := intervalIntegral.integral_pos (by norm_num) (hcont.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨t, Ioo_subset_Icc_self ht, sq_pos_of_ne_zero hp⟩
  let u (t : ℝ) := p t / Real.sqrt mass
  have hu : Continuous u := hcont.div_const _
  have hunit : (∫ t in (0 : ℝ)..1, u t ^ 2) = 1 := by
    simp only [u, div_pow, intervalIntegral.integral_div, Real.sq_sqrt hm.le]
    exact div_self hm.ne'
  refine ⟨fun t => (u t, u t), fun t => (u t, -u t), hu.prodMk hu, hu.prodMk hu.neg, ?_, ?_, ?_⟩
  · intro t ht
    have hp0 : p t = 0 := Finset.prod_eq_zero ht (sub_self _)
    simp [u, hp0]
  · simpa only [pow_two] using hunit
  · simp only [mul_neg, ← pow_two, intervalIntegral.integral_neg, hunit]

end Mhd.HallTerminalObservation
