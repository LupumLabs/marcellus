import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time-integrated compression of constant-speed dissolving populations

The live stock is the cube of the remaining radius, and is zero at the threshold and
after it. A coupling of finite weighted populations controls integrated inventory error.
-/

namespace Navier.Semantics.DissolutionCompression

open MeasureTheory Set
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option warningAsError true

noncomputable section

/-- The post-reset stock is used at a threshold tie. -/
def stock (rho c r t : ℝ) : ℝ :=
  if rho < r - c * t then (r - c * t) ^ 3 else 0

/-- The extinction time when the radius starts at or above the threshold. -/
def extinction (rho c r : ℝ) : ℝ := (r - rho) / c

theorem stock_nonneg {rho c r t : ℝ} (hrho : 0 ≤ rho) : 0 ≤ stock rho c r t := by
  unfold stock
  split_ifs with h
  · exact pow_nonneg (hrho.trans h.le) _
  · exact le_rfl

theorem stock_mono_radius {rho c r s t : ℝ} (hrho : 0 ≤ rho) (hrs : r ≤ s) :
    stock rho c r t ≤ stock rho c s t := by
  by_cases h : rho < r - c * t
  · have hle := sub_le_sub_right hrs (c * t)
    have hs := h.trans_le hle
    simp only [stock, if_pos h, if_pos hs]
    exact pow_le_pow_left₀ (hrho.trans h.le) hle _
  · rw [stock, if_neg h]
    exact stock_nonneg hrho

theorem stock_zero_of_extinction_le {rho c r t : ℝ} (hc : 0 < c)
    (ht : extinction rho c r ≤ t) : stock rho c r t = 0 := by
  have h := (div_le_iff₀ hc).mp ht
  exact if_neg (by linarith)

theorem stock_at_extinction {rho c r : ℝ} (hc : 0 < c) :
    stock rho c r (extinction rho c r) = 0 :=
  stock_zero_of_extinction_le hc le_rfl

private theorem continuous_cubic (c r : ℝ) :
    Continuous (fun t : ℝ => (r - c * t) ^ 3) :=
  (continuous_const.sub (continuous_const.mul continuous_id)).pow 3

theorem intervalIntegrable_stock (rho c r a b : ℝ) :
    IntervalIntegrable (stock rho c r) volume a b := by
  have affine : Continuous (fun t : ℝ => r - c * t) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hset : MeasurableSet {t : ℝ | rho < r - c * t} :=
    measurableSet_lt measurable_const affine.measurable
  have hcubic := (continuous_cubic c r).intervalIntegrable a b (μ := volume)
  exact intervalIntegrable_iff.mpr (hcubic.def'.indicator hset)

private theorem integral_cubic_to_extinction {rho c r : ℝ} (hc : 0 < c) :
    (∫ t in (0 : ℝ)..extinction rho c r, (r - c * t) ^ 3) =
      (r ^ 4 - rho ^ 4) / (4 * c) := by
  let primitive : ℝ → ℝ := fun t => -(r - c * t) ^ 4 / (4 * c)
  have derivative (t : ℝ) : HasDerivAt primitive ((r - c * t) ^ 3) t := by
    have affine : HasDerivAt (fun t : ℝ => r - c * t) (-c) t := by
      simpa only [Pi.sub_def, zero_sub] using
        (hasDerivAt_const t r).sub (hasDerivAt_const_mul (x := t) c)
    convert (affine.pow 4).neg.div_const (4 * c) using 1 <;>
      first | rfl | (norm_num; field_simp [hc.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t)
    ((continuous_cubic c r).intervalIntegrable _ _)]
  have atEnd : r - c * extinction rho c r = rho := by
    rw [extinction, mul_div_cancel₀ _ hc.ne', sub_sub_cancel]
  simp only [primitive, atEnd, mul_zero, sub_zero]
  ring

theorem integral_stock {rho c r T : ℝ} (hc : 0 < c) (hr : rho ≤ r)
    (cover : extinction rho c r ≤ T) :
    (∫ t in (0 : ℝ)..T, stock rho c r t) = (r ^ 4 - rho ^ 4) / (4 * c) := by
  have h0 : 0 ≤ extinction rho c r := div_nonneg (sub_nonneg.mpr hr) hc.le
  have before :
      (∫ t in (0 : ℝ)..extinction rho c r, stock rho c r t) =
        ∫ t in (0 : ℝ)..extinction rho c r, (r - c * t) ^ 3 := by
    apply intervalIntegral.integral_congr_Ioo_of_le h0
    intro t ht
    have early := (lt_div_iff₀ hc).mp ht.2
    exact if_pos (by linarith)
  have after : (∫ t in extinction rho c r..T, stock rho c r t) = 0 := by
    calc
      _ = ∫ _t in extinction rho c r..T, (0 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le cover
          (fun _ ht => stock_zero_of_extinction_le hc ht.1.le)
      _ = 0 := intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_stock rho c r 0 (extinction rho c r))
    (intervalIntegrable_stock rho c r (extinction rho c r) T),
    before, after, add_zero, integral_cubic_to_extinction hc]

private theorem integral_abs_stock_sub_of_le {rho c r s T : ℝ} (hrho : 0 ≤ rho)
    (hc : 0 < c) (hs : rho ≤ s) (hsr : s ≤ r) (coverR : extinction rho c r ≤ T)
    (coverS : extinction rho c s ≤ T) :
    (∫ t in (0 : ℝ)..T, |stock rho c r t - stock rho c s t|) =
      (r ^ 4 - s ^ 4) / (4 * c) := by
  have agree : ∀ t : ℝ, |stock rho c r t - stock rho c s t| =
      stock rho c r t - stock rho c s t :=
    fun _ => abs_of_nonneg (sub_nonneg.mpr (stock_mono_radius hrho hsr))
  simp_rw [agree]
  rw [intervalIntegral.integral_sub (intervalIntegrable_stock rho c r 0 T)
    (intervalIntegrable_stock rho c s 0 T), integral_stock hc (hs.trans hsr) coverR,
    integral_stock hc hs coverS]
  ring

/-- Pointwise ordering of the two stocks makes the integrated distance an exact
difference of fourth powers once the horizon covers both extinctions. -/
theorem integral_abs_stock_sub {rho c r s T : ℝ} (hrho : 0 ≤ rho) (hc : 0 < c)
    (hr : rho ≤ r) (hs : rho ≤ s) (coverR : extinction rho c r ≤ T)
    (coverS : extinction rho c s ≤ T) :
    (∫ t in (0 : ℝ)..T, |stock rho c r t - stock rho c s t|) =
      |r ^ 4 - s ^ 4| / (4 * c) := by
  rcases le_total s r with hsr | hrs
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hrho.trans hs) hsr 4))]
    exact integral_abs_stock_sub_of_le hrho hc hs hsr coverR coverS
  · rw [abs_sub_comm (r ^ 4) (s ^ 4),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hrho.trans hr) hrs 4))]
    simpa only [abs_sub_comm] using
      integral_abs_stock_sub_of_le hrho hc hr hrs coverS coverR

private theorem fourth_power_sub_le {r s R : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrR : r ≤ R) :
    r ^ 4 - s ^ 4 ≤ 4 * R ^ 3 * (r - s) := by
  have hr := hs.trans hsr
  have hsR := hsr.trans hrR
  have hR := hr.trans hrR
  have middle₁ : r ^ 2 * s ≤ R ^ 3 := by
    rw [show R ^ 3 = R ^ 2 * R by ring]
    exact mul_le_mul (pow_le_pow_left₀ hr hrR 2) hsR hs (pow_nonneg hR 2)
  have middle₂ : r * s ^ 2 ≤ R ^ 3 := by
    rw [show R ^ 3 = R * R ^ 2 by ring]
    exact mul_le_mul hrR (pow_le_pow_left₀ hs hsR 2) (pow_nonneg hs 2) hR
  have sumBound : r ^ 3 + r ^ 2 * s + r * s ^ 2 + s ^ 3 ≤ 4 * R ^ 3 := by
    linarith [pow_le_pow_left₀ hr hrR 3, pow_le_pow_left₀ hs hsR 3]
  calc
    _ = (r - s) * (r ^ 3 + r ^ 2 * s + r * s ^ 2 + s ^ 3) := by ring
    _ ≤ (r - s) * (4 * R ^ 3) := mul_le_mul_of_nonneg_left sumBound (sub_nonneg.mpr hsr)
    _ = _ := by ring

private theorem abs_fourth_power_sub_le {r s R : ℝ}
    (hr : r ∈ Icc 0 R) (hs : s ∈ Icc 0 R) :
    |r ^ 4 - s ^ 4| ≤ 4 * R ^ 3 * |r - s| := by
  rcases le_total s r with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs.1 h 4))]
    exact fourth_power_sub_le hs.1 h hr.2
  · rw [abs_sub_comm r s, abs_sub_comm (r ^ 4) (s ^ 4),
      abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr.1 h 4))]
    exact fourth_power_sub_le hr.1 h hs.2

/-- Any nonnegative time window is bounded by integrating the nonnegative
pair error through a horizon containing both extinctions. -/
theorem integral_abs_stock_sub_le {rho c r s R a b : ℝ} (hrho : 0 ≤ rho) (hc : 0 < c)
    (hr : r ∈ Icc rho R) (hs : s ∈ Icc rho R) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, |stock rho c r t - stock rho c s t|) ≤ R ^ 3 / c * |r - s| := by
  let T := max b (extinction rho c R)
  have cover {x : ℝ} (hx : x ≤ R) : extinction rho c x ≤ T :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hx rho) hc.le).trans (le_max_right _ _)
  have pairIntegrable :=
    ((intervalIntegrable_stock rho c r 0 T).sub (intervalIntegrable_stock rho c s 0 T)).abs
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, |stock rho c r t - stock rho c s t| :=
      intervalIntegral.integral_mono_interval ha hab (le_max_left _ _)
        (ae_of_all _ fun _ => abs_nonneg _) pairIntegrable
    _ = |r ^ 4 - s ^ 4| / (4 * c) :=
      integral_abs_stock_sub hrho hc hr.1 hs.1 (cover hr.2) (cover hs.2)
    _ ≤ (4 * R ^ 3 * |r - s|) / (4 * c) :=
      div_le_div_of_nonneg_right
        (abs_fourth_power_sub_le ⟨hrho.trans hr.1, hr.2⟩ ⟨hrho.trans hs.1, hs.2⟩)
        (mul_nonneg (by norm_num) hc.le)
    _ = _ := by ring

/-- On a nondegenerate radius interval the uniform constant is already
sharp for a pair of single grains. -/
theorem sharp_integral_abs_stock_sub {rho c R K T : ℝ} (hrho : 0 ≤ rho)
    (hrhoR : rho < R) (hc : 0 < c) (hK : K < R ^ 3 / c)
    (coverR : extinction rho c R ≤ T) :
    ∃ s ∈ Ico rho R, K * |R - s| <
      ∫ t in (0 : ℝ)..T, |stock rho c R t - stock rho c s t| := by
  have hopen : IsOpen {x : ℝ | K * c < x ^ 3} :=
    isOpen_lt continuous_const (continuous_id.pow 3)
  obtain ⟨epsilon, hepsilon, hball⟩ :=
    Metric.isOpen_iff.mp hopen R ((lt_div_iff₀ hc).mp hK)
  let delta := min (epsilon / 2) ((R - rho) / 2)
  have hdelta : 0 < delta := lt_min (half_pos hepsilon) (half_pos (sub_pos.mpr hrhoR))
  let s := R - delta
  have hs : rho ≤ s := by
    dsimp [s, delta]
    linarith [min_le_right (epsilon / 2) ((R - rho) / 2)]
  have hsR : s < R := sub_lt_self _ hdelta
  have inside : s ∈ Metric.ball R epsilon := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsR.le)]
    dsimp [s, delta]
    linarith [min_le_left (epsilon / 2) ((R - rho) / 2)]
  have better : K < s ^ 3 / c := (lt_div_iff₀ hc).mpr (hball inside)
  have coverS : extinction rho c s ≤ T :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hsR.le rho) hc.le).trans coverR
  have hs0 := hrho.trans hs
  have middle₁ : s ^ 3 ≤ R ^ 2 * s := by
    rw [show s ^ 3 = s ^ 2 * s by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hsR.le 2) hs0
  have middle₂ : s ^ 3 ≤ R * s ^ 2 := by
    rw [show s ^ 3 = s * s ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hsR.le (pow_nonneg hs0 2)
  have lower : 4 * s ^ 3 ≤ R ^ 3 + R ^ 2 * s + R * s ^ 2 + s ^ 3 := by
    linarith [pow_le_pow_left₀ hs0 hsR.le 3]
  refine ⟨s, ⟨hs, hsR⟩, ?_⟩
  rw [integral_abs_stock_sub hrho hc hrhoR.le hs coverR coverS,
    abs_of_nonneg (sub_nonneg.mpr hsR.le),
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs0 hsR.le 4))]
  calc
    _ < s ^ 3 / c * (R - s) := mul_lt_mul_of_pos_right better (sub_pos.mpr hsR)
    _ = ((R - s) * (4 * s ^ 3)) / (4 * c) := by ring
    _ ≤ ((R - s) * (R ^ 3 + R ^ 2 * s + R * s ^ 2 + s ^ 3)) / (4 * c) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr hsR.le))
        (mul_nonneg (by norm_num) hc.le)
    _ = _ := by ring

section Population

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The weights of two finite populations are the exact marginals of the
same nonnegative array. In particular, their total weights agree. -/
structure Coupling (p : ι → ℝ) (q : κ → ℝ) where
  weight : ι → κ → ℝ
  nonnegative : ∀ i j, 0 ≤ weight i j
  left : ∀ i, ∑ j, weight i j = p i
  right : ∀ j, ∑ i, weight i j = q j

theorem Coupling.total_eq {p : ι → ℝ} {q : κ → ℝ} (C : Coupling p q) :
    ∑ i, p i = ∑ j, q j := by
  calc
    _ = ∑ i, ∑ j, C.weight i j := Finset.sum_congr rfl (fun i _ => (C.left i).symm)
    _ = ∑ j, ∑ i, C.weight i j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun j _ => C.right j)

def Coupling.cost {p : ι → ℝ} {q : κ → ℝ} (C : Coupling p q)
    (r : ι → ℝ) (s : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, C.weight i j * |r i - s j|

def inventory (rho c : ℝ) (r p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, p i * stock rho c (r i) t

private theorem intervalIntegrable_finite_sum {a b : ℝ} {f : ι → ℝ → ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i, f i t) volume a b := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ (fun i _ => h i)

theorem intervalIntegrable_inventory (rho c : ℝ) (r p : ι → ℝ) (a b : ℝ) :
    IntervalIntegrable (inventory rho c r p) volume a b :=
  intervalIntegrable_finite_sum fun i => (intervalIntegrable_stock rho c (r i) a b).const_mul (p i)

theorem Coupling.inventory_sub_eq {p : ι → ℝ} {q : κ → ℝ} (C : Coupling p q)
    (rho c : ℝ) (r : ι → ℝ) (s : κ → ℝ) (t : ℝ) :
    inventory rho c r p t - inventory rho c s q t =
      ∑ i, ∑ j, C.weight i j * (stock rho c (r i) t - stock rho c (s j) t) := by
  have left :
      (∑ i, ∑ j, C.weight i j * stock rho c (r i) t) = inventory rho c r p t := by
    simp_rw [← Finset.sum_mul, C.left, inventory]
  have right :
      (∑ i, ∑ j, C.weight i j * stock rho c (s j) t) = inventory rho c s q t := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, C.right, inventory]
  simp_rw [mul_sub, Finset.sum_sub_distrib, left, right]

theorem Coupling.abs_inventory_sub_le {p : ι → ℝ} {q : κ → ℝ} (C : Coupling p q)
    (rho c : ℝ) (r : ι → ℝ) (s : κ → ℝ) (t : ℝ) :
    |inventory rho c r p t - inventory rho c s q t| ≤
      ∑ i, ∑ j, C.weight i j * |stock rho c (r i) t - stock rho c (s j) t| := by
  rw [C.inventory_sub_eq rho c r s t]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl (fun j _ => by rw [abs_mul, abs_of_nonneg (C.nonnegative i j)]))

/-- The time-integrated inventory discrepancy of the two finite populations is
bounded by the supplied coupling cost. The horizon can stop before extinction. -/
theorem Coupling.integral_abs_inventory_sub_le {p : ι → ℝ} {q : κ → ℝ} (C : Coupling p q)
    {rho c R a b : ℝ} (hrho : 0 ≤ rho) (hc : 0 < c) {r : ι → ℝ} {s : κ → ℝ}
    (hr : ∀ i, r i ∈ Icc rho R) (hs : ∀ j, s j ∈ Icc rho R) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, |inventory rho c r p t - inventory rho c s q t|) ≤
      (R ^ 3 / c) * C.cost r s := by
  let pair (i : ι) (j : κ) (t : ℝ) := |stock rho c (r i) t - stock rho c (s j) t|
  have weightIntegrable (i : ι) (j : κ) :
      IntervalIntegrable (fun t => C.weight i j * pair i j t) volume a b :=
    (((intervalIntegrable_stock rho c (r i) a b).sub
      (intervalIntegrable_stock rho c (s j) a b)).abs).const_mul (C.weight i j)
  have rowIntegrable (i : ι) :
      IntervalIntegrable (fun t => ∑ j, C.weight i j * pair i j t) volume a b :=
    intervalIntegrable_finite_sum (weightIntegrable i)
  calc
    _ ≤ ∫ t in a..b, ∑ i, ∑ j, C.weight i j * pair i j t :=
      intervalIntegral.integral_mono_on hab
        (((intervalIntegrable_inventory rho c r p a b).sub
          (intervalIntegrable_inventory rho c s q a b)).abs)
        (intervalIntegrable_finite_sum rowIntegrable)
        (fun t _ => C.abs_inventory_sub_le rho c r s t)
    _ = ∑ i, ∑ j, C.weight i j * ∫ t in a..b, pair i j t := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => rowIntegrable i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => weightIntegrable i j)]
      exact Finset.sum_congr rfl (fun j _ => intervalIntegral.integral_const_mul _ _)
    _ ≤ ∑ i, ∑ j, C.weight i j * ((R ^ 3 / c) * |r i - s j|) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left
        (integral_abs_stock_sub_le hrho hc (hr i) (hs j) ha hab) (C.nonnegative i j)
    _ = _ := by simp only [Coupling.cost, Finset.mul_sum, mul_left_comm (R ^ 3 / c)]

def moment (r p : ι → ℝ) (k : ℕ) : ℝ := ∑ i, p i * r i ^ k

end Population

namespace MomentControl

def leftRadii : Fin 3 → ℝ := ![1, 3, 5]
def leftWeights : Fin 3 → ℝ := ![1, 6, 1]
def rightRadii : Fin 2 → ℝ := ![2, 4]
def rightWeights : Fin 2 → ℝ := ![4, 4]

/-- Matching moments through degree three leaves the reset inventory undetermined. -/
theorem matched_moments_distinct_inventory :
    (∀ k : Fin 4, moment leftRadii leftWeights k = moment rightRadii rightWeights k) ∧
      inventory (1 / 2) 1 leftRadii leftWeights 2 = 33 ∧
      inventory (1 / 2) 1 rightRadii rightWeights 2 = 32 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [moment, leftRadii, leftWeights, rightRadii, rightWeights,
      Fin.sum_univ_succ]
  · norm_num [inventory, stock, leftRadii, leftWeights, Fin.sum_univ_succ]
  · norm_num [inventory, stock, rightRadii, rightWeights, Fin.sum_univ_succ]

/-- The same moment match leaves the first extinction time undetermined. -/
theorem first_extinctions :
    IsLeast (Set.range fun i => extinction (1 / 2) 1 (leftRadii i)) (1 / 2) ∧
      IsLeast (Set.range fun j => extinction (1 / 2) 1 (rightRadii j)) (3 / 2) := by
  constructor
  · refine ⟨⟨0, by norm_num [extinction, leftRadii]⟩, ?_⟩
    rintro t ⟨i, rfl⟩
    fin_cases i <;> norm_num [extinction, leftRadii]
  · refine ⟨⟨0, by norm_num [extinction, rightRadii]⟩, ?_⟩
    rintro t ⟨j, rfl⟩
    fin_cases j <;> norm_num [extinction, rightRadii]

end MomentControl

end
end Navier.Semantics.DissolutionCompression

/--
info: 'Navier.Semantics.DissolutionCompression.integral_abs_stock_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DissolutionCompression.integral_abs_stock_sub

/--
info: 'Navier.Semantics.DissolutionCompression.sharp_integral_abs_stock_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DissolutionCompression.sharp_integral_abs_stock_sub

/--
info: 'Navier.Semantics.DissolutionCompression.Coupling.integral_abs_inventory_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DissolutionCompression.Coupling.integral_abs_inventory_sub_le

/--
info: 'Navier.Semantics.DissolutionCompression.MomentControl.matched_moments_distinct_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DissolutionCompression.MomentControl.matched_moments_distinct_inventory

/--
info: 'Navier.Semantics.DissolutionCompression.MomentControl.first_extinctions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DissolutionCompression.MomentControl.first_extinctions
