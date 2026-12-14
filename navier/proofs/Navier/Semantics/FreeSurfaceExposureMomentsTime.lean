import Navier.Semantics.FreeSurfaceExposureCovarianceCells
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Euler and Radau stage interpolants are quadratics in the cell's local
time; the shutter integral of a product of two is a fixed sum of nine coefficient products
against five exact power integrals in the clipped local times. A shutter is a finite union of
clipped cells with durations, whose weights `ν_c = dur_c / T` are derived, not stored. Its mean is
the `Weights` mean of cell means with masses `ν_c Δθ_c`, the cell law of
`FreeSurfaceExposureCovarianceCells`. Physical time: when cell `c` maps local time `θ` to
`origin c + dur_c θ` and the mapped clips have disjoint interiors inside `(a, b)` and total length
`b - a`, the shutter mean of a physical signal is its uniform average over `[a, b]`. -/

namespace Navier.Semantics.FreeSurfaceExposureMoments

open Navier.Semantics.FreeSurfaceExposureCovariance (Weights)
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-! ### Stage interpolants -/

/-- `u₀ + u₁ θ + u₂ θ²`. -/
def quadratic (u : Fin 3 → ℝ) (θ : ℝ) : ℝ := u 0 + u 1 * θ + u 2 * θ ^ 2

@[fun_prop] theorem quadratic_continuous (u : Fin 3 → ℝ) : Continuous (quadratic u) := by
  unfold quadratic
  fun_prop

/-- The body of `CatalogueObservation.Temporal.eulerHeight`. -/
def euler (a₀ a₁ θ : ℝ) : ℝ := (1 - θ) * a₀ + θ * a₁

/-- The body of `CatalogueObservation.Temporal.radauHeight` (nodes `0, 1/3, 1`). -/
def radau (a₀ a₁ a₂ θ : ℝ) : ℝ :=
  (1 - 4 * θ + 3 * θ ^ 2) * a₀ + (9 / 2) * θ * (1 - θ) * a₁ + (1 / 2) * θ * (3 * θ - 1) * a₂

def eulerCoefficients (a₀ a₁ : ℝ) : Fin 3 → ℝ := ![a₀, a₁ - a₀, 0]

def radauCoefficients (a₀ a₁ a₂ : ℝ) : Fin 3 → ℝ :=
  ![a₀, -4 * a₀ + 9 / 2 * a₁ - 1 / 2 * a₂, 3 * a₀ - 9 / 2 * a₁ + 3 / 2 * a₂]

theorem euler_eq (a₀ a₁ θ : ℝ) : euler a₀ a₁ θ = quadratic (eulerCoefficients a₀ a₁) θ := by
  simp [euler, quadratic, eulerCoefficients]
  ring

theorem radau_eq (a₀ a₁ a₂ θ : ℝ) :
    radau a₀ a₁ a₂ θ = quadratic (radauCoefficients a₀ a₁ a₂) θ := by
  simp [radau, quadratic, radauCoefficients]
  ring

theorem radau_nodes (a₀ a₁ a₂ : ℝ) :
    radau a₀ a₁ a₂ 0 = a₀ ∧ radau a₀ a₁ a₂ (1 / 3) = a₁ ∧ radau a₀ a₁ a₂ 1 = a₂ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [radau] <;> ring

/-! ### Exact shutter integrals -/

/-- Nine coefficient products into five degrees. -/
def productCoefficients (u v : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![u 0 * v 0, u 0 * v 1 + u 1 * v 0, u 0 * v 2 + u 1 * v 1 + u 2 * v 0,
    u 1 * v 2 + u 2 * v 1, u 2 * v 2]

theorem quadratic_mul (u v : Fin 3 → ℝ) (θ : ℝ) :
    quadratic u θ * quadratic v θ = ∑ l : Fin 5, productCoefficients u v l * θ ^ (l : ℕ) := by
  simp [quadratic, productCoefficients, Fin.sum_univ_five]
  ring

/-- `∫ θ in θ₀..θ₁, θ ^ l`. -/
def powerIntegral (θ₀ θ₁ : ℝ) (l : ℕ) : ℝ := (θ₁ ^ (l + 1) - θ₀ ^ (l + 1)) / (l + 1)

theorem integral_poly {n : ℕ} (e : Fin n → ℝ) (θ₀ θ₁ : ℝ) :
    ∫ θ in θ₀..θ₁, ∑ l : Fin n, e l * θ ^ (l : ℕ) = ∑ l : Fin n, e l * powerIntegral θ₀ θ₁ l := by
  rw [intervalIntegral.integral_finsetSum (f := fun (l : Fin n) θ => e l * θ ^ (l : ℕ)) fun l _ =>
    ((continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, powerIntegral]

theorem integral_quadratic (u : Fin 3 → ℝ) (θ₀ θ₁ : ℝ) :
    ∫ θ in θ₀..θ₁, quadratic u θ = ∑ l : Fin 3, u l * powerIntegral θ₀ θ₁ l := by
  have e : (fun θ => quadratic u θ) = fun θ => ∑ l : Fin 3, u l * θ ^ (l : ℕ) := by
    funext θ
    simp [quadratic, Fin.sum_univ_three]
  rw [e, integral_poly]

/-- (d) One cell: the shutter integral of a product of two stage quadratics. -/
theorem integral_quadratic_mul (u v : Fin 3 → ℝ) (θ₀ θ₁ : ℝ) :
    ∫ θ in θ₀..θ₁, quadratic u θ * quadratic v θ =
      ∑ l : Fin 5, productCoefficients u v l * powerIntegral θ₀ θ₁ l := by
  have e : (fun θ => quadratic u θ * quadratic v θ) =
      fun θ => ∑ l : Fin 5, productCoefficients u v l * θ ^ (l : ℕ) := by
    funext θ
    exact quadratic_mul u v θ
  rw [e, integral_poly]

/-- Physical time `t₀ + dur θ` against local time `θ` on one cell. -/
theorem cell_time_integral (f : ℝ → ℝ) (t₀ : ℝ) {dur : ℝ} (hdur : dur ≠ 0) (θ₀ θ₁ : ℝ) :
    ∫ t in t₀ + dur * θ₀..t₀ + dur * θ₁, f t = dur * ∫ θ in θ₀..θ₁, f (t₀ + dur * θ) := by
  have h := intervalIntegral.integral_comp_mul_add (a := θ₀) (b := θ₁) f hdur t₀
  simp only [smul_eq_mul] at h
  have e : (fun θ => f (t₀ + dur * θ)) = fun θ => f (dur * θ + t₀) := by
    funext θ
    rw [add_comm]
  rw [e, h, add_comm t₀, add_comm t₀, ← mul_assoc, mul_inv_cancel₀ hdur, one_mul]

/-! ### Shutters as weighted unions of clipped cells -/

/-- A duration-weighted mean over clipped cells: local times `[start c, stop c]`, durations
`dur c ≥ 0`, exposed time `T = Σ dur_c Δθ_c > 0`. Weights are not data: `weight` derives
`ν_c = dur_c / T`. Under a physical-time witness `Partitions` the mean is the uniform average over
the exposure interval (`Partitions.mean_eq`); without one it is only the weighted mean. -/
structure Shutter (κ : Type*) [Fintype κ] where
  start : κ → ℝ
  stop : κ → ℝ
  dur : κ → ℝ
  ordered : ∀ c, start c ≤ stop c
  dur_nonneg : ∀ c, 0 ≤ dur c
  exposed : 0 < ∑ c, dur c * (stop c - start c)

namespace Shutter

variable {κ : Type*} [Fintype κ] (S : Shutter κ)

/-- `ν_c = dur_c / T`, `T = Σ dur_c Δθ_c`. -/
def weight (c : κ) : ℝ := S.dur c / ∑ c', S.dur c' * (S.stop c' - S.start c')

theorem nonneg (c : κ) : 0 ≤ S.weight c := div_nonneg (S.dur_nonneg c) S.exposed.le

/-- `Σ ν_c Δθ_c = 1`. -/
theorem total : ∑ c, S.weight c * (S.stop c - S.start c) = 1 := by
  simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_self S.exposed.ne'

/-- `Σ_c ν_c ∫_{θ₀,c}^{θ₁,c} f c θ dθ`. -/
def mean (f : κ → ℝ → ℝ) : ℝ := ∑ c, S.weight c * ∫ θ in S.start c..S.stop c, f c θ

/-- The shutter of clipped local times and durations: the constructor. -/
def ofDurations (start stop dur : κ → ℝ) (ordered : ∀ c, start c ≤ stop c)
    (positive : ∀ c, 0 ≤ dur c) (exposed : 0 < ∑ c, dur c * (stop c - start c)) : Shutter κ :=
  ⟨start, stop, dur, ordered, positive, exposed⟩

/-- The masses `ν_c Δθ_c` as `Weights`, the cell law's input. -/
def cells : Weights κ where
  p c := S.weight c * (S.stop c - S.start c)
  nonneg c := mul_nonneg (S.nonneg c) (sub_nonneg.mpr (S.ordered c))
  total := S.total

def cellMean (c : κ) (f : ℝ → ℝ) : ℝ :=
  (S.stop c - S.start c)⁻¹ * ∫ θ in S.start c..S.stop c, f θ

/-- The shutter mean is the cell-weighted mean of cell means; empty cells contribute zero. -/
theorem mean_eq_cells (f : κ → ℝ → ℝ) : S.mean f = S.cells.mean fun c => S.cellMean c (f c) := by
  simp only [mean, Weights.mean, cells, cellMean]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : S.stop c - S.start c = 0
  · have he : S.stop c = S.start c := by linarith
    rw [he, intervalIntegral.integral_same]
    simp
  · rw [mul_assoc, ← mul_assoc (S.stop c - S.start c), mul_inv_cancel₀ h, one_mul]

theorem mean_const (a : ℝ) : S.mean (fun _ _ => a) = a := by
  simp only [mean, intervalIntegral.integral_const, smul_eq_mul]
  calc ∑ c, S.weight c * ((S.stop c - S.start c) * a) =
      (∑ c, S.weight c * (S.stop c - S.start c)) * a := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = a := by rw [S.total, one_mul]

/-- (d) Union of cells: `B̄ = Σ_c ν_c Σ_l e_l (θ₁,c^(l+1) - θ₀,c^(l+1)) / (l + 1)`. -/
theorem mean_quadratic_mul (u v : κ → Fin 3 → ℝ) :
    S.mean (fun c θ => quadratic (u c) θ * quadratic (v c) θ) =
      ∑ c, S.weight c * ∑ l : Fin 5,
        productCoefficients (u c) (v c) l * powerIntegral (S.start c) (S.stop c) l := by
  simp only [mean, integral_quadratic_mul]

theorem mean_quadratic (u : κ → Fin 3 → ℝ) :
    S.mean (fun c θ => quadratic (u c) θ) =
      ∑ c, S.weight c * ∑ l : Fin 3, u c l * powerIntegral (S.start c) (S.stop c) l := by
  simp only [mean, integral_quadratic]

/-! ### Physical time -/

section Physical

open MeasureTheory Set Function

/-- Physical start `origin c + dur_c θ₀,c` of clip `c`. -/
def physStart (origin : κ → ℝ) (c : κ) : ℝ := origin c + S.dur c * S.start c

/-- Physical stop `origin c + dur_c θ₁,c` of clip `c`. -/
def physStop (origin : κ → ℝ) (c : κ) : ℝ := origin c + S.dur c * S.stop c

theorem physStart_le_physStop (origin : κ → ℝ) (c : κ) :
    S.physStart origin c ≤ S.physStop origin c := by
  have := mul_le_mul_of_nonneg_left (S.ordered c) (S.dur_nonneg c)
  unfold physStart physStop
  linarith

/-- Physical-time witness: cell `c` maps local time `θ` to `origin c + dur_c θ`; the open mapped
clips lie in `(a, b)` and are pairwise disjoint, and the clip lengths sum to `b - a`. A clip of zero
length (zero duration or `start c = stop c`) meets the first two vacuously. -/
structure Partitions (origin : κ → ℝ) (a b : ℝ) : Prop where
  inside : ∀ c, Ioo (S.physStart origin c) (S.physStop origin c) ⊆ Ioo a b
  disjoint : Pairwise (Disjoint on fun c => Ioo (S.physStart origin c) (S.physStop origin c))
  length : ∑ c, S.dur c * (S.stop c - S.start c) = b - a

variable {S}

/-- Under a partition witness the shutter mean of a physical signal `F`, interval integrable on
`[a, b]`, is its uniform average over `[a, b]`. -/
theorem Partitions.mean_eq {origin : κ → ℝ} {a b : ℝ} (h : S.Partitions origin a b) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume a b) :
    S.mean (fun c θ => F (origin c + S.dur c * θ)) = (b - a)⁻¹ * ∫ t in a..b, F t := by
  have hab : a < b := by have := S.exposed; linarith [h.length]
  have cell : ∀ c, S.dur c * ∫ θ in S.start c..S.stop c, F (origin c + S.dur c * θ) =
      ∫ t in Ioc (S.physStart origin c) (S.physStop origin c), F t := by
    intro c
    rw [← intervalIntegral.integral_of_le (S.physStart_le_physStop origin c)]
    by_cases hd : S.dur c = 0
    · simp [physStart, physStop, hd]
    · exact (cell_time_integral F (origin c) hd _ _).symm
  have hd : Pairwise (Disjoint on fun c => Ioc (S.physStart origin c) (S.physStop origin c)) := by
    intro c d hcd
    have := h.disjoint hcd
    simp only [Function.onFun] at this ⊢
    rw [Set.Ioo_disjoint_Ioo] at this
    exact Set.Ioc_disjoint_Ioc.mpr this
  have hsub : ⋃ c, Ioc (S.physStart origin c) (S.physStop origin c) ⊆ Ioc a b := by
    refine iUnion_subset fun c => ?_
    rcases (S.physStart_le_physStop origin c).lt_or_eq with hlt | heq
    · have := (Set.Ioo_subset_Ioo_iff hlt).mp (h.inside c)
      exact Ioc_subset_Ioc this.1 this.2
    · rw [heq, Ioc_self]
      exact empty_subset _
  have hint : IntegrableOn F (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hF
  have hU := integral_iUnion (fun c => measurableSet_Ioc) hd (hint.mono_set hsub)
  rw [tsum_fintype] at hU
  have hvol : volume (Ioc a b) ≤
      volume (⋃ c, Ioc (S.physStart origin c) (S.physStop origin c)) := by
    rw [measure_iUnion hd (fun c => measurableSet_Ioc), tsum_fintype, Real.volume_Ioc]
    simp only [Real.volume_Ioc]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ =>
      sub_nonneg.mpr (S.physStart_le_physStop origin c)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [← h.length]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold physStart physStop
    ring
  have hae := ae_eq_of_subset_of_measure_ge hsub hvol
    (MeasurableSet.iUnion fun c => measurableSet_Ioc).nullMeasurableSet measure_Ioc_lt_top.ne
  rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set hae, hU]
  simp only [mean, weight, h.length, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← cell c]
  ring

end Physical

end Shutter

end
end Navier.Semantics.FreeSurfaceExposureMoments

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.quadratic_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.quadratic_continuous

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.euler_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.euler_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.radau_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.radau_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.radau_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.radau_nodes

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.quadratic_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.quadratic_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.integral_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.integral_poly

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.integral_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.integral_quadratic

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.integral_quadratic_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.integral_quadratic_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.cell_time_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.cell_time_integral

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.total

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_eq_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_eq_cells

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_const

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_quadratic_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_quadratic_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_quadratic

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.physStart_le_physStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.physStart_le_physStop

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.Partitions.mean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.Partitions.mean_eq
