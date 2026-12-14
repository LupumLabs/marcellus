import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.Core
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Geometry

/-! Source-bound specialization with the original five physical cells, their broken L²
metric, the genuine weak projection, and multiplication by q(x,y)=(1+y)/2. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.FiveCell

noncomputable section
open Submodule MeasureTheory RangeCertificate RectangularSweep
open RectangularSweep.Reflection (square)
open RectangularSweep.RT0Weak (weakKernel)
open DegreeEdgeTransport

abbrev trial (k : ℕ) := (evaluate k).range

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) := Submodule.finiteDimensional_inf_left _ _

/-- Each lower trial mode lives on the same original cell and has the same two degrees after
increasing the cap. The inclusion carries every polynomial on the intact coarse cell. -/
theorem trial_mono {k l : ℕ} (hkl : k ≤ l) : trial k ≤ trial l := by
  have hm (s : Slot k) : basisField s ∈ trial l := by
    obtain ⟨i,d⟩ := s
    rcases d with ⟨a,b⟩ | ⟨a,b⟩
    · let t : Slot l := ⟨i, .inl (⟨a.val, by have := a.isLt; omega⟩, ⟨b.val, by have := b.isLt; omega⟩)⟩
      refine ⟨Pi.single t 1, ?_⟩
      rw [evaluate, Fintype.linearCombination_apply_single, one_smul]
      rfl
    · let t : Slot l := ⟨i, .inr (⟨a.val, by have := a.isLt; omega⟩, ⟨b.val, by have := b.isLt; omega⟩)⟩
      refine ⟨Pi.single t 1, ?_⟩
      rw [evaluate, Fintype.linearCombination_apply_single, one_smul]
      rfl
  rintro y ⟨x,rfl⟩
  rw [evaluate, Fintype.linearCombination_apply]
  exact (trial l).sum_mem (fun s _ => (trial l).smul_mem _ (hm s))

/-- Zero, one, and the midpoint are in physical coordinates. -/
private theorem ordinate (i : Cell) : ∀ᵐ z ∂volume.restrict (square i).cell, z.im ∈ Set.Icc 0 1 := by
  have hm : MeasurableSet (square i).cell :=
    (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable
  filter_upwards [ae_restrict_mem hm] with z hz
  have hy : (square i).bottom < z.im ∧ z.im ≤ (square i).top := hz.2
  have bound : 0 ≤ (square i).bottom ∧ (square i).top ≤ 1 := by
    fin_cases i <;> norm_num [square, FrozenTrace.Square.top]
  exact ⟨bound.1.trans hy.1.le, hy.2.trans bound.2⟩

private def q (z : ℂ) : ℝ := (1+z.im)/2

private theorem q_mem (i : Cell) : MemLp q ⊤ (volume.restrict (square i).cell) := by
  apply memLp_top_of_bound (show Continuous q by unfold q; fun_prop).aestronglyMeasurable 1
  filter_upwards [ordinate i] with z hz
  change ‖(1+z.im)/2‖ ≤ 1
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hz.1, hz.2]

private def raw (u : PatchField) : PatchField :=
  WithLp.toLp 2 fun i => ((Lp.memLp (u i)).smul (r := 2) (q_mem i)).toLp _

private theorem raw_ae (u : PatchField) (i : Cell) :
    ⇑(raw u i) =ᵐ[volume.restrict (square i).cell] fun z => q z • (u i z) :=
  ((Lp.memLp (u i)).smul (r := 2) (q_mem i)).coeFn_toLp

private theorem patch_bound (u v : PatchField) {d : ℝ} (hd : 0 ≤ d) (cell : ∀ i, ‖v i‖ ≤ d*‖u i‖) :
    ‖v‖ ≤ d*‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2 _ v, PiLp.norm_sq_eq_of_L2 _ u, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (cell i) 2

private theorem raw_norm (u : PatchField) : ‖raw u‖ ≤ 1*‖u‖ := by
  apply patch_bound u (raw u) zero_le_one
  intro i
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [raw_ae u i, ordinate i] with z h hz
  rw [h, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (norm_nonneg _)
  all_goals unfold q; linarith [hz.1,hz.2]

private def rawLinear : PatchField →ₗ[ℝ] PatchField where
  toFun := raw
  map_add' u v := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [raw_ae (u+v) i, raw_ae u i, raw_ae v i, Lp.coeFn_add (u i) (v i),
      Lp.coeFn_add (raw u i) (raw v i)] with z huv hu hv hsum hsum'
    change (raw (u+v) i) z = (raw u i + raw v i) z
    rw [huv, PiLp.add_apply, hsum, hsum', Pi.add_apply, Pi.add_apply, hu, hv, smul_add]
  map_smul' r u := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [raw_ae (r•u) i, raw_ae u i, Lp.coeFn_smul r (u i),
      Lp.coeFn_smul r (raw u i)] with z hru hu hs hs'
    change (raw (r•u) i) z = (r • raw u i) z
    rw [hru, PiLp.smul_apply, hs, hs', Pi.smul_apply, Pi.smul_apply, hu, smul_comm r]

/-- Multiplication by the single physical window on the five L² classes. -/
def cutoff : PatchField →L[ℝ] PatchField := rawLinear.mkContinuous 1 raw_norm

theorem cutoff_ae (u : PatchField) (i : Cell) :
    ⇑(cutoff u i) =ᵐ[volume.restrict (square i).cell] fun z => ((1+z.im)/2) • (u i z) := raw_ae u i

theorem cutoff_norm : ‖cutoff‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound cutoff zero_le_one raw_norm

theorem cutoff_centered : ‖cutoff - (3/4 : ℝ) • ContinuousLinearMap.id ℝ PatchField‖ ≤ 1/4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  apply patch_bound u _ (by norm_num)
  intro i
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cutoff_ae u i, ordinate i, Lp.coeFn_sub (cutoff u i) ((3/4 : ℝ) • u i),
    Lp.coeFn_smul (3/4 : ℝ) (u i)] with z h hz hsub hs
  change ‖(cutoff u i - (3/4 : ℝ) • u i) z‖ ≤ _
  rw [hsub, Pi.sub_apply, h, hs, Pi.smul_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (norm_nonneg _)
  all_goals linarith [hz.1,hz.2]

/-- The actual finite physical weak compression and the specified exact band. -/
def operator (k : ℕ) := physical (nativeQuotient k) weakKernelᗮ

def selected := space (operator 320) (1/20) (2299/10000)

/-- The three independently replayable moment inequalities imply an interior physical
eigenvalue and nonemptiness of the entire registered degree-320 band. -/
theorem nonempty (u : nativeQuotient 320) (hu : u ≠ 0) {s g : PatchField}
    (hs : s ∈ weakKernel) (hg : g ∈ weakKernelᗮ)
    (energy : ‖(u : PatchField)-s‖^2 ≤ (11393/50000)*‖u‖^2)
    (polynomial : ‖(trial 320).starProjection ((1-11393/50000 : ℝ) • (u : PatchField)-s)‖^2 ≤ (3/1000)^2*‖u‖^2)
    (reconstruction : ‖(u : PatchField)-s-g‖^2 ≤ (151/10000)^2*‖u‖^2) :
    (∃ μ : ℝ, μ ∈ Set.Ioo (1/20) (2299/10000) ∧ Module.End.HasEigenvalue (operator 320).toLinearMap μ) ∧
      selected ≠ ⊥ :=
  experiment_nonempty (trial 320) (nativeSpace 320) weakKernelᗮ inf_le_left
    (inf_le_right.trans weakKernel.le_orthogonal_orthogonal) u hu (weakKernel.le_orthogonal_orthogonal hs) hg
    energy polynomial reconstruction

/-- The original degree-319/320/321 flag and actual affine multiplier on the whole exact
selected space. All four enclosures are in the physical squared L² norm. -/
theorem intervals {u : nativeQuotient 320} (hu : u ∈ selected) (hn : ‖u‖ = 1) :
    ‖band (trial 319) (trial 320) (u : PatchField)‖^2 ∈ Set.Icc 0 1 ∧
    ‖band (trial 320) (trial 321) (weakKernelᗮ.starProjection (u : PatchField))‖^2 ∈ Set.Icc 0 (17704599/100000000) ∧
    ‖(nativeSpace 320).starProjection (cutoff (u : PatchField))‖^2 ∈ Set.Icc 0 (1/16) ∧
    ‖(nativeQuotient 320).starProjection (cutoff (u : PatchField))‖^2 ∈ Set.Icc (1/4) 1 := by
  have h := experiment_intervals (trial 319) (trial 320) (trial 321) (nativeSpace 320) weakKernelᗮ
    (trial_mono (show 320 ≤ 321 by decide)) cutoff cutoff_centered cutoff_norm hu hn
  exact ⟨h.1,h.2.1,h.2.2.2⟩

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.FiveCell
