import Mhd.Hall.HallGuideStress
import Mhd.Hall.HallSpectralTail
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The current norm of the compressed native Hall guide operator

The full forward-difference energy is the sum of the squared backward curl and
forward divergence in the native volume metric. Hence on exact face fields the
three forward differences measure precisely the current, both before and after
applying the compressed Riesz operator.
-/

namespace Mhd.HallGuideCurrentBound

open HallAdjoint (Triple)
open HallAdjoint.Periodic (Field)
open HallGuideCovariance
open HallGuideStress (axisWrap axisSpacing axisWrap_commute)
open HallMidpoint (nativeSize_nonneg nativeSize_sq)
open HallSpectralTail (currentSize)
open HallTerminalObservation (nativeSize)
open NativeHallGuide

noncomputable section

variable {Site : Type*}

/-- Apply the forward difference to every component at the same anchor. -/
def densityDifference (s : Equiv.Perm Site) (d : ℝ) (v : Density Site) : Density Site :=
  d⁻¹ • (v ∘ s - v)

private theorem densityDifference_components (s : Equiv.Perm Site) (d : ℝ) (v : Density Site) :
    densityDifference s d v = Field.ofComponents (forwardDifference s d v.x)
      (forwardDifference s d v.y) (forwardDifference s d v.z) := rfl

private theorem current_components (m : Grid Site) (v : Density Site) :
    current m v = Field.ofComponents
      (backwardDifference m.wraps.y m.spacing.2.1 v.z - backwardDifference m.wraps.z m.spacing.2.2 v.y)
      (backwardDifference m.wraps.z m.spacing.2.2 v.x - backwardDifference m.wraps.x m.spacing.1 v.z)
      (backwardDifference m.wraps.x m.spacing.1 v.y - backwardDifference m.wraps.y m.spacing.2.1 v.x) := rfl

/-- Every native axis translation commutes with all the grid wraps. -/
theorem axisCommutes (m : Grid Site) (i : Fin 3) : CommutesWithWraps m (axisWrap m i) :=
  ⟨axisWrap_commute m i 0, axisWrap_commute m i 1, axisWrap_commute m i 2⟩

/-- The physical forward difference along an axis, restricted to exact curls. -/
def axisDifference (m : Grid Site) (i : Fin 3) : Module.End ℝ (exactSector m) :=
  exactForwardDifference (axisCommutes m i) (axisSpacing m i)

theorem axisDifference_coe (m : Grid Site) (i : Fin 3) (v : exactSector m) :
    (axisDifference m i v).val = densityDifference (axisWrap m i) (axisSpacing m i) v := rfl

variable [Fintype Site]

/-- Two periodic summations by parts exchange the two directions in a mixed
backward-difference product, leaving a forward difference on each operand. -/
private theorem backward_pair_exchange {s t : Equiv.Perm Site} (h : Commute s t)
    (d e : ℝ) (f g : Site → ℝ) :
    scalarPair (backwardDifference s d f) (backwardDifference t e g) =
      scalarPair (forwardDifference t e f) (forwardDifference s d g) := by
  simp only [backwardDifference, LinearMap.neg_apply, scalarPair_neg_left, scalarPair_neg_right,
    neg_neg]
  rw [difference_adjoint t.symm, Equiv.symm_symm, difference_adjoint s]
  exact congrArg (fun a ↦ scalarPair a g)
    (DFunLike.congr_fun (difference_commute h.inv_left.symm e d).eq f)

/-- The volume-weighted discrete div–curl identity for every native face field.
The divergence contribution uses the same cell volume as the vector norms. -/
theorem sum_directional_sq_eq_current_add_divergence (m : Grid Site) (v : Density Site) :
    nativeSize m (densityDifference m.wraps.x m.spacing.1 v) ^ 2 +
      nativeSize m (densityDifference m.wraps.y m.spacing.2.1 v) ^ 2 +
      nativeSize m (densityDifference m.wraps.z m.spacing.2.2 v) ^ 2 =
    currentSize m v ^ 2 + m.volume * scalarPair (divergence m v) (divergence m v) := by
  simp only [currentSize, nativeSize_sq, metricPair_components, densityDifference_components,
    current_components, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    divergence, scalarPair_sub_left, scalarPair_sub_right, scalarPair_add_left, scalarPair_add_right,
    backward_pair_exchange (Commute.refl m.wraps.x), backward_pair_exchange (Commute.refl m.wraps.y),
    backward_pair_exchange (Commute.refl m.wraps.z), backward_pair_exchange m.wraps.xy,
    backward_pair_exchange m.wraps.xy.symm, backward_pair_exchange m.wraps.xz,
    backward_pair_exchange m.wraps.xz.symm, backward_pair_exchange m.wraps.yz,
    backward_pair_exchange m.wraps.yz.symm]
  ring

/-- On exact curls the three squared forward-difference norms sum to the
squared native current norm. This includes grids with coincident neighbors. -/
theorem sum_forwardDifference_sq_eq_currentSize_sq (m : Grid Site) (v : exactSector m) :
    (∑ i, nativeSize m (axisDifference m i v) ^ 2) = currentSize m v ^ 2 := by
  obtain ⟨a, ha⟩ := v.property
  have closed : divergence m v = 0 := ha ▸ divergence_curl m a
  rw [Fin.sum_univ_three]
  refine (sum_directional_sq_eq_current_add_divergence m v.val).trans ?_
  simp [closed, scalarPair]

/-- A bound for the compressed operator transports unchanged to the translated
coefficient by the volume isometry on exact curls. -/
theorem translated_operator_le {m : Grid Site} {k : Site → ℝ} {guide : Triple} {L : ℝ}
    {s : Equiv.Perm Site} (hs : CommutesWithWraps m s)
    (hbase : ∀ v : exactSector m,
      nativeSize m (nativeGuideOperator m k guide v) ≤ L * nativeSize m v)
    (v : exactSector m) :
    nativeSize m (nativeGuideOperator m (k ∘ s) guide v) ≤ L * nativeSize m v := by
  obtain ⟨w, rfl⟩ := (translateExact hs).surjective v
  rw [nativeGuideOperator_translate]
  change nativeSize m ((nativeGuideOperator m k guide w).val ∘ s) ≤ L * nativeSize m (w.val ∘ s)
  simpa only [nativeSize_translate] using hbase w

/-- Take the Euclidean norm of componentwise affine bounds using the direct
sum triangle inequality, keeping the full length of the coefficient vector. -/
private theorem euclidean_affine_bound {ι : Type*} [Fintype ι] (w u A : ι → ℝ) {L F : ℝ}
    (hL : 0 ≤ L) (hF : 0 ≤ F) (hw₀ : ∀ i, 0 ≤ w i)
    (hw : ∀ i, w i ≤ L * u i + F * A i) :
    Real.sqrt (∑ i, w i ^ 2) ≤
      L * Real.sqrt (∑ i, u i ^ 2) + Real.sqrt (∑ i, A i ^ 2) * F := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 A
  calc
    _ ≤ ‖L • x + F • a‖ := by
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, a, PiLp.toLp_apply,
        Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (hw₀ i) (hw i) 2
    _ ≤ ‖L • x‖ + ‖F • a‖ := norm_add_le _ _
    _ = _ := by
      simp only [norm_smul, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
        abs_of_nonneg hL, abs_of_nonneg hF, x, a, mul_comm F]

/-- Differentiating the compressed output gives one translated-coefficient
term and one coefficient-difference term per native axis. The latter terms
contribute the Euclidean norm of their three volume-norm bounds. -/
theorem nativeGuideOperator_current_le {m : Grid Site} {k : Site → ℝ} {guide : Triple}
    {L : ℝ} {A : Fin 3 → ℝ} (hL : 0 ≤ L)
    (hbase : ∀ v : exactSector m,
      nativeSize m (nativeGuideOperator m k guide v) ≤ L * nativeSize m v)
    (hdiff : ∀ i (v : exactSector m),
      nativeSize m (nativeGuideOperator m (forwardDifference (axisWrap m i) (axisSpacing m i) k)
        guide v) ≤ A i * nativeSize m v) (v : exactSector m) :
    currentSize m (nativeGuideOperator m k guide v) ≤
      L * currentSize m v + Real.sqrt (∑ i, A i ^ 2) * nativeSize m v := by
  let n (u : exactSector m) (i : Fin 3) := nativeSize m (axisDifference m i u)
  have step (i : Fin 3) : n (nativeGuideOperator m k guide v) i ≤
      L * n v i + nativeSize m v * A i := by
    change nativeSize m (exactForwardDifference (axisCommutes m i) (axisSpacing m i)
      (nativeGuideOperator m k guide v)) ≤ _
    rw [nativeGuideOperator_forwardDifference]
    exact (nativeSize_add_le m _ _).trans (add_le_add
      (translated_operator_le (axisCommutes m i) hbase _) ((hdiff i v).trans_eq (mul_comm _ _)))
  have hn (u : exactSector m) : Real.sqrt (∑ i, n u i ^ 2) = currentSize m u := by
    rw [show (∑ i, n u i ^ 2) = currentSize m u ^ 2 from sum_forwardDifference_sq_eq_currentSize_sq m u,
      Real.sqrt_sq (nativeSize_nonneg m _)]
  simpa only [hn] using euclidean_affine_bound (n (nativeGuideOperator m k guide v)) (n v) A
    hL (nativeSize_nonneg m v) (fun i ↦ nativeSize_nonneg m _) step

/-- A positive lower current gap on exact curls absorbs the field norm into
the homogeneous bound needed for the sharp spectral tail. -/
theorem nativeGuideOperator_current_le_of_gap {m : Grid Site} {k : Site → ℝ} {guide : Triple}
    {L σ : ℝ} {A : Fin 3 → ℝ} (hL : 0 ≤ L)
    (hbase : ∀ v : exactSector m,
      nativeSize m (nativeGuideOperator m k guide v) ≤ L * nativeSize m v)
    (hdiff : ∀ i (v : exactSector m),
      nativeSize m (nativeGuideOperator m (forwardDifference (axisWrap m i) (axisSpacing m i) k)
        guide v) ≤ A i * nativeSize m v)
    (hσ : 0 < σ) (hgap : ∀ v : exactSector m, σ * nativeSize m v ≤ currentSize m v)
    (v : exactSector m) :
    currentSize m (nativeGuideOperator m k guide v) ≤
      (L + Real.sqrt (∑ i, A i ^ 2) / σ) * currentSize m v := by
  have hv : nativeSize m v ≤ currentSize m v / σ :=
    (le_div_iff₀ hσ).2 ((mul_comm _ _).trans_le (hgap v))
  calc
    _ ≤ _ := nativeGuideOperator_current_le hL hbase hdiff v
    _ ≤ L * currentSize m v + Real.sqrt (∑ i, A i ^ 2) * (currentSize m v / σ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)) _
    _ = _ := by ring

end

/-- info: 'Mhd.HallGuideCurrentBound.sum_directional_sq_eq_current_add_divergence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_directional_sq_eq_current_add_divergence

/-- info: 'Mhd.HallGuideCurrentBound.sum_forwardDifference_sq_eq_currentSize_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_forwardDifference_sq_eq_currentSize_sq

/-- info: 'Mhd.HallGuideCurrentBound.nativeGuideOperator_current_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeGuideOperator_current_le

/-- info: 'Mhd.HallGuideCurrentBound.nativeGuideOperator_current_le_of_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeGuideOperator_current_le_of_gap

end Mhd.HallGuideCurrentBound
