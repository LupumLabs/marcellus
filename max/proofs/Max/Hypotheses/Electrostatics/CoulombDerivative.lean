import Max.Hypotheses.Electrostatics.Coulomb
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The fixed-strength spatial derivative of the Coulomb field -/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false
noncomputable section
open scoped Topology

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem hasStrictFDerivAt_weight (p : ι → V) (q : ι → ℝ) (x : V) (i : ι)
    (away : x ≠ p i) :
    HasStrictFDerivAt (fun y => weight p q y i)
      ((-(3 * q i) / dist x (p i) ^ 5) • innerSL ℝ (x - p i)) x := by
  have hd := (dist_pos.mpr away).ne'
  have hs := (hasStrictFDerivAt_norm_sq (x - p i)).comp x
    ((hasStrictFDerivAt_id (𝕜 := ℝ) x).sub_const (p i))
  have hn := hs.sqrt (by simpa [Function.comp_def, ← dist_eq_norm] using pow_ne_zero 2 hd)
  simp only [id_eq, Real.sqrt_sq dist_nonneg, ← dist_eq_norm] at hn
  have h := (hasStrictDerivAt_const (dist x (p i)) (q i)).div
    (hasStrictDerivAt_pow 3 _) (pow_ne_zero 3 hd)
  convert! (h.comp_hasStrictFDerivAt x hn) using 1
  ext v
  simp
  field_simp

variable [Fintype ι]

def jacobian (p : ι → V) (q : ι → ℝ) (x : V) : V →L[ℝ] V :=
  ∑ i, (weight p q x i • ContinuousLinearMap.id ℝ V -
    (3 * q i / dist x (p i) ^ 5) • (innerSL ℝ (x - p i)).smulRight (x - p i))

theorem jacobian_apply (p : ι → V) (q : ι → ℝ) (x v : V) :
    jacobian p q x v = ∑ i, ((q i / dist x (p i) ^ 3) • v -
      (3 * q i / dist x (p i) ^ 5 * inner ℝ (x - p i) v) • (x - p i)) := by
  simp [jacobian, weight, smul_smul, inner_sub_left]

variable {p : ι → V} {q : ι → ℝ} {x : V}

theorem hasStrictFDerivAt_field (away : ∀ i, x ≠ p i) :
    HasStrictFDerivAt (field p q) (jacobian p q x) x := by
  have h := HasStrictFDerivAt.sum (u := Finset.univ) fun i _ =>
    (hasStrictFDerivAt_weight p q x i (away i)).smul
      ((hasStrictFDerivAt_id (𝕜 := ℝ) x).sub_const (p i))
  convert h using 1
  · ext y
    simp [field]
  · apply Finset.sum_congr rfl
    intro i _
    ext v
    simp only [sub_eq_add_neg, neg_div, add_apply,
      neg_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_smul, neg_smul, smul_eq_mul, id_eq]

theorem fderiv_field (away : ∀ i, x ≠ p i) :
    fderiv ℝ (field p q) x = jacobian p q x :=
  (hasStrictFDerivAt_field away).hasFDerivAt.fderiv

def axialField (p : ι → V) (q : ι → ℝ) (e : V) (z : ℝ) :=
  inner ℝ e (field p q (z • e))

theorem hasDerivAt_axialField {e : V} {z : ℝ} (away : ∀ i, z • e ≠ p i) :
    HasDerivAt (axialField p q e) (inner ℝ e (jacobian p q (z • e) e)) z := by
  have h := (hasStrictFDerivAt_field (q := q) away).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id' z).smul_const e)
  simpa [axialField, Function.comp_def] using! (hasDerivAt_const z e).inner ℝ h

def Nondegenerate (p : ι → V) (q : ι → ℝ) (x : V) : Prop :=
  Equilibrium p q x ∧ Function.Bijective (fderiv ℝ (field p q) x)

theorem Nondegenerate.isolated [FiniteDimensional ℝ V] (h : Nondegenerate p q x) :
    ∀ᶠ y in 𝓝 x, field p q y = 0 → y = x := by
  haveI := FiniteDimensional.complete ℝ V
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ (field p q) x)
    (LinearMap.ker_eq_bot.mpr h.2.1) (LinearMap.range_eq_top.mpr h.2.2)
  have hd : HasStrictFDerivAt (field p q) (L : V →L[ℝ] V) x := by
    change HasStrictFDerivAt _ (fderiv ℝ (field p q) x) _
    rw [fderiv_field h.1.1]
    exact hasStrictFDerivAt_field h.1.1
  filter_upwards [hd.eventually_left_inverse] with y hy hz
  rw [← h.1.2] at hz
  exact hy.symm.trans (by rw [hz, hd.localInverse_apply_image])

/-- A diagonal spatial derivative is invertible exactly when all entries are nonzero. -/
theorem bijective_iff_diagonal {κ : Type*} [Fintype κ]
    {D : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ} {d : κ → ℝ}
    (hd : ∀ v i, D v i = d i * v i) : Function.Bijective D ↔ ∀ i, d i ≠ 0 := by
  constructor
  · intro h i hi
    obtain ⟨v, hv⟩ := h.2 (WithLp.toLp 2 fun _ => (1 : ℝ))
    have he := hd v i
    rw [hv, hi, zero_mul] at he
    exact one_ne_zero he
  · intro h
    have hinj : Function.Injective D := by
      intro v w he
      ext i
      apply mul_left_cancel₀ (h i)
      rw [← hd, ← hd, he]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj⟩

end
end Max.Hypotheses.Electrostatics
