import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorReplay
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stationary activity and cap contact for generator rows -/

namespace Max.RemeshingQuadraticEnvelope

open Filter Matrix
open scoped BigOperators Matrix Topology

set_option autoImplicit false

variable {ι P : Type*} [Fintype ι]

private theorem eval_line (a : Form ι) (z v : ι → ℝ) (t : ℝ) :
    eval a (z + t • v) = eval a z + t *
      (v ⬝ᵥ (a.map (Rat.castHom ℝ) *ᵥ z) + z ⬝ᵥ (a.map (Rat.castHom ℝ) *ᵥ v)) +
      (t * t) * eval a v := by
  simp only [eval, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private theorem continuous_form_eval (a : Form ι) : Continuous (eval a) := by
  unfold eval
  fun_prop

private theorem derivative_zero_of_stationary (g : Form ι) (h : Form (ι ⊕ Unit))
    (z : ι ⊕ Unit → ℝ)
    (hz : (liftGenerator g).map (Rat.castHom ℝ) *ᵥ z = 0) :
    eval (generatorDerivative g h) z = 0 := by
  simp only [eval_generatorDerivative, hz, zero_dotProduct, mulVec_zero, dotProduct_zero, add_zero]

/-- A valid piece that strictly wins at a stationary point has a globally
nonpositive scalar derivative. Zero rates satisfy the pointwise inequality.
`checkGeneratorRow` additionally checks that the exact residual matrix equals
the supplied rational PSD factorization. -/
theorem generatorDerivative_nonpos_of_strict_stationary [Fintype P] {g : Form ι}
    {pieces : P → Form (ι ⊕ Unit)} {i : P} {z : ι ⊕ Unit → ℝ}
    (stationary : (liftGenerator g).map (Rat.castHom ℝ) *ᵥ z = 0)
    (strict : ∀ j ≠ i, eval (pieces j) z < eval (pieces i) z)
    (valid : ∀ y, (∀ j, eval (pieces j) y ≤ eval (pieces i) y) →
      eval (generatorDerivative g (pieces i)) y ≤ 0) :
    ∀ v, eval (generatorDerivative g (pieces i)) v ≤ 0 := by
  let q := generatorDerivative g (pieces i)
  have qz : eval q z = 0 := derivative_zero_of_stationary g _ z stationary
  have active : ∀ᶠ y in 𝓝 z, ∀ j, eval (pieces j) y ≤ eval (pieces i) y := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases e : j = i
    · subst j
      exact Eventually.of_forall fun _ => le_rfl
    · exact ((continuous_form_eval (pieces j)).continuousAt.eventually_lt
        (continuous_form_eval (pieces i)).continuousAt (strict j e)).mono fun _ h => h.le
  have near : ∀ᶠ y in 𝓝 z, eval q y ≤ 0 := active.mono valid
  intro v
  have plus : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    have line : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    simpa [ContinuousAt] using line.continuousAt (x := (0 : ℝ))
  have minus : Tendsto (fun t : ℝ => z + (-t) • v) (𝓝 0) (𝓝 z) := by
    have line : Continuous (fun t : ℝ => z + (-t) • v) := by fun_prop
    simpa [ContinuousAt] using line.continuousAt (x := (0 : ℝ))
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff.mp
    ((plus.eventually near).and (minus.eventually near))
  have half : 0 < r / 2 := by positivity
  have close : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos half]
    linarith
  obtain ⟨hp, hm⟩ := ball close
  rw [eval_line, qz] at hp hm
  have scaled : 2 * (r / 2 * (r / 2)) * eval q v ≤ 0 := by
    linear_combination hp + hm
  exact nonpos_of_mul_nonpos_right scaled (by positivity)

private theorem mulVec_eq_zero_of_psd_eval_zero (a : Form ι) (z : ι → ℝ)
    (psd : (a.map (Rat.castHom ℝ)).PosSemidef) (zero : eval a z = 0) :
    a.map (Rat.castHom ℝ) *ᵥ z = 0 := by
  classical
  let m := a.map (Rat.castHom ℝ)
  have symmetric : mᵀ = m := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using psd.isHermitian
  funext i
  let v : ι → ℝ := Pi.single i 1
  have left : v ⬝ᵥ (m *ᵥ z) = (m *ᵥ z) i := by simp [v, single_dotProduct]
  have right : z ⬝ᵥ (m *ᵥ v) = (m *ᵥ z) i := by
    rw [← symmetric, dotProduct_transpose_mulVec]
    simpa only [dotProduct_comm, symmetric] using left
  have h : discrim (eval a v) (2 * (m *ᵥ z) i) 0 ≤ 0 := by
    apply discrim_le_zero
    intro t
    have nonneg := psd.dotProduct_mulVec_nonneg (z + t • v)
    change 0 ≤ eval a (z + t • v) at nonneg
    change v ⬝ᵥ (a.map (Rat.castHom ℝ) *ᵥ z) = _ at left
    change z ⬝ᵥ (a.map (Rat.castHom ℝ) *ᵥ v) = _ at right
    rw [eval_line, zero, left, right] at nonneg
    linear_combination nonneg
  change (m *ᵥ z) i = 0
  simp only [discrim, mul_zero, sub_zero] at h
  nlinarith only [h, sq_nonneg ((m *ᵥ z) i)]

/-- At a stationary cap contact, every positively weighted comparison must
also contact the cap there. Its PSD slack annihilates the stationary vector. -/
theorem cap_residual_mulVec_eq_zero_of_positive_rate [Fintype P] {g : Form ι}
    {pieces : P → Form (ι ⊕ Unit)} {cap : Form (ι ⊕ Unit)} {i j : P}
    {z : ι ⊕ Unit → ℝ} {rates : P → ℝ}
    (stationary : (liftGenerator g).map (Rat.castHom ℝ) *ᵥ z = 0)
    (contact : eval cap z = eval (pieces i) z)
    (capPsd : ∀ k, ((cap - pieces k).map (Rat.castHom ℝ)).PosSemidef)
    (rates_nonneg : ∀ k, 0 ≤ rates k)
    (row : eval (generatorDerivative g (pieces i)) z ≤
      ∑ k, rates k * (eval (pieces k) z - eval (pieces i) z))
    (positive : 0 < rates j) :
    (cap - pieces j).map (Rat.castHom ℝ) *ᵥ z = 0 := by
  have nonneg (k : P) : 0 ≤ rates k * eval (cap - pieces k) z :=
    mul_nonneg (rates_nonneg k) ((capPsd k).dotProduct_mulVec_nonneg z)
  have negate : (∑ k, rates k * (eval (pieces k) z - eval (pieces i) z)) =
      -(∑ k, rates k * eval (cap - pieces k) z) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [eval_sub, contact]
    ring
  rw [derivative_zero_of_stationary g _ z stationary, negate] at row
  have vanish : (∑ k, rates k * eval (cap - pieces k) z) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun k _ => nonneg k)
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nonneg k)).mp vanish j
    (Finset.mem_univ j)
  exact mulVec_eq_zero_of_psd_eval_zero _ z (capPsd j)
    ((mul_eq_zero.mp term).resolve_left positive.ne')

/-- The anchor derivative is affine in the free multiplier. A global sign
therefore forces the coefficient of that multiplier to vanish. -/
theorem anchor_read_annihilates_generator_of_derivative_nonpos
    (g gram : Form ι) (load : ι → ℚ)
    (nonpos : ∀ y, eval (generatorDerivative g (payoffForm gram load 0)) y ≤ 0)
    (x : ι → ℝ) :
    (fun i => (load i : ℝ)) ⬝ᵥ (g.map (Rat.castHom ℝ) *ᵥ x) = 0 := by
  let f : ι → ℝ := fun i => load i
  let G := gram.map (Rat.castHom ℝ)
  let d := -(g.map (Rat.castHom ℝ) *ᵥ x)
  have act (y : ι → ℝ) (lam : ℝ) :
      (payoffForm gram load 0).map (Rat.castHom ℝ) *ᵥ augment y lam =
        augment (G *ᵥ y + lam • f) (f ⬝ᵥ y) := by
    ext j
    cases j <;>
      simp [G, f, payoffForm, augment, mulVec, dotProduct, Fintype.sum_sum_type,
        Pi.smul_apply, smul_eq_mul, mul_comm]
  let base := d ⬝ᵥ (G *ᵥ x) + x ⬝ᵥ (G *ᵥ d)
  let coeff := f ⬝ᵥ d
  have affine (lam : ℝ) :
      eval (generatorDerivative g (payoffForm gram load 0)) (augment x lam) =
        base + 2 * lam * coeff := by
    have hd : (liftGenerator g).map (Rat.castHom ℝ) *ᵥ augment x lam = augment d 0 :=
      liftGenerator_apply g x lam
    have dot_unit (a b : ℝ) : (fun _ : Unit => a) ⬝ᵥ (fun _ => b) = a * b := by
      simp [dotProduct]
    rw [eval_generatorDerivative, hd, act, act]
    simp only [augment, sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_smul,
      zero_smul, dot_unit, zero_mul, add_zero, smul_eq_mul, dotProduct_comm d f]
    dsimp only [base, coeff]
    ring
  have vanishes : coeff = 0 := by
    by_contra nonzero
    let lam := (1 - base) / (2 * coeff)
    have positive : base + 2 * lam * coeff = 1 := by
      dsimp only [lam]
      field_simp
      ring
    have tested := nonpos (augment x lam)
    rw [affine, positive] at tested
    norm_num at tested
  have negated : -(f ⬝ᵥ (g.map (Rat.castHom ℝ) *ᵥ x)) = 0 := by
    simpa only [coeff, d, dotProduct_neg] using vanishes
  exact neg_eq_zero.mp negated

/-- info: 'Max.RemeshingQuadraticEnvelope.generatorDerivative_nonpos_of_strict_stationary'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generatorDerivative_nonpos_of_strict_stationary

/-- info: 'Max.RemeshingQuadraticEnvelope.cap_residual_mulVec_eq_zero_of_positive_rate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_residual_mulVec_eq_zero_of_positive_rate

end Max.RemeshingQuadraticEnvelope
