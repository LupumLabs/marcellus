import Max.Hypotheses.PolyMax.JetDirection
import Max.Hypotheses.Electrostatics.Kelvin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Null contractions of the Coulomb potential and field

At each step differentiation annihilates the numerator power. Only the
radial factor contributes, raising the exponent of the projected inverted
site by one and multiplying by a nonzero odd integer.
-/

namespace Max.Hypotheses.PolyMax.NullDirection

open Complex Electrostatics Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable (z : NullDirection)

private theorem radial {a x : Space} (ha : x ≠ a) (q : ℝ) (k : ℕ) :
    HasFDerivAt (fun y => q / dist y a ^ (2*k+1))
      ((-((2*k+1 : ℝ)) * (q / dist x a ^ (2*(k+1)+1))) • innerSL ℝ (x - a)) x := by
  have hd := dist_ne_zero.mpr ha
  have hs := (hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)
  have hn := hs.sqrt (by simpa [Function.comp_def, ← dist_eq_norm] using pow_ne_zero 2 hd)
  simp only [Function.comp_apply, id_eq, Real.sqrt_sq dist_nonneg, ← dist_eq_norm] at hn
  have h := (hasDerivAt_const (dist x a) q).div
    (hasDerivAt_pow (2*k+1) _) (pow_ne_zero _ hd)
  convert! (h.comp_hasFDerivAt x hn) using 1
  ext v
  simp [pow_succ, Nat.mul_add]
  field_simp
  ring

private def term (a : Space) (q : ℝ) (k : ℕ) (x : Space) : ℂ :=
  (q / dist x a ^ (2*k+1) : ℝ) * z.coord (x - a) ^ k

private theorem step {a x : Space} (ha : x ≠ a) (q : ℝ) (k : ℕ) :
    DifferentiableAt ℝ (z.term a q k) x ∧
      fderiv ℝ (z.term a q k) x z.u + I * fderiv ℝ (z.term a q k) x z.v =
        -(2*k+1 : ℂ) * z.term a q (k+1) x := by
  have hr := ofRealCLM.hasFDerivAt.comp x (radial ha q k)
  have hz := z.coord.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)
  have ht := hr.fun_mul (hz.pow k)
  refine ⟨ht.differentiableAt, ?_⟩
  unfold term
  rw [show fderiv ℝ (fun y => (q / dist y a ^ (2*k+1) : ℝ) * z.coord (y - a) ^ k) x =
      _ from ht.fderiv]
  simp only [Function.comp_apply, id_eq, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, ofRealCLM_apply, smul_eq_mul, ofReal_mul, ofReal_neg, ofReal_add,
    ofReal_one, ofReal_natCast, ofReal_ofNat]
  rw [real_inner_comm z.u (x - a), real_inner_comm z.v (x - a),
    show z.coord z.u = -(I * z.coord z.v) from eq_neg_of_add_eq_zero_left z.null,
    z.coord_apply (x - a)]
  ring

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {x : Space}

private def moment (p : ι → Space) (q : ι → ℝ) (k : ℕ) (x : Space) : ℂ :=
  ∑ i, z.term (p i) (q i) k x

private theorem moment_step (away : ∀ i, x ≠ p i) (q : ι → ℝ) (k : ℕ) (c : ℂ) :
    fderiv ℝ (fun y => c * z.moment p q k y) x z.u +
      I * fderiv ℝ (fun y => c * z.moment p q k y) x z.v =
        (c * -(2*k+1 : ℂ)) * z.moment p q (k+1) x := by
  have ht (i : ι) (_ : i ∈ Finset.univ) := (z.step (away i) (q i) k).1.hasFDerivAt
  have h := (HasFDerivAt.fun_sum ht).const_mul c
  unfold moment
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul, sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← (z.step (away i) (q i) k).2]
  ring

/-- Signed product of the odd factors contributed by successive derivatives.
The starting exponent is zero for potential and one for field. -/
def factor (m : ℕ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, -(2*((m+j : ℕ) : ℂ)+1)

theorem factor_ne_zero (m k : ℕ) : factor m k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply neg_ne_zero.mpr
  exact_mod_cast (show 2*(m+i)+1 ≠ 0 by omega)

private theorem contract_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] ℂ) (g : Space → E) (m : ℕ)
    (smooth : ∀ y, (∀ i, y ≠ p i) → ContDiffAt ℝ ∞ g y)
    (base : ∀ y, A (g y) = z.moment p q m y)
    (away : ∀ i, x ≠ p i) (k : ℕ) :
    z.contract A k (iteratedFDeriv ℝ k g x) = factor m k * z.moment p q (m+k) x := by
  induction k generalizing x with
  | zero => simp [z.contract_zero, base, factor]
  | succ k ih =>
    have ev : z.contract A k ∘ iteratedFDeriv ℝ k g =ᶠ[𝓝 x]
        fun y => factor m k * z.moment p q (m+k) y := by
      have h : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
        eventually_all.mpr fun i => isOpen_ne.mem_nhds (away i)
      exact h.mono fun y hy => ih hy
    rw [z.contract_succ A (smooth x away), ev.fderiv_eq, z.moment_step away]
    simp only [factor, Finset.prod_range_succ, Nat.add_assoc]

open EuclideanGeometry

/-- The field convention uses the displacement from the site to the test point. -/
def node (x a : Space) : ℂ :=
  z.coord (inversion 0 1 (x - a))

theorem node_eq (x a : Space) :
    z.node x a = z.coord (x - a) / (dist x a : ℂ) ^ 2 := by
  simp [node, inversion, ← dist_eq_norm, Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem moment_eq (p : ι → Space) (q : ι → ℝ) (k : ℕ) (x : Space) :
    z.moment p q k x = ∑ i, (q i / dist x (p i) : ℝ) * z.node x (p i) ^ k := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [term, node_eq, ofReal_div, ofReal_mul, ofReal_pow, pow_succ, pow_mul, div_pow]
  ring

/-- Null contractions of the real potential jet are ordinary power moments
of the projected inverted sites, up to a known nonzero factor. -/
theorem contract_potential (away : ∀ i, x ≠ p i) (q : ι → ℝ) (k : ℕ) :
    z.contract ofRealCLM k (iteratedFDeriv ℝ k (Kelvin.potential p q) x) =
      factor 0 k * ∑ i, (q i / dist x (p i) : ℝ) * z.node x (p i) ^ k := by
  rw [← moment_eq]
  have smooth (y : Space) (hy : ∀ i, y ≠ p i) : ContDiffAt ℝ ∞ (Kelvin.potential p q) y := by
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (hy i))
      (dist_ne_zero.mpr (hy i))
  simpa using z.contract_moment ofRealCLM (Kelvin.potential p q) 0 smooth
    (q := q) (by intro y; simp [Kelvin.potential, moment, term]) away k

private theorem smooth_field (q : ι → ℝ) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ ∞ (field p q) x := by
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (away i)).pow 3)
    (pow_ne_zero 3 (dist_ne_zero.mpr (away i)))).smul (contDiffAt_id.sub contDiffAt_const)

/-- Projecting the field and contracting its real jet gives the same moments,
starting at exponent one. -/
theorem contract_field (away : ∀ i, x ≠ p i) (q : ι → ℝ) (k : ℕ) :
    z.contract z.coord k (iteratedFDeriv ℝ k (field p q) x) =
      factor 1 k * ∑ i, (q i / dist x (p i) : ℝ) * z.node x (p i) ^ (k+1) := by
  rw [← moment_eq]
  simpa only [Nat.add_comm 1] using z.contract_moment z.coord (field p q) 1 (fun _ => smooth_field q)
    (q := q) (by intro y; simp [field, weight, moment, term, Complex.real_smul]) away k


end
end Max.Hypotheses.PolyMax.NullDirection

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {p : ι → Space} {x : Space}

theorem fderiv_kelvin_potential (away : ∀ i, x ≠ p i) (q : ι → ℝ) :
    fderiv ℝ (Kelvin.potential p q) x = -innerSL ℝ (field p q x) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    fun i _ => NullDirection.radial (away i) (q i) 0
  simp only [mul_zero, zero_add, pow_one] at h
  rw [show fderiv ℝ (Kelvin.potential p q) x = _ from h.fderiv]
  ext v
  simp [field, weight, Finset.sum_neg_distrib]

/-- Differentiating the potential once turns its positive orders into field orders. -/
theorem potential_jet_succ_eq_zero_iff (away : ∀ i, x ≠ p i) (q : ι → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ (k+1) (Kelvin.potential p q) x = 0 ↔
      iteratedFDeriv ℝ k (field p q) x = 0 := by
  let A : Space →L[ℝ] Space →L[ℝ] ℝ := -innerSL ℝ
  have ev : fderiv ℝ (Kelvin.potential p q) =ᶠ[𝓝 x] A ∘ field p q := by
    have h : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
      eventually_all.mpr fun i => isOpen_ne.mem_nhds (away i)
    exact h.mono fun y hy => fderiv_kelvin_potential hy q
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, norm_eq_zero,
    (ev.iteratedFDeriv ℝ k).eq_of_nhds,
    A.iteratedFDeriv_comp_left (NullDirection.smooth_field q away)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)).le]
  constructor
  · intro h
    ext m : 1
    have hm := congrArg (fun f : Space [×k]→L[ℝ] (Space →L[ℝ] ℝ) =>
      f m (iteratedFDeriv ℝ k (field p q) x m)) h
    change -inner ℝ (iteratedFDeriv ℝ k (field p q) x m) (iteratedFDeriv ℝ k (field p q) x m) = 0 at hm
    simpa using hm
  · rintro h
    ext m : 1
    simp [h]

end Max.Hypotheses.PolyMax
