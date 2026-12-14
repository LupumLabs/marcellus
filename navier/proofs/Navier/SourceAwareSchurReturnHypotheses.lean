import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# and source-aware Schur returns

In isometric tail coordinates the two derivatives factor in opposite orders.
Only the lowering weight is bounded on the whole tail. The physical realization,
signed energy estimate and finite residual bounds are separate obligations.
-/

namespace Navier.SourceAwareSchurReturnHypotheses

open ContinuousLinearMap

noncomputable section

/-- For a Fourier tail, `lower = J^(-1/2)` and `drift` is the projected first-order
part after one inverse derivative. The weak inverse is supplied by the caller. -/
structure Tail (W T : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup T] [NormedSpace ℝ T] where
  ν : ℝ
  positive : 0 < ν
  lower : T →L[ℝ] W
  drift : W →L[ℝ] T
  weak : W ≃L[ℝ] W
  weak_apply : ∀ x, weak x = ν • x + lower (drift x)

variable {W T S U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Tail

variable (H : Tail W T)

private def solve : T →L[ℝ] T :=
  H.ν⁻¹ • (ContinuousLinearMap.id ℝ T - H.drift.comp
    (H.weak.symm.toContinuousLinearMap.comp H.lower))

private theorem lower_solve (f : T) : H.lower (H.solve f) = H.weak.symm (H.lower f) := by
  have heq := H.weak_apply (H.weak.symm (H.lower f))
  rw [H.weak.apply_symm_apply] at heq
  simp only [solve, smul_apply, sub_apply, id_apply, comp_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, map_sub]
  rw [sub_eq_of_eq_add heq, inv_smul_smul₀ H.positive.ne']

/-- Strong bijectivity follows from the weak solve, without a bounded raising weight. -/
def strong : T ≃L[ℝ] T :=
  ContinuousLinearEquiv.equivOfInverse
    (H.ν • ContinuousLinearMap.id ℝ T + H.drift.comp H.lower) H.solve
    (by
      intro x
      have hx : H.lower (H.ν • x + H.drift (H.lower x)) = H.weak (H.lower x) := by
        rw [map_add, map_smul, H.weak_apply]
      simp only [solve, smul_apply, sub_apply, id_apply, comp_apply, add_apply,
        ContinuousLinearEquiv.coe_coe, hx, H.weak.symm_apply_apply, add_sub_cancel_right,
        inv_smul_smul₀ H.positive.ne'])
    (by
      intro f
      change H.ν • H.solve f + H.drift (H.lower (H.solve f)) = f
      rw [H.lower_solve]
      simp [solve, smul_inv_smul₀ H.positive.ne'])

theorem strong_apply (x : T) : H.strong x = H.ν • x + H.drift (H.lower x) := rfl

theorem lower_inverse (f : T) :
    H.lower (H.strong.symm f) = H.weak.symm (H.lower f) := H.lower_solve f

/-- Transport the returned observable through the finite core change of coordinates. -/
theorem return_transport (M : S ≃L[ℝ] U) (B₁ : W →L[ℝ] S) (C₁ : S →L[ℝ] W)
    (B₂ : T →L[ℝ] U) (C₂ : U →L[ℝ] T)
    (hB : ∀ t, B₂ t = M (B₁ (H.lower t)))
    (hC : ∀ x, H.lower (C₂ x) = C₁ (M.symm x)) (x : U) :
    B₂ (H.strong.symm (C₂ x)) = M (B₁ (H.weak.symm (C₁ (M.symm x)))) := by
  rw [hB, H.lower_inverse, hC]

end Tail

/-- The unused linear margin `s` selects the upper root even for zero source moment. -/
theorem response_cap {ν y t d c a b s : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hlinear : d + s ≤ ν * b)
    (hproduct : c * a ^ 2 ≤ b * s)
    (henergy : ν * y ^ 2 ≤ d * t * y + c * (a * t) ^ 2) :
    y ≤ b * t := by
  by_contra! h
  have hy := (mul_nonneg hb ht).trans_lt h
  have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h hν) hy
  have h₁ := mul_le_mul_of_nonneg_right hlinear (mul_nonneg ht hy.le)
  have h₂ := mul_le_mul_of_nonneg_right hproduct (sq_nonneg t)
  have h₃ := mul_le_mul_of_nonneg_left h.le (mul_nonneg hs ht)
  linarith only [hlt, h₁, h₂, h₃, henergy]

/-- Control all inputs of a particular source map, retaining its weak forcing moment. -/
theorem Tail.response_bound (H : Tail W T) (R : S →L[ℝ] T) {c a b s : ℝ}
    (hc : 0 ≤ c)
    (henergy : ∀ x, H.ν * ‖x‖ ^ 2 ≤ ‖H.strong x‖ * ‖x‖ + c * ‖H.lower x‖ ^ 2)
    (hweak : ‖H.weak.symm.toContinuousLinearMap‖ * ‖H.lower.comp R‖ ≤ a)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hlinear : ‖R‖ + s ≤ H.ν * b)
    (hproduct : c * a ^ 2 ≤ b * s) :
    ‖H.strong.symm.toContinuousLinearMap.comp R‖ ≤ b := by
  apply opNorm_le_bound _ hb
  intro v
  let x := H.strong.symm (R v)
  have hw : ‖H.lower x‖ ≤ a * ‖v‖ := by
    rw [show H.lower x = _ from H.lower_inverse (R v)]
    exact le_of_opNorm_le _ ((opNorm_comp_le _ _).trans hweak) v
  apply response_cap H.positive (norm_nonneg v) hb hs hlinear hproduct
  have he := henergy x
  rw [show H.strong x = R v from H.strong.apply_symm_apply _] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right (R.le_opNorm v) (norm_nonneg x))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hc))

/-- Lifted trial response and dual row. Both residuals live on the entire tail. -/
structure Trial (S T U : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup U] [NormedSpace ℝ U] where
  X : S →L[ℝ] T
  K : T →L[ℝ] U

namespace Trial

variable (P : Trial S T U) (H : T ≃L[ℝ] T) (B : T →L[ℝ] U) (C : S →L[ℝ] T)

def primal : S →L[ℝ] T := C - H.toContinuousLinearMap.comp P.X

def dual : T →L[ℝ] U := B - P.K.comp H.toContinuousLinearMap

def corrected : S →L[ℝ] U := B.comp P.X + P.K.comp (P.primal H C)

/-- The dual is already a row in the requested output metric. No symmetry is used. -/
theorem return_error :
    B.comp (H.symm.toContinuousLinearMap.comp C) - P.corrected H B C =
      (P.dual H B).comp (H.symm.toContinuousLinearMap.comp (P.primal H C)) := by
  ext x
  simp [corrected, primal, dual]
  abel

theorem return_error_bound {σ b : ℝ} (hdual : ‖P.dual H B‖ ≤ σ)
    (hsolve : ‖H.symm.toContinuousLinearMap.comp (P.primal H C)‖ ≤ b) :
    ‖B.comp (H.symm.toContinuousLinearMap.comp C) - P.corrected H B C‖ ≤ σ * b := by
  rw [P.return_error]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul hdual hsolve (norm_nonneg _) ((norm_nonneg _).trans hdual))

end Trial

/-- A finite defect estimate can retain all cancellation in the corrected return. -/
theorem schur_defect (H : Tail W T) (P : Trial S T S) (A D : S →L[ℝ] S)
    (B : T →L[ℝ] S) (C : S →L[ℝ] T) {c a b s σ gap target : ℝ}
    (hc : 0 ≤ c)
    (henergy : ∀ x, H.ν * ‖x‖ ^ 2 ≤ ‖H.strong x‖ * ‖x‖ + c * ‖H.lower x‖ ^ 2)
    (hweak : ‖H.weak.symm.toContinuousLinearMap‖ * ‖H.lower.comp (P.primal H.strong C)‖ ≤ a)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hlinear : ‖P.primal H.strong C‖ + s ≤ H.ν * b)
    (hproduct : c * a ^ 2 ≤ b * s)
    (hdual : ‖P.dual H.strong (A.comp B)‖ ≤ σ)
    (hbudget : σ * b < gap)
    (hfinite : ‖ContinuousLinearMap.id ℝ S - A.comp D +
      P.corrected H.strong (A.comp B) C‖ + gap ≤ target) :
    ‖ContinuousLinearMap.id ℝ S -
      A.comp (D - B.comp (H.strong.symm.toContinuousLinearMap.comp C))‖ < target := by
  have hr := H.response_bound _ hc henergy hweak hb hs hlinear hproduct
  have herr := P.return_error_bound H.strong (A.comp B) C hdual hr
  have hid : ContinuousLinearMap.id ℝ S -
      A.comp (D - B.comp (H.strong.symm.toContinuousLinearMap.comp C)) =
      (ContinuousLinearMap.id ℝ S - A.comp D + P.corrected H.strong (A.comp B) C) +
      ((A.comp B).comp (H.strong.symm.toContinuousLinearMap.comp C) -
        P.corrected H.strong (A.comp B) C) := by
    ext x
    simp
    abel
  rw [hid]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add_right (herr.trans_lt hbudget) _).trans_le hfinite)

/-- A strict left defect suffices on a square finite core, including noncoercive cores. -/
theorem core_bijective [FiniteDimensional ℝ S] (A schur : S →L[ℝ] S)
    (h : ‖ContinuousLinearMap.id ℝ S - A.comp schur‖ < 1) : Function.Bijective schur := by
  have hi : Function.Injective schur := by
    intro x y hxy
    by_contra hne
    have hlt := mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hle := (ContinuousLinearMap.id ℝ S - A.comp schur).le_opNorm (x - y)
    simpa [map_sub, hxy] using hle.trans_lt hlt
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := schur.toLinearMap)).mp hi⟩

/--, cube two. The response cap improves the reported defect using the
same primal and dual maps. The Fourier and Gram bounds remain premises. -/
theorem cyclic_defect (H : Tail W T) (P : Trial S T S) (A D : S →L[ℝ] S)
    (B : T →L[ℝ] S) (C : S →L[ℝ] T) (hν : H.ν = 1)
    (henergy : ∀ x, H.ν * ‖x‖ ^ 2 ≤ ‖H.strong x‖ * ‖x‖ + 8 * ‖H.lower x‖ ^ 2)
    (hinv : ‖H.weak.symm.toContinuousLinearMap‖ ≤ 49 / 18)
    (hmixed : ‖H.lower.comp (P.primal H.strong C)‖ ≤ 21317721 / 250000000)
    (hstrong : ‖P.primal H.strong C‖ ≤ 243353489 / 500000000)
    (hdual : ‖P.dual H.strong (A.comp B)‖ ≤ 87318199 / 500000000)
    (hfinite : ‖ContinuousLinearMap.id ℝ S - A.comp D +
      P.corrected H.strong (A.comp B) C‖ ≤ 54072 / 100000000000) :
    ‖ContinuousLinearMap.id ℝ S -
      A.comp (D - B.comp (H.strong.symm.toContinuousLinearMap.comp C))‖ < 33 / 200 := by
  have hweak := mul_le_mul hinv hmixed (norm_nonneg _) (by norm_num)
  refine schur_defect H P A D B C (b := 118 / 125) (s := 228646511 / 500000000)
    (gap := 33 / 200 - 54072 / 100000000000) (by norm_num) henergy hweak
    (by norm_num) (by norm_num) ?_ (by norm_num) hdual (by norm_num) ?_
  · rw [hν]
    linarith only [hstrong]
  · linarith only [hfinite]

section Counterexamples

/-- With zero constant term, the polynomial alone accepts the wrong root. -/
theorem false_zero_cap {d : ℝ} (hd : 0 < d) :
    let b : ℝ := 0
    b ^ 2 - d * b ≥ 0 ∧ d ^ 2 ≤ d * d ∧ ¬ d ≤ b := by
  simp [pow_two, hd]

/-- Loss of strictness at the core threshold admits the zero operator. -/
theorem singular_at_equality :
    let A := ContinuousLinearMap.id ℝ ℝ
    let D : ℝ →L[ℝ] ℝ := 0
    ‖A - A.comp D‖ = 1 ∧ ¬ Function.Injective D := by
  refine ⟨by simp, fun h => one_ne_zero (h (show (0 : ℝ →L[ℝ] ℝ) 1 = 0 from rfl))⟩

private def shear (n : ℝ) (hn : 0 < n) : Tail (ℝ × ℝ) (ℝ × ℝ) where
  ν := 1
  positive := one_pos
  lower := (fst ℝ ℝ ℝ).prod (n⁻¹ • snd ℝ ℝ ℝ)
  drift := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (n • fst ℝ ℝ ℝ)
  weak := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ)
  weak_apply := by
    intro x
    change (x.1, x.2 + x.1) = (1 : ℝ) • x + (0, n⁻¹ * (n * x.1))
    ext <;> simp [hn.ne']

/-- A bounded weak inverse and contractive lowering map allow arbitrarily large
strong responses. The weight on the second coordinate is `1/n`. -/
theorem weak_cap_does_not_transport (n : ℝ) (hn : 1 ≤ n) :
    let H := shear n (zero_lt_one.trans_le hn)
    ‖H.lower‖ ≤ 1 ∧ ‖H.weak.symm.toContinuousLinearMap‖ ≤ 2 ∧
      n ≤ ‖H.strong.symm.toContinuousLinearMap‖ := by
  intro H
  have hn' := zero_lt_one.trans_le hn
  refine ⟨opNorm_le_bound _ zero_le_one ?_, opNorm_le_bound _ zero_le_two ?_, ?_⟩
  · intro x
    change max ‖x.1‖ ‖n⁻¹ * x.2‖ ≤ 1 * ‖x‖
    rw [one_mul, norm_mul, norm_inv, Real.norm_of_nonneg hn'.le]
    exact max_le (norm_fst_le x) ((mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ hn)).trans (norm_snd_le x))
  · intro x
    change max ‖x.1‖ ‖x.2 - x.1‖ ≤ 2 * ‖x‖
    rw [two_mul]
    exact max_le ((norm_fst_le x).trans (le_add_of_nonneg_right (norm_nonneg _)))
      ((norm_sub_le _ _).trans (add_le_add (norm_snd_le x) (norm_fst_le x)))
  · have heq : H.strong (1, -n) = (1, 0) := by
      rw [H.strong_apply]
      change (1 : ℝ) • ((1, -n) : ℝ × ℝ) + (0, n * 1) = _
      simp
    have hb := H.strong.symm.toContinuousLinearMap.le_opNorm (1, 0)
    rw [ContinuousLinearEquiv.coe_coe, ← heq, H.strong.symm_apply_apply, heq] at hb
    simpa [Prod.norm_def, Real.norm_of_nonneg hn'.le, max_eq_right hn] using hb

end Counterexamples

end

end Navier.SourceAwareSchurReturnHypotheses

/-- info: 'Navier.SourceAwareSchurReturnHypotheses.Tail.return_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceAwareSchurReturnHypotheses.Tail.return_transport

/-- info: 'Navier.SourceAwareSchurReturnHypotheses.Tail.response_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceAwareSchurReturnHypotheses.Tail.response_bound

/-- info: 'Navier.SourceAwareSchurReturnHypotheses.Trial.return_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceAwareSchurReturnHypotheses.Trial.return_error

/-- info: 'Navier.SourceAwareSchurReturnHypotheses.schur_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceAwareSchurReturnHypotheses.schur_defect

/-- info: 'Navier.SourceAwareSchurReturnHypotheses.core_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceAwareSchurReturnHypotheses.core_bijective

/-- info: 'Navier.SourceAwareSchurReturnHypotheses.cyclic_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceAwareSchurReturnHypotheses.cyclic_defect

/-- info: 'Navier.SourceAwareSchurReturnHypotheses.weak_cap_does_not_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceAwareSchurReturnHypotheses.weak_cap_does_not_transport
