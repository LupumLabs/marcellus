import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Neutral contacts of synchronized leapfrog words

The list is chronological, so appending a step multiplies the return on the left.
The transported shear forms give its actual derivative with respect to frequency.
-/

namespace Max.LeapfrogNeutralContact

set_option autoImplicit false
noncomputable section
open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def J : Mat := !![0, 1; -1, 0]

def kick (b s : ℝ) : Mat := !![1, 0; -(b * s), 1]

def drift (a s : ℝ) : Mat := !![1, a * s; 0, 1]

def step (h s : ℝ) : Mat := kick (h / 2) s * drift h s * kick (h / 2) s

/-- The three shears give the synchronized update in physical modal coordinates. -/
theorem step_matrix (h s : ℝ) :
    step h s = !![1 - (h * s) ^ 2 / 2, h * s;
      -(h * s) * (1 - (h * s) ^ 2 / 4), 1 - (h * s) ^ 2 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step, kick, drift, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The entries of the matrix have the stated real derivatives at the same frequency. -/
def HasMatrixDerivAt (F : ℝ → Mat) (D : Mat) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => F t i j) (D i j) s

private theorem hasMatrixDerivAt_mul {F G : ℝ → Mat} {D E : Mat} {s : ℝ}
    (hf : HasMatrixDerivAt F D s) (hg : HasMatrixDerivAt G E s) :
    HasMatrixDerivAt (fun t => F t * G t) (D * G s + F s * E) s := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [add_add_add_comm (D i 0 * G s 0 j) (D i 1 * G s 1 j)]
  exact ((hf i 0).fun_mul (hg 0 j)).fun_add ((hf i 1).fun_mul (hg 1 j))

private def kickSlope (b : ℝ) : Mat := !![0, 0; -b, 0]

private def driftSlope (a : ℝ) : Mat := !![0, a; 0, 0]

private theorem kick_hasDerivAt (b s : ℝ) :
    HasMatrixDerivAt (kick b) (kickSlope b) s := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first | exact hasDerivAt_const _ _ | simpa [kick, kickSlope, Pi.neg_def] using
    ((hasDerivAt_id s).const_mul b).neg

private theorem drift_hasDerivAt (a s : ℝ) :
    HasMatrixDerivAt (drift a) (driftSlope a) s := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first | exact hasDerivAt_const _ _ | simpa [drift, driftSlope] using
    ((hasDerivAt_id s).const_mul a)

/-- Pullback of a real quadratic form by a matrix. -/
def pullback (A H : Mat) : Mat := Aᵀ * H * A

/-- The last half kick and drift give the pullback of diag(h/2,h).
The first half kick gives the other summand. The matrices in the pullbacks
undo the operations after the corresponding shear. -/
def stepForm (h s : ℝ) : Mat :=
  pullback (kick (h / 2) (-s)) (diagonal ![h / 2, h]) +
  pullback (drift h (-s) * kick (h / 2) (-s)) (diagonal ![h / 2, 0])

private theorem pullback_nonneg {H : Mat} (hH : H.PosSemidef) (A : Mat) :
    (pullback A H).PosSemidef := by
  simpa [pullback, conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same A

private theorem pullback_pos {H A : Mat} (hH : H.PosDef) (hA : A.det = 1) :
    (pullback A H).PosDef := by
  have hi : Function.Injective A.mulVec :=
    mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (hA ▸ isUnit_one))
  simpa [pullback, conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hi

private theorem kick_det (b s : ℝ) : (kick b s).det = 1 := by
  simp [kick, det_fin_two]

private theorem drift_det (a s : ℝ) : (drift a s).det = 1 := by
  simp [drift, det_fin_two]

theorem step_det (h s : ℝ) : (step h s).det = 1 := by
  simp [step, det_mul, kick_det, drift_det]

private theorem kickForm_nonneg {h : ℝ} (hh : 0 ≤ h) :
    (diagonal ![h / 2, 0] : Mat).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [div_nonneg hh]

private theorem stepForm_nonneg {h : ℝ} (hh : 0 ≤ h) (s : ℝ) :
    (stepForm h s).PosSemidef := by
  apply PosSemidef.add _ (pullback_nonneg (kickForm_nonneg hh) _)
  apply pullback_nonneg
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [div_nonneg hh, hh]

theorem stepForm_pos {h : ℝ} (hh : 0 < h) (s : ℝ) :
    (stepForm h s).PosDef := by
  apply PosDef.add_posSemidef _ (pullback_nonneg (kickForm_nonneg hh.le) _)
  apply pullback_pos _ (kick_det _ _)
  apply PosDef.diagonal
  intro i
  fin_cases i <;> simp [div_pos hh, hh]

/-- Product rule with the earlier Hamiltonian transported through the last factor. -/
private theorem compose {F G : ℝ → Mat} {HF HG B : Mat} {s : ℝ}
    (hf : HasMatrixDerivAt F (J * HF * F s) s) (hg : HasMatrixDerivAt G (J * HG * G s) s)
    (hi : B * F s = 1) (hj : F s * J = J * Bᵀ) :
    HasMatrixDerivAt (fun t => F t * G t)
      (J * (HF + pullback B HG) * (F s * G s)) s := by
  have transport : F s * (J * HG * G s) = J * pullback B HG * (F s * G s) := by
    calc
      _ = (F s * J) * HG * G s := by simp only [mul_assoc]
      _ = (J * Bᵀ) * HG * (B * F s) * G s := by rw [hi, mul_one, hj]
      _ = _ := by simp only [pullback, mul_assoc]
  simpa only [mul_add, add_mul, ← transport, mul_assoc] using hasMatrixDerivAt_mul hf hg

private theorem step_hasDerivAt (h s : ℝ) :
    HasMatrixDerivAt (step h) (J * stepForm h s * step h s) s := by
  let b := h / 2
  let K := kick b
  let U := drift h
  let Hk : Mat := diagonal ![b, 0]
  let Hu : Mat := diagonal ![0, h]
  have hk : HasMatrixDerivAt K (J * Hk * K s) s := by
    have e : J * Hk * K s = kickSlope b := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Hk, K, J, kickSlope, kick, diagonal_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e]
    exact kick_hasDerivAt b s
  have hu : HasMatrixDerivAt U (J * Hu * U s) s := by
    have e : J * Hu * U s = driftSlope h := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Hu, U, J, driftSlope, drift, diagonal_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e]
    exact drift_hasDerivAt h s
  have ki : K (-s) * K s = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, kick, Matrix.mul_apply, Fin.sum_univ_two]
  have ui : U (-s) * U s = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, drift, Matrix.mul_apply, Fin.sum_univ_two]
  have kj : K s * J = J * (K (-s))ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, J, kick, Matrix.mul_apply, Fin.sum_univ_two]
  have uj : U s * J = J * (U (-s))ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, J, drift, Matrix.mul_apply, Fin.sum_univ_two]
  have lastKick : pullback (K (-s)) Hk = Hk := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pullback, Hk, K, kick, diagonal, Matrix.mul_apply,
      Fin.sum_univ_two]
  have diag : (diagonal ![b, h] : Mat) = Hk + Hu := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Hk, Hu, diagonal]
  have form : stepForm h s = Hk + pullback (K (-s)) (Hu + pullback (U (-s)) Hk) := by
    change pullback (K (-s)) (diagonal ![b, h]) + pullback (U (-s) * K (-s)) Hk = _
    rw [diag]
    simp only [pullback, transpose_mul, mul_add, add_mul]
    change pullback (K (-s)) Hk + _ + _ = _
    rw [lastKick]
    simp only [mul_assoc, add_assoc]
  have product := compose hk (compose hu hk ui uj) ki kj
  change HasMatrixDerivAt (fun t => step h t) _ s
  simpa only [step, form, K, U, b, mul_assoc] using product

private theorem step_inverse (h s : ℝ) : step h (-s) * step h s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, kick, drift, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem step_symplectic (h s : ℝ) : step h s * J = J * (step h (-s))ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, J, kick, drift, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The latest synchronized step acts on the left. -/
def word (hs : List ℝ) (s : ℝ) : Mat :=
  hs.foldl (fun F h => step h s * F) 1

/-- Successively transport each earlier contribution through the inverse of the new step. -/
def hamiltonian (hs : List ℝ) (s : ℝ) : Mat :=
  hs.foldl (fun H h => stepForm h s + pullback (step h (-s)) H) 0

@[simp] theorem word_nil (s : ℝ) : word [] s = 1 := rfl

@[simp] theorem hamiltonian_nil (s : ℝ) : hamiltonian [] s = 0 := rfl

theorem word_append (hs : List ℝ) (h s : ℝ) :
    word (hs ++ [h]) s = step h s * word hs s := by
  simp [word, List.foldl_append]

theorem hamiltonian_append (hs : List ℝ) (h s : ℝ) :
    hamiltonian (hs ++ [h]) s = stepForm h s + pullback (step h (-s)) (hamiltonian hs s) := by
  simp [hamiltonian, List.foldl_append]

theorem word_det (hs : List ℝ) (s : ℝ) : (word hs s).det = 1 := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs h ih => simp [word_append, det_mul, step_det, ih]

/-- Symmetry of the transported forms holds for arbitrary signed labels. -/
theorem hamiltonian_symmetric (hs : List ℝ) (s : ℝ) : (hamiltonian hs s).IsHermitian := by
  have sym {H : Mat} (hH : H.IsHermitian) (A : Mat) : (pullback A H).IsHermitian := by
    simpa [pullback, conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul A hH
  induction hs using List.reverseRecOn with
  | nil => exact isHermitian_zero
  | append_singleton hs h ih =>
    rw [hamiltonian_append]
    exact ((sym (isHermitian_diagonal _) _).add (sym (isHermitian_diagonal _) _)).add (sym ih _)

private theorem hamiltonian_nonneg {hs : List ℝ} (hn : ∀ h ∈ hs, 0 ≤ h) (s : ℝ) :
    (hamiltonian hs s).PosSemidef := by
  induction hs using List.reverseRecOn with
  | nil => exact PosSemidef.zero
  | append_singleton hs h ih =>
    rw [hamiltonian_append]
    exact (stepForm_nonneg (hn h (by simp)) s).add
      (pullback_nonneg (ih fun k hk => hn k (by simp [hk])) _)

/-- Zero labels may occur anywhere. A single strictly positive label is enough. -/
theorem hamiltonian_pos {hs : List ℝ} (hn : ∀ h ∈ hs, 0 ≤ h)
    (hp : ∃ h ∈ hs, 0 < h) (s : ℝ) : (hamiltonian hs s).PosDef := by
  induction hs using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton hs h ih =>
    rw [hamiltonian_append]
    have hpre : ∀ k ∈ hs, 0 ≤ k := fun k hk => hn k (by simp [hk])
    by_cases hh : 0 < h
    · exact (stepForm_pos hh s).add_posSemidef (pullback_nonneg (hamiltonian_nonneg hpre s) _)
    · obtain ⟨k, hk, hkpos⟩ := hp
      have hmem : k ∈ hs := by
        rcases List.mem_append.mp hk with hmem | hmem
        · exact hmem
        · have : k = h := by simpa using hmem
          exact False.elim (hh (this ▸ hkpos))
      exact PosDef.posSemidef_add (stepForm_nonneg (hn h (by simp)) s)
        (pullback_pos (ih hpre ⟨k, hmem, hkpos⟩) (step_det _ _))

/-- The derivative of the entire return, in logarithmic Hamiltonian form. -/
theorem word_hasDerivAt (hs : List ℝ) (s : ℝ) :
    HasMatrixDerivAt (word hs) (J * hamiltonian hs s * word hs s) s := by
  induction hs using List.reverseRecOn with
  | nil => intro i j; simpa using hasDerivAt_const s ((1 : Mat) i j)
  | append_singleton hs h ih =>
    have hx : word (hs ++ [h]) = fun t => step h t * word hs t := funext (word_append hs h)
    rw [hx, hamiltonian_append]
    exact compose (step_hasDerivAt h s) ih (step_inverse h s) (step_symplectic h s)

/-- The matrix of ordinary real derivatives of the entries. -/
def wordSlope (hs : List ℝ) (s : ℝ) : Mat :=
  fun i j => deriv (fun t => word hs t i j) s

theorem wordSlope_eq (hs : List ℝ) (s : ℝ) :
    wordSlope hs s = J * hamiltonian hs s * word hs s := by
  ext i j
  exact (word_hasDerivAt hs s i j).deriv

/-- Right logarithmic derivative, in the determinant-one matrix group. -/
theorem word_log_derivative (hs : List ℝ) (s : ℝ) :
    wordSlope hs s * (word hs s)⁻¹ = J * hamiltonian hs s := by
  rw [wordSlope_eq, mul_assoc, mul_nonsing_inv _ ((word_det hs s) ▸ isUnit_one), mul_one]

theorem wordSlope_det_pos {hs : List ℝ} (hn : ∀ h ∈ hs, 0 ≤ h)
    (hp : ∃ h ∈ hs, 0 < h) (s : ℝ) : 0 < (wordSlope hs s).det := by
  rw [wordSlope_eq, det_mul, det_mul, word_det]
  simpa [J, det_fin_two] using (hamiltonian_pos hn hp s).det_pos

private theorem trace_J_mul {H : Mat} (hH : H.IsHermitian) : (J * H).trace = 0 := by
  have hsym := hH.apply 0 1
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, J, of_apply, cons_val_zero,
    cons_val_one, zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
  simpa [sub_eq_add_neg] using sub_eq_zero.mpr (show H 1 0 = H 0 1 by simpa using hsym)

/-- Scalarity cancels the trace derivative. Positive labels are needed only
to ensure that the remaining derivative is nondegenerate. -/
theorem traceSlope_of_scalar {hs : List ℝ} {s ε : ℝ}
    (hc : word hs s = ε • (1 : Mat)) : (wordSlope hs s).trace = 0 := by
  rw [wordSlope_eq, hc, Matrix.mul_smul, mul_one, trace_smul,
    trace_J_mul (hamiltonian_symmetric hs s), smul_zero]

def centered (hs : List ℝ) (s : ℝ) : Mat :=
  word hs s - ((word hs s).trace / 2) • (1 : Mat)

theorem centered_eq_zero_of_scalar {hs : List ℝ} {s ε : ℝ} (hc : word hs s = ε • (1 : Mat)) :
    centered hs s = 0 := by
  simp [centered, hc, trace_smul, trace_one, smul_eq_mul]

/-- At a scalar contact the centered return and the uncentered return have
the same derivative. Together with its positive determinant this identifies
a first-order centered zero with invertible leading matrix. -/
theorem centered_contact {hs : List ℝ} {s ε : ℝ} (hn : ∀ h ∈ hs, 0 ≤ h)
    (hp : ∃ h ∈ hs, 0 < h) (hc : word hs s = ε • (1 : Mat)) :
    centered hs s = 0 ∧ HasMatrixDerivAt (centered hs) (wordSlope hs s) s ∧
      (wordSlope hs s).trace = 0 ∧ 0 < (wordSlope hs s).det := by
  have hD : HasMatrixDerivAt (word hs) (wordSlope hs s) s := wordSlope_eq hs s ▸ word_hasDerivAt hs s
  have ht := traceSlope_of_scalar hc
  have hd : HasDerivAt (fun t => (word hs t).trace) 0 s := by
    rw [← ht, trace_fin_two]
    simpa only [trace_fin_two] using (hD 0 0).fun_add (hD 1 1)
  refine ⟨centered_eq_zero_of_scalar hc, ?_, ht, wordSlope_det_pos hn hp s⟩
  intro i j
  simpa [centered, smul_eq_mul] using
    (hD i j).fun_sub ((hd.div_const 2).mul_const ((1 : Mat) i j))

/-- The trace gap is precisely the determinant of the centered return. -/
theorem centered_det (hs : List ℝ) (s : ℝ) :
    (centered hs s).det = 1 - ((word hs s).trace / 2) ^ 2 := by
  calc
    _ = (word hs s).det - ((word hs s).trace / 2) ^ 2 := by
      simp [centered, det_fin_two, trace_fin_two, smul_eq_mul]
      ring
    _ = _ := by rw [word_det]

open Filter
open scoped Topology

/-- The centered entries have linear leading terms, and the trace gap has a
quadratic leading term with strictly positive coefficient. Both are two-sided limits. -/
theorem scalar_contact_limits {hs : List ℝ} {s ε : ℝ} (hn : ∀ h ∈ hs, 0 ≤ h)
    (hp : ∃ h ∈ hs, 0 < h) (hc : word hs s = ε • (1 : Mat)) :
    (∀ i j, Tendsto (fun t => centered hs t i j / (t - s)) (𝓝[≠] s)
      (𝓝 (wordSlope hs s i j))) ∧
    Tendsto (fun t => (1 - ((word hs t).trace / 2) ^ 2) / (t - s) ^ 2)
      (𝓝[≠] s) (𝓝 (wordSlope hs s).det) ∧ 0 < (wordSlope hs s).det := by
  obtain ⟨hz, hd, _, hpdet⟩ := centered_contact hn hp hc
  have entries (i j : Fin 2) : Tendsto (fun t => centered hs t i j / (t - s))
      (𝓝[≠] s) (𝓝 (wordSlope hs s i j)) := by
    have H : slope (fun t => centered hs t i j) s = fun t => centered hs t i j / (t - s) := by
      funext t
      simp [slope_def_field, hz]
    exact H ▸ (hd i j).tendsto_slope
  refine ⟨entries, ?_, hpdet⟩
  rw [det_fin_two]
  apply (((entries 0 0).mul (entries 1 1)).sub ((entries 0 1).mul (entries 1 0))).congr
  intro t
  rw [← centered_det, det_fin_two, pow_two]
  rw [div_mul_div_comm, div_mul_div_comm, sub_div]

/-- Squared Frobenius norm in the physical modal coordinates. -/
def frobeniusSq (F : Mat) : ℝ :=
  F 0 0 ^ 2 + F 0 1 ^ 2 + F 1 0 ^ 2 + F 1 1 ^ 2

/-- The conditioning quotient has a finite two-sided limit at every scalar
contact of a positive word. The positive denominator is the determinant
of the centered linear coefficient. -/
theorem conditioning_limit {hs : List ℝ} {s ε : ℝ} (hn : ∀ h ∈ hs, 0 ≤ h)
    (hp : ∃ h ∈ hs, 0 < h) (hc : word hs s = ε • (1 : Mat)) :
    Tendsto (fun t => frobeniusSq (centered hs t) / (1 - ((word hs t).trace / 2) ^ 2))
      (𝓝[≠] s) (𝓝 (frobeniusSq (wordSlope hs s) / (wordSlope hs s).det)) := by
  obtain ⟨he, hg, hpos⟩ := scalar_contact_limits hn hp hc
  have num := ((((he 0 0).pow 2).add ((he 0 1).pow 2)).add ((he 1 0).pow 2)).add ((he 1 1).pow 2)
  apply (num.div hg hpos.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hr : t - s ≠ 0 := sub_ne_zero.mpr (show t ≠ s from ht)
  dsimp [frobeniusSq]
  simp only [div_pow, ← add_div]
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hr)]

/-- On a compact set accepted by the elliptic-or-scalar test, one constant
bounds the squared Frobenius norm by the trace gap, including at the contacts. -/
theorem compact_conditioning_bound {hs : List ℝ} (hn : ∀ h ∈ hs, 0 ≤ h)
    (hp : ∃ h ∈ hs, 0 < h) {band : Set ℝ} (hk : IsCompact band)
    (accepted : ∀ t ∈ band, 0 < 1 - ((word hs t).trace / 2) ^ 2 ∨
      ∃ ε : ℝ, word hs t = ε • (1 : Mat)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ band,
      frobeniusSq (centered hs t) ≤ B * (1 - ((word hs t).trace / 2) ^ 2) := by
  let gap (t : ℝ) := 1 - ((word hs t).trace / 2) ^ 2
  let energy (t : ℝ) := frobeniusSq (centered hs t)
  let coeff (t : ℝ) := frobeniusSq (wordSlope hs t) / (wordSlope hs t).det
  let ratio (t : ℝ) := if gap t = 0 then coeff t else energy t / gap t
  have hentry (i j : Fin 2) : Continuous (fun t => word hs t i j) :=
    continuous_iff_continuousAt.mpr fun t => (word_hasDerivAt hs t i j).continuousAt
  have htrace : Continuous (fun t => (word hs t).trace) := by
    simpa only [trace_fin_two, Pi.add_def] using (hentry 0 0).add (hentry 1 1)
  have hgap : Continuous gap := continuous_const.sub ((htrace.div_const 2).pow 2)
  have hcenter (i j : Fin 2) : Continuous (fun t => centered hs t i j) := by
    simpa only [centered, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      (hentry i j).sub ((htrace.div_const 2).mul_const ((1 : Mat) i j))
  have henergy : Continuous energy :=
    ((((hcenter 0 0).pow 2).add ((hcenter 0 1).pow 2)).add ((hcenter 1 0).pow 2)).add ((hcenter 1 1).pow 2)
  have hratio : ContinuousOn ratio band := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    by_cases hzero : gap t = 0
    · obtain hpnt | ⟨ε, hc⟩ := accepted t ht
      · exact False.elim (hpnt.ne' hzero)
      have lim := scalar_contact_limits hn hp hc
      have neighbors : ∀ᶠ u in 𝓝[≠] t, gap u ≠ 0 := by
        filter_upwards [lim.2.1.eventually (lt_mem_nhds lim.2.2)] with u hu
        intro hg
        change 0 < gap u / (u - t) ^ 2 at hu
        simp [hg] at hu
      rw [continuousAt_iff_punctured_nhds]
      change Tendsto ratio _ (𝓝 (if gap t = 0 then coeff t else _))
      rw [if_pos hzero]
      apply (conditioning_limit hn hp hc).congr'
      filter_upwards [neighbors] with u hu
      simp [ratio, hu, energy, gap]
    · apply (henergy.continuousAt.div hgap.continuousAt hzero).congr_of_eventuallyEq
      filter_upwards [hgap.continuousAt.eventually_ne hzero] with u hu
      simp [ratio, hu]
  obtain ⟨B, hB⟩ := hk.bddAbove_image hratio
  refine ⟨max 0 B, le_max_left _ _, fun t ht => ?_⟩
  obtain hpos | ⟨ε, hc⟩ := accepted t ht
  · have bound := hB (Set.mem_image_of_mem ratio ht)
    change (if gap t = 0 then coeff t else energy t / gap t) ≤ B at bound
    rw [if_neg hpos.ne'] at bound
    exact (div_le_iff₀ hpos).mp (bound.trans (le_max_right _ _))
  · have hz := centered_eq_zero_of_scalar hc
    have hg := centered_det hs t
    rw [hz, det_zero (inferInstance : Nonempty (Fin 2))] at hg
    simp [hg.symm, hz, frobeniusSq]

private theorem step_zero (h : ℝ) : step h 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step, kick, drift, Matrix.mul_apply, Fin.sum_univ_two]

private theorem stepForm_zero (h : ℝ) : stepForm h 0 = h • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stepForm, pullback, kick, drift, diagonal, Matrix.mul_apply, Fin.sum_univ_two]

/-- At zero the word is the identity and its Hamiltonian is the total step
length times the Euclidean physical metric. This formula also holds for signed labels. -/
theorem zero_frequency (hs : List ℝ) :
    word hs 0 = 1 ∧ hamiltonian hs 0 = hs.sum • (1 : Mat) ∧ wordSlope hs 0 = hs.sum • J := by
  suffices h : word hs 0 = 1 ∧ hamiltonian hs 0 = hs.sum • (1 : Mat) by
    refine ⟨h.1, h.2, ?_⟩
    rw [wordSlope_eq, h.1, h.2, mul_one, Matrix.mul_smul, mul_one]
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs h ih =>
    simp [word_append, hamiltonian_append, step_zero, stepForm_zero, ih.1, ih.2, pullback,
      add_smul, add_comm]

/-- A positive step followed by its negative cancels at every frequency. -/
theorem cancellation (h s : ℝ) : word [h, -h] s = 1 ∧ wordSlope [h, -h] s = 0 := by
  have ident (t : ℝ) : word [h, -h] t = 1 := by
    have back : step (-h) t = step h (-t) := by
      simp [step, kick, drift, neg_div]
    simpa [word, back] using step_inverse h t
  refine ⟨ident s, ?_⟩
  ext i j
  simp [wordSlope, ident]

/-- The empty return has no derivative contribution, including at scalar contacts. -/
theorem empty_contact (s : ℝ) : centered [] s = 0 ∧ wordSlope [] s = 0 := by
  exact ⟨centered_eq_zero_of_scalar (ε := 1) (by simp), by simp [wordSlope_eq]⟩

/-- Three unit steps at unit frequency have a genuine negative-identity contact. -/
theorem three_unit_contact :
    word [1, 1, 1] 1 = (-1 : ℝ) • (1 : Mat) ∧ centered [1, 1, 1] 1 = 0 ∧
      (wordSlope [1, 1, 1] 1).trace = 0 ∧ 0 < (wordSlope [1, 1, 1] 1).det := by
  have hid : word [1, 1, 1] 1 = (-1 : ℝ) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [word, step, kick, drift, Matrix.mul_fin_two]
  obtain ⟨hz, _, ht, hd⟩ := centered_contact (by simp) (by simp) hid
  exact ⟨hid, hz, ht, hd⟩

/-- The length-one CFL endpoint has trace minus two, a nonzero centered part
and a nonzero trace slope. It fails the scalar hypothesis of the contact theorem. -/
theorem jordan_endpoint :
    (word [2] 1).trace = -2 ∧ centered [2] 1 0 1 = 2 ∧ (wordSlope [2] 1).trace = -8 := by
  have hm : word [2] 1 = !![-1, 2; 0, -1] := by
    norm_num [word, step, kick, drift, Matrix.mul_fin_two]
  have hh : hamiltonian [2] 1 = !![4, 4; 4, 6] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [hamiltonian, stepForm, pullback, kick, drift, diagonal_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, vecMul, dotProduct, vecHead, vecTail]
  norm_num [wordSlope_eq, hm, hh, centered, trace_fin_two, J, Matrix.mul_fin_two]

end
end Max.LeapfrogNeutralContact

/-- info: 'Max.LeapfrogNeutralContact.word_log_derivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LeapfrogNeutralContact.word_log_derivative

/-- info: 'Max.LeapfrogNeutralContact.centered_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LeapfrogNeutralContact.centered_contact

/-- info: 'Max.LeapfrogNeutralContact.scalar_contact_limits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LeapfrogNeutralContact.scalar_contact_limits

/-- info: 'Max.LeapfrogNeutralContact.compact_conditioning_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LeapfrogNeutralContact.compact_conditioning_bound

/-- info: 'Max.LeapfrogNeutralContact.zero_frequency' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LeapfrogNeutralContact.zero_frequency
