import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-! # Frequency sensitivity of midpoint words

On a mode with eigenvalue `i ω` of a fixed generator, a midpoint step of
duration `h` acts by a complex multiplier of modulus one. Comparing two
frequencies in the same word costs at most the sum of absolute durations
times the frequency difference.

In supplied orthonormal eigenmode coordinates, a low-frequency bin shares one
multiplier across its modes. The discarded part of a dual row has norm at most
the norm of the row composed with the generator divided by the cutoff.
-/

namespace Max.RemeshingMidpointModalWord

open Complex
open scoped ComplexConjugate

set_option autoImplicit false

noncomputable section

/-- The midpoint denominator on a mode with eigenvalue `i ω`. -/
def denominator (h ω : ℝ) : ℂ := 1 - (↑(h * ω / 2) : ℂ) * I

theorem one_le_norm_denominator (h ω : ℝ) : 1 ≤ ‖denominator h ω‖ := by
  simpa only [denominator, sub_re, one_re, mul_I_re, ofReal_im, neg_zero, sub_zero] using
    re_le_norm (denominator h ω)

theorem denominator_ne_zero (h ω : ℝ) : denominator h ω ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_denominator h ω))

/-- The scalar implicit midpoint step at frequency `ω`. -/
def multiplier (h ω : ℝ) : ℂ := (1 + (↑(h * ω / 2) : ℂ) * I) / denominator h ω

/-- The implicit midpoint equation on one generator mode gives its scalar update. -/
theorem eq_multiplier_mul_of_midpoint (h ω : ℝ) {before after : ℂ}
    (midpoint : after - before = (↑(h * ω / 2) : ℂ) * I * (after + before)) :
    after = multiplier h ω * before := by
  rw [multiplier, div_mul_eq_mul_div, eq_div_iff (denominator_ne_zero h ω)]
  calc
    _ = before + (after - before) - (↑(h * ω / 2) : ℂ) * I * after := by
      unfold denominator
      ring
    _ = _ := by
      rw [midpoint]
      ring

@[simp] theorem norm_multiplier (h ω : ℝ) : ‖multiplier h ω‖ = 1 := by
  have numerator : 1 + (↑(h * ω / 2) : ℂ) * I = conj (denominator h ω) := by
    simp [denominator, conj_ofNat, sub_neg_eq_add]
  rw [multiplier, numerator, norm_div, norm_conj,
    div_self (norm_ne_zero_iff.mpr (denominator_ne_zero h ω))]

/-- Cross-multiplication cancels the terms quadratic in the frequencies. -/
theorem multiplier_sub_eq (h ω ν : ℝ) :
    multiplier h ω - multiplier h ν =
      (h : ℂ) * (↑(ω - ν) : ℂ) * I / (denominator h ω * denominator h ν) := by
  unfold multiplier
  rw [div_sub_div _ _ (denominator_ne_zero h ω) (denominator_ne_zero h ν)]
  congr 1
  simp only [denominator, ofReal_div, ofReal_mul, ofReal_sub, ofReal_ofNat]
  ring

theorem norm_multiplier_sub_le (h ω ν : ℝ) :
    ‖multiplier h ω - multiplier h ν‖ ≤ |h| * |ω - ν| := by
  rw [multiplier_sub_eq]
  simp only [norm_div, norm_mul, norm_real, norm_I, Real.norm_eq_abs, mul_one]
  exact div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (one_le_mul_of_one_le_of_one_le (one_le_norm_denominator h ω) (one_le_norm_denominator h ν))

/-- The sum of absolute durations in the word. For positive steps this is elapsed time. -/
def totalDuration (word : List ℝ) : ℝ := (word.map abs).sum

theorem totalDuration_nonneg (word : List ℝ) : 0 ≤ totalDuration word := by
  induction word with
  | nil => simp [totalDuration]
  | cons h word ih => exact add_nonneg (abs_nonneg h) ih

/-- The product of the midpoint multipliers at one fixed frequency. -/
def wordMultiplier (word : List ℝ) (ω : ℝ) : ℂ := (word.map (fun h => multiplier h ω)).prod

@[simp] theorem norm_wordMultiplier (word : List ℝ) (ω : ℝ) : ‖wordMultiplier word ω‖ = 1 := by
  induction word with
  | nil => simp [wordMultiplier]
  | cons h word ih =>
    change ‖multiplier h ω * wordMultiplier word ω‖ = 1
    rw [norm_mul, norm_multiplier, ih, mul_one]

/-- Telescoping the products leaves each single-step error weighted by factors
of modulus one. The coefficient depends only on the total absolute duration. -/
theorem norm_wordMultiplier_sub_le (word : List ℝ) (ω ν : ℝ) :
    ‖wordMultiplier word ω - wordMultiplier word ν‖ ≤ totalDuration word * |ω - ν| := by
  induction word with
  | nil => simp [wordMultiplier, totalDuration]
  | cons h word ih =>
    change ‖multiplier h ω * wordMultiplier word ω - multiplier h ν * wordMultiplier word ν‖ ≤
      (|h| + totalDuration word) * |ω - ν|
    calc
      _ = ‖(multiplier h ω - multiplier h ν) * wordMultiplier word ω +
            multiplier h ν * (wordMultiplier word ω - wordMultiplier word ν)‖ := by
        congr 1
        ring
      _ ≤ ‖(multiplier h ω - multiplier h ν) * wordMultiplier word ω‖ +
            ‖multiplier h ν * (wordMultiplier word ω - wordMultiplier word ν)‖ := norm_add_le _ _
      _ = ‖multiplier h ω - multiplier h ν‖ + ‖wordMultiplier word ω - wordMultiplier word ν‖ := by
        simp only [norm_mul, norm_multiplier, norm_wordMultiplier, one_mul, mul_one]
      _ ≤ |h| * |ω - ν| + totalDuration word * |ω - ν| :=
        add_le_add (norm_multiplier_sub_le h ω ν) ih
      _ = _ := (add_mul _ _ _).symm

section ModalCoordinates

variable {ι : Type*}

/-- The `ℓ²` norm in the supplied orthonormal eigenmode coordinates is the energy norm. -/
abbrev ModalState (ι : Type*) := EuclideanSpace ℂ ι

/-- A diagonal operator in modal coordinates, specified by its entries. -/
def diagonal (entries : ι → ℂ) (x : ModalState ι) : ModalState ι :=
  WithLp.toLp 2 fun i => entries i * x i

/-- The diagonal generator with eigenvalues `i ω`. -/
def modalGenerator (frequency : ι → ℝ) (x : ModalState ι) : ModalState ι :=
  diagonal (fun i => (frequency i : ℂ) * I) x

/-- The retained modes use the multiplier of their representative frequency. -/
def binnedWordMultiplier (word : List ℝ) (center : ι → ℝ) (keep : ι → Bool) (i : ι) : ℂ :=
  if keep i then wordMultiplier word (center i) else 0

/-- The orthogonal projection onto the discarded modes. -/
def omitted (keep : ι → Bool) (x : ModalState ι) : ModalState ι :=
  diagonal (fun i => if keep i then 0 else 1) x

private theorem diagonal_sub (a b : ι → ℂ) (x : ModalState ι) :
    diagonal (fun i => a i - b i) x = diagonal a x - diagonal b x := by
  apply PiLp.ext
  intro i
  simp [diagonal, sub_mul]

private theorem norm_sub_binnedWordMultiplier_le (word : List ℝ) (frequency center : ι → ℝ)
    (keep : ι → Bool) {T δ : ℝ} (duration : totalDuration word ≤ T)
    (within : ∀ i, keep i = true → |frequency i - center i| ≤ δ) (i : ι) :
    ‖wordMultiplier word (frequency i) - binnedWordMultiplier word center keep i‖ ≤
      if keep i then T * δ else 1 := by
  cases h : keep i with
  | false => simp [binnedWordMultiplier, h]
  | true =>
    simpa [binnedWordMultiplier, h] using
      (norm_wordMultiplier_sub_le word (frequency i) (center i)).trans
        (mul_le_mul duration (within i h) (abs_nonneg _) ((totalDuration_nonneg word).trans duration))

variable [Fintype ι]

private theorem inner_diagonal (entries : ι → ℂ) (row x : ModalState ι) :
    inner ℂ row (diagonal entries x) = inner ℂ (diagonal (fun i => conj (entries i)) row) x := by
  simp only [PiLp.inner_apply, diagonal, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change entries i * x i * conj (row i) = x i * conj (conj (entries i) * row i)
  rw [map_mul, starRingEnd_self_apply]
  ring

/-- Composing the read with the generator acts on its dual row by the adjoint generator. -/
theorem inner_modalGenerator (frequency : ι → ℝ) (row x : ModalState ι) :
    inner ℂ row (modalGenerator frequency x) = inner ℂ (-modalGenerator frequency row) x := by
  rw [modalGenerator, inner_diagonal]
  congr 1
  apply PiLp.ext
  intro i
  simp [modalGenerator, diagonal]

private theorem norm_le_mul_of_apply_le (x y : ModalState ι) {c : ℝ} (nonneg : 0 ≤ c)
    (bound : ∀ i, ‖x i‖ ≤ c * ‖y i‖) : ‖x‖ ≤ c * ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nonneg (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nonneg (norm_nonneg _))).mpr (bound i)

private theorem norm_diagonal_le_of_keep (entries : ι → ℂ) (keep : ι → Bool) (x : ModalState ι)
    {c : ℝ} (nonneg : 0 ≤ c) (bound : ∀ i, ‖entries i‖ ≤ if keep i then c else 1) :
    ‖diagonal entries x‖ ≤ c * ‖x‖ + ‖omitted keep x‖ := by
  let kept := diagonal (fun i => if keep i then entries i else 0) x
  let dropped := diagonal (fun i => if keep i then 0 else entries i) x
  have split : diagonal entries x = kept + dropped := by
    apply PiLp.ext
    intro i
    cases h : keep i <;> simp [diagonal, kept, dropped, h]
  have keptBound : ‖kept‖ ≤ c * ‖x‖ := by
    apply norm_le_mul_of_apply_le _ x nonneg
    intro i
    cases h : keep i with
    | false => simp [kept, diagonal, h, mul_nonneg nonneg (norm_nonneg _)]
    | true =>
      simpa [kept, diagonal, h] using
        mul_le_mul_of_nonneg_right (by simpa [h] using bound i) (norm_nonneg (x i))
  have droppedBound : ‖dropped‖ ≤ ‖omitted keep x‖ := by
    rw [← one_mul ‖omitted keep x‖]
    apply norm_le_mul_of_apply_le _ _ zero_le_one
    intro i
    cases h : keep i with
    | false =>
      simpa [dropped, omitted, diagonal, h] using
        mul_le_of_le_one_left (norm_nonneg (x i)) (by simpa [h] using bound i)
    | true => simp [dropped, omitted, diagonal, h]
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add keptBound droppedBound)

/-- The original-energy state error is bounded by the retained phase error and
the omitted state norm. -/
theorem norm_binned_state_error_le (word : List ℝ) (frequency center : ι → ℝ) (keep : ι → Bool)
    (x : ModalState ι) {T δ : ℝ} (duration : totalDuration word ≤ T) (δ_nonneg : 0 ≤ δ)
    (within : ∀ i, keep i = true → |frequency i - center i| ≤ δ) :
    ‖diagonal (wordMultiplier word ∘ frequency) x -
      diagonal (binnedWordMultiplier word center keep) x‖ ≤ T * δ * ‖x‖ + ‖omitted keep x‖ := by
  rw [← diagonal_sub]
  exact norm_diagonal_le_of_keep _ keep x (mul_nonneg ((totalDuration_nonneg word).trans duration) δ_nonneg)
    (norm_sub_binnedWordMultiplier_le word frequency center keep duration within)

/-- Discarding modes above a positive cutoff bounds their norm by the generator norm
divided by that cutoff. This applies in particular to the dual of an observed row. -/
theorem norm_omitted_le (frequency : ι → ℝ) (keep : ι → Bool) (x : ModalState ι)
    {Λ : ℝ} (Λ_pos : 0 < Λ) (above : ∀ i, keep i = false → Λ ≤ |frequency i|) :
    ‖omitted keep x‖ ≤ ‖modalGenerator frequency x‖ / Λ := by
  rw [div_eq_inv_mul]
  apply norm_le_mul_of_apply_le _ _ (inv_nonneg.mpr Λ_pos.le)
  intro i
  cases h : keep i with
  | false =>
    simp only [omitted, modalGenerator, diagonal, PiLp.toLp_apply, h, Bool.false_eq_true, if_false,
      one_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ Λ_pos).mpr (by
      rw [mul_comm ‖x i‖ Λ]
      exact mul_le_mul_of_nonneg_right (above i h) (norm_nonneg _))
  | true =>
    simp [omitted, diagonal, h, mul_nonneg (inv_nonneg.mpr Λ_pos.le) (norm_nonneg _)]

/-- An observation in the original energy coordinates has a uniform error bound
for all words within the same duration budget. The row carries the units of the read. -/
theorem norm_binned_observation_error_le (word : List ℝ) (frequency center : ι → ℝ) (keep : ι → Bool)
    (row x : ModalState ι) {T δ Λ : ℝ} (duration : totalDuration word ≤ T) (δ_nonneg : 0 ≤ δ)
    (within : ∀ i, keep i = true → |frequency i - center i| ≤ δ)
    (Λ_pos : 0 < Λ) (above : ∀ i, keep i = false → Λ ≤ |frequency i|) :
    ‖inner ℂ row (diagonal (wordMultiplier word ∘ frequency) x) -
      inner ℂ row (diagonal (binnedWordMultiplier word center keep) x)‖ ≤
      (T * δ * ‖row‖ + ‖modalGenerator frequency row‖ / Λ) * ‖x‖ := by
  rw [← inner_sub_right, ← diagonal_sub, inner_diagonal]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  refine (norm_diagonal_le_of_keep _ keep row
    (mul_nonneg ((totalDuration_nonneg word).trans duration) δ_nonneg) ?_).trans
    (add_le_add le_rfl (norm_omitted_le frequency keep row Λ_pos above))
  intro i
  simpa only [norm_conj, Function.comp_apply] using
    norm_sub_binnedWordMultiplier_le word frequency center keep duration within i

/-- A real signed read represented by the real part of the modal inner product
obeys the same bound in its declared output units. -/
theorem abs_re_binned_observation_error_le (word : List ℝ) (frequency center : ι → ℝ) (keep : ι → Bool)
    (row x : ModalState ι) {T δ Λ : ℝ} (duration : totalDuration word ≤ T) (δ_nonneg : 0 ≤ δ)
    (within : ∀ i, keep i = true → |frequency i - center i| ≤ δ)
    (Λ_pos : 0 < Λ) (above : ∀ i, keep i = false → Λ ≤ |frequency i|) :
    |(inner ℂ row (diagonal (wordMultiplier word ∘ frequency) x)).re -
      (inner ℂ row (diagonal (binnedWordMultiplier word center keep) x)).re| ≤
      (T * δ * ‖row‖ + ‖modalGenerator frequency row‖ / Λ) * ‖x‖ := by
  rw [← sub_re]
  exact (abs_re_le_norm _).trans
    (norm_binned_observation_error_le word frequency center keep row x duration δ_nonneg within Λ_pos above)

/-- The single field-dependent complex amplitude for one bin and one fixed dual row. -/
def binAmplitude {β : Type*} [DecidableEq β] (bin : ι → β) (keep : ι → Bool)
    (row x : ModalState ι) (b : β) : ℂ :=
  ∑ i, if keep i then (if bin i = b then x i * conj (row i) else 0) else 0

/-- The binned read is the sum of the amplitudes evolved at their representative frequencies. -/
theorem binned_observation_eq_sum {β : Type*} [Fintype β] [DecidableEq β]
    (word : List ℝ) (bin : ι → β) (center : β → ℝ) (keep : ι → Bool) (row x : ModalState ι) :
    inner ℂ row (diagonal (binnedWordMultiplier word (center ∘ bin) keep) x) =
      ∑ b, wordMultiplier word (center b) * binAmplitude bin keep row x b := by
  simp only [binAmplitude, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [PiLp.inner_apply, diagonal, binnedWordMultiplier, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases keep i with
  | false => simp
  | true => simp [mul_ite, mul_assoc]

end ModalCoordinates

end

end Max.RemeshingMidpointModalWord

/-- info: 'Max.RemeshingMidpointModalWord.eq_multiplier_mul_of_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.eq_multiplier_mul_of_midpoint

/-- info: 'Max.RemeshingMidpointModalWord.norm_multiplier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.norm_multiplier

/-- info: 'Max.RemeshingMidpointModalWord.multiplier_sub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.multiplier_sub_eq

/-- info: 'Max.RemeshingMidpointModalWord.norm_wordMultiplier_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.norm_wordMultiplier_sub_le

/-- info: 'Max.RemeshingMidpointModalWord.inner_modalGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.inner_modalGenerator

/-- info: 'Max.RemeshingMidpointModalWord.norm_binned_state_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.norm_binned_state_error_le

/-- info: 'Max.RemeshingMidpointModalWord.norm_omitted_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.norm_omitted_le

/-- info: 'Max.RemeshingMidpointModalWord.norm_binned_observation_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.norm_binned_observation_error_le

/-- info: 'Max.RemeshingMidpointModalWord.abs_re_binned_observation_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.abs_re_binned_observation_error_le

/-- info: 'Max.RemeshingMidpointModalWord.binned_observation_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointModalWord.binned_observation_eq_sum
