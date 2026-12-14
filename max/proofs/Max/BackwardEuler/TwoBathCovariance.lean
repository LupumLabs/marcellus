import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Directional emission from two labeled baths

The fixed reference supplies all deterministic exterior-input columns. A bath-input rotation
preserves them and changes the covariance that reaches the exterior. The submitted symmetric
matrix is the hot-bath Gram in the *reference bath coordinates*. Its two scalar identities
certify a real realization. A realization over the rational numbers has one further square
condition. Complex phases give a Gaussian-rational construction for these real rational Grams.

Covariance here is the centered second moment in a common, power-normalized port basis.
The model specifies uncorrelated bath inputs and their variances. Actual emission requires
the device coupling as well.
-/

namespace Max.TwoBathCovariance

open Matrix
open scoped BigOperators ComplexConjugate
set_option autoImplicit false

abbrev Mode := Fin 2
abbrev Port := Mode ⊕ Mode
abbrev Block (K : Type*) := Matrix Mode Mode K
abbrev Full (K : Type*) := Matrix Port Port K

def gram {K : Type*} (p q r : K) : Block K := !![p, q; q, r]

def ValidGram {K : Type*} [CommRing K] (p q r : K) : Prop :=
  p + r = 1 ∧ p * r = q ^ 2

/-- Column zero is cold and column one is hot, in the same named input basis throughout. -/
def hotGram {K : Type*} [Mul K] (Q : Block K) : Block K :=
  Matrix.of fun i j => Q i 1 * Q j 1

def RealizesHot {K : Type*} [CommRing K] (P : Block K) : Prop :=
  ∃ Q : Block K, Q.transpose * Q = 1 ∧ hotGram Q = P

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem factor_iff (p q r : K) :
    (∃ x y : K, x ^ 2 + y ^ 2 = 1 ∧ x ^ 2 = p ∧ x*y = q ∧ y ^ 2 = r) ↔
      ValidGram p q r ∧ IsSquare p := by
  constructor
  · rintro ⟨x,y,h,rfl,rfl,rfl⟩
    exact ⟨⟨h, by ring⟩, ⟨x, by ring⟩⟩
  · rintro ⟨⟨ht,hr⟩, ⟨x,hx⟩⟩
    have hs : x ^ 2 = p := by rw [hx]; ring
    by_cases hz : x = 0
    · subst x
      have hp : p = 0 := by simpa using hs.symm
      subst p
      have hq : q = 0 := by nlinarith
      have hh : r = 1 := by linarith
      subst q r
      exact ⟨0,1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · have hy : (q/x) ^ 2 = r := by
        rw [div_pow]
        apply (div_eq_iff (pow_ne_zero 2 hz)).2
        rw [hs, ← hr, mul_comm]
      exact ⟨x,q/x, by rw [hs,hy,ht], hs, by field_simp, hy⟩

/-- In any ordered field the only extra requirement for amplitudes is one square.
The zero pivot is included and does not require division. -/
theorem field_iff (p q r : K) :
    RealizesHot (gram p q r) ↔ ValidGram p q r ∧ IsSquare p := by
  rw [← factor_iff]
  constructor
  · rintro ⟨Q,hQ,hP⟩
    have hn := congrFun (congrFun hQ 1) 1
    have hp := congrFun (congrFun hP 0) 0
    have hb := congrFun (congrFun hP 0) 1
    have hr := congrFun (congrFun hP 1) 1
    refine ⟨Q 0 1, Q 1 1, ?_, ?_, ?_, ?_⟩
    · simpa [mul_apply, Fin.sum_univ_two, pow_two] using hn
    · simpa [hotGram, gram, pow_two] using hp
    · simpa [hotGram, gram] using hb
    · simpa [hotGram, gram, pow_two] using hr
  · rintro ⟨x,y,hn,hp,hb,hr⟩
    refine ⟨!![-y, x; x, y], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mul_apply, Fin.sum_univ_two, one_apply] <;> nlinarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hotGram, gram] <;> nlinarith

end Ordered

theorem rational_iff (p q r : ℚ) :
    RealizesHot (gram p q r) ↔ ValidGram p q r ∧ IsSquare p := field_iff p q r

theorem real_iff (p q r : ℝ) : RealizesHot (gram p q r) ↔ ValidGram p q r := by
  rw [field_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨ht,hr⟩ := h
  have hp : 0 ≤ p := by
    by_contra! hn
    have hh : 0 < r := by linarith
    nlinarith [mul_neg_of_neg_of_pos hn hh, sq_nonneg q]
  exact ⟨Real.sqrt p, by rw [← sq, Real.sq_sqrt hp]⟩

theorem real_of_rational_valid {p q r : ℚ} (h : ValidGram p q r) :
    RealizesHot (gram (p : ℝ) (q : ℝ) (r : ℝ)) := by
  apply (real_iff _ _ _).2
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

section Frame
variable {K E B : Type*} [CommRing K] [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- Two lossless completions sharing all signed exterior-input columns differ only
by a right bath-input rotation. Both reference Gram identities follow from either one. -/
theorem shared_frame (U₀ U : Matrix (E ⊕ B) (E ⊕ B) K)
    (h₀ : U₀.transpose*U₀=1) (h₂ : U.transpose*U=1)
    (same : ∀ i j,U i (Sum.inl j)=U₀ i (Sum.inl j)) :
    ∃ Q : Matrix B B K, Q.transpose*Q=1 ∧ U=U₀*fromBlocks 1 0 0 Q := by
  have h₁ : U₀*U₀.transpose=1 := mul_eq_one_comm.mp h₀
  let V := U₀.transpose*U
  let Q := toBlocks₂₂ V
  have left (i) (j : E) : V i (Sum.inl j)=(1 : Matrix (E ⊕ B) (E ⊕ B) K) i (Sum.inl j) := by
    rw [← h₀]; simp only [V, mul_apply, same]
  have top (i : E) (j) : V (Sum.inl i) j=(1 : Matrix (E ⊕ B) (E ⊕ B) K) (Sum.inl i) j := by
    rw [← h₂]; simp only [V, mul_apply, transpose_apply, same]
  have split : V=fromBlocks 1 0 0 Q := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simpa [one_apply] using top i (Sum.inl j)
    · simpa [one_apply] using top i (Sum.inr j)
    · simpa [one_apply] using left (Sum.inr i) j
    · rfl
  have hv : V.transpose*V=1 := by
    dsimp [V]
    rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc U₀ U₀.transpose U,
      h₁, one_mul, h₂]
  refine ⟨Q, ?_, ?_⟩
  · rw [split, fromBlocks_transpose, fromBlocks_multiply] at hv
    ext i j
    have x := congrFun (congrFun hv (Sum.inr i)) (Sum.inr j)
    simpa [one_apply] using x
  · calc U = (U₀*U₀.transpose)*U := by rw [h₁, one_mul]
         _ = U₀*V := Matrix.mul_assoc _ _ _
         _ = _ := by rw [split]

/-- Every bath rotation supplies a lossless completion of the identical named frame. -/
theorem rotate_frame (U₀ : Matrix (E ⊕ B) (E ⊕ B) K) (Q : Matrix B B K)
    (h₀ : U₀.transpose*U₀=1) (hq : Q.transpose*Q=1) :
    let U := U₀*fromBlocks (1 : Matrix E E K) 0 0 Q
    U.transpose*U=1 ∧ ∀ i j, U i (Sum.inl j)=U₀ i (Sum.inl j) := by
  let R := fromBlocks (1 : Matrix E E K) 0 0 Q
  have hr : R.transpose*R=1 := by
    dsimp [R]
    rw [fromBlocks_transpose, fromBlocks_multiply]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [hq, one_apply]
  change (U₀*R).transpose*(U₀*R)=1 ∧ _
  constructor
  · rw [transpose_mul, mul_assoc, ← mul_assoc U₀.transpose U₀ R, h₀, one_mul, hr]
  · intro i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]

end Frame

section Covariance
variable {K : Type*} [CommRing K]

def weightedGram (θ₀ θ₁ : K) (P : Block K) : Block K := θ₀ • (1-P) + θ₁ • P

def emitted (L : Block K) (θ₀ θ₁ : K) (P : Block K) : Block K :=
  L * weightedGram θ₀ θ₁ P * L.transpose

/-- Actual bath-to-exterior block of the specified full device, with centered
uncorrelated inputs at the named variances. -/
def actualEmission (U : Full K) (θ₀ θ₁ : K) : Block K :=
  let L := toBlocks₁₂ U
  L * diagonal ![θ₀, θ₁] * L.transpose

/-- A proposed output is compatible with some completion with the entire committed frame. -/
def CovariancePossible (U₀ : Full K) (θ₀ θ₁ : K) (N : Block K) : Prop :=
  ∃ U : Full K, U.transpose*U=1 ∧ (∀ i j, U i (Sum.inl j)=U₀ i (Sum.inl j)) ∧
    actualEmission U θ₀ θ₁ = N

theorem bath_block_rotate (U₀ : Full K) (Q : Block K) :
    toBlocks₁₂ (U₀ * fromBlocks (1 : Block K) 0 0 Q) = toBlocks₁₂ U₀ * Q := by
  ext i j
  simp [toBlocks₁₂, mul_apply, Fintype.sum_sum_type]

theorem rotated_diagonal (Q : Block K) (θ₀ θ₁ : K) (h : Q.transpose*Q=1) :
    Q * diagonal ![θ₀, θ₁] * Q.transpose = weightedGram θ₀ θ₁ (hotGram Q) := by
  have hh : Q*Q.transpose=1 := mul_eq_one_comm.mp h
  ext i j
  have ij := congrFun (congrFun hh i) j
  simp only [mul_apply, Fin.sum_univ_two, transpose_apply] at ij
  simp [mul_apply, Fin.sum_univ_two, weightedGram, hotGram, ← ij]
  ring

/-- This equality identifies the statistic of one actual completion. -/
theorem actual_rotated (U₀ : Full K) (Q : Block K) (θ₀ θ₁ : K)
    (hq : Q.transpose*Q=1) :
    actualEmission (U₀ * fromBlocks (1 : Block K) 0 0 Q) θ₀ θ₁ =
      emitted (toBlocks₁₂ U₀) θ₀ θ₁ (hotGram Q) := by
  unfold actualEmission emitted
  dsimp only
  rw [bath_block_rotate, transpose_mul, ← rotated_diagonal Q θ₀ θ₁ hq]
  simp only [Matrix.mul_assoc]

/-- Centered bath samples whose weighted second moment is the specified diagonal
have the claimed exterior second moment through this particular device. -/
theorem actual_of_centered_samples {S : Type*} [Fintype S] [DecidableEq S]
    (U : Full K) (θ₀ θ₁ : K) (X : Matrix Mode S K) (w : S → K)
    (h : X * diagonal w * X.transpose = diagonal ![θ₀, θ₁]) :
    let Y := toBlocks₁₂ U * X
    Y * diagonal w * Y.transpose = actualEmission U θ₀ θ₁ := by
  unfold actualEmission
  dsimp
  rw [← h, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem covariance_of_lift (U₀ : Full K) (h₀ : U₀.transpose*U₀=1)
    (θ₀ θ₁ : K) (P : Block K) (h : RealizesHot P) :
    CovariancePossible U₀ θ₀ θ₁ (emitted (toBlocks₁₂ U₀) θ₀ θ₁ P) := by
  obtain ⟨Q,hq,rfl⟩ := h
  obtain ⟨ho,hf⟩ := rotate_frame U₀ Q h₀ hq
  exact ⟨_,ho,hf,actual_rotated U₀ Q θ₀ θ₁ hq⟩

end Covariance

section Identifiability
variable {K : Type*} [Field K]

/-- Distinct temperatures and an injective exterior coupling recover the submitted
Gram from its complete covariance. -/
theorem emitted_injective (L : Block K) (θ₀ θ₁ : K)
    (hinv : L.det ≠ 0) (ht : θ₀ ≠ θ₁) :
    Function.Injective (emitted L θ₀ θ₁) := by
  intro P P' h
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hinv
  letI := L.invertibleOfIsUnitDet hu
  letI := L.transpose.invertibleOfIsUnitDet (L.isUnit_det_transpose hu)
  unfold emitted at h
  have hm := (Matrix.mul_left_inj_of_invertible L.transpose).mp h
  have hw := (Matrix.mul_right_inj_of_invertible L).mp hm
  ext i j
  have he := congrFun (congrFun hw i) j
  simp only [weightedGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at he
  have hz : (θ₀-θ₁)*(P i j-P' i j)=0 := by linear_combination -he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht))

/-- Exact equivalence for the *given exterior output*, over the chosen amplitude
field. Invertibility and the variance gap are used only for necessity. -/
theorem covariance_iff (U₀ : Full K) (h₀ : U₀.transpose*U₀=1) (θ₀ θ₁ : K)
    (hinv : (toBlocks₁₂ U₀).det ≠ 0) (ht : θ₀ ≠ θ₁) (P : Block K) :
    CovariancePossible U₀ θ₀ θ₁ (emitted (toBlocks₁₂ U₀) θ₀ θ₁ P) ↔ RealizesHot P := by
  refine ⟨?_,covariance_of_lift U₀ h₀ θ₀ θ₁ P⟩
  rintro ⟨U,hu,hf,he⟩
  obtain ⟨Q,hq,rfl⟩ := shared_frame U₀ U h₀ hu hf
  refine ⟨Q,hq,emitted_injective _ θ₀ θ₁ hinv ht ?_⟩
  rwa [actual_rotated U₀ Q θ₀ θ₁ hq] at he

end Identifiability

/-- A complex scalar has rational Cartesian components in the fixed phase convention. -/
def GaussianRational (z : ℂ) : Prop := ∃ a b : ℚ, z = ⟨(a : ℝ), (b : ℝ)⟩

def gaussian (a b : ℚ) : ℂ := ⟨(a : ℝ), (b : ℝ)⟩

def gaussianMix (p q r : ℚ) : Block ℂ :=
  !![gaussian r (-q), gaussian p q; gaussian (-q) p, gaussian q r]

def complexHot (Q : Block ℂ) : Block ℂ :=
  Matrix.of fun i j => Q i 1 * star (Q j 1)

/-- Real rational rank-one Grams admit a Gaussian-rational unitary amplitude
matrix. The entries are signed input coordinates, so no square root is needed. -/
theorem gaussian_lift (p q r : ℚ) (h : ValidGram p q r) :
    let Q := gaussianMix p q r
    Q.conjTranspose * Q = 1 ∧ Q * Q.conjTranspose = 1 ∧
    complexHot Q = gram (p : ℂ) (q : ℂ) (r : ℂ) ∧ ∀ i j, GaussianRational (Q i j) := by
  have ht : (p : ℝ) + r = 1 := by exact_mod_cast h.1
  have hr : (p : ℝ) * r = (q : ℝ)^2 := by exact_mod_cast h.2
  have hp : (p : ℝ)^2 + (q : ℝ)^2 = p := by linear_combination (p : ℝ)*ht-hr
  have hh : (r : ℝ)^2 + (q : ℝ)^2 = r := by linear_combination (r : ℝ)*ht-hr
  have hb : (p : ℝ)*q + (q : ℝ)*r = q := by linear_combination (q : ℝ)*ht
  dsimp only
  have unit : (gaussianMix p q r).conjTranspose * gaussianMix p q r = 1 := by
    apply Matrix.ext
    intro i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      simp [gaussianMix, gaussian, mul_apply, Fin.sum_univ_two, one_apply,
        Complex.mul_re, Complex.mul_im] <;> nlinarith
  refine ⟨unit, mul_eq_one_comm.mp unit, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      simp [complexHot, gaussianMix, gaussian, gram, Complex.mul_re, Complex.mul_im] <;> nlinarith
  · intro i j
    fin_cases i <;> fin_cases j <;> exact ⟨_, _, rfl⟩

/-- Centered complex waves use conjugate transpose in their spectral covariance. -/
def complexEmission (U : Full ℂ) (θ₀ θ₁ : ℝ) : Block ℂ :=
  let L := toBlocks₁₂ U
  L * diagonal ![(θ₀ : ℂ), (θ₁ : ℂ)] * L.conjTranspose

private theorem shared_unitary_frame (U₀ U : Full ℂ)
    (h₀ : U₀.conjTranspose * U₀ = 1) (hu : U.conjTranspose * U = 1)
    (same : ∀ i j, U i (Sum.inl j) = U₀ i (Sum.inl j)) :
    ∃ Q : Block ℂ, Q.conjTranspose * Q = 1 ∧ U = U₀ * fromBlocks 1 0 0 Q := by
  have h₁ : U₀ * U₀.conjTranspose = 1 := mul_eq_one_comm.mp h₀
  let V := U₀.conjTranspose * U
  let Q := toBlocks₂₂ V
  have left (i : Port) (j : Mode) : V i (Sum.inl j) = (1 : Full ℂ) i (Sum.inl j) := by
    rw [← h₀]
    simp only [V, mul_apply, same]
  have top (i : Mode) (j : Port) : V (Sum.inl i) j = (1 : Full ℂ) (Sum.inl i) j := by
    rw [← hu]
    simp only [V, mul_apply, conjTranspose_apply, same]
  have split : V = fromBlocks 1 0 0 Q := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simpa [one_apply] using top i (Sum.inl j)
    · simpa [one_apply] using top i (Sum.inr j)
    · simpa [one_apply] using left (Sum.inr i) j
    · rfl
  have hv : V.conjTranspose * V = 1 := by
    dsimp [V]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc,
      ← mul_assoc U₀ U₀.conjTranspose U, h₁, one_mul, hu]
  refine ⟨Q, ?_, ?_⟩
  · rw [split, fromBlocks_conjTranspose, fromBlocks_multiply] at hv
    ext i j
    simpa [one_apply] using congrFun (congrFun hv (Sum.inr i)) (Sum.inr j)
  · rw [← split, ← mul_assoc, h₁, one_mul]

/-- Conjugate-transpose counterpart of the real deterministic frame construction. -/
theorem rotate_unitary_frame (U₀ : Full ℂ) (Q : Block ℂ)
    (h₀ : U₀.conjTranspose * U₀ = 1) (hq : Q.conjTranspose * Q = 1) :
    let U := U₀ * fromBlocks (1 : Block ℂ) 0 0 Q
    U.conjTranspose * U = 1 ∧ ∀ i j, U i (Sum.inl j) = U₀ i (Sum.inl j) := by
  let R := fromBlocks (1 : Block ℂ) 0 0 Q
  have hr : R.conjTranspose * R = 1 := by
    dsimp [R]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [hq, one_apply]
  change (U₀*R).conjTranspose*(U₀*R) = 1 ∧ _
  constructor
  · rw [conjTranspose_mul, mul_assoc, ← mul_assoc U₀.conjTranspose U₀ R, h₀, one_mul, hr]
  · intro i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]

theorem complex_actual_rotated (U₀ : Full ℂ) (Q : Block ℂ) (θ₀ θ₁ : ℝ)
    (hq : Q.conjTranspose * Q = 1) :
    let L := toBlocks₁₂ U₀
    complexEmission (U₀ * fromBlocks (1 : Block ℂ) 0 0 Q) θ₀ θ₁ =
      L * weightedGram (θ₀ : ℂ) (θ₁ : ℂ) (complexHot Q) * L.conjTranspose := by
  have hh : Q * Q.conjTranspose = 1 := mul_eq_one_comm.mp hq
  have hd : Q * diagonal ![(θ₀ : ℂ), (θ₁ : ℂ)] * Q.conjTranspose =
      weightedGram (θ₀ : ℂ) (θ₁ : ℂ) (complexHot Q) := by
    apply Matrix.ext
    intro i j
    have ij := congrFun (congrFun hh i) j
    simp only [mul_apply, Fin.sum_univ_two, conjTranspose_apply] at ij
    simp [mul_apply, Fin.sum_univ_two, weightedGram, complexHot, ← ij]
    ring
  dsimp only [complexEmission]
  rw [bath_block_rotate, conjTranspose_mul, ← hd]
  simp only [Matrix.mul_assoc]

theorem gaussian_completion (U₀ : Full ℂ) (h₀ : U₀.conjTranspose * U₀ = 1)
    (θ₀ θ₁ : ℝ) (p q r : ℚ) (h : ValidGram p q r) :
    let Q := gaussianMix p q r
    let U := U₀ * fromBlocks (1 : Block ℂ) 0 0 Q
    U.conjTranspose*U=1 ∧ (∀ i j, U i (Sum.inl j)=U₀ i (Sum.inl j)) ∧
    complexEmission U θ₀ θ₁ = toBlocks₁₂ U₀ *
      weightedGram (θ₀ : ℂ) (θ₁ : ℂ) (gram (p : ℂ) (q : ℂ) (r : ℂ)) *
      (toBlocks₁₂ U₀).conjTranspose := by
  obtain ⟨hq,_,hg,_⟩ := gaussian_lift p q r h
  obtain ⟨hu,hf⟩ := rotate_unitary_frame U₀ _ h₀ hq
  exact ⟨hu,hf, by simpa [hg] using complex_actual_rotated U₀ _ θ₀ θ₁ hq⟩

theorem validGram_iff_trace_det {K : Type*} [CommRing K] (p q r : K) :
    ValidGram p q r ↔ (gram p q r).trace = 1 ∧ (gram p q r).det = 0 := by
  simp [ValidGram, gram, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, sub_eq_zero, pow_two]

theorem reference_orthogonal {K : Type*} [Field K] [CharZero K] (U₀ : Full ℚ)
    (h₀ : U₀.transpose * U₀ = 1) :
    let V := (Rat.castHom K).mapMatrix U₀
    V.transpose * V = 1 := by
  change (Rat.castHom K).mapMatrix U₀.transpose * (Rat.castHom K).mapMatrix U₀ = 1
  rw [← map_mul, h₀, map_one]

theorem rational_covariance_iff (U₀ : Full ℚ) (h₀ : U₀.transpose*U₀=1) (θ₀ θ₁ : ℚ)
    (hinv : (toBlocks₁₂ U₀).det ≠ 0) (ht : θ₀ ≠ θ₁) (p q r : ℚ) :
    CovariancePossible U₀ θ₀ θ₁ (emitted (toBlocks₁₂ U₀) θ₀ θ₁ (gram p q r)) ↔
      ValidGram p q r ∧ IsSquare p :=
  (covariance_iff U₀ h₀ θ₀ θ₁ hinv ht _).trans (rational_iff p q r)

theorem real_covariance_iff (U₀ : Full ℝ) (h₀ : U₀.transpose*U₀=1) (θ₀ θ₁ : ℝ)
    (hinv : (toBlocks₁₂ U₀).det ≠ 0) (ht : θ₀ ≠ θ₁) (p q r : ℝ) :
    CovariancePossible U₀ θ₀ θ₁ (emitted (toBlocks₁₂ U₀) θ₀ θ₁ (gram p q r)) ↔
      ValidGram p q r := (covariance_iff U₀ h₀ θ₀ θ₁ hinv ht _).trans (real_iff p q r)

theorem gaussian_zero : GaussianRational 0 := ⟨0,0,by apply Complex.ext <;> simp⟩

theorem gaussian_rat (x : ℚ) : GaussianRational (x : ℂ) :=
  ⟨x,0,by apply Complex.ext <;> simp⟩

theorem GaussianRational.add {z w : ℂ} (hz : GaussianRational z) (hw : GaussianRational w) :
    GaussianRational (z+w) := by
  rcases hz with ⟨a,b,rfl⟩
  rcases hw with ⟨c,d,rfl⟩
  exact ⟨a+c,b+d,by apply Complex.ext <;> simp⟩

theorem GaussianRational.mul {z w : ℂ} (hz : GaussianRational z) (hw : GaussianRational w) :
    GaussianRational (z*w) := by
  rcases hz with ⟨a,b,rfl⟩
  rcases hw with ⟨c,d,rfl⟩
  exact ⟨a*c-b*d,a*d+b*c,by apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]⟩

private theorem gaussian_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (h : ∀ i, GaussianRational (z i)) : GaussianRational (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussian_zero
  | insert i s hi ih => simpa [hi] using (h i).add ih

/-- All amplitudes of the entire synthesized device have rational Cartesian parts
when the complete reference has them. -/
theorem gaussian_rotated_entries (U₀ : Full ℂ) (Q : Block ℂ)
    (h₀ : ∀ i j, GaussianRational (U₀ i j)) (hq : ∀ i j, GaussianRational (Q i j)) :
    ∀ i j, GaussianRational ((U₀ * fromBlocks (1 : Block ℂ) 0 0 Q) i j) := by
  intro i j
  rw [mul_apply]
  apply gaussian_sum Finset.univ
  intro k
  apply (h₀ i k).mul
  rcases k with k|k <;> rcases j with j|j
  · by_cases h : k = j <;> simp [one_apply,h,gaussian_zero,show GaussianRational 1 from
      by simpa using gaussian_rat 1]
  · exact gaussian_zero
  · exact gaussian_zero
  · exact hq _ _

theorem complex_reference_unitary (U₀ : Full ℚ) (h₀ : U₀.transpose * U₀ = 1) :
    let V := (Rat.castHom ℂ).mapMatrix U₀
    V.conjTranspose * V = 1 := by
  let V := (Rat.castHom ℂ).mapMatrix U₀
  have hc : V.conjTranspose = V.transpose := by
    apply Matrix.ext
    intro i j
    change star ((U₀ j i : ℚ) : ℂ) = (U₀ j i : ℂ)
    simp
  change V.conjTranspose * V = _
  rw [hc]
  exact reference_orthogonal U₀ h₀

/-- An exact rational reference and rational Gram give a full Gaussian-rational
unitary completion of the same frame with the candidate exterior covariance. -/
theorem gaussian_of_rational_reference (U₀ : Full ℚ) (h₀ : U₀.transpose * U₀ = 1)
    (p q r : ℚ) (h : ValidGram p q r) (θ₀ θ₁ : ℝ) :
    let V := (Rat.castHom ℂ).mapMatrix U₀
    let U := V * fromBlocks (1 : Block ℂ) 0 0 (gaussianMix p q r)
    U.conjTranspose*U=1 ∧ (∀ i j, U i (Sum.inl j)=V i (Sum.inl j)) ∧
    (∀ i j, GaussianRational (U i j)) ∧
    complexEmission U θ₀ θ₁ = toBlocks₁₂ V *
      weightedGram (θ₀ : ℂ) (θ₁ : ℂ) (gram (p : ℂ) (q : ℂ) (r : ℂ)) *
      (toBlocks₁₂ V).conjTranspose := by
  let V := (Rat.castHom ℂ).mapMatrix U₀
  obtain ⟨hu,hf,he⟩ := gaussian_completion V (complex_reference_unitary U₀ h₀) θ₀ θ₁ p q r h
  exact ⟨hu,hf,gaussian_rotated_entries V _ (fun i j => gaussian_rat (U₀ i j))
    (gaussian_lift p q r h).2.2.2,he⟩

theorem emitted_cast {K : Type*} [Field K] [CharZero K] (L P : Block ℚ) (θ₀ θ₁ : ℚ) :
    (Rat.castHom K).mapMatrix (emitted L θ₀ θ₁ P) =
      emitted ((Rat.castHom K).mapMatrix L) (θ₀ : K) (θ₁ : K) ((Rat.castHom K).mapMatrix P) := by
  ext i j
  change ((emitted L θ₀ θ₁ P i j : ℚ) : K)=_
  simp [emitted, weightedGram, mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The covariance read back as rational words is compatible with a real full
device precisely when its reference-coordinate Gram passes the two scalar rows. -/
theorem real_covariance_of_words_iff (U₀ : Full ℚ) (h₀ : U₀.transpose*U₀=1)
    (θ₀ θ₁ : ℚ) (hinv : (toBlocks₁₂ U₀).det ≠ 0) (ht : θ₀ ≠ θ₁) (p q r : ℚ) :
    let V := (Rat.castHom ℝ).mapMatrix U₀
    let N := (Rat.castHom ℝ).mapMatrix (emitted (toBlocks₁₂ U₀) θ₀ θ₁ (gram p q r))
    CovariancePossible V (θ₀ : ℝ) (θ₁ : ℝ) N ↔ ValidGram p q r := by
  let V := (Rat.castHom ℝ).mapMatrix U₀
  have hl : (Rat.castHom ℝ).mapMatrix (toBlocks₁₂ U₀) = toBlocks₁₂ V := rfl
  have hd : (toBlocks₁₂ V).det ≠ 0 := by
    have he : (toBlocks₁₂ V).det = ((toBlocks₁₂ U₀).det : ℝ) := by
      simp [V,det_fin_two,toBlocks₁₂]
    rw [he]
    exact_mod_cast hinv
  have hg : (Rat.castHom ℝ).mapMatrix (gram p q r)=gram (p : ℝ) (q : ℝ) (r : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  dsimp only
  rw [emitted_cast,hl,hg,real_covariance_iff V (reference_orthogonal U₀ h₀) _ _ hd
    (by exact_mod_cast ht)]
  constructor <;> intro h <;> exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩


/-- Rejection of the projector equations rules out even complex amplitudes
for the given covariance of a real rational Gram in this frame. -/
theorem validGram_of_complex_covariance (U₀ : Full ℚ) (h₀ : U₀.transpose * U₀ = 1)
    (θ₀ θ₁ : ℚ) (hinv : (toBlocks₁₂ U₀).det ≠ 0) (ht : θ₀ ≠ θ₁) (p q r : ℚ)
    (U : Full ℂ) (hu : U.conjTranspose * U = 1)
    (same : ∀ i j, U i (Sum.inl j) = ((Rat.castHom ℂ).mapMatrix U₀) i (Sum.inl j))
    (cov : complexEmission U (θ₀ : ℝ) (θ₁ : ℝ) = (Rat.castHom ℂ).mapMatrix
      (emitted (toBlocks₁₂ U₀) θ₀ θ₁ (gram p q r))) : ValidGram p q r := by
  let V := (Rat.castHom ℂ).mapMatrix U₀
  let L := toBlocks₁₂ V
  have hL : (Rat.castHom ℂ).mapMatrix (toBlocks₁₂ U₀) = L := rfl
  have starL : L.conjTranspose = L.transpose := by
    ext i j
    change star ((toBlocks₁₂ U₀ j i : ℚ) : ℂ) = ((toBlocks₁₂ U₀ j i : ℚ) : ℂ)
    simp
  have hdet : L.det ≠ 0 := by
    have eq : L.det = ((toBlocks₁₂ U₀).det : ℂ) := by
      simp [L, V, det_fin_two, toBlocks₁₂]
    rw [eq]
    exact_mod_cast hinv
  have hG : (Rat.castHom ℂ).mapMatrix (gram p q r) = gram (p : ℂ) (q : ℂ) (r : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨Q, hQ, rfl⟩ := shared_unitary_frame V U (complex_reference_unitary U₀ h₀) hu same
  rw [complex_actual_rotated V Q _ _ hQ, emitted_cast, hL, hG] at cov
  change L * weightedGram _ _ (complexHot Q) * L.conjTranspose = _ at cov
  rw [starL] at cov
  push_cast at cov
  have sameHot := emitted_injective L (θ₀ : ℂ) (θ₁ : ℂ) hdet (by exact_mod_cast ht) cov
  have qTrace : (complexHot Q).trace = 1 := by
    have h := congrFun (congrFun hQ 1) 1
    simpa [Matrix.trace, complexHot, Fin.sum_univ_two, mul_apply, conjTranspose_apply, mul_comm]
      using h
  have qDet : (complexHot Q).det = 0 := by
    simp only [det_fin_two, complexHot, Matrix.of_apply]
    ring
  rw [sameHot] at qTrace qDet
  have valid := (validGram_iff_trace_det (p : ℂ) (q : ℂ) (r : ℂ)).mpr ⟨qTrace, qDet⟩
  exact ⟨by exact_mod_cast valid.1, by exact_mod_cast valid.2⟩

end Max.TwoBathCovariance
