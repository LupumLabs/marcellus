import Max.Contact.OrderThreeTraceKernel
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Two invariant four-dimensional spaces of real cubics testing necessary
conditions for a structured catalecticant kernel. The examples are realized
by linear quotient maps. Realization by a Whitney sixth moment is a separate condition. -/

namespace Max.OrderThreeTraceKernelRegressions

open MvPolynomial Max.OrderThreeTraceKernel

set_option autoImplicit false

noncomputable section

abbrev P := Poly ℝ
private abbrev a : P := X 0
private abbrev b : P := X 1
private abbrev c : P := X 2
private abbrev d : P := X 3

private def encode (v₀ v₁ v₂ v₃ : P) : (Fin 4 → ℝ) →ₗ[ℝ] P :=
  (LinearMap.proj 0).smulRight v₀ + (LinearMap.proj 1).smulRight v₁ +
    (LinearMap.proj 2).smulRight v₂ + (LinearMap.proj 3).smulRight v₃

private theorem encode_apply (v₀ v₁ v₂ v₃ : P) (x : Fin 4 → ℝ) :
    encode v₀ v₁ v₂ v₃ x = C (x 0) * v₀ + C (x 1) * v₁ + C (x 2) * v₂ + C (x 3) * v₃ := by
  simp [encode, smul_eq_C_mul]

/-- Two copies of the rotating plane, multiplied respectively by c² and d². -/
def standardCode : (Fin 4 → ℝ) →ₗ[ℝ] P := encode (a * c ^ 2) (b * c ^ 2) (a * d ^ 2) (b * d ^ 2)

private theorem standard_injective : Function.Injective standardCode := by
  intro x y h
  funext i
  fin_cases i
  · simpa [standardCode, encode_apply, a, b, c, d, Matrix.cons_val] using
      congrArg (eval (![1, 0, 1, 0] : Fin 4 → ℝ)) h
  · simpa [standardCode, encode_apply, a, b, c, d, Matrix.cons_val] using
      congrArg (eval (![0, 1, 1, 0] : Fin 4 → ℝ)) h
  · simpa [standardCode, encode_apply, a, b, c, d, Matrix.cons_val] using
      congrArg (eval (![1, 0, 0, 1] : Fin 4 → ℝ)) h
  · simpa [standardCode, encode_apply, a, b, c, d, Matrix.cons_val] using
      congrArg (eval (![0, 1, 0, 1] : Fin 4 → ℝ)) h

private theorem standard_rotate (x : Fin 4 → ℝ) :
    rot ℝ (standardCode x) = standardCode ![-x 1, x 0 - x 1, -x 3, x 2 - x 3] := by
  simp [standardCode, encode_apply, a, b, c, d, Matrix.cons_val]
  ring

private theorem standard_homogeneous (x : Fin 4 → ℝ) : (standardCode x).IsHomogeneous 3 := by
  rw [standardCode, encode_apply]
  repeat' apply IsHomogeneous.add
  all_goals exact ((isHomogeneous_X ℝ _).mul ((isHomogeneous_X ℝ _).pow 2)).C_mul _

private theorem standard_stable (p : P) (h : p ∈ LinearMap.range standardCode) :
    rot ℝ p ∈ LinearMap.range standardCode := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, (standard_rotate x).symm⟩

private theorem standard_fixed_zero (p : P) (h : p ∈ LinearMap.range standardCode)
    (fixed : rot ℝ p = p) : p = 0 := by
  obtain ⟨x, rfl⟩ := h
  rw [standard_rotate] at fixed
  have hx := standard_injective fixed
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  have h3 := congrFun hx 3
  simp only [Matrix.cons_val] at h0 h1 h2 h3
  have hz : x = 0 := by
    funext i
    fin_cases i
    · change x 0 = 0; linarith only [h0, h1]
    · change x 1 = 0; linarith only [h0, h1]
    · change x 2 = 0; linarith only [h2, h3]
    · change x 3 = 0; linarith only [h2, h3]
  rw [hz, map_zero]

/-- A four-dimensional invariant kernel with no fixed cubic and no product.
The quotient map exhibits it as the exact kernel of a linear map. -/
theorem four_dimensional_standard_kernel :
    let K := LinearMap.range standardCode
    LinearMap.ker K.mkQ = K ∧ Module.finrank ℝ K = 4 ∧ K ≤ Cubic ℝ ∧
    (∀ p ∈ K, rot ℝ p ∈ K) ∧ (∀ p ∈ K, rot ℝ p = p → p = 0) ∧
    ∀ q : P, q ≠ 0 → ∃ i : Fin 4, q * X i ∉ K := by
  dsimp only
  refine ⟨Submodule.ker_mkQ _, ?_, ?_, standard_stable, standard_fixed_zero, ?_⟩
  · rw [LinearMap.finrank_range_of_inj standard_injective, Module.finrank_pi]
    simp
  · rintro _ ⟨x, rfl⟩
    exact standard_homogeneous x
  · intro q hq
    by_contra! h
    obtain ⟨p, hp, fixed, nonzero⟩ := exists_fixed_of_contains_products ℝ _ standard_stable hq h
    exact nonzero (standard_fixed_zero p hp fixed)

/-- All four directions multiplied by the repeated factor c². -/
def repeatedCode : (Fin 4 → ℝ) →ₗ[ℝ] P :=
  (LinearMap.mulLeft ℝ (c ^ 2)).comp (encode a b c d)

private theorem repeated_apply (x : Fin 4 → ℝ) :
    repeatedCode x = c ^ 2 * (C (x 0) * a + C (x 1) * b + C (x 2) * c + C (x 3) * d) := by
  simp [repeatedCode, encode_apply]

private theorem repeated_injective : Function.Injective repeatedCode := by
  intro x y h
  simp only [repeated_apply, mul_right_inj' (pow_ne_zero 2 (X_ne_zero (2 : Fin 4)))] at h
  funext i
  have e := congrArg (eval (fun j => if j = i then (1 : ℝ) else 0)) h
  fin_cases i <;> simpa [a, b, c, d] using e

private theorem repeated_rotate (x : Fin 4 → ℝ) :
    rot ℝ (repeatedCode x) = repeatedCode ![-x 1, x 0 - x 1, x 2, x 3] := by
  simp [repeated_apply, a, b, c, d, Matrix.cons_val]
  ring

private def fixedCoordinates : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![0, 0, x 0, x 1]
  map_add' := by intro x y; funext i; fin_cases i <;> simp [Matrix.cons_val]
  map_smul' := by intro s x; funext i; fin_cases i <;> simp [Matrix.cons_val]

private def fixedCode := repeatedCode.comp fixedCoordinates

private theorem fixed_injective : Function.Injective fixedCode := by
  intro x y h
  change repeatedCode ![0, 0, x 0, x 1] = repeatedCode ![0, 0, y 0, y 1] at h
  have h' := repeated_injective h
  funext i
  fin_cases i
  · exact congrFun h' 2
  · exact congrFun h' 3

private theorem repeated_fixedSpace :
    LinearMap.range repeatedCode ⊓ LinearMap.ker ((rot ℝ).toLinearMap - LinearMap.id) =
      LinearMap.range fixedCode := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, fixed⟩
    change rot ℝ (repeatedCode x) - repeatedCode x = 0 at fixed
    have hx := repeated_injective ((repeated_rotate x).symm.trans (sub_eq_zero.mp fixed))
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp only [Matrix.cons_val] at h0 h1
    refine ⟨![x 2, x 3], congrArg repeatedCode ?_⟩
    funext i
    fin_cases i
    · change 0 = x 0; linarith only [h0, h1]
    · change 0 = x 1; linarith only [h0, h1]
    · rfl
    · rfl
  · rintro ⟨x, rfl⟩
    refine ⟨⟨![0, 0, x 0, x 1], rfl⟩, ?_⟩
    change rot ℝ (repeatedCode ![0, 0, x 0, x 1]) - repeatedCode ![0, 0, x 0, x 1] = 0
    rw [repeated_rotate]
    simp [Matrix.cons_val]

private theorem scalar_multiple_of_dvd_linear {u : P} (hu : u ≠ 0)
    (degree : u.IsHomogeneous 1) (dvd : c ∣ u) : ∃ s : ℝ, u = s • c := by
  obtain ⟨w, hw⟩ := dvd
  have hw₀ : w ≠ 0 := fun hz => hu (by rw [hw, hz, mul_zero])
  have h := congrArg MvPolynomial.totalDegree hw
  rw [degree.totalDegree hu, totalDegree_mul_of_isDomain (X_ne_zero _) hw₀, totalDegree_X] at h
  have hc := totalDegree_eq_zero_iff_eq_C.mp (by omega : w.totalDegree = 0)
  exact ⟨w.coeff 0, by rw [hw, smul_eq_C_mul, ← hc, mul_comm]⟩

/-- Containment of all cubic products forces both linear factors to lie on
the same line. Testing the single multiplier d already suffices. -/
theorem repeated_kernel_forces_proportional {u v : P}
    (hu : u ≠ 0) (hv : v ≠ 0) (du : u.IsHomogeneous 1) (dv : v.IsHomogeneous 1)
    (member : u * v * X 3 ∈ LinearMap.range repeatedCode) :
    (∃ s : ℝ, u = s • X 2) ∧ (∃ t : ℝ, v = t • X 2) := by
  obtain ⟨x, hx⟩ := member
  have multiple : c ^ 2 ∣ u * v * d := ⟨_, hx.symm.trans (repeated_apply x)⟩
  have h := (X_prime (R := ℝ) (i := (2 : Fin 4))).pow_dvd_of_dvd_mul_right 2
    (by simp [d]) multiple
  have noSquare (p : P) (nonzero : p ≠ 0) (degree : p.IsHomogeneous 1) : ¬ c ^ 2 ∣ p := by
    intro dvd
    have bound := totalDegree_le_of_dvd_of_isDomain dvd nonzero
    rw [degree.totalDegree nonzero, totalDegree_X_pow] at bound
    omega
  have prime : Prime c := X_prime
  exact ⟨scalar_multiple_of_dvd_linear hu du (by
    by_contra h'
    exact noSquare v hv dv (prime.pow_dvd_of_dvd_mul_left 2 h' h)),
    scalar_multiple_of_dvd_linear hv dv (by
    by_contra h'
    exact noSquare u hu du (prime.pow_dvd_of_dvd_mul_right 2 h' h))⟩

theorem repeated_kernel_excludes_independent {u v : P}
    (independent : LinearIndependent ℝ ![u, v]) (du : u.IsHomogeneous 1) (dv : v.IsHomogeneous 1) :
    u * v * X 3 ∉ LinearMap.range repeatedCode := by
  intro member
  have hu : u ≠ 0 := independent.ne_zero 0
  have hv : v ≠ 0 := independent.ne_zero 1
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := repeated_kernel_forces_proportional hu hv du dv member
  have ht₀ : t ≠ 0 := fun h => hv (by rw [ht, h, zero_smul])
  apply (linearIndependent_fin2.mp independent).2 (s / t)
  change (s / t) • v = u
  rw [hs, ht, smul_smul, div_mul_cancel₀ _ ht₀]

/-- This invariant space has the candidate dimensions four and two. The
previous theorem exhibits the repeated-factor obstruction. -/
theorem repeated_kernel_dimensions :
    let K := LinearMap.range repeatedCode
    LinearMap.ker K.mkQ = K ∧ Module.finrank ℝ K = 4 ∧ K ≤ Cubic ℝ ∧
    (∀ p ∈ K, rot ℝ p ∈ K) ∧
    Module.finrank ℝ ↥(K ⊓ LinearMap.ker ((rot ℝ).toLinearMap - LinearMap.id)) = 2 := by
  dsimp only
  refine ⟨Submodule.ker_mkQ _, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj repeated_injective, Module.finrank_pi]
    simp
  · rintro _ ⟨x, rfl⟩
    rw [repeated_apply]
    have lin : (C (x 0) * a + C (x 1) * b + C (x 2) * c + C (x 3) * d).IsHomogeneous 1 := by
      repeat' apply IsHomogeneous.add
      all_goals exact (isHomogeneous_X ℝ _).C_mul _
    exact ((isHomogeneous_X ℝ (2 : Fin 4)).pow 2).mul lin
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (repeated_rotate x).symm⟩
  · rw [repeated_fixedSpace, LinearMap.finrank_range_of_inj fixed_injective, Module.finrank_pi]
    simp

end

end Max.OrderThreeTraceKernelRegressions

/-- info: 'Max.OrderThreeTraceKernelRegressions.repeated_kernel_excludes_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.OrderThreeTraceKernelRegressions.repeated_kernel_excludes_independent
