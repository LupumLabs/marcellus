import Max.Whitney.CoarseSplitCertificate
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual lower certificates and the finite kernel obstruction

`D` holds the strong rows and `Q` their metric, so the penalty form is
`B = Dᵀ Q D`. Allowed images, coarse included, are injections `J i`. A row `ℓ`
with `ℓ Jᵢ = rᵢᵀ D Jᵢ` on every image bounds the penalty of every split.

The factorization lemma supplies such rows whenever `ℓ` vanishes on each local
kernel `Jᵢ (ker D Jᵢ)`. Hence a kernel vector outside their sum yields an N2
witness, with no limit argument.
-/

namespace Max.CoarseSplit

open Matrix Max.MixedPairing
open scoped BigOperators

set_option autoImplicit false

section Factor

variable {K : Type*} [Field K]

/-- A row that vanishes on the kernel of a matrix factors through it. -/
theorem exists_vecMul_eq_of_ker_le {p m : Type*} [Fintype p] [Fintype m] [DecidableEq p]
    [DecidableEq m] (M : Matrix p m K) (f : m → K) (h : ∀ y, M *ᵥ y = 0 → f ⬝ᵥ y = 0) :
    ∃ r : p → K, r ᵥ* M = f := by
  let φ : Module.Dual K (m → K) :=
    { toFun := fun y => f ⬝ᵥ y
      map_add' := fun y z => dotProduct_add f y z
      map_smul' := fun c y => by simp [dotProduct_smul] }
  have hφ : φ ∈ (LinearMap.ker M.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    exact h y (by simpa using hy)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  let r : p → K := fun j => ψ fun k => if j = k then 1 else 0
  have key (y : m → K) : (r ᵥ* M) ⬝ᵥ y = f ⬝ᵥ y := by
    have h₁ := LinearMap.congr_fun hψ y
    simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply] at h₁
    rw [← dotProduct_mulVec]
    change r ⬝ᵥ (M *ᵥ y) = φ y
    rw [← h₁, LinearMap.pi_apply_eq_sum_univ ψ (M *ᵥ y)]
    simp only [dotProduct, smul_eq_mul, r, mul_comm]
  refine ⟨r, funext fun k => ?_⟩
  simpa [dotProduct_single] using key (Pi.single k 1)

/-- Exact reconstruction of observations from a summary: `ker F ⊆ ker O` if and
only if `O = W F` for some `W`. Restrict both to an admissible space by composing
with its injection. -/
theorem ker_le_iff_exists_left_factor {p q m : Type*} [Fintype p] [Fintype m]
    [DecidableEq p] [DecidableEq m] (F : Matrix p m K) (O : Matrix q m K) :
    (∀ x, F *ᵥ x = 0 → O *ᵥ x = 0) ↔ ∃ W : Matrix q p K, W * F = O := by
  constructor
  · intro h
    have row (j : q) : ∃ r : p → K, r ᵥ* F = O j :=
      exists_vecMul_eq_of_ker_le F (O j) fun y hy => by
        simpa [mulVec] using congrFun (h y hy) j
    choose r hr using row
    refine ⟨Matrix.of r, ?_⟩
    ext j k
    rw [← hr j]
    simp [Matrix.mul_apply, vecMul, dotProduct]
  · rintro ⟨W, rfl⟩ x hx
    rw [← mulVec_mulVec, hx, mulVec_zero]

end Factor

section KernelSpan

variable {K : Type*} [Field K]
variable {n f ι : Type*} [Fintype n] [Fintype f]
variable {m : ι → Type*} [∀ i, Fintype (m i)]

/-- The assembled local kernels `Σ Jᵢ (ker D Jᵢ)`, equal to `Σ (Xᵢ ∩ ker D)`. -/
def localKernelSpan (D : Matrix f n K) (J : ∀ i, Matrix n (m i) K) : Submodule K (n → K) :=
  ⨆ i, (LinearMap.ker (D * J i).mulVecLin).map (J i).mulVecLin

/-- A vector outside the assembled local kernels has a dual witness that factors on
every image and does not vanish on it. -/
theorem exists_dual_certificate [DecidableEq n] [DecidableEq f] [∀ i, DecidableEq (m i)]
    (D : Matrix f n K) (J : ∀ i, Matrix n (m i) K) {x : n → K}
    (hx : x ∉ localKernelSpan D J) :
    ∃ ℓ : n → K, ∃ r : ι → f → K, (∀ i, ℓ ᵥ* J i = r i ᵥ* (D * J i)) ∧ ℓ ⬝ᵥ x ≠ 0 := by
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let ℓ : n → K := fun j => φ fun k => if j = k then 1 else 0
  have hℓ (v : n → K) : ℓ ⬝ᵥ v = φ v := by
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    simp only [dotProduct, smul_eq_mul, ℓ, mul_comm]
  have vanish (i : ι) (y : m i → K) (hy : (D * J i) *ᵥ y = 0) : (ℓ ᵥ* J i) ⬝ᵥ y = 0 := by
    rw [← dotProduct_mulVec, hℓ]
    have mem : J i *ᵥ y ∈ localKernelSpan D J := by
      refine Submodule.mem_iSup_of_mem i (Submodule.mem_map.mpr ⟨y, ?_, by simp⟩)
      simpa using hy
    have image : φ (J i *ᵥ y) ∈ (localKernelSpan D J).map φ := Submodule.mem_map_of_mem mem
    rw [hφ] at image
    simpa using image
  choose r hr using fun i => exists_vecMul_eq_of_ker_le (D * J i) (ℓ ᵥ* J i) (vanish i)
  exact ⟨ℓ, r, fun i => (hr i).symm, by rw [hℓ]; exact hφx⟩

end KernelSpan

section Dual

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n f ι : Type*} [Fintype n] [Fintype f] [Fintype ι]
variable {m : ι → Type*} [∀ i, Fintype (m i)]

omit [IsStrictOrderedRing K] in
/-- The pairing of a row with a residual, in the metric `Q` and its inverse. -/
theorem dual_metric_quadratic [DecidableEq f] {Q Qinv : Matrix f f K} (hQs : Q.IsSymm)
    (hQ : QuadraticNonnegative Q) (hinv : Q * Qinv = 1) (r v : f → K) (t : K) :
    0 ≤ energy Qinv r * (t * t) + 2 * (r ⬝ᵥ v) * t + energy Q v := by
  have hu : Q *ᵥ (Qinv *ᵥ r) = r := by rw [mulVec_mulVec, hinv, one_mulVec]
  have e₁ : energy Q (Qinv *ᵥ r) = energy Qinv r := by
    change (Qinv *ᵥ r) ⬝ᵥ (Q *ᵥ (Qinv *ᵥ r)) = r ⬝ᵥ (Qinv *ᵥ r)
    rw [hu, dotProduct_comm]
  have e₂ : mixed Q (Qinv *ᵥ r) v = r ⬝ᵥ v := by
    rw [mixed_comm_of_isSymm hQs v (Qinv *ᵥ r)]
    change v ⬝ᵥ (Q *ᵥ (Qinv *ᵥ r)) = _
    rw [hu, dotProduct_comm]
  have h := quadratic_of_nonnegative hQs hQ (Qinv *ᵥ r) v t
  rwa [e₁, e₂] at h

omit [IsStrictOrderedRing K] in
theorem dual_norm_nonneg [DecidableEq f] {Q Qinv : Matrix f f K} (hQs : Q.IsSymm)
    (hQ : QuadraticNonnegative Q) (hinv : Q * Qinv = 1) (r : f → K) : 0 ≤ energy Qinv r := by
  have h := dual_metric_quadratic hQs hQ hinv r 0 1
  have h0 : energy Q (0 : f → K) = 0 := by simp [mixed]
  simpa [h0] using h

/-- N2. If `ℓ Jᵢ = rᵢᵀ D Jᵢ` on every allowed image, then every split obeys
`(ℓ x)² ≤ (Σ rᵢᵀ Q⁻¹ rᵢ) Σ b(xᵢ)` with `b(z) = (D z)ᵀ Q (D z)`. The metric `Q`
is symmetric and nonnegative with `Q Qinv = 1`, hence positive definite. -/
theorem dual_split_bound [DecidableEq f] (D : Matrix f n K) {Q Qinv : Matrix f f K} (hQs : Q.IsSymm)
    (hQ : QuadraticNonnegative Q) (hinv : Q * Qinv = 1) (J : ∀ i, Matrix n (m i) K)
    (ℓ : n → K) (r : ι → f → K) (hFactor : ∀ i, ℓ ᵥ* J i = r i ᵥ* (D * J i))
    (y : ∀ i, m i → K) {x : n → K} (hSplit : ∑ i, J i *ᵥ y i = x) :
    (ℓ ⬝ᵥ x) ^ 2 ≤ (∑ i, energy Qinv (r i)) * ∑ i, energy Q (D *ᵥ (J i *ᵥ y i)) := by
  have hPair : ℓ ⬝ᵥ x = ∑ i, r i ⬝ᵥ (D *ᵥ (J i *ᵥ y i)) := by
    rw [← hSplit, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_mulVec, hFactor i, ← dotProduct_mulVec, mulVec_mulVec]
  rw [hPair]
  exact sq_sum_le_of_quadratic _ _ _ fun i t => dual_metric_quadratic hQs hQ hinv _ _ t

/-- N2 lower bound on split energy at shift `s`. -/
theorem dual_lower_bound [DecidableEq f] (A : Matrix n n K) (D : Matrix f n K) (hA : QuadraticNonnegative A)
    {Q Qinv : Matrix f f K} (hQs : Q.IsSymm) (hQ : QuadraticNonnegative Q)
    (hinv : Q * Qinv = 1) (J : ∀ i, Matrix n (m i) K) (ℓ : n → K) (r : ι → f → K)
    (hFactor : ∀ i, ℓ ᵥ* J i = r i ᵥ* (D * J i)) {s : K} (hs : 0 ≤ s)
    (y : ∀ i, m i → K) {x : n → K} (hSplit : ∑ i, J i *ᵥ y i = x) :
    s * (ℓ ⬝ᵥ x) ^ 2 ≤
      (∑ i, energy Qinv (r i)) * ∑ i, energy (A + s • (Dᵀ * Q * D)) (J i *ᵥ y i) := by
  have h := dual_split_bound D hQs hQ hinv J ℓ r hFactor y hSplit
  have hσ : 0 ≤ ∑ i, energy Qinv (r i) :=
    Finset.sum_nonneg fun i _ => dual_norm_nonneg hQs hQ hinv (r i)
  have hEnergy : s * ∑ i, energy Q (D *ᵥ (J i *ᵥ y i)) ≤
      ∑ i, energy (A + s • (Dᵀ * Q * D)) (J i *ᵥ y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [energy_family, energy_pullback]
    linarith [hA (J i *ᵥ y i)]
  calc s * (ℓ ⬝ᵥ x) ^ 2
      ≤ s * ((∑ i, energy Qinv (r i)) * ∑ i, energy Q (D *ᵥ (J i *ᵥ y i))) :=
        mul_le_mul_of_nonneg_left h hs
    _ = (∑ i, energy Qinv (r i)) * (s * ∑ i, energy Q (D *ᵥ (J i *ᵥ y i))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hEnergy hσ

/-- A zero dual norm with `ℓ x ≠ 0` proves that no split of `x` exists. -/
theorem unreachable_of_zero_dual_norm [DecidableEq f] (D : Matrix f n K) {Q Qinv : Matrix f f K}
    (hQs : Q.IsSymm) (hQ : QuadraticNonnegative Q) (hinv : Q * Qinv = 1)
    (J : ∀ i, Matrix n (m i) K) (ℓ : n → K) (r : ι → f → K)
    (hFactor : ∀ i, ℓ ᵥ* J i = r i ᵥ* (D * J i)) (hZero : ∑ i, energy Qinv (r i) = 0)
    {x : n → K} (hℓ : ℓ ⬝ᵥ x ≠ 0) : ¬ ∃ y : ∀ i, m i → K, ∑ i, J i *ᵥ y i = x := by
  rintro ⟨y, hy⟩
  have h := dual_split_bound D hQs hQ hinv J ℓ r hFactor y hy
  rw [hZero, zero_mul] at h
  exact hℓ (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _)))

/-- N2 at one penalty-kernel vector `x`: no constant bounds its splits at every
shift. The assembled energy stays `a(x)`; the split energy is at least
`s (ℓ x)² / σ` by `dual_lower_bound`. -/
theorem dual_no_uniform_bound [DecidableEq f] (A : Matrix n n K) (D : Matrix f n K) (hA : QuadraticNonnegative A)
    {Q Qinv : Matrix f f K} (hQs : Q.IsSymm) (hQ : QuadraticNonnegative Q)
    (hinv : Q * Qinv = 1) (J : ∀ i, Matrix n (m i) K) (ℓ : n → K) (r : ι → f → K)
    (hFactor : ∀ i, ℓ ᵥ* J i = r i ᵥ* (D * J i)) {x : n → K} (hx : D *ᵥ x = 0)
    (hℓ : ℓ ⬝ᵥ x ≠ 0) (C : K) :
    ∃ s : K, 0 ≤ s ∧ energy (A + s • (Dᵀ * Q * D)) x = energy A x ∧
      ∀ y : ∀ i, m i → K, ∑ i, J i *ᵥ y i = x →
        C * energy (A + s • (Dᵀ * Q * D)) x < ∑ i, energy (A + s • (Dᵀ * Q * D)) (J i *ᵥ y i) := by
  obtain ⟨σ, hσ_def⟩ : ∃ σ : K, σ = ∑ i, energy Qinv (r i) := ⟨_, rfl⟩
  have hσ : 0 ≤ σ := hσ_def ▸ Finset.sum_nonneg fun i _ => dual_norm_nonneg hQs hQ hinv (r i)
  have hL : 0 < (ℓ ⬝ᵥ x) ^ 2 := by positivity
  obtain ⟨s, hs_def⟩ : ∃ s : K, s = (σ * (|C * energy A x| + 1) + 1) / (ℓ ⬝ᵥ x) ^ 2 :=
    ⟨_, rfl⟩
  have hs : 0 ≤ s := by rw [hs_def]; positivity
  have hKernel (t : K) : energy (A + t • (Dᵀ * Q * D)) x = energy A x := by
    rw [energy_family, energy_pullback, hx]
    simp [energy, mixed]
  refine ⟨s, hs, hKernel s, fun y hy => ?_⟩
  have h := dual_lower_bound A D hA hQs hQ hinv J ℓ r hFactor hs y hy
  have hsL : s * (ℓ ⬝ᵥ x) ^ 2 = σ * (|C * energy A x| + 1) + 1 := by
    rw [hs_def]
    field_simp
  rw [hsL, ← hσ_def] at h
  rw [hKernel s]
  by_contra hle
  push Not at hle
  have := mul_le_mul_of_nonneg_left (hle.trans (le_abs_self _)) hσ
  nlinarith only [h, this, hσ]

/-- Finite N1. A penalty-kernel vector outside the assembled local and coarse
kernels admits no split constant valid at every shift. -/
theorem finite_kernel_obstruction [DecidableEq n] [DecidableEq f] [∀ i, DecidableEq (m i)]
    (A : Matrix n n K) (D : Matrix f n K) (hA : QuadraticNonnegative A) {Q Qinv : Matrix f f K}
    (hQs : Q.IsSymm) (hQ : QuadraticNonnegative Q) (hinv : Q * Qinv = 1)
    (J : ∀ i, Matrix n (m i) K) {x : n → K} (hxK : D *ᵥ x = 0)
    (hx : x ∉ localKernelSpan D J) (C : K) :
    ∃ s : K, 0 ≤ s ∧ energy (A + s • (Dᵀ * Q * D)) x = energy A x ∧
      ∀ y : ∀ i, m i → K, ∑ i, J i *ᵥ y i = x →
        C * energy (A + s • (Dᵀ * Q * D)) x < ∑ i, energy (A + s • (Dᵀ * Q * D)) (J i *ᵥ y i) := by
  obtain ⟨ℓ, r, hFactor, hℓ⟩ := exists_dual_certificate D J hx
  exact dual_no_uniform_bound A D hA hQs hQ hinv J ℓ r hFactor hxK hℓ C

end Dual

end Max.CoarseSplit

/-- info: 'Max.CoarseSplit.exists_vecMul_eq_of_ker_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.exists_vecMul_eq_of_ker_le

/-- info: 'Max.CoarseSplit.ker_le_iff_exists_left_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.ker_le_iff_exists_left_factor

/-- info: 'Max.CoarseSplit.dual_split_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.dual_split_bound

/-- info: 'Max.CoarseSplit.dual_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.dual_lower_bound

/-- info: 'Max.CoarseSplit.unreachable_of_zero_dual_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.unreachable_of_zero_dual_norm

/-- info: 'Max.CoarseSplit.dual_no_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.dual_no_uniform_bound

/-- info: 'Max.CoarseSplit.exists_dual_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.exists_dual_certificate

/-- info: 'Max.CoarseSplit.finite_kernel_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.finite_kernel_obstruction
