import Max.Whitney.CoarseSplitCertificate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exact local solves, additive Schwarz bounds, and a minimum-rank obstruction

Exact local solves are stated in Galerkin form on patch submodules. For
injections `J i` they are the solves `(Jᵢᵀ A Jᵢ) yᵢ = Jᵢᵀ A v`. The quantity
`h(x) = Σ a(xᵢ*)` equals `a(Σ xᵢ*, x)`; with invertible Grams `Σ xᵢ* = P x` for
`P = Σ Jᵢ (Jᵢᵀ A Jᵢ)⁻¹ Jᵢᵀ A`. The Schwarz bounds are pointwise energy bounds at one
vector. Eigenvalue bounds need a positive definite `A` and bounds uniform over all
vectors; see `schwarz_eigen_bounds`.

N3 is proved by a dimension count. It needs no eigendecomposition and no
square root.
-/

namespace Max.CoarseSplit

open Matrix Max.MixedPairing
open scoped BigOperators

set_option autoImplicit false

section Galerkin

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Exact local solves: `vstar i ∈ X i` and `a(z, vstar i) = a(z, v)` for `z ∈ X i`. -/
def IsLocalSolve (A : Matrix n n K) (X : ι → Submodule K (n → K)) (v : n → K)
    (vstar : ι → n → K) : Prop :=
  ∀ i, vstar i ∈ X i ∧ ∀ z ∈ X i, mixed A z (vstar i) = mixed A z v

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem dotProduct_mulVec_left {p : Type*} [Fintype p] (J : Matrix n p K) (w : p → K)
    (u : n → K) : (J *ᵥ w) ⬝ᵥ u = w ⬝ᵥ (Jᵀ *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `h(x) = a(Σ xᵢ*, x)` for exact local solves of `x`. -/
theorem localSolve_energy_sum {A : Matrix n n K} {X : ι → Submodule K (n → K)} {x : n → K}
    {xstar : ι → n → K} (hstar : IsLocalSolve A X x xstar) :
    ∑ i, energy A (xstar i) = mixed A (∑ i, xstar i) x := by
  change ∑ i, mixed A (xstar i) (xstar i) = (∑ i, xstar i) ⬝ᵥ (A *ᵥ x)
  rw [sum_dotProduct]
  exact Finset.sum_congr rfl fun i _ => (hstar i).2 (xstar i) (hstar i).1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem energy_eq_sum_mixed (A : Matrix n n K) (y : ι → n → K) {v : n → K}
    (hsum : ∑ i, y i = v) : energy A v = ∑ i, mixed A (y i) v := by
  change v ⬝ᵥ (A *ᵥ v) = ∑ i, y i ⬝ᵥ (A *ᵥ v)
  rw [← sum_dotProduct, hsum]

/-- Cauchy–Schwarz against exact local solves: for pieces `y i ∈ X i`,
`(Σ a(yᵢ, v))² ≤ h(v) Σ a(yᵢ)`. -/
theorem galerkin_pair_sq_le {A : Matrix n n K} (hAs : A.IsSymm) (hA : QuadraticNonnegative A)
    {X : ι → Submodule K (n → K)} {v : n → K} {vstar : ι → n → K}
    (hstar : IsLocalSolve A X v vstar) (y : ι → n → K) (hy : ∀ i, y i ∈ X i) :
    (∑ i, mixed A (y i) v) ^ 2 ≤ (∑ i, energy A (vstar i)) * ∑ i, energy A (y i) := by
  have term (i : ι) : mixed A (y i) v = mixed A (vstar i) (y i) := by
    rw [← (hstar i).2 (y i) (hy i)]
    exact mixed_comm_of_isSymm hAs _ _
  simp only [term]
  exact sq_sum_le_of_quadratic _ _ _ fun i t => quadratic_of_nonnegative hAs hA _ _ t

/-- Pointwise Schwarz lower bound at one vector `x`. If `x` has a split into the
patch spaces of cost at most `C a(x)` and `xstar` are exact local solves of `x`,
then `a(x) ≤ C h(x)`. This alone is no spectral bound: for a semidefinite `A` the
operator can have eigenvalue zero (`schwarz_pointwise_not_spectral`). -/
theorem schwarz_lower {A : Matrix n n K} (hAs : A.IsSymm) (hA : QuadraticNonnegative A)
    {X : ι → Submodule K (n → K)} {x : n → K} {xstar : ι → n → K}
    (hstar : IsLocalSolve A X x xstar) {C : K} (hC : 0 ≤ C) (y : ι → n → K)
    (hy : ∀ i, y i ∈ X i) (hsum : ∑ i, y i = x)
    (hcost : ∑ i, energy A (y i) ≤ C * energy A x) :
    energy A x ≤ C * ∑ i, energy A (xstar i) := by
  have hcs := galerkin_pair_sq_le hAs hA hstar y hy
  rw [← energy_eq_sum_mixed A y hsum] at hcs
  have hh : 0 ≤ ∑ i, energy A (xstar i) := Finset.sum_nonneg fun i _ => hA _
  have he := hA x
  have step := mul_le_mul_of_nonneg_left hcost hh
  rcases he.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hC hh
  · nlinarith only [hcs, step, hpos]

/-- Pointwise Schwarz upper bound at one vector `x`. Summation `q` on the exact
local solves of `x` gives `h(x) ≤ q a(x)`. -/
theorem schwarz_upper {A : Matrix n n K} (hAs : A.IsSymm) (hA : QuadraticNonnegative A)
    {X : ι → Submodule K (n → K)} {x : n → K} {xstar : ι → n → K}
    (hstar : IsLocalSolve A X x xstar) {q : K} (hq : 0 ≤ q)
    (hsum : energy A (∑ i, xstar i) ≤ q * ∑ i, energy A (xstar i)) :
    ∑ i, energy A (xstar i) ≤ q * energy A x := by
  have hh := localSolve_energy_sum hstar
  have hcs := mixed_sq_le_of_nonnegative A hAs hA (∑ i, xstar i) x
  rw [← hh] at hcs
  have hpos : 0 ≤ ∑ i, energy A (xstar i) := Finset.sum_nonneg fun i _ => hA _
  have step := mul_le_mul_of_nonneg_right hsum (hA x)
  rcases hpos.eq_or_lt with h0 | hlt
  · rw [← h0]
    exact mul_nonneg hq (hA x)
  · nlinarith only [hcs, step, hlt]

variable {m : ι → Type*} [∀ i, Fintype (m i)]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
/-- Matrix local solves are Galerkin solves on the injected images. -/
theorem isLocalSolve_of_mulVec (A : Matrix n n K) (J : ∀ i, Matrix n (m i) K) (v : n → K)
    (ystar : ∀ i, m i → K)
    (hSolve : ∀ i, (J i)ᵀ *ᵥ (A *ᵥ (J i *ᵥ ystar i)) = (J i)ᵀ *ᵥ (A *ᵥ v)) :
    IsLocalSolve A (fun i => LinearMap.range (J i).mulVecLin) v (fun i => J i *ᵥ ystar i) := by
  intro i
  refine ⟨⟨ystar i, by simp⟩, ?_⟩
  rintro z ⟨w, rfl⟩
  change (J i *ᵥ w) ⬝ᵥ (A *ᵥ (J i *ᵥ ystar i)) = (J i *ᵥ w) ⬝ᵥ (A *ᵥ v)
  rw [dotProduct_mulVec_left, dotProduct_mulVec_left, hSolve i]

/-- Spectral Schwarz bounds. For a positive definite symmetric `A`, injections whose
Grams have right inverses `Ginv i`, a split bound `C` valid for every vector, and
summation `q` valid for every family of pieces, each eigenvalue `μ ∈ K` of
`P = Σ Jᵢ Ginvᵢ Jᵢᵀ A` satisfies `1 ≤ C μ` and `μ ≤ q`. -/
theorem schwarz_eigen_bounds [∀ i, DecidableEq (m i)] {A : Matrix n n K} (hAs : A.IsSymm)
    (hA : QuadraticNonnegative A) (hPD : ∀ v, v ≠ 0 → 0 < energy A v)
    (J : ∀ i, Matrix n (m i) K) (Ginv : ∀ i, Matrix (m i) (m i) K)
    (hGinv : ∀ i, ((J i)ᵀ * A * J i) * Ginv i = 1) {C q : K} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hSplit : ∀ x, ∃ y : ∀ i, m i → K, ∑ i, J i *ᵥ y i = x ∧
      ∑ i, energy A (J i *ᵥ y i) ≤ C * energy A x)
    (hSum : ∀ y : ∀ i, m i → K,
      energy A (∑ i, J i *ᵥ y i) ≤ q * ∑ i, energy A (J i *ᵥ y i))
    {μ : K} {v : n → K} (hv : v ≠ 0)
    (hEig : (∑ i, J i * Ginv i * (J i)ᵀ * A) *ᵥ v = μ • v) :
    1 ≤ C * μ ∧ μ ≤ q := by
  let ystar : ∀ i, m i → K := fun i => Ginv i *ᵥ ((J i)ᵀ *ᵥ (A *ᵥ v))
  have hSolve (i : ι) : (J i)ᵀ *ᵥ (A *ᵥ (J i *ᵥ ystar i)) = (J i)ᵀ *ᵥ (A *ᵥ v) := by
    change (J i)ᵀ *ᵥ (A *ᵥ (J i *ᵥ (Ginv i *ᵥ ((J i)ᵀ *ᵥ (A *ᵥ v))))) = _
    generalize (J i)ᵀ *ᵥ (A *ᵥ v) = w
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hGinv i, one_mulVec]
  have hLocal := isLocalSolve_of_mulVec A J v ystar hSolve
  have hP : ∑ i, J i *ᵥ ystar i = μ • v := by
    rw [← hEig, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ystar, mulVec_mulVec, Matrix.mul_assoc]
  have hh : ∑ i, energy A (J i *ᵥ ystar i) = μ * energy A v := by
    rw [localSolve_energy_sum hLocal, hP]
    simp only [mixed, smul_dotProduct, smul_eq_mul]
  have hpos := hPD v hv
  obtain ⟨y, hy, hcost⟩ := hSplit v
  have lower := schwarz_lower hAs hA hLocal hC (fun i => J i *ᵥ y i)
    (fun i => ⟨y i, by simp⟩) hy hcost
  have upper := schwarz_upper hAs hA hLocal hq (hSum ystar)
  rw [hh] at lower upper
  constructor
  · nlinarith only [lower, hpos]
  · nlinarith only [upper, hpos]

end Galerkin

section Rank

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n ι d r : Type*} [Fintype n] [Fintype ι] [Fintype d] [Fintype r]
variable {m : ι → Type*} [∀ i, Fintype (m i)]

/-- N3 by dimension count. Fine injections `J i` and exact local solves
`(Jᵢᵀ A Jᵢ) Yᵢ = Jᵢᵀ A V` give the compression
`N = Σ (Jᵢᵀ A V)ᵀ Yᵢ - t Vᵀ A V`, which is `Vᵀ (A H A - t A) V`. If `N` is negative
definite on `d` coordinates and the coarse injection `J₀` has fewer than `d`
columns, some `v = V c ≠ 0` is `A`-orthogonal to the coarse image, and every split
`v = J₀ y₀ + Σ Jᵢ yᵢ` costs more than `a(v) / t`.

This licenses one verdict: at this operator `A`, for these fine images with exact
local and coarse energies, no coarse image of fewer than `d` columns, of any
support, attains decomposition constant `1 / t`. It says nothing about other
patches, operators, contrasts, inexact coarse solves, the largest eigenvalue, the
sufficiency of `d` columns, or physical solvability. -/
theorem rank_obstruction (A : Matrix n n K) (hAs : A.IsSymm) (hA : QuadraticNonnegative A)
    (J : ∀ i, Matrix n (m i) K) (V : Matrix n d K) (Y : ∀ i, Matrix (m i) d K)
    (hSolve : ∀ i, ((J i)ᵀ * A * J i) * Y i = (J i)ᵀ * A * V) {t : K} (ht : 0 < t)
    (hNeg : ∀ c : d → K, c ≠ 0 →
      energy (∑ i, ((J i)ᵀ * A * V)ᵀ * Y i - t • (Vᵀ * A * V)) c < 0)
    (J₀ : Matrix n r K) (hr : Fintype.card r < Fintype.card d) :
    ∃ c : d → K, c ≠ 0 ∧ (J₀ᵀ * A) *ᵥ (V *ᵥ c) = 0 ∧
      ∀ (y₀ : r → K) (y : ∀ i, m i → K), J₀ *ᵥ y₀ + ∑ i, J i *ᵥ y i = V *ᵥ c →
        energy A (V *ᵥ c) < t * (energy A (J₀ *ᵥ y₀) + ∑ i, energy A (J i *ᵥ y i)) := by
  have hker : LinearMap.ker ((J₀ᵀ * A) * V).mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hr)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hOrth : (J₀ᵀ * A) *ᵥ (V *ᵥ c) = 0 := by
    have h := LinearMap.mem_ker.mp hc
    rw [Matrix.mulVecLin_apply] at h
    rw [mulVec_mulVec]
    exact h
  refine ⟨c, hc0, hOrth, fun y₀ y hsplit => ?_⟩
  set v := V *ᵥ c with hv
  let ystar : ∀ i, m i → K := fun i => Y i *ᵥ c
  have hSolve' (i : ι) : (J i)ᵀ *ᵥ (A *ᵥ (J i *ᵥ ystar i)) = (J i)ᵀ *ᵥ (A *ᵥ v) := by
    have h := congrArg (· *ᵥ c) (hSolve i)
    simpa only [← mulVec_mulVec] using h
  have hLocal := isLocalSolve_of_mulVec A J v ystar hSolve'
  have hTerm (i : ι) : energy (((J i)ᵀ * A * V)ᵀ * Y i) c = energy A (J i *ᵥ ystar i) := by
    change c ⬝ᵥ ((((J i)ᵀ * A * V)ᵀ * Y i) *ᵥ c) = (J i *ᵥ ystar i) ⬝ᵥ (A *ᵥ (J i *ᵥ ystar i))
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hP : ((J i)ᵀ * A * V) *ᵥ c = (J i)ᵀ *ᵥ (A *ᵥ (J i *ᵥ ystar i)) := by
      rw [hSolve' i, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hP, dotProduct_comm, ← dotProduct_mulVec_left, dotProduct_comm]
  have hNc := hNeg c hc0
  rw [energy_sub_matrix, energy_smul_matrix, energy_pullback] at hNc
  change mixed (∑ i, ((J i)ᵀ * A * V)ᵀ * Y i) c c - t * energy A v < 0 at hNc
  rw [mixed_sum] at hNc
  simp only [hTerm] at hNc
  have hcoarse : (J₀ *ᵥ y₀) ⬝ᵥ (A *ᵥ v) = 0 := by
    rw [dotProduct_mulVec_left, mulVec_mulVec, hOrth, dotProduct_zero]
  have hav : energy A v = ∑ i, mixed A (J i *ᵥ y i) v := by
    have h₁ : v ⬝ᵥ (A *ᵥ v) = (J₀ *ᵥ y₀ + ∑ i, J i *ᵥ y i) ⬝ᵥ (A *ᵥ v) := by rw [hsplit]
    rw [add_dotProduct, sum_dotProduct, hcoarse, zero_add] at h₁
    exact h₁
  have hcs := galerkin_pair_sq_le hAs hA hLocal (fun i => J i *ᵥ y i) fun i => ⟨y i, by simp⟩
  rw [← hav] at hcs
  set h := ∑ i, energy A (J i *ᵥ ystar i)
  set E := ∑ i, energy A (J i *ᵥ y i)
  have hh : 0 ≤ h := Finset.sum_nonneg fun i _ => hA _
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => hA _
  have hapos : 0 < energy A v := by nlinarith only [hNc, hh, ht]
  have hEpos : 0 < E := by
    rcases hE.eq_or_lt with h0 | hlt
    · rw [← h0, mul_zero] at hcs
      nlinarith only [hcs, hapos]
    · exact hlt
  have hlt : h * E < t * energy A v * E := mul_lt_mul_of_pos_right (by linarith) hEpos
  have hmain : energy A v < t * E := by nlinarith only [hcs, hlt, hapos]
  have h0 := hA (J₀ *ᵥ y₀)
  nlinarith only [hmain, h0, ht]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype d] in
/-- The compression in N3 is `Vᵀ (A H A - t A) V` for `H = Σ Jᵢ Ginvᵢ Jᵢᵀ`. -/
theorem shifted_compression (A : Matrix n n K) (hAs : A.IsSymm) (J : ∀ i, Matrix n (m i) K)
    (Ginv : ∀ i, Matrix (m i) (m i) K) (V : Matrix n d K) (t : K) :
    ∑ i, ((J i)ᵀ * A * V)ᵀ * (Ginv i * ((J i)ᵀ * A * V)) - t • (Vᵀ * A * V) =
      Vᵀ * (A * (∑ i, J i * Ginv i * (J i)ᵀ) * A - t • A) * V := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAs.eq, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- N3 with the exact patch inverse `H = Σ Jᵢ (Jᵢᵀ A Jᵢ)⁻¹ Jᵢᵀ`, given as right inverses. -/
theorem rank_obstruction_of_inverse [∀ i, DecidableEq (m i)] (A : Matrix n n K)
    (hAs : A.IsSymm) (hA : QuadraticNonnegative A) (J : ∀ i, Matrix n (m i) K)
    (Ginv : ∀ i, Matrix (m i) (m i) K) (hGinv : ∀ i, ((J i)ᵀ * A * J i) * Ginv i = 1)
    (V : Matrix n d K) {t : K} (ht : 0 < t)
    (hNeg : ∀ c : d → K, c ≠ 0 →
      energy (Vᵀ * (A * (∑ i, J i * Ginv i * (J i)ᵀ) * A - t • A) * V) c < 0)
    (J₀ : Matrix n r K) (hr : Fintype.card r < Fintype.card d) :
    ∃ c : d → K, c ≠ 0 ∧ (J₀ᵀ * A) *ᵥ (V *ᵥ c) = 0 ∧
      ∀ (y₀ : r → K) (y : ∀ i, m i → K), J₀ *ᵥ y₀ + ∑ i, J i *ᵥ y i = V *ᵥ c →
        energy A (V *ᵥ c) < t * (energy A (J₀ *ᵥ y₀) + ∑ i, energy A (J i *ᵥ y i)) := by
  refine rank_obstruction A hAs hA J V (fun i => Ginv i * ((J i)ᵀ * A * V)) ?_ ht ?_ J₀ hr
  · intro i
    rw [← Matrix.mul_assoc, hGinv i, Matrix.one_mul]
  · intro c hc
    rw [shifted_compression A hAs J Ginv V t]
    exact hNeg c hc

end Rank

end Max.CoarseSplit

/-- info: 'Max.CoarseSplit.galerkin_pair_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.galerkin_pair_sq_le

/-- info: 'Max.CoarseSplit.schwarz_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.schwarz_lower

/-- info: 'Max.CoarseSplit.schwarz_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.schwarz_upper

/-- info: 'Max.CoarseSplit.schwarz_eigen_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.schwarz_eigen_bounds

/-- info: 'Max.CoarseSplit.rank_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.rank_obstruction

/-- info: 'Max.CoarseSplit.rank_obstruction_of_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.rank_obstruction_of_inverse
