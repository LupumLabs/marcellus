import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The kernel of a connected semidefinite Z-matrix

Absolute values can only decrease the quadratic form. A zero coordinate
of a nonnegative kernel vector propagates along its negative entries.
These arguments stay in the ordered coefficient field. -/

namespace Max.PositiveZKernel

open Matrix

set_option autoImplicit false

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Two distinct coordinates linked by a strictly negative matrix entry. -/
def NegativeEdge (A : Matrix ι ι K) (i j : ι) : Prop := i ≠ j ∧ A i j < 0

variable [Fintype ι] [StarRing K] [TrivialStar K]
  {A : Matrix ι ι K}

omit [StarRing K] [TrivialStar K] in
private theorem abs_energy_le (off : ∀ i j, i ≠ j → A i j ≤ 0) (x : ι → K) :
    (fun i => |x i|) ⬝ᵥ (A *ᵥ fun i => |x i|) ≤ x ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    rw [show |x i| * (A i i * |x i|) = A i i * (|x i| ^ 2) by ring, sq_abs]
    exact le_of_eq (by ring)
  · have order := mul_le_mul_of_nonpos_left (le_abs_self (x i * x j)) (off i j hij)
    rw [abs_mul] at order
    simpa only [mul_left_comm, mul_assoc] using order

private theorem kernel_of_zero_energy (psd : A.PosSemidef) {x : ι → K}
    (hx : x ⬝ᵥ (A *ᵥ x) = 0) : A *ᵥ x = 0 := by
  classical
  have nonneg (y : ι → K) : 0 ≤ A.toBilin' y y := by
    rw [Matrix.toBilin'_apply']
    simpa only [star_trivial] using psd.dotProduct_mulVec_nonneg y
  have symm : A.toBilin'.IsSymm :=
    Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isHermitian_iff_isSymm.mp psd.1)
  have ker := (A.toBilin'.apply_apply_same_eq_zero_iff nonneg
    (LinearMap.BilinForm.isSymm_iff.mp symm)).mp (by rwa [Matrix.toBilin'_apply'])
  funext i
  have pair := LinearMap.congr_fun (LinearMap.mem_ker.mp ker) (Pi.single i 1)
  rw [symm.eq, Matrix.toBilin'_apply', single_dotProduct, one_mul, LinearMap.zero_apply] at pair
  exact pair

private theorem abs_in_kernel (psd : A.PosSemidef) (off : ∀ i j, i ≠ j → A i j ≤ 0)
    {x : ι → K} (hx : A *ᵥ x = 0) : A *ᵥ (fun i => |x i|) = 0 := by
  apply kernel_of_zero_energy psd
  have upper := abs_energy_le off x
  rw [hx, dotProduct_zero] at upper
  exact le_antisymm upper (by simpa only [star_trivial] using
    psd.dotProduct_mulVec_nonneg (fun i => |x i|))

omit [StarRing K] [TrivialStar K] in
private theorem zero_propagates (off : ∀ i j, i ≠ j → A i j ≤ 0)
    {u : ι → K} (nonneg : ∀ i, 0 ≤ u i) (hu : A *ᵥ u = 0)
    {i j : ι} (hi : u i = 0) (edge : NegativeEdge A i j) : u j = 0 := by
  have row : (∑ k, A i k * u k) = 0 := congrFun hu i
  have terms (k : ι) (_ : k ∈ Finset.univ) : A i k * u k ≤ 0 := by
    by_cases h : i = k
    · simp [← h, hi]
    · exact mul_nonpos_of_nonpos_of_nonneg (off i k h) (nonneg k)
  have term := (Finset.sum_eq_zero_iff_of_nonpos terms).mp row j (Finset.mem_univ j)
  exact (mul_eq_zero.mp term).resolve_left edge.2.ne

omit [StarRing K] [TrivialStar K] in
private theorem kernel_zero_of_zero_at (off : ∀ i j, i ≠ j → A i j ≤ 0)
    (connected : ∀ i j, Relation.ReflTransGen (NegativeEdge A) i j)
    {u : ι → K} (nonneg : ∀ i, 0 ≤ u i) (hu : A *ᵥ u = 0)
    {i : ι} (hi : u i = 0) : u = 0 := by
  funext j
  have path := connected i j
  induction path with
  | refl => exact hi
  | tail _ edge ih => exact zero_propagates off nonneg hu ih edge

/-- A connected singular semidefinite Z-matrix has a strictly positive kernel
generator. Every kernel vector is a scalar multiple of that generator. -/
theorem exists_positive_kernel_generator (psd : A.PosSemidef)
    (off : ∀ i j, i ≠ j → A i j ≤ 0)
    (connected : ∀ i j, Relation.ReflTransGen (NegativeEdge A) i j)
    {x : ι → K} (nonzero : x ≠ 0) (hx : A *ᵥ x = 0) :
    ∃ u : ι → K, (∀ i, 0 < u i) ∧ A *ᵥ u = 0 ∧
      ∀ v : ι → K, A *ᵥ v = 0 → ∃ a : K, v = a • u := by
  classical
  have nonzero_at : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact nonzero (funext h)
  obtain ⟨i, hi⟩ := nonzero_at
  let u (j : ι) : K := |x j|
  have hu : A *ᵥ u = 0 := abs_in_kernel psd off hx
  have nonneg (j : ι) : 0 ≤ u j := abs_nonneg _
  have hpos (j : ι) : 0 < u j := by
    apply lt_of_le_of_ne (nonneg j)
    intro zero
    have vanishes := kernel_zero_of_zero_at off connected nonneg hu zero.symm
    exact (abs_ne_zero.mpr hi) (congrFun vanishes i)
  refine ⟨u, hpos, hu, fun v hv => ?_⟩
  let a : K := v i / u i
  let w : ι → K := v - a • u
  have hw : A *ᵥ w = 0 := by simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hv, hu]
  have wi : w i = 0 := by
    simp [w, a, div_mul_cancel₀ _ (hpos i).ne']
  have abs_w := kernel_zero_of_zero_at off connected (fun j => abs_nonneg (w j))
    (abs_in_kernel psd off hw) (i := i) (by simp [wi])
  have w_zero : w = 0 := funext fun j => abs_eq_zero.mp (congrFun abs_w j)
  exact ⟨a, sub_eq_zero.mp w_zero⟩

private def signedRows : Matrix (Fin 2) (Fin 3) ℚ :=
  !![-1, 1, -3; 1, 0, 1]

def positiveChord : Matrix (Fin 3) (Fin 3) ℚ := signedRowsᵀ * signedRows

/-- A positive chord can defeat the claim even with a connected negative-edge graph. -/
theorem positive_chord_obstruction :
    positiveChord.PosSemidef ∧
    (∀ i j, Relation.ReflTransGen (NegativeEdge positiveChord) i j) ∧
    positiveChord *ᵥ ![1, -2, -1] = 0 ∧
    ¬ ∃ u : Fin 3 → ℚ, (∀ i, 0 < u i) ∧ positiveChord *ᵥ u = 0 := by
  refine ⟨?_, ?_, by decide +kernel, ?_⟩
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · simpa [positiveChord] using Matrix.isHermitian_conjTranspose_mul_self signedRows
    · intro u
      rw [positiveChord, star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((signedRows *ᵥ u) i)
  · have e01 : NegativeEdge positiveChord 0 1 := by
      unfold NegativeEdge
      decide +kernel
    have e10 : NegativeEdge positiveChord 1 0 := by
      unfold NegativeEdge
      decide +kernel
    have e12 : NegativeEdge positiveChord 1 2 := by
      unfold NegativeEdge
      decide +kernel
    have e21 : NegativeEdge positiveChord 2 1 := by
      unfold NegativeEdge
      decide +kernel
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact .refl
      | exact .single e01
      | exact .single e10
      | exact .single e12
      | exact .single e21
      | exact .tail (.single e01) e12
      | exact .tail (.single e21) e10
  · rintro ⟨u, pos, ker⟩
    have zero : u ⬝ᵥ (positiveChord *ᵥ u) = 0 := by rw [ker, dotProduct_zero]
    rw [positiveChord, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at zero
    have second : (signedRows *ᵥ u) 1 = u 0 + u 2 := by
      simp [signedRows, mulVec, dotProduct, Fin.sum_univ_three]
    simp only [dotProduct, Fin.sum_univ_two, second] at zero
    have nonneg := mul_self_nonneg ((signedRows *ᵥ u) 0)
    have impossible := mul_pos (add_pos (pos 0) (pos 2)) (add_pos (pos 0) (pos 2))
    exact (add_pos_of_nonneg_of_pos nonneg impossible).ne' zero

end Max.PositiveZKernel

/-- info: 'Max.PositiveZKernel.exists_positive_kernel_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveZKernel.exists_positive_kernel_generator

/-- info: 'Max.PositiveZKernel.positive_chord_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveZKernel.positive_chord_obstruction
