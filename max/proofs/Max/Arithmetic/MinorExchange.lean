import Max.Arithmetic.MinorDenominators
import Mathlib.Tactic.FieldSimp

/-!
# Single exchanges for competing bases

If the preferred basis lies in the other lattice plus one direction,
each finite family integral in the preferred basis generates a cyclic
module modulo the other lattice. A single exchange then detects any excess there.
-/

namespace Max.Arithmetic.MinorDenominators

open Matrix

set_option autoImplicit false

variable {p b : ℕ} [hp : Fact p.Prime] {ι κ ν : Type*}

/-- All columns are integral up to multiples of one common direction. -/
def OneDirection (p : ℕ) (A : Matrix ι κ ℚ) : Prop :=
  ∃ (u : ι → ℚ) (v : κ → ℚ), ∀ i j, 0 ≤ padicValRat p (A i j - u i * v j)

private theorem integral_mul {x y : ℚ} (hx : 0 ≤ padicValRat p x)
    (hy : 0 ≤ padicValRat p y) : 0 ≤ padicValRat p (x*y) := by
  by_cases z : x*y = 0
  · simp [z]
  rw [padicValRat.mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)]
  exact add_nonneg hx hy

private theorem integral_sub {x y : ℚ} (hx : 0 ≤ padicValRat p x)
    (hy : 0 ≤ padicValRat p y) : 0 ≤ padicValRat p (x-y) := by
  by_cases z : x-y = 0
  · simp [z]
  rw [sub_eq_add_neg] at z ⊢
  apply le_trans _ (padicValRat.min_le_padicValRat_add z)
  rwa [padicValRat.neg, le_min_iff, and_iff_right hx]

theorem OneDirection.mul [Fintype κ] {P : Matrix ι κ ℚ} {A : Matrix κ ν ℚ}
    (h : OneDirection p P) (ok : Bounded p 0 A) : OneDirection p (P * A) := by
  obtain ⟨u, v, integral⟩ := h
  refine ⟨u, v ᵥ* A, fun i j => ?_⟩
  change 0 ≤ padicValRat p ((P*A - vecMulVec u (v ᵥ* A)) i j)
  rw [← vecMulVec_mul, ← Matrix.sub_mul, Matrix.mul_apply]
  exact sum_bound le_rfl (fun l => integral_mul (integral i l) ((zero_budget A).mp ok l j)) _

omit hp in
private theorem column_bound {u : ι → ℚ} (ok : ∀ i, -(b : ℤ) ≤ padicValRat p (u i)) :
    Bounded p b (replicateCol Unit u) := by
  intro k r c
  match k with
  | 0 => simp
  | 1 => rw [det_fin_one]; exact ok _
  | k+2 =>
    rw [det_zero_of_column_eq (show (0 : Fin (k+2)) ≠ 1 by simp) (fun _ => rfl)]
    simp

/-- Pivot on a nonzero coefficient of least valuation. Clearing the other
columns only uses integral multipliers, including at ties. -/
theorem OneDirection.bound {A : Matrix ι κ ℚ} (h : OneDirection p A)
    (entries : ∀ i j, -(b : ℤ) ≤ padicValRat p (A i j)) : Bounded p b A := by
  classical
  obtain ⟨u, v, integral⟩ := h
  intro k r c
  by_cases all : ∀ j, v (c j) = 0
  · have ok : Bounded p 0 (A.submatrix r c) := by
      apply (zero_budget _).mpr
      intro i j
      simpa [all] using integral (r i) (c j)
    exact le_trans (by simp) (ok k id id)
  push Not at all
  obtain ⟨j, hj⟩ := all
  obtain ⟨t, ht, least⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun x => v (c x) ≠ 0)) (fun x => padicValRat p (v (c x)))
    ⟨j, by simpa using hj⟩
  have nz := (Finset.mem_filter.mp ht).2
  let a (j : Fin k) : ℚ := if j = t then 0 else v (c j) / v (c t)
  let M : Matrix (Fin k) (Fin k) ℚ :=
    Matrix.of fun i j => A (r i) (c j) - a j * A (r i) (c t)
  have at' : a t = 0 := by simp [a]
  have eq : M.det = (A.submatrix r c).det := by
    rw [← det_transpose, ← det_transpose (A.submatrix r c)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun j => -a j) t (by simp [at']) ?_
    intro i j
    simp only [M, transpose_apply, of_apply, submatrix_apply, neg_mul, sub_eq_add_neg]
  rw [← eq]
  have ok : Admissible p (replicateCol Unit (fun i => A (r i) (c t))) M := by
    intro j
    by_cases same : j = t
    · subst j
      exact Or.inr ⟨(), fun i => by simp [M, at']⟩
    have aj : 0 ≤ padicValRat p (a j) := by
      rw [show a j = v (c j) / v (c t) from if_neg same]
      by_cases z : v (c j) = 0
      · simp [z]
      rw [padicValRat.div z nz]
      exact sub_nonneg.mpr (least j (by simpa using z))
    left
    intro i
    have e : M i j = (A (r i) (c j) - u (r i) * v (c j)) -
        a j * (A (r i) (c t) - u (r i) * v (c t)) := by
      simp only [M, of_apply, a, if_neg same]
      field_simp
      ring
    rw [e]
    exact integral_sub (integral _ _) (integral_mul aj (integral _ _))
  exact ((column_bound (u := fun i => A (r i) (c t)) (fun _ => entries _ _)).admissible ok) k id id

omit hp in
theorem entries_of_bounded {A : Matrix ι κ ℚ} (h : Bounded p b A) (i : ι) (j : κ) :
    -(b : ℤ) ≤ padicValRat p (A i j) := by
  simpa [det_fin_one] using h 1 (fun _ => i) (fun _ => j)

/-- P takes preferred coordinates to alternate coordinates. The preferred
basis has zero allowance and the alternate may trail by any b. -/
theorem competing [Fintype κ] {P : Matrix ι κ ℚ} (h : OneDirection p P)
    (A : Matrix κ ν ℚ) :
    Bounded p 0 A ∧ Bounded p b (P*A) ↔
      (∀ i j, 0 ≤ padicValRat p (A i j)) ∧
      ∀ i j, -(b : ℤ) ≤ padicValRat p ((P*A) i j) := by
  rw [← zero_budget]
  exact ⟨fun ok => ⟨ok.1, entries_of_bounded ok.2⟩,
    fun ok => ⟨ok.1, (h.mul ok.1).bound ok.2⟩⟩

/-- Even a one-digit deficit cannot be checked entrywise for an
unrestricted change of basis. Take the preferred coordinates to be I. -/
theorem unrestricted_fails (p : ℕ) [Fact p.Prime] :
    ∃ P : Matrix (Fin 2) (Fin 2) ℚ,
      (∀ i j, -1 ≤ padicValRat p (P i j)) ∧ ¬ Bounded p 1 P ∧ ¬ OneDirection p P := by
  obtain ⟨P, small, bad⟩ := sharp p 1
  have entries : ∀ i j, -1 ≤ padicValRat p (P i j) := by
    intro i j
    simpa [det_fin_one] using small 1 le_rfl (fun _ => i) (fun _ => j)
  exact ⟨P, entries, bad, fun h => bad (h.bound (by simpa using entries))⟩

end Max.Arithmetic.MinorDenominators
