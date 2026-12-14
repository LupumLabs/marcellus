import Max.Heat.TreeCondensationSchur
import Max.Heat.TreeCondensationRegressions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A positive denominator bound for one exact elimination

For integer blocks with invertible eliminated block `P`, Cramer's rule makes
`det P • (J - Qᵀ P⁻¹ Q)` an integer matrix (`det_smul_schur`). With the PSD case of H2 the
exact minimum over the eliminated block at an integer retained vector has denominator dividing
`det P` (`min_den_dvd`). Read in port coordinates `p = T x₁` for an invertible integer `T`, the
value at an integer port has denominator dividing `det P · (det T)²` (`min_den_dvd_port`).

The tree corollary holds only for an integral block presentation: integer patch coordinates,
the eliminated coordinates forming an integer block `P` with `det P ≠ 0`, and ports equal to
integer retained coordinates. Then summary denominators at integer ports divide `det P`. The
change to work coordinates can add a factor: `WorkScale.work_scale_regression` has energy
`x² + u²` and work `2x`, value `1/4` at work `1`, eliminated block `[1]`; the factor
`4 = (det T)²` comes from `T = [2]`. Identifying a tree summary with one block elimination
(H5 with H2), and the H9 block `tridiag(-1, 4, -1)` having determinant `Dₖ`, are not
formalized here.

Ledger:
* B5 proved: `det_smul_schur`, `min_den_dvd`, `min_den_dvd_port`.
* B5 regression: `WorkScale.work_scale_regression`.
-/

namespace Max.TreeCondensation.Schur

open Matrix

set_option autoImplicit false

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- An integer matrix over the rationals. -/
abbrev castQ {a b : Type*} (M : Matrix a b ℤ) : Matrix a b ℚ := M.map (Int.castRingHom ℚ)

omit [Fintype m] in
/-- B5 proved. `det P` clears every denominator of the Schur complement. -/
theorem det_smul_schur (J : Matrix m m ℤ) (Q : Matrix n m ℤ) (P : Matrix n n ℤ)
    (hP : P.det ≠ 0) :
    (P.det : ℚ) • (castQ J - (castQ Q)ᵀ * (castQ P)⁻¹ * castQ Q) =
      castQ (P.det • J - Qᵀ * P.adjugate * Q) := by
  have hdet : (castQ P).det = (P.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) P).symm
  have hadj : (castQ P).adjugate = castQ P.adjugate :=
    (RingHom.map_adjugate (Int.castRingHom ℚ) P).symm
  have hne : (P.det : ℚ) ≠ 0 := by exact_mod_cast hP
  rw [inv_def, hdet, hadj, Ring.inverse_eq_inv']
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, mul_inv_cancel₀ hne,
    one_smul]
  ext i j
  simp [castQ, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- `det P` times the Schur value at an integer vector is an integer. -/
theorem det_mul_schurValue (J : Matrix m m ℤ) (Q : Matrix n m ℤ) (P : Matrix n n ℤ)
    (hP : P.det ≠ 0) (x₁ : m → ℤ) :
    (P.det : ℚ) * schurValue (castQ J) (castQ Q) (castQ P)⁻¹ (fun i => (x₁ i : ℚ)) =
      ((x₁ ⬝ᵥ ((P.det • J - Qᵀ * P.adjugate * Q) *ᵥ x₁) : ℤ) : ℚ) := by
  set x : m → ℚ := fun i => (x₁ i : ℚ)
  have quad : schurValue (castQ J) (castQ Q) (castQ P)⁻¹ x =
      x ⬝ᵥ ((castQ J - (castQ Q)ᵀ * (castQ P)⁻¹ * castQ Q) *ᵥ x) := by
    rw [schurValue, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x (castQ Q)ᵀ, vecMul_transpose, dotProduct_comm (Q.map _ *ᵥ x)]
  rw [quad, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, det_smul_schur J Q P hP]
  simp only [castQ, x, dotProduct, Matrix.mulVec, Matrix.map_apply, Int.coe_castRingHom]
  push_cast
  rfl

omit [DecidableEq n] in
/-- The Schur value is quadratic in the retained vector. -/
theorem schurValue_smul {R : Type*} [Field R] (J : Matrix m m R) (Q : Matrix n m R)
    (G : Matrix n n R) (c : R) (x : m → R) :
    schurValue J Q G (c • x) = c ^ 2 * schurValue J Q G x := by
  simp only [schurValue, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem invertible_ginv (P : Matrix n n ℤ) (hP : P.det ≠ 0) :
    castQ P * (castQ P)⁻¹ * castQ P = castQ P := by
  have hdet : (castQ P).det = (P.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) P).symm
  have unit : IsUnit (castQ P).det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hP)
  rw [mul_nonsing_inv _ unit, one_mul]

/-- B5 proved, for an integral block presentation. For a positive semidefinite integer block
with invertible `P`, the exact minimum over the eliminated block at an integer retained vector
has denominator dividing `det P`. -/
theorem min_den_dvd (J : Matrix m m ℤ) (Q : Matrix n m ℤ) (P : Matrix n n ℤ)
    (hP : P.det ≠ 0) (hsymm : (castQ P)ᵀ = castQ P)
    (psd : ∀ x₁ x₂, 0 ≤ blockEnergy (castQ J) (castQ Q) (castQ P) x₁ x₂) (x₁ : m → ℤ) :
    ∃ v : ℚ, IsLeast {e | ∃ x₂, blockEnergy (castQ J) (castQ Q) (castQ P)
        (fun i => (x₁ i : ℚ)) x₂ = e} v ∧ (v.den : ℤ) ∣ P.det := by
  have hne : (P.det : ℚ) ≠ 0 := by exact_mod_cast hP
  refine ⟨_, schur_isLeast hsymm psd (invertible_ginv P hP) _, ?_⟩
  have eq : schurValue (castQ J) (castQ Q) (castQ P)⁻¹ (fun i => (x₁ i : ℚ)) =
      Rat.divInt (x₁ ⬝ᵥ ((P.det • J - Qᵀ * P.adjugate * Q) *ᵥ x₁)) P.det := by
    rw [Rat.divInt_eq_div, ← det_mul_schurValue J Q P hP, mul_div_cancel_left₀ _ hne]
  rw [eq]
  exact Rat.den_dvd _ _

/-- B5 proved in port coordinates. If ports are `p = T x₁` for an invertible integer `T`, the
exact minimum at an integer port has denominator dividing `det P · (det T)²`. -/
theorem min_den_dvd_port (J : Matrix m m ℤ) (Q : Matrix n m ℤ) (P : Matrix n n ℤ)
    [DecidableEq m] (T : Matrix m m ℤ) (hP : P.det ≠ 0) (hT : T.det ≠ 0)
    (hsymm : (castQ P)ᵀ = castQ P)
    (psd : ∀ x₁ x₂, 0 ≤ blockEnergy (castQ J) (castQ Q) (castQ P) x₁ x₂) (p : m → ℤ) :
    ∃ v : ℚ, IsLeast {e | ∃ x₂, blockEnergy (castQ J) (castQ Q) (castQ P)
        ((castQ T)⁻¹ *ᵥ fun i => (p i : ℚ)) x₂ = e} v ∧ (v.den : ℤ) ∣ P.det * T.det ^ 2 := by
  have hne : (P.det : ℚ) ≠ 0 := by exact_mod_cast hP
  have hneT : (T.det : ℚ) ≠ 0 := by exact_mod_cast hT
  set x := (castQ T)⁻¹ *ᵥ fun i => (p i : ℚ)
  refine ⟨_, schur_isLeast hsymm psd (invertible_ginv P hP) x, ?_⟩
  have hdetT : (castQ T).det = (T.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) T).symm
  have hadjT : (castQ T).adjugate = castQ T.adjugate :=
    (RingHom.map_adjugate (Int.castRingHom ℚ) T).symm
  have hscale : (T.det : ℚ) • x = fun i => (((T.adjugate *ᵥ p) i : ℤ) : ℚ) := by
    simp only [x, inv_def, hdetT, hadjT, Ring.inverse_eq_inv', smul_mulVec, smul_smul,
      mul_inv_cancel₀ hneT, one_smul]
    funext i
    simp only [castQ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
    push_cast
    rfl
  have key := det_mul_schurValue J Q P hP (T.adjugate *ᵥ p)
  rw [← hscale, schurValue_smul] at key
  set k := (T.adjugate *ᵥ p) ⬝ᵥ ((P.det • J - Qᵀ * P.adjugate * Q) *ᵥ (T.adjugate *ᵥ p))
  have eq : schurValue (castQ J) (castQ Q) (castQ P)⁻¹ x = Rat.divInt k (P.det * T.det ^ 2) := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast mul_ne_zero hP (pow_ne_zero 2 hT)),
      ← key, Int.cast_mul, Int.cast_pow]
    ring
  rw [eq]
  exact Rat.den_dvd _ _

namespace WorkScale

open Regressions PartialQuad

/-- One patch with coordinates `(x, u)`, energy `x² + u²` and work `2x`. -/
def tree : PatchTree ℚ ℚ 0 :=
  .node 2 (ofForm (Regressions.sq (0 : Fin 2) + Regressions.sq (1 : Fin 2))
    ((Regressions.sq_psd 0).add (Regressions.sq_psd 1))) 0 ((2 : ℚ) • coord 0) 0 Fin.elim0
    (fun j => j.elim0) fun j => j.elim0

theorem value : (summary tree).val (0, 1) = ((1 / 4 : ℚ) : WithTop ℚ) := by
  apply root_val_eq_of_isLeast
  constructor
  · rw [Set.mem_setOf_eq, tree, realizes_leaf]
    refine ⟨(![1 / 2, 0] : Fin 2 → ℚ), Submodule.mem_top, Subsingleton.elim _ _, ?_, ?_⟩
    · simp
    · simp [ofForm]
      norm_num
  · intro e he
    rw [Set.mem_setOf_eq, tree, realizes_leaf] at he
    obtain ⟨x, -, -, hw, rfl⟩ := he
    simp [ofForm] at hw ⊢
    nlinarith [sq_nonneg (x 1)]

/-- Regression for B5. The eliminated `u` block is `[1]`, with determinant `1`, yet the value at
work `1` is `1/4`: the change to the work coordinate `w = 2x`, `T = [2]`, adds `(det T)² = 4`,
which `min_den_dvd_port` allows. -/
theorem work_scale_regression :
    (summary tree).val (0, 1) = ((1 / 4 : ℚ) : WithTop ℚ) ∧ (1 / 4 : ℚ).den = 4 ∧
      (!![1] : Matrix (Fin 1) (Fin 1) ℤ).det = 1 ∧ ¬ ((4 : ℤ) ∣ 1) ∧
      (!![2] : Matrix (Fin 1) (Fin 1) ℤ).det ^ 2 = 4 := by
  refine ⟨value, ?_, by simp, by decide, by simp⟩
  have hq : (1 / 4 : ℚ) = ((1 : ℤ) : ℚ) / ((4 : ℤ) : ℚ) := by norm_num
  have := Rat.den_div_eq_of_coprime (a := 1) (b := 4) (by norm_num) (by norm_num)
  rw [← hq] at this
  exact_mod_cast this

end WorkScale

end Max.TreeCondensation.Schur

/-- info: 'Max.TreeCondensation.Schur.det_smul_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Schur.det_smul_schur

/-- info: 'Max.TreeCondensation.Schur.min_den_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Schur.min_den_dvd

/-- info: 'Max.TreeCondensation.Schur.min_den_dvd_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Schur.min_den_dvd_port

/-- info: 'Max.TreeCondensation.Schur.WorkScale.work_scale_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Schur.WorkScale.work_scale_regression
