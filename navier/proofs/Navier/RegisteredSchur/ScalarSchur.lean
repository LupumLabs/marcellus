import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bubble elimination in one scalar gradient Gram. The columns may be any joint load block.
The same bubble coupling solve determines the Schur block and the residualized edge load. -/

set_option warningAsError true

namespace Navier.RegisteredSchur.ScalarSchur

open Matrix

noncomputable section

variable {b e g k : Type*}

/-- Assemble the common scalar Gram from its bubble, coupling, and edge blocks. -/
def gram (A : Matrix b b ℝ) (E : Matrix b e ℝ) (D : Matrix e e ℝ) :
    Matrix (b ⊕ e) (b ⊕ e) ℝ :=
  fromBlocks A E Eᵀ D

theorem gram_transpose {A : Matrix b b ℝ} (E : Matrix b e ℝ) {D : Matrix e e ℝ}
    (hA : Aᵀ = A) (hD : Dᵀ = D) : (gram A E D)ᵀ = gram A E D := by
  simp only [gram, fromBlocks_transpose, transpose_transpose, hA, hD]

/-- The edge block after subtracting the bubble response to the coupling columns. -/
def schur [Fintype b] (D : Matrix e e ℝ) (E X : Matrix b e ℝ) : Matrix e e ℝ :=
  D - Eᵀ * X

/-- Eliminate the bubble load using the transpose of the same coupling solve. -/
def residualize [Fintype b] (X : Matrix b e ℝ) (rB : Matrix b k ℝ) (rE : Matrix e k ℝ) :
    Matrix e k ℝ :=
  rE - Xᵀ * rB

section Solve

variable [Fintype b]

private theorem transpose_coupling {A : Matrix b b ℝ} {E X : Matrix b e ℝ}
    (hA : Aᵀ = A) (hAX : A * X = E) : Xᵀ * A = Eᵀ := by
  simpa only [transpose_mul, hA] using congrArg Matrix.transpose hAX

/-- A checked bubble solution for the load gives the usual signed edge residual. -/
theorem residualize_eq_of_bubble_solve
    {A : Matrix b b ℝ} {E X : Matrix b e ℝ} {rB U : Matrix b k ℝ} (rE : Matrix e k ℝ)
    (hA : Aᵀ = A) (hAX : A * X = E) (hU : A * U = rB) :
    residualize X rB rE = rE - Eᵀ * U := by
  rw [residualize, ← hU, ← Matrix.mul_assoc, transpose_coupling hA hAX]

variable [Fintype e]

/-- The coupling solution yields an exact block factorization of the common Gram. -/
theorem gram_factor [DecidableEq b] [DecidableEq e]
    {A : Matrix b b ℝ} {E X : Matrix b e ℝ} (D : Matrix e e ℝ)
    (hA : Aᵀ = A) (hAX : A * X = E) :
    let L := fromBlocks (1 : Matrix b b ℝ) X 0 (1 : Matrix e e ℝ)
    gram A E D = Lᵀ * fromBlocks A 0 0 (schur D E X) * L := by
  dsimp only
  simp [gram, fromBlocks_transpose, fromBlocks_multiply, hAX, transpose_coupling hA hAX, schur]

/-- Positivity of the common Gram passes to the residualized edge space. -/
theorem schur_posDef [DecidableEq e]
    {A : Matrix b b ℝ} {E X : Matrix b e ℝ} {D : Matrix e e ℝ}
    (hG : (gram A E D).PosDef) (hAX : A * X = E) : (schur D E X).PosDef := by
  let T := fromRows (-X) (1 : Matrix e e ℝ)
  have hT : gram A E D * T = fromRows 0 (schur D E X) := by
    dsimp only [T]
    rw [gram, fromBlocks_mul_fromRows]
    simp only [Matrix.mul_neg, hAX, Matrix.mul_one, neg_add_cancel]
    rw [show -(Eᵀ * X) + D = schur D E X by
      unfold schur
      abel]
  have hInj : Function.Injective T.mulVec := by
    intro u v huv
    funext i
    simpa only [T, fromRows_mulVec, one_mulVec, Sum.elim_inr] using
      congrFun huv (Sum.inr i)
  have hCongr : Tᴴ * gram A E D * T = schur D E X := by
    rw [Matrix.mul_assoc, hT, conjTranspose_eq_transpose_of_trivial]
    simp [T, transpose_fromRows, fromCols_mul_fromRows]
  rw [← hCongr]
  exact hG.conjTranspose_mul_mul_same hInj

/-- The two supplied solves recover the full solution and its joint response Gram.
The matrix equality includes the off-diagonal pairings among the load columns. -/
theorem twoStageSolve
    {A : Matrix b b ℝ} {E X : Matrix b e ℝ} {D : Matrix e e ℝ}
    {rB U : Matrix b k ℝ} {rE V : Matrix e k ℝ}
    (hA : Aᵀ = A) (hAX : A * X = E) (hU : A * U = rB)
    (hV : schur D E X * V = residualize X rB rE) :
    let S := fromRows (U - X * V) V
    gram A E D * S = fromRows rB rE ∧
      (fromRows rB rE)ᵀ * S = rBᵀ * U + (residualize X rB rE)ᵀ * V := by
  dsimp only
  constructor
  · rw [gram, fromBlocks_mul_fromRows, fromRows_ext_iff]
    constructor
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc, hAX, hU, sub_add_cancel]
    · calc
        Eᵀ * (U - X * V) + D * V = Eᵀ * U + schur D E X * V := by
          simp only [schur, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
        _ = rE := by
          rw [hV, residualize_eq_of_bubble_solve rE hA hAX hU]
          abel
  · rw [transpose_fromRows, fromCols_mul_fromRows]
    simp only [residualize, transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
    abel

end Solve

/-- The feasible response Gram for the common paired loads `P` and trial coefficients `T`. -/
def feasibleGram [Fintype g] [Fintype k] (G : Matrix g g ℝ) (P T : Matrix g k ℝ) :
    Matrix k k ℝ :=
  Pᵀ * T + Tᵀ * P - Tᵀ * G * T

private theorem feasibleGram_gap [Fintype g] [Fintype k]
    {G : Matrix g g ℝ} {P T S : Matrix g k ℝ}
    (hG : Gᵀ = G) (hS : G * S = P - G * T) :
    Pᵀ * (T + S) - feasibleGram G P T = (P - G * T)ᵀ * S := by
  calc
    _ = Pᵀ * S - Tᵀ * (P - G * T) := by
      simp only [feasibleGram, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    _ = _ := by rw [transpose_sub, transpose_mul, hG, Matrix.sub_mul, Matrix.mul_assoc, hS]

section Residual

variable [Fintype b] [Fintype e] [Fintype k]

/-- The exact response corrects a trial by solving its common residual. The resulting gap
is both the sum of the two stage energies and the full Gram energy of the correction. -/
theorem feasibleGram_gap_eq
    {A : Matrix b b ℝ} {E X : Matrix b e ℝ} {D : Matrix e e ℝ}
    {P T : Matrix (b ⊕ e) k ℝ} {rB U : Matrix b k ℝ} {rE V : Matrix e k ℝ}
    (hA : Aᵀ = A) (hD : Dᵀ = D) (hAX : A * X = E)
    (hR : fromRows rB rE = P - gram A E D * T) (hU : A * U = rB)
    (hV : schur D E X * V = residualize X rB rE) :
    let G := gram A E D
    let S := fromRows (U - X * V) V
    let gap := Pᵀ * (T + S) - feasibleGram G P T
    G * (T + S) = P ∧
      gap = rBᵀ * U + (residualize X rB rE)ᵀ * V ∧
      gap = Sᵀ * G * S := by
  dsimp only
  obtain ⟨hsolve, henergy⟩ := twoStageSolve hA hAX hU hV
  have hG := gram_transpose E hA hD
  have hgap := feasibleGram_gap hG (hsolve.trans hR)
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_add, hsolve, hR]
    abel
  · rw [hgap, ← hR, henergy]
  · rw [hgap, ← hR, ← hsolve, transpose_mul, hG]

/-- Joint positive semidefinite bounds for the bubble and residualized edge energies add
to an upper bound on the common trial gap. -/
theorem feasibleGram_gap_le
    {A : Matrix b b ℝ} {E X : Matrix b e ℝ} {D : Matrix e e ℝ}
    {P T : Matrix (b ⊕ e) k ℝ} {rB U : Matrix b k ℝ} {rE V : Matrix e k ℝ}
    (hG : (gram A E D).PosSemidef) (hAX : A * X = E)
    (hR : fromRows rB rE = P - gram A E D * T) (hU : A * U = rB)
    (hV : schur D E X * V = residualize X rB rE)
    {budgetB budgetE : Matrix k k ℝ}
    (hB : (budgetB - rBᵀ * U).PosSemidef)
    (hE : (budgetE - (residualize X rB rE)ᵀ * V).PosSemidef) :
    let G := gram A E D
    let S := fromRows (U - X * V) V
    let gap := Pᵀ * (T + S) - feasibleGram G P T
    G * (T + S) = P ∧ gap.PosSemidef ∧ (budgetB + budgetE - gap).PosSemidef := by
  have hGT : (gram A E D)ᵀ = gram A E D := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.isHermitian
  rw [gram, fromBlocks_transpose, fromBlocks_inj] at hGT
  obtain ⟨hA, _, _, hD⟩ := hGT
  obtain ⟨hsolve, hparts, hgap⟩ := feasibleGram_gap_eq hA hD hAX hR hU hV
  dsimp only
  refine ⟨hsolve, ?_, ?_⟩
  · rw [hgap]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hG.conjTranspose_mul_mul_same (fromRows (U - X * V) V)
  · rw [hparts]
    convert hB.add hE using 1
    abel

end Residual

private theorem coupledGram_energy (t : ℝ) (z : Unit ⊕ Unit → ℝ) :
    z ⬝ᵥ (gram 1 1 (diagonal (fun _ : Unit => 1 + t)) *ᵥ z) =
      (z (Sum.inl ()) + z (Sum.inr ())) ^ 2 + t * (z (Sum.inr ())) ^ 2 := by
  rw [gram, fromBlocks_mulVec, dotProduct_block]
  simp only [transpose_one, one_mulVec, dotProduct, Fintype.sum_unique, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mulVec_diagonal]
  ring

/-- A fixed unit bubble floor, a common Gram bounded by three, and zero bubble residual
can coexist with an arbitrarily small positive Schur pivot and arbitrarily large edge energy. -/
theorem smallSchur_largeEdgeEnergy {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ M < t⁻¹ ∧
      let A : Matrix Unit Unit ℝ := 1
      let E : Matrix Unit Unit ℝ := 1
      let X : Matrix Unit Unit ℝ := 1
      let D := diagonal (fun _ : Unit => 1 + t)
      let rB : Matrix Unit Unit ℝ := 0
      let rE : Matrix Unit Unit ℝ := 1
      let V := diagonal (fun _ : Unit => t⁻¹)
      let S := schur D E X
      A * X = E ∧
        (∀ q : Unit → ℝ, q ⬝ᵥ (A *ᵥ q) = q ⬝ᵥ q) ∧
        (gram A E D).PosDef ∧
        (∀ z : Unit ⊕ Unit → ℝ, z ⬝ᵥ (gram A E D *ᵥ z) ≤ 3 * (z ⬝ᵥ z)) ∧
        S = diagonal (fun _ : Unit => t) ∧ S * V = residualize X rB rE ∧
        ((residualize X rB rE)ᵀ * V) () () = t⁻¹ := by
  let t := min ε 1 / (M + 2)
  have hden : 0 < M + 2 := by linarith only [hM]
  have ht : 0 < t := div_pos (lt_min hε zero_lt_one) hden
  have hsmall : t < ε := (div_lt_iff₀ hden).mpr (by
    have hεM := mul_nonneg hε.le hM
    nlinarith only [min_le_left ε 1, hεM, hε])
  have hupper : t ≤ 1 := (div_le_iff₀ hden).mpr (by
    linarith only [min_le_right ε (1 : ℝ), hM])
  have hlarge : M < t⁻¹ := by
    rw [← one_div, lt_div_iff₀ ht]
    change M * (min ε 1 / (M + 2)) < 1
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    have hscaled := mul_le_mul_of_nonneg_left (min_le_right ε (1 : ℝ)) hM
    linarith only [hscaled]
  refine ⟨t, ht, hsmall, hlarge, ?_⟩
  dsimp only
  have hSchur : schur (diagonal (fun _ : Unit => 1 + t))
      (1 : Matrix Unit Unit ℝ) 1 = diagonal (fun _ : Unit => t) := by
    ext ⟨⟩ ⟨⟩
    simp [schur]
  refine ⟨one_mul _, fun q => by rw [one_mulVec], ?_, ?_, hSchur, ?_, ?_⟩
  · apply PosDef.of_dotProduct_mulVec_pos
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact gram_transpose 1 transpose_one (diagonal_transpose _)
    · intro z hz
      rw [star_trivial, coupledGram_energy]
      by_cases hy : z (Sum.inr ()) = 0
      · have hx : z (Sum.inl ()) ≠ 0 := by
          intro hx
          apply hz
          funext i
          rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
          · exact hx
          · exact hy
        simpa only [hy, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
          sq_pos_of_ne_zero hx
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ht (sq_pos_of_ne_zero hy))
  · intro z
    rw [coupledGram_energy, dotProduct_block]
    simp only [dotProduct, Fintype.sum_unique, Function.comp_apply]
    have hscaled := mul_le_mul_of_nonneg_right hupper (sq_nonneg (z (Sum.inr ())))
    nlinarith only [hscaled, sq_nonneg (z (Sum.inl ()) - z (Sum.inr ())),
      sq_nonneg (z (Sum.inl ()))]
  · rw [hSchur, diagonal_mul_diagonal]
    ext ⟨⟩ ⟨⟩
    simp [residualize, ht.ne']
  · simp [residualize]

end

end Navier.RegisteredSchur.ScalarSchur

/-- info: 'Navier.RegisteredSchur.ScalarSchur.gram_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.ScalarSchur.gram_factor

/-- info: 'Navier.RegisteredSchur.ScalarSchur.feasibleGram_gap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.ScalarSchur.feasibleGram_gap_le

/-- info: 'Navier.RegisteredSchur.ScalarSchur.smallSchur_largeEdgeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.ScalarSchur.smallSchur_largeEdgeEnergy
