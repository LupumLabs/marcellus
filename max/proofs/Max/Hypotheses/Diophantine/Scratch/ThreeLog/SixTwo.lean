import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSizes

/-! # The last two dimensions of the determinant construction

Two bases require the primitive square projection. For a single base the
matrix has no additive rows and becomes an ordinary Vandermonde matrix.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTwo

open SixMatrix

set_option autoImplicit false
noncomputable section

variable {n H : ℕ}

section
open OneZero OneGrid

variable {K L q : ℕ} {γ : Roots 1} {c : Keys 1}

def k (r : Row K L) : Fin 1 → ℕ := fun _ => r.2.val

def input (i : Box L q) : Input 1 := ![i.1.val, i.2.val]

theorem row (γ : Roots 1) (c : Keys 1) (r : Row K L) (i : Box L q) :
    SixMatrix.value γ c (k r) r.1.val (input i) =
      OneZero.entry r (column (c 0, c 1) (γ 0) (γ 1) i) := by
  rw [SixMatrix.value, Fin.prod_univ_one, nodes, Fin.prod_univ_two]
  rfl

theorem shape (e : Selection K L q) :
    Shape 1 K L (3 * q + L) k (fun r : Row K L => r.1.val) (fun r => input (e r)) := by
  refine ⟨?_, ?_, fun r => ?_, fun r => r.1.isLt, fun r j => ?_⟩
  · simp only [Row, Fintype.card_prod, Fintype.card_fin, pow_one]
    omega
  · simp [Row]
  · rw [Fin.sum_univ_one]
    exact r.2.isLt
  have h := OneClear.limits (e r)
  simp only [index] at h
  fin_cases j <;> simp [input] <;> omega

theorem minor (pos : ∀ i, 0 < γ i) (ne : γ 1 ≠ 1) (cop : IsCoprime (c 0) (c 1))
    (large : q ≤ OneGrid.norm (c 0, c 1)) (size : L * (K - 1) < q * q) :
    Selected K L (3 * q + L) γ c := by
  obtain ⟨e, h⟩ := OneGrid.minor (b := (c 0, c 1)) (pos 0) (pos 1) ne cop large size
  apply SixMatrix.selected (shape e)
  simp only [row]
  exact h

end

open SixSchedule

theorem pair {γ : Roots 1} {c : Keys 1} (hn : 16 ≤ n) (hh : 0 < H)
    (pos : ∀ i, 0 < γ i) (ne : γ 1 ≠ 1) (cop : IsCoprime (c 0) (c 1))
    (large : q n H ≤ OneGrid.norm (c 0, c 1)) :
    Selected (K n H) (L n) (R n H) γ c := by
  apply minor pos ne cop large
  rw [← sq]
  exact SixSizes.square hn hh

theorem scalar {γ : Roots 0} (c : Keys 0) (hn : 16 ≤ n) (hh : 0 < H)
    (pos : 0 < γ 0) (ne : γ 0 ≠ 1) : Selected (K n H) (L n) (R n H) γ c := by
  let z (i : Fin (L n)) := γ 0 ^ i.val
  have inj : Function.Injective z :=
    (pow_right_injective₀ pos ne).comp (Fin.val_injective (n := L n))
  have det := Vandermonde.det_ne (Fin.val_injective (n := L n)) inj fun i => pow_pos pos i.val
  have shape' : Shape 0 (K n H) (L n) (R n H)
      (fun _ : Fin (L n) => 0) Fin.val (fun i _ => i.val) := by
    refine ⟨?_, ?_, fun i => ?_, fun i => i.isLt, fun i j => ?_⟩
    · simp only [pow_zero, mul_one, Fintype.card_fin]
      omega
    · simp
    · simpa using (Lpos hn).trans_le (Klarge n hh)
    unfold R
    omega
  apply SixMatrix.selected shape'
  rw [← Matrix.det_transpose]
  simpa [Matrix.transpose, value, nodes, Fin.prod_univ_one, z] using det

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTwo
