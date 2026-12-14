import Navier.CyclicTail.FiveLayout
import Navier.FourierSchurCapture.Direct

/-! Reuse the kernel-checked cube-five order for arbitrary real sector forms. -/

namespace Navier.CyclicTail.Lattice.Five

open Aeneas Aeneas.Std NavierFourierSchurCapture hom_poly.schur hom_poly.kernel
open Navier.FourierSchurCapture

set_option autoImplicit false

variable {σ : Sector} {n : ℕ}

/-- Both the rounding proof and the captured run refer to the same matrix words.
The form itself is defined independently of the proposed arrays. -/
def Replayed (order : Fin n ≃ ↥(keys σ)) (A : ↥(keys σ) → ↥(keys σ) → ℝ) : Prop :=
  ∃ (M Z : Fin n → Fin n → ℤ) (matrix factor : Slice I64) (size : Usize),
    RowMajor M matrix ∧ RowMajor Z factor ∧ size.val = n ∧
    (∀ i j, |2 ^ 80 * A (order i) (order j) - 2 ^ 32 * (M i j : ℝ)| ≤ 2 ^ 31) ∧
    check_direct_gram matrix factor size = Result.ok HomStatus.Ok

/-- Reconstruct only the lower triangle. The stored matrix must mirror it,
while the factor may have arbitrary support on either side. -/
theorem Replayed.of_triangle (order : Fin n ≃ ↥(keys σ))
    {A : ↥(keys σ) → ↥(keys σ) → ℝ} (symm : ∀ i j, A i j = A j i)
    {M Z : Fin n → Fin n → ℤ} {matrix factor : Slice I64} {size : Usize}
    (hm : RowMajor M matrix) (hz : RowMajor Z factor) (hn : size.val = n)
    (mirror : ∀ i j, M i j = M j i)
    (entry : Fin n → Fin n → Entry.Fraction)
    (rep : ∀ i j, j ≤ i → (entry i j).rep (A (order i) (order j)))
    (fit : ∀ i j, j ≤ i → (entry i j).fits (M i j) = true)
    (run : check_direct_gram matrix factor size = Result.ok HomStatus.Ok) :
    Replayed order A := by
  refine ⟨M, Z, matrix, factor, size, hm, hz, hn, ?_, run⟩
  intro i j
  rcases le_total j i with h | h
  · exact Entry.Fraction.enclosure (rep i j h) (fit i j h)
  · rw [symm, mirror]
    exact Entry.Fraction.enclosure (rep j i h) (fit j i h)

theorem Replayed.gram {order : Fin n ≃ ↥(keys σ)} {A : ↥(keys σ) → ↥(keys σ) → ℝ}
    (h : Replayed order A) (symm : ∀ i j, A i j = A j i) :
    ∃ M Z, DirectGram A M Z := by
  obtain ⟨M, Z, matrix, factor, size, hm, hz, hn, rounding, run⟩ := h
  have gram := check_direct_gram_sound (fun i j => A (order i) (order j))
    hm hz hn (fun i j => symm _ _) rounding run
  refine ⟨fun i j => M (order.symm i) (order.symm j), fun i j => Z (order.symm i) (order.symm j), ?_⟩
  simpa only [Equiv.apply_symm_apply] using gram.reindex order.symm

end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.Replayed.gram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.Replayed.gram

/-- info: 'Navier.CyclicTail.Lattice.Five.Replayed.of_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.Replayed.of_triangle
