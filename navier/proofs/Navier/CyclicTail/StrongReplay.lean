import Navier.CyclicTail.StrongWitness.Certificate
import Navier.CyclicTail.SectorReplay

/-! Bind each accepted pair of row-major arrays to a complete signed sector. -/

namespace Navier.CyclicTail

set_option autoImplicit false

namespace Lattice.StrongTest.Witness

open Aeneas Aeneas.Std NavierFourierSchurCapture hom_poly.schur hom_poly.kernel
open Navier.FourierSchurCapture Five

theorem localEntry_symm (b : Bool) (σ : Sector) (u v : ↥(keys σ)) :
    localEntry b σ u v = localEntry b σ v u := by
  have eq (x y : Key) : entry b σ x y = form b (column σ x) (column σ y) := by
    simp [column_form]
  rw [localEntry_eq, localEntry_eq, eq, eq]
  cases b <;> simp only [form, ↓reduceIte, Bool.false_eq_true, real_inner_comm]

/-- The bijection fixes both axes. Accepted residuals still require a proof
that the proposed matrix rounds the local stencil on that same ordering. -/
theorem Certified.of_replay {b : Bool} {σ : Sector} {n : ℕ} (order : Fin n ≃ ↥(keys σ))
    {matrix factor : Slice I64} {size : Usize} {M Z : Fin n → Fin n → ℤ}
    (hm : RowMajor M matrix) (hz : RowMajor Z factor) (hn : size.val = n)
    (rounding : ∀ i j, |2 ^ 80 * localEntry b σ (order i) (order j) -
      2 ^ 32 * (M i j : ℝ)| ≤ 2 ^ 31)
    (run : check_direct_gram matrix factor size = Result.ok HomStatus.Ok) :
    Certified b σ := by
  exact Replayed.gram (order := order) (A := localEntry b σ)
    ⟨M, Z, matrix, factor, size, hm, hz, hn, rounding, run⟩ (localEntry_symm b σ)

/-- Eight pairs in the existing checked layouts imply one uniform inverse bound. -/
theorem inverse_of_replay
    (checks : ∀ b σ (h : representative σ), Replayed (layout σ h).order (localEntry b σ))
    {a : ℝ} (ha : |a| ≤ 20) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = atAmplitude a ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 1000000 / 245199 :=
  inverse_of_factors (fun b σ h => (checks b σ h).gram (localEntry_symm b σ)) ha

end Lattice.StrongTest.Witness
end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Witness.Certified.of_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Witness.Certified.of_replay

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Witness.inverse_of_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Witness.inverse_of_replay
