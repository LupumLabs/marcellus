import Max.Hypotheses.PolyMax.Balance.Eight.Data
import Max.Hypotheses.PolyMax.Witness.Fast

/-! # Kernel checks of the eight signed boxes -/

namespace Max.Hypotheses.PolyMax.Balance.Eight

open Witness

set_option autoImplicit false

theorem distinct : Function.Injective sites := by
  have h : ∀ i j : Fin 5, i ≠ j → sites i 0 ≠ sites j 0 := by decide +kernel
  exact fun i j eq => by_contra fun ne => h i j ne (congrFun eq 0)

theorem nonzero : ∀ i, charges i ≠ 0 := by decide +kernel

theorem height : ∀ i, sites i 2 = 0 := by decide +kernel

/-- Every closed box avoids the site plane. -/
theorem clear : ∀ k, (boxes k).radius < |(boxes k).center (.inl 2)| := by decide +kernel

private theorem central (k : Fin 8) : Fast.Central 2 2 512 sites charges (boxes k) := by
  fin_cases k <;> decide +kernel

/-- Each of the eight boxes passes the contraction test, with
strict separation of the closed boxes. -/
theorem checked :
    (∀ k, Passes sites charges (boxes k)) ∧ Pairwise (fun j k => Apart (boxes j) (boxes k)) := by
  have apart : ∀ j k, j ≠ k → Apart (boxes j) (boxes k) := by decide +kernel
  refine ⟨fun k => (central k).passes ?_ ?_ ?_ ?_, fun i j => apart i j⟩ <;> decide +kernel

end Max.Hypotheses.PolyMax.Balance.Eight
