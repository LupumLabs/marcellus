import Max.Arithmetic.DyadicJetCapture
import Max.Arithmetic.DyadicJetMarked

/-!. The same captured Rust threshold detects integral marked interpolation
and attainment of the value-only ceiling for the original determinant. -/

namespace Max.Arithmetic.DyadicJetCapture

open Aeneas Aeneas.Std Result MaxDyadicJetSource.dyadic
open DyadicJetIntegral DyadicJetAffine DyadicJetMarked DyadicJetSpectrum
open DyadicPencil.Evaluation DyadicBlock DyadicExchange

set_option autoImplicit false

/-- No restriction on V is needed for the linear mark. -/
theorem marked_iff_loss_zero {n : ℕ} (hn : 2 ≤ n) (V : ℕ) :
    (∀ p : Polynomial R, Marked n ((2 : R)^V • p)) ↔ loss n V = 0 := by
  have nonneg : 0 ≤ loss n V := by
    rw [loss_eq]
    exact Finset.sum_nonneg fun _ _ => by omega
  have h : Nat.card (Polynomial R ⧸ kernel n V) = 1 ↔ loss n V = 0 := by
    rw [cardinality hn, Nat.pow_eq_one]
    omega
  rw [← h, Nat.card_eq_one_iff_unique, Submodule.Quotient.subsingleton_iff,
    and_iff_left (show Nonempty (Polynomial R ⧸ kernel n V) from ⟨0⟩),
    Submodule.eq_top_iff']
  exact forall_congr' fun p => (mem_kernel n V p).symm

/-- One `u128` threshold answers both tests. Only the vanishing threshold
is shared. Positive marked loss can miss a quadratic contribution. -/
theorem marked_threshold (order : U64) (hn : 2 ≤ order.val) :
    ∃ w, dyadic_jet_onset order = ok (some w) ∧ ∀ V : ℕ,
      ((∀ p : Polynomial R, Marked order.val ((2 : R)^V • p)) ↔ w.val ≤ V) ∧
      ∀ U : ℤ, 3 ≤ V → depth (U-1) = V →
        (Bound order.val (unit 9 U) (plateau order.val) ↔ w.val ≤ V) := by
  obtain ⟨w, run, spec⟩ := spectrum_threshold order hn
  obtain ⟨u, same, grid⟩ := onset_threshold order (by omega)
  have h : u = w := Option.some.inj (Result.ok.inj (same.symm.trans run))
  subst u
  exact ⟨w, run, fun V => ⟨(marked_iff_loss_zero hn V).trans (spec V).1, grid V⟩⟩

end Max.Arithmetic.DyadicJetCapture
