import Max.Hypotheses.PolyMax.Witness.Test

/-! # A finite certificate for an attained root count

No real numbers occur in the data or the acceptance test.
-/

namespace Max.Hypotheses.PolyMax

open Lift Witness

set_option autoImplicit false

/-- A proposed lower bound m at n sites. -/
structure Certificate (n m : ℕ) where
  sites : Fin n → Fin 3 → ℤ
  charges : Fin n → ℤ
  boxes : Fin m → Box (Coord (Fin n)) ℚ

variable {n m : ℕ}

def Certificate.Valid (C : Certificate n m) : Prop :=
  0 < n ∧ Function.Injective C.sites ∧ (∀ i, C.charges i ≠ 0) ∧
    (∀ j, Passes (fun i k => (C.sites i k : ℚ)) (fun i => (C.charges i : ℚ)) (C.boxes j)) ∧
    Pairwise fun j k => Apart (C.boxes j) (C.boxes k)

instance (C : Certificate n m) : Decidable C.Valid := by
  unfold Certificate.Valid Function.Injective Pairwise
  infer_instance

/-- A proposed upper bound rules out a certificate for one more root at
each site count. The certificate entries have no prescribed bit bound. -/
def CertificateBound (B : ℕ → ℕ) : Prop :=
  ∀ n, ∀ C : Certificate n (B n + 1), ¬ C.Valid

end Max.Hypotheses.PolyMax
