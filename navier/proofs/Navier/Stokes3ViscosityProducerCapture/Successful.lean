import Navier.Stokes3ViscosityProducerCapture.Representation

open Aeneas Aeneas.Std Result

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false

theorem bind_successful {α β : Type} (first : Result α) (next : α → Result β) (out : β)
    (called : (do let x ← first; next x) = ok out) :
    ∃ x, first = ok x ∧ next x = ok out := by
  cases first with
  | ok x => exact ⟨x, rfl, called⟩
  | fail e => simp only [bind_tc_fail] at called; cases called
  | div => simp only [bind_tc_div] at called; cases called

end Navier.Stokes3ViscosityProducerCapture
