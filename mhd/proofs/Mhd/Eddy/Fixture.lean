import Mhd.Eddy.Balance

/-! Max's periodic two-cell interval. Face 1 is the return across the seam. -/

namespace Mhd.Eddy.Fixture

open Mhd.Generated.EddyMidpoint

set_option autoImplicit false

private instance {α : Type} [DecidableEq α] (r : Aeneas.Std.Result α) (x : α) :
    Decidable (r = .ok x) := by
  cases r with
  | ok y => exact decidable_of_iff (y = x) ⟨congrArg _, Aeneas.Std.Result.ok.inj⟩
  | fail _ => exact isFalse (by simp)
  | div => exact isFalse (by simp)

def pair (seam : ℚ) : Winding 2 2 1 where
  graph := ⟨id, fun i => if i = 0 then 1 else 0⟩
  g i := if i = 0 then 2 else 1
  positive := by decide +kernel
  turns e _ := if e = 0 then 1 else seam
  inductance _ _ := 1 / 4
  reciprocal _ _ := rfl

def Matches (s : ℚ) : Prop :=
  let w := pair 1
  let k := fun _ : Fin 1 => 2 * s
  let x := fun _ : Fin 1 => 3 * s / 2
  let y := fun _ : Fin 1 => 5 * s / 2
  let p := fun i : Fin 2 => if i = 0 then 0 else 3 * s
  let source := fun e : Fin 2 => if e = 0 then 5 * s else 0
  let motion := fun e : Fin 2 => if e = 0 then 0 else -s
  let induced := fun e : Fin 2 => if e = 0 then -s else 0
  w.Closed ∧
  oneLoop (1/4) (1 / w.g 0 + 1 / w.g 1) (1/4) (x 0)
    (source 0 + motion 1) = .ok (k 0, y 0) ∧
  (∀ e, restored rational (w.g e) (p (w.graph.tail e) - p (w.graph.head e))
    (source e) (motion e) (induced e) (w.link k e) = .ok true) ∧
  faraday rational (w.flux x 0) (w.flux y 0) (1/4)
    (∑ e, w.turns e 0 * induced e) = .ok true ∧
  w.flux y 0 - w.flux x 0 = s / 4 ∧
  heat rational (1/4) (w.link k 0) (w.g 0) = .ok (1/2) ∧
  heat rational (1/4) (w.link k 1) (w.g 1) = .ok 1 ∧
  (∀ v, w.graph.depositedHeat (w.loss k (1/4)) v = 3/4) ∧
  w.work k (1/4) source = 5/2 ∧ -w.work k (1/4) motion = 1/2 ∧
  w.energy y - w.energy x = 1/2 ∧
  balanced rational (w.work k (1/4) source) (-w.work k (1/4) motion)
    (w.energy y - w.energy x) (∑ e, w.loss k (1/4) e)
    (∑ v, w.graph.depositedHeat (w.loss k (1/4)) v) = .ok true

theorem forward : Matches 1 := by
  unfold Matches Winding.Closed
  decide +kernel

theorem reverse : Matches (-1) := by
  unfold Matches Winding.Closed
  decide +kernel

/-- At zero drive both columns yield zero aggregate current. Only one closes. -/
theorem open_winding_at_rest :
    oneLoop (1/4) (3/2) (1/4) 0 0 = .ok (0,0) ∧
    (∀ e, (pair 0).link (fun _ => 0) e = (pair 1).link (fun _ => 0) e) ∧
    (pair 1).Closed ∧ ¬(pair 0).Closed := by
  unfold Winding.Closed
  decide +kernel

theorem refuse_inconsistent :
    faraday rational (1/2) (1/2) (1/4) (-1) = .ok false ∧
    restored rational 2 (-3) 5 0 (-1) (3/2) = .ok false ∧
    balanced rational (5/2) (1/2) (1/2) (3/2) 3 = .ok false := by
  decide +kernel

end Mhd.Eddy.Fixture
