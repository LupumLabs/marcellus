import Max.Arithmetic.FourLogFareySubmission
import Max.Arithmetic.FourLogWidthRefinement
import Max.Arithmetic.FourLogWordControl

/-! Controls for compressed search, including inputs on which the unrestricted
minimum, a primary line, or coordinate crossings alone lose the optimum. -/

namespace Max.Arithmetic.FourLogFareyControl

open Aeneas Aeneas.Std
open FourLogProjection FourLogDescent FourLogMinors FourLogProducer Farey
open FourLogReplay FourLogSubmission FourLogDescentRefinement FourLogWidth FourLogWidthRefinement

set_option autoImplicit false

-- Even extending every primary to all integers misses the sibling (1/2, 1).
#guard
  let c : Vector4 := ![12, 29, 1, 0]
  let m : Vector4 := ![-14, -13, 0, 1]
  let lines := cover c m
  let primary := lines.filter fun l => l.step.b == 0 || l.step.e == 0
  let fee := fun ls => (least weights ls fun l => l.minimum c m weights 10).map
    fun t => t.product weights
  fee primary == some 560 && fee lines == some 440

-- The cap excludes the cheaper basis until the fourth tick.
#guard
  let c : Vector4 := ![15, -30, 1, 0]
  let m : Vector4 := ![0, -8, 0, 1]
  let fee := fun E => (least weights (cover c m) fun l => l.minimum c m weights E).map
    fun t => t.product weights
  fee 3 == some 225 && fee 4 == some 198 && fee 5 == some 198

-- No coordinate crossing is ready. Products involving an unweighted row restrict the shift.
#guard
  let h := FourLogWordControl.sparse
  let j := (FourLogWordControl.lone.eval 4).product h
  (Farey.minimum FourLogWordControl.loneSeed h 1).map (fun t => t.product h) == some j

-- The mathematical minimum costs J, but the first replayable product is J + 3.
#guard
  let p : Array I128 4#usize := ⟨[0#i128, 1#i128, (-2)#i128, 0#i128], rfl⟩
  let q : Array I128 4#usize := ⟨[1#i128, IScalar.ofInt (-(N : ℤ)), 0#i128, 0#i128], rfl⟩
  let run := fun j => constructExact p q relation (budget j)
  match run (UScalar.ofNat (J + 2)), run (UScalar.ofNat (J + 3)) with
  | .ok none, .ok (some d) => (exactTerms d.terms).product weights == J + 3
  | _, _ => false

-- Only one order can represent the minor at the negative endpoint.
#guard
  let w := Orientation.terms
  match constructExact w.u w.v Orientation.relation Orientation.budget with
  | .ok (some d) => minor (vector d.terms.u) (vector d.terms.v) 2 3 == -(2 ^ 127)
  | _ => false

-- A single quotient spans almost the full positive signed range.
#guard
  let p : Array I128 4#usize := ⟨[1#i128, 0#i128, 0#i128, 0#i128], rfl⟩
  let q : Array I128 4#usize := ⟨[0#i128, 1#i128, 0#i128, 0#i128], rfl⟩
  let c : Array I128 4#usize := ⟨[1#i128, IScalar.ofInt (2 ^ 127 - 1), 0#i128, 0#i128], rfl⟩
  let b := fun e j => { budget j with max_exponent := e }
  let e := UScalar.ofNat (ty := .U128) (2 ^ 127 - 2)
  match constructExact p q c (b e 2#u128), constructExact p q c (b e 1#u128),
      constructExact p q c (b 0#u128 2#u128), constructExact p p c (b e 2#u128) with
  | .ok (some d), .ok none, .ok none, .error .dependent => (exactTerms d.terms).product weights == 2
  | _, _, _, _ => false

end Max.Arithmetic.FourLogFareyControl
