import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Samples
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Tape

/-! # The characteristic 97 certificate -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

namespace Table

open Tape

def P : Tape :=
  ⟨[51,0,0,28,0,18,46,0,13,47,80,87,7,4,68,64,33,55,
   50,56,21,75,14,29,40,59,46,21,37,6,65,18,53,0,51,59,
   10,88,21,74,34,58,94,55,76,13,82,34,13,70,57,0,13,62,
   87,38,34,0,95,23,0,68,0,0,60]⟩

def Q : Tape :=
  ⟨[39,0,0,33,0,78,72,0,87,3,42,10,18,73,10,48,59,68,
   35,34,6,63,52,55,33,58,27,3,31,25,22,55,34,16,58,6,
   58,26,64,43,35,50,54,56,15,44,81,84,7,4,64,12,11,52,
   22,57,15,0,51,68,0,72,0,0,31]⟩

def U : Tape :=
  ⟨[64,0,0,87,0,0,32,0,0,55,0,0,49,0,0,58,0,0,
   26,0,0,54,0,0,56,0,0,60,0,0,52,0,0,35]⟩

def W : Tape :=
  ⟨[76,0,0,84,0,0,22,0,0,2,0,0,5,0,0,42,0,0,
   90,0,0,39,0,0,24,0,0,11,0,0,31,0,0,73]⟩

def delta : Tape :=
  ⟨[0,0,84,0,90,82,0,7,35,24,84,84,52,79,87,43,62,27,
   94,32,23,17,85,87,20,32,82,66,77,10,73,47,0,85,28,69,
   55,22,73,2,50,68,37,46,3,86,46,42,35,37,0,94,85,42,
   53,61,0,78,96,0,74,0,0,57]⟩


def forward : Tape :=
  (eliminant (const 1) (const 10) (const 61) (const 63) (const 23) var).E

def backward : Tape :=
  (eliminant (const 10) (const 1) (const 61) (const 74) (const 34) var).E

def split : List Sample → Tape
  | [] => const 1
  | x :: xs => (var - const x.t) * split xs

def diff : List Digit → List Digit
  | [] => []
  | _::us => join us (0 :: diff us)

def valid (x : Sample) : Bool :=
  let z := eliminant (1:Digit) 10 61 63 23 x.t
  decide (x.r = x.t*x.t*x.t) && Digit.ok x.k && Digit.ok z.L &&
    decide (z.L * x.k + z.N = 0) &&
    Digit.ok (delta.data.foldr (fun u y => u+x.t*y) 0)

/- Each certificate below is a closed computation on natural numbers.
The division-free polynomial identities are checked coefficientwise. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem forward_eq : zero (forward - P) := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem backward_eq : zero (backward - Q) := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem bezout : zero (U * P + W * ⟨Q.data.reverse⟩ - split samples) := by decide +kernel

theorem gradient : zero (⟨diff P.data⟩ - delta) := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem table : samples.all valid := by decide +kernel

end Table

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
