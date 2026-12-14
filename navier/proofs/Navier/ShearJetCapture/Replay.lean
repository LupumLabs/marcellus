import Navier.ShearJetCapture.Refinement
import Navier.Analysis.ShearJetData

/-! # Replay the signed symbols and rational residuals -/

namespace Navier.ShearJetCapture

open Navier.Shear.Nonlinear.Fourier Navier.Shear.Nonlinear.Fourier.Jet

set_option autoImplicit false

private theorem lift_row {k : K} {f : Symbol → Bool} (h : (captured k).any f = true) :
    (exactSymbol k).any f = true := by
  by_cases hk : Fits k
  · rwa [captured_eq k hk] at h
  · simp [captured, hk] at h

private theorem lift_flow {back : Bool} {a i f : Table} (h : flow captured back a i f = true) :
    flow exactSymbol back a i f = true :=
  List.all_eq_true.mpr fun k hk => lift_row (List.all_eq_true.mp h k hk)

private theorem lift_forcing {back : Bool} {a b f : Table}
    (h : forcing captured back a b f = true) : forcing exactSymbol back a b f = true :=
  List.all_eq_true.mpr fun k hk => lift_row (List.all_eq_true.mp h k hk)

theorem replay_sound {C : Certificate} (h : C.check captured = true) :
    C.check exactSymbol = true := by
  simp only [Certificate.check, Bool.and_eq_true, and_assoc] at h ⊢
  obtain ⟨ok,p,f,b,g,a,v,q,r⟩ := h
  exact ⟨ok, lift_flow p, lift_flow f, lift_forcing b, lift_flow g, lift_forcing a, lift_flow v, q, r⟩

def witness : Certificate :=
  ⟨Data.sensor, Data.primal, Data.convection, Data.quadratic, Data.gradient,
    Data.adjoint, Data.integral⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem accepted : witness.check captured = true := by decide +kernel

/-- The signed pair alone satisfies the terminal data but misses the shifted rolls. -/
theorem missing_rolls :
    let mode : V := ⟨[⟨2,-2,0,1,1,0⟩], [], []⟩
    flow captured true [((1,1),mode), ((-1,-1),mode)] terminal [] = false := by
  decide +kernel

/-- An empty output table must still pay for every generated sum wave. -/
theorem missing_convection :
    forcing captured false Data.primal Data.primal [] = false := by decide +kernel

theorem malformed :
    validTable (terminal ++ terminal) = false ∧
    validPoly [⟨0,0,0,1,0,0⟩] = false ∧ captured (32768,0) = none := by decide +kernel

end Navier.ShearJetCapture

/-- info: 'Navier.ShearJetCapture.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearJetCapture.accepted
