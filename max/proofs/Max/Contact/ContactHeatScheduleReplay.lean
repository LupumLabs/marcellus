import Max.Contact.ContactHeatReplay
import Max.Contact.ContactHeatSchedule

/-! The captured contact equations check every mode against one graph,
capacitance vector, marked edge, and exact witness. -/

namespace Max.ContactHeatScheduleReplay

open ContactHeatReplay ContactHeatSchedule
open Matrix

set_option autoImplicit false

variable {n m modes : ℕ}

/-- A mode changes the rates of a registered network. -/
def atRates (network : EventWords n m) (rates : Fin m → ℕ) : EventWords n m :=
  { network with rates }

/-- Replay each mode against the same witness words and registered network.
Each mode applies its declared positive conductance scale. -/
noncomputable def fromCaptured (network : EventWords n m) (witness : WitnessWords n)
    (marked : Fin m) (rates : Fin modes → Fin m → ℕ) (rateScale : Fin modes → ℝ)
    (width : n ≤ 16) (capacityWordsPos : ∀ i, 0 < network.capacitances i)
    (capScale : network.capacitanceDenominator ≠ 0) (witnessScale : witness.denominator ≠ 0)
    (symmetric : ∀ i j, witness.coefficients i j = witness.coefficients j i)
    (ratesPos : ∀ mode e, 0 < rates mode e) (scalesPos : ∀ mode, 0 < rateScale mode)
    (checked : ∀ mode, CapturedEquations (atRates network (rates mode)) witness marked) :
    CheckedModes (Fin n) (Fin m) (Fin modes) where
  graph := network.graph
  capacity := network.capacity
  capacity_pos i := by
    unfold EventWords.capacity
    have positiveDenominator := Nat.pos_of_ne_zero capScale
    exact div_pos (by exact_mod_cast capacityWordsPos i) (by exact_mod_cast positiveDenominator)
  marked := marked
  witness := witness.matrix
  witness_symmetric := by
    ext i j
    simp only [transpose_apply, WitnessWords.matrix, symmetric j i]
  rates mode e := rateScale mode * (rates mode e : ℝ)
  rates_pos mode e := mul_pos (scalesPos mode) (by exact_mod_cast ratesPos mode e)
  form mode :=
    network.graph.exactForm_scale
      ((checked mode).exactForm width capScale witnessScale symmetric) (rateScale mode)

section

open Aeneas.Std

private def pairNetwork : EventWords 2 1 where
  graph := ⟨fun _ => 0, fun _ => 1⟩
  capacitances := fun _ => 1
  capacitanceDenominator := 1
  voltages := fun _ => 0
  voltageDenominator := 1
  rates := fun _ => 1

private def pairWitness : WitnessWords 2 where
  coefficients i j := if i = j then 1 else -1
  denominator := 4

private def pairRates (mode : Fin 2) (_ : Fin 1) : ℕ := if mode = 0 then 1 else 2

private def pairLaplacian (mode i : Fin 2) : Slice I32 :=
  let (p, q) := if mode = 0 then (1#i32, (-1)#i32) else (2#i32, (-2)#i32)
  (Aeneas.Std.Array.make 2#usize [if i = 0 then p else q, if i = 0 then q else p]).to_slice

private def pairCoefficients (i : Fin 2) : Slice I64 :=
  (Aeneas.Std.Array.make 2#usize
    [if i = 0 then 1#i64 else (-1)#i64, if i = 0 then (-1)#i64 else 1#i64]).to_slice

private def pairRow (mode i : Fin 2) : CapturedRow (atRates pairNetwork (pairRates mode)) pairWitness i where
  laplacian := pairLaplacian mode i
  witness := pairCoefficients i
  capacity := 1#u16
  laplacianWidth := by fin_cases mode <;> fin_cases i <;> decide
  witnessWidth := by fin_cases i <;> decide
  laplacianValue k := by fin_cases mode <;> fin_cases i <;> fin_cases k <;> decide
  witnessValue k := by fin_cases i <;> fin_cases k <;> decide
  capacityValue := rfl

private def pairRhs (mode i j : Fin 2) : I128 :=
  if mode = 0 then (if i = j then 4#i128 else (-4)#i128)
  else (if i = j then 8#i128 else (-8)#i128)

private def pairChecks (mode : Fin 2) : CapturedEquations (atRates pairNetwork (pairRates mode)) pairWitness 0 where
  rows := pairRow mode
  rhs := pairRhs mode
  rhsValue i j := by fin_cases mode <;> fin_cases i <;> fin_cases j <;> decide
  checked i j _ := by
    let a := pairRow mode i
    let b := pairRow mode j
    exact (ContactHeatWords.equation_matches_true_iff a.laplacian b.laplacian a.witness b.witness
      a.capacity b.capacity (pairRhs mode i j) (a.laplacianWidth.trans b.witnessWidth.symm)
      (b.laplacianWidth.trans a.witnessWidth.symm) (by rw [a.witnessWidth]; decide)
      (by rw [b.witnessWidth]; decide)).mpr (by
        fin_cases mode <;> fin_cases i <;> fin_cases j <;> decide)

private def pairScale (mode : Fin 2) : ℝ := if mode = 0 then 3 else 5

private noncomputable def pairModes : CheckedModes (Fin 2) (Fin 1) (Fin 2) :=
  fromCaptured pairNetwork pairWitness 0 pairRates pairScale (by decide) (fun _ => by simp [pairNetwork])
    (by decide) (by decide) (by intro i j; fin_cases i <;> fin_cases j <;> decide)
    (by intro mode _; fin_cases mode <;> norm_num [pairRates])
    (by intro mode; fin_cases mode <;> norm_num [pairScale]) pairChecks

/-- Two successful captured mode checks share witness words and replay at their declared scales. -/
theorem two_scale_control : pairModes.rates 0 0 = 3 ∧ pairModes.rates 1 0 = 10 := by
  norm_num [pairModes, fromCaptured, pairRates, pairScale]

end

end Max.ContactHeatScheduleReplay

/-- info: 'Max.ContactHeatScheduleReplay.fromCaptured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatScheduleReplay.fromCaptured

/-- info: 'Max.ContactHeatScheduleReplay.two_scale_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatScheduleReplay.two_scale_control
