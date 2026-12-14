import Max.Heat.CollapsingLayerHeatReplay
import Max.Heat.SteadyHeat

/-! # Indistinguishable terminal responses with distinct layer heats

Unit leads surround two half-ohm resistors. A two-ampere source is either concentrated at
the middle cell or split evenly between the outer cells. For arbitrary electrode voltages
both circuits have a steady replay and exactly the same entrance and exit currents.
-/

namespace Max.CollapsingLayerHeat.Controls

open Matrix
open CurrentCertificate (Circuit)

set_option autoImplicit false

private def resistances : Fin 4 → ℚ := ![1, 1/2, 1/2, 1]

private theorem positive (e : Fin 4) : 0 < resistances e := by
  fin_cases e <;> decide +kernel

/-- True places the full source at the middle node. -/
def injections (middle : Bool) : Fin 3 → ℚ := if middle then ![0,2,0] else ![1,0,1]

def circuit (middle : Bool) (left right : ℚ) : Circuit 3 2 4 :=
  seriesCircuit resistances positive left right (injections middle)

def path (middle : Bool) (left right : ℚ) : Path (circuit middle left right) 2 :=
  seriesPath (by decide) resistances positive left right (injections middle)

def inlet (left right : ℚ) : ℚ := (left-right-3)/3

private def voltages (middle : Bool) (left right : ℚ) : Fin 5 → ℚ :=
  let k := inlet left right
  ![left, left-k, left-k-(if middle then k else k+1)/2, right+(k+2), right]

def potential (middle : Bool) (left right : ℚ) (v : Fin 3) : ℚ :=
  voltages middle left right v.succ.castSucc

def currents (middle : Bool) (left right : ℚ) : Fin 4 → ℚ :=
  let k := inlet left right
  if middle then ![k, k, k+2, k+2] else ![k, k+1, k+1, k+2]

theorem replay (middle : Bool) (left right : ℚ) :
    (circuit middle left right).replay (potential middle left right) = currents middle left right := by
  funext e
  let V := voltages middle left right
  calc
    _ = (resistances e)⁻¹ * (V e.castSucc - V e.succ) :=
      series_replay resistances positive V (injections middle) e
    _ = _ := by
      cases middle <;> fin_cases e <;>
        norm_num [V, voltages, currents, resistances, inlet, Matrix.cons_val, Matrix.cons_val_two] <;> ring

theorem steady (middle : Bool) (left right : ℚ) :
    (circuit middle left right).Steady (potential middle left right) := by
  intro k
  rw [replay]
  calc
    _ = currents middle left right k.succ - currents middle left right k.castSucc :=
      (path middle left right).outflow_eq _ k
    _ = _ := by
      cases middle <;> fin_cases k <;>
        norm_num [currents, circuit, seriesCircuit, injections, Matrix.cons_val, Matrix.cons_val_two]

/-- Every steady potential has the displayed four face currents, with no gauge choice. -/
theorem every_steady_replay {middle : Bool} {left right : ℚ} {p : Fin 3 → ℚ}
    (hp : (circuit middle left right).Steady p) :
    (circuit middle left right).replay p = currents middle left right :=
  ((circuit middle left right).steadyReplay_eq hp (steady middle left right)).trans (replay middle left right)

private theorem readings {middle : Bool} {left right : ℚ} {p : Fin 3 → ℚ}
    (hp : (circuit middle left right).Steady p) :
    let s := path middle left right
    let k := inlet left right
    s.entrance p = k ∧ s.exitCurrent p = k+2 ∧
      s.heat p = (k+1)^2 + (if middle then 1 else 0) := by
  change (circuit middle left right).replay p 0 = _ ∧
    (circuit middle left right).replay p 3 = _ ∧
    (∑ i : Fin 2, ((circuit middle left right).replay p i.castSucc.succ)^2 /
      (resistances i.castSucc.succ)⁻¹) = _
  rw [every_steady_replay hp]
  cases middle <;> norm_num [currents, resistances, Fin.sum_univ_two, Matrix.cons_val, Matrix.cons_val_three] <;> ring

/-- The whole terminal relation is fixed at both electrodes for every voltage pair, and
the middle-source layer has exactly one extra watt at every bias. -/
theorem all_voltage_twins (left right : ℚ) {p q : Fin 3 → ℚ}
    (hp : (circuit false left right).Steady p) (hq : (circuit true left right).Steady q) :
    let s := path false left right
    let t := path true left right
    let k := inlet left right
    s.entrance p = k ∧ t.entrance q = k ∧ s.exitCurrent p = k+2 ∧ t.exitCurrent q = k+2 ∧
      s.heat p = (k+1)^2 ∧ t.heat q = s.heat p + 1 := by
  obtain ⟨ep, xp, fp⟩ := readings hp
  obtain ⟨eq, xq, fq⟩ := readings hq
  simp only [Bool.false_eq_true, if_false, add_zero] at fp
  simp only [if_true] at fq
  exact ⟨ep, eq, xp, xq, fp, by rw [fp]; exact fq⟩

theorem reference_voltages (middle : Bool) :
    (path middle 1 (-2)).Observes (potential middle 1 (-2)) 0 2 1 1 (if middle then 2 else 1) := by
  refine ⟨steady middle 1 (-2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    cases middle <;> fin_cases k <;> decide +kernel
  all_goals cases middle <;> decide +kernel

/-- An interior heat is feasible on its own registered steady circuit. -/
theorem three_halves_attained : RealizableWith 2 0 2 1 1 (3/2) := by
  have h := two_resistors (a := 0) (b := 2) (x := 0) (y := 3/2) (r := 1/3) (t := 2/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Reverse the stored direction of just the first half-ohm resistor. -/
private def reversedCircuit : Circuit 3 2 4 :=
  let c := circuit false 1 (-2)
  { c with
    tail := fun e => if e = 1 then c.head e else c.tail e
    head := fun e => if e = 1 then c.tail e else c.head e }

private def reversedPath : Path reversedCircuit 2 where
  nonempty := by decide
  cell := Function.Embedding.refl _
  face := Function.Embedding.refl _
  forward e := decide (e ≠ 1)
  tail_iff := by decide +kernel
  head_iff := by decide +kernel
  zeroMotion := by decide +kernel

/-- The reversed face carries a negative stored ampere. Its signed traversal current and
the five physical layer readings agree with the original circuit. -/
theorem reversed_storage :
    let p := potential false 1 (-2)
    reversedCircuit.replay p 1 = -1 ∧ reversedPath.oriented (reversedCircuit.replay p) 1 = 1 ∧
      reversedPath.Observes p 0 2 1 1 1 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro k
    fin_cases k <;> decide +kernel
  · intro k
    fin_cases k <;> decide +kernel

end Max.CollapsingLayerHeat.Controls
