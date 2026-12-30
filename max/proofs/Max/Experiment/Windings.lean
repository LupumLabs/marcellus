import Max.Experiment.Coupled
import Max.Circuit.Eddy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Each winding is a pair of oppositely oriented links between two cells.
Split its series resistance and each applied voltage equally between the links. -/

namespace Max.Experiment.Coupled

open Max.Circuit.Eddy
open Aeneas Aeneas.Std Result

set_option autoImplicit false

def loopValues (x y : ℚ) (k : Fin 2) := if k = 0 then x else y

def linkValues (x y : ℚ) (k : Fin 4) := if k.val < 2 then x else y

variable {a b m r s dt : ℚ}

def circuit (hr : 0 < r) (hs : 0 < s) (hd : 0 < dt) (u v e f w z : ℚ) :
    Max.Circuit.Eddy.Interval 4 4 where
  dt := dt
  duration := hd
  tail k := k
  head k := if k = 0 then 1 else if k = 1 then 0 else if k = 2 then 3 else 2
  distinct := by intro k; fin_cases k <;> decide
  conductance := linkValues (2/r) (2/s)
  positive := by intro k; unfold linkValues; split <;> positivity
  source := linkValues (u/2) (v/2)
  motion := linkValues (e/2) (f/2)
  induced := linkValues (w/2) (z/2)

def windings (ha : 0 < a) (det : m^2 < a*b) : Magnetics 4 2 where
  winding k := loopValues (linkValues 1 0 k) (linkValues 0 1 k)
  inductance k := if k = 0 then loopValues a m else loopValues m b
  reciprocal := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  passive := by
    intro x
    have pos := (storage ha det (x 0) (x 1)).2
    simp only [Fin.sum_univ_two]
    norm_num [loopValues]
    unfold field at pos
    linarith only [pos]

private theorem closed (ha : 0 < a) (det : m^2 < a*b)
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < dt) (u v e f w z : ℚ) :
    (windings ha det).Closed (circuit hr hs hd u v e f w z) := by
  rw [← Magnetics.checkClosed_iff]
  change (windings zero_lt_one (show (0:ℚ)^2 < 1*1 by norm_num)).checkClosed
    (circuit zero_lt_one zero_lt_one zero_lt_one 0 0 0 0 0 0) = true
  decide +kernel

variable {p q u v e f i j p' q' w z : ℚ}

private theorem currents (hr : 0 < r) (hs : 0 < s) (hd : 0 < dt)
    (h : Interval a b m r s dt p q u v e f i j p' q' w z) :
    (circuit hr hs hd u v e f w z).current (fun _ => 0) = linkValues i j := by
  funext k
  rw [Max.Circuit.Eddy.Interval.law]
  fin_cases k <;> norm_num [linkValues, circuit] <;> field_simp <;>
    linarith only [h.ohm₁, h.ohm₂]

/-- Each link and each cell in a winding receive half of that winding's heat. -/
def observed (i j before after work mech left right : ℚ) : Receipt 4 4 :=
  let heat := linkValues (left/2) (right/2)
  ⟨linkValues i j, heat, heat, work, mech, after-before⟩

theorem Interval.published (ha : 0 < a) (det : m^2 < a*b)
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < dt)
    (h : Interval a b m r s dt p q u v e f i j p' q' w z) :
    publish (circuit hr hs hd u v e f w z) (windings ha det)
      (fun _ => 0) (loopValues p q) (loopValues p' q') =
        some (observed i j (field a b m p q) (field a b m p' q') (dt*(u*i+v*j))
          (dt*(0-(e*i+f*j))) (dt*(r*i)*i) (dt*(s*j)*j)) := by
  have cur := currents hr hs hd h
  refine (accepted ..).mpr ⟨closed ha det hr hs hd u v e f w z, ?_, ?_, ?_⟩
  · rw [cur]
    funext k
    fin_cases k <;> norm_num [linkValues, loopValues, Magnetics.linksAtMidpoint, Magnetics.midpoint,
      windings, Fin.sum_univ_two] <;> linarith only [h.left, h.right]
  · intro k
    fin_cases k <;> norm_num [linkValues, loopValues, Magnetics.flux, windings, circuit, Fin.sum_univ_two,
      Fin.sum_univ_succ] <;> linarith only [h.flux₁, h.flux₂]
  · have heat :
        (circuit hr hs hd u v e f w z).heat (linkValues i j) =
          linkValues (dt*(r*i)*i/2) (dt*(s*j)*j/2) := by
      funext k
      fin_cases k <;> norm_num [Max.Circuit.Eddy.Interval.heat, Max.CurrentCertificate.Circuit.faceHeat,
        Max.Circuit.Eddy.Interval.base, circuit, linkValues] <;> field_simp
    simp only [receipt, observed, cur, heat]
    congr 1
    · funext k
      simp only [Max.Circuit.Eddy.Interval.cellHeat, heat]
      fin_cases k <;> simp (config := {decide := true}) [circuit, linkValues, Fin.sum_univ_succ]
    · simp only [Max.Circuit.Eddy.Interval.work, circuit, linkValues, Fin.sum_univ_succ]
      congr 1
      simp (config := {decide := true})
      ring
    · simp only [Max.Circuit.Eddy.Interval.work, circuit, linkValues, Fin.sum_univ_succ]
      simp (config := {decide := true})
      ring
    · norm_num [Magnetics.stored, Magnetics.flux, windings, field, loopValues, Fin.sum_univ_two]
      ring

/-- The checker accepts the captured two-loop update with the captured meter readings. -/
theorem checked (ha : 0 < a) (hb : 0 < b) (det : m^2 < a*b)
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < dt) (p q u v e f : ℚ) :
    ∃ i j p' q' w z before after work mech left right,
      update a b m r s dt p q u v e f = ok ((i,p',w),(j,q',z)) ∧
      stored a b m p q = ok before ∧ stored a b m p' q' = ok after ∧
      meters dt (r,s) (i,j) (u,v) (e,f) = ok (work,mech,left,right) ∧
      publish (circuit hr hs hd u v e f w z) (windings ha det)
        (fun _ => 0) (loopValues p q) (loopValues p' q') =
          some (observed i j before after work mech left right) := by
  obtain ⟨i,j,p',q',w,z,run,h⟩ := midpoint ha hb det hr hs hd p q u v e f
  exact ⟨i,j,p',q',w,z,_,_,_,_,_,_,run,(storage ha det p q).1,(storage ha det p' q').1,
    rfl,h.published ha det hr hs hd⟩

/-- For equal windings the sum and difference evolve with inductances L + M and L - M. -/
theorem modes (ha : 0 < a) (det : m^2 < a*a) (hr : 0 < r) (hd : 0 < dt)
    (p q u v e f : ℚ) :
    ∃ i j p' q' w z,
      update a a m r r dt p q u v e f = ok ((i,p',w),(j,q',z)) ∧
      (2*(a+m)+dt*r)*(p'+q') = (2*(a+m)-dt*r)*(p+q) + 2*dt*((u+e)+(v+f)) ∧
      (2*(a-m)+dt*r)*(p'-q') = (2*(a-m)-dt*r)*(p-q) + 2*dt*((u+e)-(v+f)) := by
  obtain ⟨i,j,p',q',w,z,run,h⟩ := midpoint ha ha det hr hr hd p q u v e f
  refine ⟨i,j,p',q',w,z,run,?_,?_⟩
  · linear_combination 2*h.flux₁ + 2*h.flux₂ + 2*dt*h.ohm₁ + 2*dt*h.ohm₂
      - 2*dt*r*h.left - 2*dt*r*h.right
  · linear_combination 2*h.flux₁ - 2*h.flux₂ + 2*dt*h.ohm₁ - 2*dt*h.ohm₂
      - 2*dt*r*h.left + 2*dt*r*h.right

end Max.Experiment.Coupled

/-- info: 'Max.Experiment.Coupled.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Coupled.checked

/-- info: 'Max.Experiment.Coupled.modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Coupled.modes
