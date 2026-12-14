import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Two successful draws after permanent first-draw loss, blank refill and early transport. -/

namespace Navier.StoppedTransport

set_option autoImplicit false
noncomputable section

abbrev Site := Fin 4

def request : ℝ := 5/102
def err : ℝ := 49/1000

/-- Concentration after transport, indexed by opening and observation site. -/
def level (s : ℝ) (w i : Site) : ℝ :=
  (if w = 0 then
     if i = 0 then 23-20*s else if i = 1 then 17 else if i = 2 then 11 else 9-4*s
   else if w = 1 then
     if i = 0 then 9-5*s else if i = 1 then 23 else if i = 2 then 17 else 11-s
   else if w = 2 then
     if i = 0 then 11-10*s else if i = 1 then 9 else if i = 2 then 23 else 17-2*s
   else
     if i = 0 then 17-15*s else if i = 1 then 11 else if i = 2 then 9 else 23-3*s) / 6

/-- Eight times the hot site's excess over three before the two successful draws. -/
def budget (s : ℝ) (w : Site) : ℝ :=
  (4 - (if w = 0 then 52 else if w = 1 then 3 else if w = 2 then 6 else 15) * s) / 3

def cost (s : ℝ) (w i : Site) (m : ℝ) : ℝ :=
  (if i = w then 5 else 1) * (m * level s w i)

def fits (s : ℝ) (w i : Site) (m y : ℝ) : Prop :=
  m * level s w i - err ≤ y ∧ y ≤ m * level s w i + err

structure Last where
  j : Site
  /-- Effective dose relative to the post-transport concentration. -/
  n : ℝ
  choose : ℝ → Site

structure Plan where
  i : Site
  m : ℝ
  next : ℝ → Last

def Last.Wins (a : Last) (s : ℝ) (w i : Site) (m : ℝ) : Prop :=
  0 ≤ a.n ∧ a.n ≤ (if i = a.j then 1-m else 1) ∧
  cost s w i m + cost s w a.j a.n < budget s w ∧
  ∀ z, fits s w a.j a.n z → a.choose z = w

def Works (p : Plan) (l h : ℝ) : Prop :=
  0 ≤ p.m ∧ p.m ≤ 1 ∧ ∀ s, l ≤ s → s ≤ h → ∀ w y,
    fits s w p.i p.m y → (p.next y).Wins s w p.i p.m

def firstMin (l h : ℝ) : ℝ := (2*err) / (2-h/2+l/6)
def repeatMin (l h : ℝ) : ℝ := (2*err) / (1/3+2*l/3-h/6)
def totalMax (h : ℝ) : ℝ := (4/3-52*h/3) / (3/2-2*h/3)

def Feasible (l h : ℝ) : Prop := firstMin l h + repeatMin l h < totalMax h

end
end Navier.StoppedTransport
