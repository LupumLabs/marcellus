import Mhd.Hall.Reversal.PanelPoly
import Mhd.Hall.Reversal.Profile

/-! Polynomial proposals on graded subintervals. Only the right cut is stored.
The left cut comes from the preceding panel. -/

namespace Mhd.HallReversal.Graded

open Mhd.Certificates Profile PanelPoly

structure Trial where
  stop : ℕ
  mass : ℕ
  pr : List ℤ
  pi : List ℤ
  jr : List ℤ
  ji : List ℤ

abbrev Trace := ℤ × ℤ × ℤ × ℤ

def Trial.start (t : Trial) : Trace :=
  (t.pr.headD 0, t.pi.headD 0, t.jr.headD 0, t.ji.headD 0)

def Trial.finish (t : Trial) : Trace := (t.pr.sum, t.pi.sum, t.jr.sum, t.ji.sum)

def drive (c : Case) (second : Bool) (r : Poly) : Poly :=
  if second then add [(omegaB c).neg] (if c.ramp then scale ((omegaB c).add (omegaB c)) r else [])
  else scale (omegaB c) r

def timesK (k dk : Band) (p : Poly) : Poly := add (scale k p) (scale dk (shift p))

def tiny (p : Poly) : Bool := small p 1000000000000000

def fits (g : Band) (m : ℕ) : Bool := decide (g.hi * 1000000000000 ≤ (m : ℤ) * g.den)

/-- Test both components of h(Dp + εf) and h(cDj − p), then integrate the
squared field defect. The residual budgets include the panel width h. -/
def panel (c : Case) (second : Bool) (i : ℕ) (t : Trial) : Bool :=
  let h := hB c i t.stop
  let k := kB c i t.stop
  let dk := dkB c i t.stop
  let r := [phiB c i t.stop, dphiB c i t.stop]
  let pr := PanelPoly.exact t.pr
  let pi := PanelPoly.exact t.pi
  let jr := PanelPoly.exact t.jr
  let ji := PanelPoly.exact t.ji
  let α := h.mul (thetaB c)
  let u := add (diff jr) (neg (scale α ji))
  let v := add (diff ji) (scale α jr)
  let e := if second then r else [Band.pt 1]
  valid c i t.stop &&
    tiny (add (diff pr) (neg (scale α pi))) &&
    tiny (add (add (diff pi) (scale α pr)) (scale (h.mul (epsB c)) (drive c second r))) &&
    tiny (add (add (timesK k dk u) (neg (scale (nuB c) v))) (neg (scale h pr))) &&
    tiny (add (add (timesK k dk v) (scale (nuB c) u)) (neg (scale h pi))) &&
    fits (h.mul ((integralSq (add jr (neg e))).add (integralSq ji))) t.mass

def segment (c : Case) (second : Bool) (j : ℕ) (right : Trace) (i : ℕ) (left : Trace) :
    List Trial → Bool
  | [] => decide (i = j ∧ left = right)
  | t :: ts => decide (left = t.start) && panel c second i t &&
      segment c second j right t.stop t.finish ts

abbrev walk (c : Case) (second : Bool) := segment c second (count c)

def massSum (ts : List Trial) : ℕ := (ts.map Trial.mass).sum

/-- A complete column must close periodically. The integer slack pays for
the global effect of both local residual budgets. -/
def check (c : Case) (second : Bool) (budget : ℕ) (ts : List Trial) : Bool :=
  match ts with
  | [] => false
  | t :: tail =>
    decide (tail.length < 256 ∧ 1001 * massSum ts + 10010000 ≤ budget * 10000000000) &&
    walk c second t.start 0 t.start ts

end Mhd.HallReversal.Graded
