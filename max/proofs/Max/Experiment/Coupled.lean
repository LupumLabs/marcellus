import Max.Generated.CoupledSource
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Implicit midpoint with two resistive windings and one reciprocal mutual inductance. -/

namespace Max.Experiment.Coupled

open Aeneas Aeneas.Std Result
open MaxCoupledSource.experiment.coupled.kernel

set_option autoImplicit false

private def copy : core.marker.Copy ℚ := ⟨{ clone := ok }⟩
private def byte : core.convert.From ℚ U8 := ⟨fun n => ok n.val⟩
private def add : MaxCoupledSource.core.ops.arith.Add ℚ ℚ ℚ := ⟨fun x y => ok (x+y)⟩
private def sub : MaxCoupledSource.core.ops.arith.Sub ℚ ℚ ℚ := ⟨fun x y => ok (x-y)⟩
private def mul : MaxCoupledSource.core.ops.arith.Mul ℚ ℚ ℚ := ⟨fun x y => ok (x*y)⟩
private def div : MaxCoupledSource.core.ops.arith.Div ℚ ℚ ℚ := ⟨fun x y => ok (x/y)⟩

def factors (a b m : ℚ) : Factors ℚ := ⟨a, m/a, b - (m/a)*m⟩

def stored (a b m i j : ℚ) := do
  let f ← factor copy div sub mul (Symmetric.mk a b m)
  energy copy byte add mul div f i j

def field (a b m i j : ℚ) := (a*i^2 + 2*m*i*j + b*j^2)/2

variable {a b m r s dt : ℚ}

theorem pivot (ha : 0 < a) (det : m^2 < a*b) : 0 < b - (m/a)*m := by
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [mul_zero, mul_sub, ← mul_assoc, mul_div_cancel₀ _ ha.ne']
  linarith only [det]

/-- The factored energy is nonnegative and includes the mutual term once. -/
theorem storage (ha : 0 < a) (det : m^2 < a*b) (i j : ℚ) :
    stored a b m i j = ok (field a b m i j) ∧ 0 ≤ field a b m i j := by
  let g := m/a
  have gain : a*g = m := mul_div_cancel₀ _ ha.ne'
  have pos : 0 < b - g*m := pivot ha det
  have eq : a*(i+g*j)/2*(i+g*j) + (b-g*m)*j/2*j = field a b m i j := by
    unfold field
    linear_combination (i*j + g*j^2/2) * gain
  constructor
  · rw [← eq]
    rfl
  · rw [← eq]
    nlinarith only [mul_nonneg ha.le (sq_nonneg (i+g*j)), mul_nonneg pos.le (sq_nonneg j)]

def slopes (t : Factors ℚ) (resistance old source motion : ℚ × ℚ) := do
  let result ← rates copy add sub mul div t resistance old source motion
  ok (result.first, result.second)

def winding (p h x y l m u e r : ℚ) (resistive : Bool) :=
  advance copy byte add sub mul div p h (x,y) (l,m) (u,e) r resistive

/-- Either expression gives the same midpoint under the loaded loop law. -/
theorem winding_eq {p h x y l m u e r : ℚ} (hr : 0 < r)
    (law : (l+h*r)*x + m*y = u+e-r*p) (resistive : Bool) :
    winding p h x y l m u e r resistive =
      ok (p+h*x, p+h*x+h*x, 0-(l*x+m*y)) := by
  cases resistive
  · rfl
  · have drop : (u+e+(0-(l*x+m*y)))/r = p+h*x := by
      apply (div_eq_iff hr.ne').2
      linear_combination -law
    change ok ((u+e+(0-(l*x+m*y)))/r, (u+e+(0-(l*x+m*y)))/r+h*x, 0-(l*x+m*y)) = _
    rw [drop]

private theorem solve (ha : 0 < a) (det : m^2 < a*b) (r s p q u v e f : ℚ) :
    ∃ x y, slopes (factors a b m) (r,s) (p,q) (u,v) (e,f) = ok (x,y) ∧
      a*x + m*y = u+e-r*p ∧ b*y + m*x = v+f-s*q := by
  let g := m/a
  let t := u+e-r*p
  let w := v+f-s*q
  let y := (w-g*t)/(b-g*m)
  have gain : a*g = m := mul_div_cancel₀ _ ha.ne'
  have first : a*(t/a) = t := mul_div_cancel₀ _ ha.ne'
  have second : (b-g*m)*y = w-g*t := mul_div_cancel₀ _ (pivot ha det).ne'
  refine ⟨t/a - g*y, y, rfl, ?_, ?_⟩
  · change _ = t
    linear_combination first - y * gain
  · change _ = w
    linear_combination second + g * first - (t/a) * gain

def update (a b m r s dt p q u v e f : ℚ) := do
  let l ← load copy add mul (Symmetric.mk a b m) (r,s) (dt/2)
  let t ← factor copy div sub mul l
  let (x,y) ← slopes t (r,s) (p,q) (u,v) (e,f)
  let left ← winding p (dt/2) x y a m u e r (decide (a ≤ (dt/2)*r))
  let right ← winding q (dt/2) y x b m v f s (decide (b ≤ (dt/2)*s))
  ok (left, right)

/-- The two orientations use the same off-diagonal coefficient. -/
structure Interval (a b m r s dt p q u v e f i j p' q' w z : ℚ) : Prop where
  left : i = (p+p')/2
  right : j = (q+q')/2
  ohm₁ : r*i = u+e+w
  ohm₂ : s*j = v+f+z
  flux₁ : a*(p'-p) + m*(q'-q) = -dt*w
  flux₂ : b*(q'-q) + m*(p'-p) = -dt*z

theorem midpoint (ha : 0 < a) (hb : 0 < b) (det : m^2 < a*b)
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < dt) (p q u v e f : ℚ) :
    ∃ i j p' q' w z, update a b m r s dt p q u v e f = ok ((i,p',w),(j,q',z)) ∧
      Interval a b m r s dt p q u v e f i j p' q' w z := by
  let h := dt/2
  have pos : 0 < h := half_pos hd
  have stronger : m^2 < (a+h*r)*(b+h*s) :=
    det.trans ((mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (mul_pos pos hr)) hb).trans
      (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mul_pos pos hs)) (by positivity)))
  obtain ⟨x,y,run,laws⟩ := solve (by positivity) stronger r s p q u v e f
  refine ⟨p+h*x, q+h*y, p+h*x+h*x, q+h*y+h*y, 0-(a*x+m*y), 0-(b*y+m*x), ?_, ?_⟩
  · have loaded : load copy add mul (Symmetric.mk a b m) (r,s) (dt/2) =
        ok ⟨a+h*r, b+h*s, m⟩ := rfl
    have factored : factor copy div sub mul (Symmetric.mk (a+h*r) (b+h*s) m) =
        ok (factors (a+h*r) (b+h*s) m) := rfl
    simp only [update, loaded, factored, run, bind_tc_ok,
      winding_eq (h := dt/2) hr laws.1, winding_eq (h := dt/2) hs laws.2]
    rfl
  obtain ⟨lhs,rhs⟩ := laws
  constructor
  · ring
  · ring
  · linear_combination lhs
  · linear_combination rhs
  · unfold h; ring
  · unfold h; ring

theorem Interval.balance {p q u v e f i j p' q' w z : ℚ}
    (h : Interval a b m r s dt p q u v e f i j p' q' w z) :
    field a b m p' q' - field a b m p q + (dt*(r*i)*i + dt*(s*j)*j) =
      dt*(u*i+v*j) - dt*(0-(e*i+f*j)) := by
  have magnetic : field a b m p' q' - field a b m p q = -dt*(w*i+z*j) := by
    rw [h.left, h.right]
    unfold field
    linear_combination ((p+p')/2) * h.flux₁ + ((q+q')/2) * h.flux₂
  rw [magnetic, h.ohm₁, h.ohm₂]
  ring

def meters := exchange copy byte add sub mul

/-- Both meters use the same midpoint. Mechanical output reduces net input. -/
theorem account (ha : 0 < a) (hb : 0 < b) (det : m^2 < a*b)
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < dt) (p q u v e f : ℚ) :
    ∃ i j p' q' w z before after work mech left right,
      update a b m r s dt p q u v e f = ok ((i,p',w),(j,q',z)) ∧
      stored a b m p q = ok before ∧ stored a b m p' q' = ok after ∧
      meters dt (r,s) (i,j) (u,v) (e,f) = ok (work,mech,left,right) ∧
      0 ≤ before ∧ 0 ≤ after ∧ 0 ≤ left ∧ 0 ≤ right ∧
      after - before + (left + right) = work - mech ∧
      (work ≤ mech → after ≤ before) := by
  obtain ⟨i,j,p',q',w,z,run,h⟩ := midpoint ha hb det hr hs hd p q u v e f
  have left : 0 ≤ dt*(r*i)*i := by nlinarith only [mul_nonneg (mul_pos hd hr).le (sq_nonneg i)]
  have right : 0 ≤ dt*(s*j)*j := by nlinarith only [mul_nonneg (mul_pos hd hs).le (sq_nonneg j)]
  refine ⟨i, j, p', q', w, z, _, _, dt*(u*i+v*j), dt*(0-(e*i+f*j)), _, _, run,
    (storage ha det p q).1, (storage ha det p' q').1, rfl, (storage ha det p q).2,
    (storage ha det p' q').2, left, right, h.balance, ?_⟩
  intro passive
  linarith only [left, right, h.balance, passive]

end Max.Experiment.Coupled

/-- info: 'Max.Experiment.Coupled.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Coupled.midpoint

/-- info: 'Max.Experiment.Coupled.account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Coupled.account
