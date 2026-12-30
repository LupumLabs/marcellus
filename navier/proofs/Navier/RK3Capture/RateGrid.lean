import Navier.RK3Capture.RateLayers

/-! Cover both staggered energy sums by the same per-link traversal. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset
open Navier.WideCapture.Row (Form)

namespace Viscous

variable {A C : Type}

def wall (b : Boundary A) (a : A) (g face : ℝ) : Visit :=
  match b with
  | .freeSlip => ⟨.tangent none, g, face, face⟩
  | .noSlip v => ⟨.tangent (some (v a)), g, face, 2 * v a - face⟩

def wallPrice : Form → Side → ℝ → ℝ → ℝ → ℝ
  | .squares => Side.loss
  | .rise => Side.power

theorem wall_price (form : Form) (b : Boundary A) (a : A) (nu g face : ℝ) :
    (wall b a g face).price nu form = wallPrice form (b.tangent a) nu g face := by
  cases b <;> cases form <;>
    simp only [wall, Visit.price, Kind.weight, moment, wallPrice, Boundary.tangent,
      Side.power, Side.loss, Side.ghost] <;> ring

def linkPrice : Form → Link → ℝ → ℝ → ℝ → ℝ → ℝ
  | .squares => Link.loss
  | .rise => Link.power

private theorem pair (form : Form) (nu g x y : ℝ) :
    total nu form [⟨.interior, g, y, x⟩] = linkPrice form .pair nu g x y := by
  cases form <;> simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Visit.price, Kind.weight, moment, linkPrice, Link.power, Link.loss] <;> ring

private theorem normal (form : Form) (nu g x : ℝ) :
    total nu form [⟨.normal, g, x, 0⟩] = linkPrice form .pair nu g x 0 := by
  cases form <;> simp [total, Visit.price, Kind.weight, moment, linkPrice,
    Link.power, Link.loss]

private theorem seam (form : Form) (lo hi : Boundary A) (a : A) (nu g x y : ℝ) :
    total nu form [wall lo a g y, wall hi a g x] =
      linkPrice form (.walls (lo.tangent a) (hi.tangent a)) nu g x y := by
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, wall_price]
  cases form <;> rfl

variable [DecidableEq A] {m : Mesh A C} (w : Walls m) (ends : Ends A) (u : A → C → ℝ)

/-- Expand a single cyclic lower link into the visits owned by moving
faces. At a cut the upper neighbor uses the other end of the same link. -/
def linkVisits (a b : A) (i : C) : List Visit :=
  let x := u a (m.prev b i)
  let y := u a i
  let g := m.g b
  if w.cut a i then
    if a = b then [⟨.normal, g, x, 0⟩] else []
  else if a ≠ b ∧ w.cut b i then
    [wall (ends b).1 a g y, wall (ends b).2 a g x]
  else [⟨.interior, g, y, x⟩]

theorem link_total (nu : ℝ) (form : Form) (closed : w.Closed u) (a b : A) (i : C) :
    total nu form (linkVisits w ends u a b i) =
      linkPrice form (w.velocityLinks ends a b i) nu (m.g b) (u a (m.prev b i)) (u a i) := by
  by_cases fixed : w.cut a i
  · by_cases same : a = b
    · subst b
      simp only [linkVisits, fixed, if_true, Walls.velocityLinks, true_or]
      rw [closed a i fixed]
      exact normal _ _ _ _
    · have zero := w.pinned_tangent ends u closed a b same i fixed nu
      simp only [linkVisits, fixed, if_true, if_neg same]
      cases form
      · exact zero.1.symm
      · exact zero.2.symm
  by_cases same : a = b
  · subst b
    simp only [linkVisits, if_neg fixed, ne_eq, not_true_eq_false, false_and, if_false,
      Walls.velocityLinks, true_or, if_true]
    exact pair _ _ _ _ _
  by_cases cut : w.cut b i
  · simp only [linkVisits, Walls.velocityLinks, if_neg fixed, same, cut, and_self,
      ne_eq, not_false_eq_true, if_true, false_or]
    exact seam _ _ _ _ _ _ _ _
  simp only [linkVisits, Walls.velocityLinks, if_neg fixed, same, cut, Bool.false_eq_true, and_false,
    if_false, false_or]
  exact pair _ _ _ _ _

variable [Fintype A] [Fintype C]

def grid : List Visit :=
  (univ : Finset (A × A × C)).toList.flatMap fun (a, b, i) => linkVisits w ends u a b i

def target (nu : ℝ) : Form → ℝ
  | .squares => w.dissipation ends nu u
  | .rise => w.wallPower ends nu u

theorem grid_total (nu : ℝ) (form : Form) (closed : w.Closed u) :
    total nu form (grid w ends u) = target w ends u nu form := by
  rw [grid, total_chunks, sum_map_toList, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, link_total w ends u nu form closed]
  cases form <;> rfl

/-- Compare visits before summation or application of viscosity.
In particular, a stationary lid still has to cover its loss links. -/
def Covered (layers : List Layer) := (visits layers).Perm (grid w ends u)

theorem Covered.total_eq {layers : List Layer} (h : Covered w ends u layers)
    (nu : ℝ) (form : Form) (closed : w.Closed u) :
    total nu form (visits layers) = target w ends u nu form := by
  rw [← grid_total w ends u nu form closed]
  exact (List.Perm.map _ h).sum_eq

end Viscous

/-- info: 'Navier.RK3Capture.Viscous.link_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.link_total

/-- info: 'Navier.RK3Capture.Viscous.grid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.grid_total

/-- info: 'Navier.RK3Capture.Viscous.Covered.total_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Covered.total_eq

end
end Navier.RK3Capture
