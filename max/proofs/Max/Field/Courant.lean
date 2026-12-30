import Max.Field.Energy
import Mathlib.Algebra.BigOperators.Fin

/-! The staggered energy in one rectangular Yee cell, in exact arithmetic. -/

namespace Max.Field.Courant

set_option autoImplicit false
noncomputable section

structure Axes (α : Type) where
  x : α
  y : α
  z : α

/-- Four parallel edges. The indices run along the two transverse axes
in cyclic order, e.g. y then z for the x component. -/
structure Corners where
  ll : ℝ
  hl : ℝ
  lh : ℝ
  hh : ℝ

structure Sides where
  lo : ℝ
  hi : ℝ

namespace Corners

def meanSquare (u : Corners) := (u.ll^2 + u.hl^2 + u.lh^2 + u.hh^2) / 4
def mean (u : Corners) := (u.ll + u.hl + u.lh + u.hh) / 4
def first (u : Corners) := (u.hl - u.ll + u.hh - u.lh) / 4
def second (u : Corners) := (u.lh - u.ll + u.hh - u.hl) / 4
def mixed (u : Corners) := (u.hh - u.hl - u.lh + u.ll) / 4

theorem split (u : Corners) :
    u.meanSquare = u.mean^2 + u.first^2 + u.second^2 + u.mixed^2 := by
  unfold meanSquare mean first second mixed
  ring

end Corners

def Sides.meanSquare (b : Sides) := (b.lo^2 + b.hi^2) / 2

/-- Inverse spacings. An absent direction contributes zero. -/
def rate (h : Axes ℝ) := h.x^2 + h.y^2 + h.z^2

def electric (e : Axes Corners) := e.x.meanSquare + e.y.meanSquare + e.z.meanSquare

def magnetic (b : Axes Sides) := b.x.meanSquare + b.y.meanSquare + b.z.meanSquare

/-- On the two x faces take the y difference of Ez less the z difference of Ey.
The other components follow by the cyclic order of `Energy.curl_axes`. -/
def normal (y z : ℝ) (u v : Corners) : Sides :=
  ⟨y * (v.lh - v.ll) - z * (u.hl - u.ll),
   y * (v.hh - v.hl) - z * (u.hh - u.lh)⟩

def curl (h : Axes ℝ) (e : Axes Corners) : Axes Sides :=
  ⟨normal h.y h.z e.y e.z, normal h.z h.x e.z e.x, normal h.x h.y e.x e.y⟩

private theorem normal_square (y z : ℝ) (u v : Corners) :
    (normal y z u v).meanSquare =
      4 * ((y * v.second - z * u.first)^2 + (y * v.mixed - z * u.mixed)^2) := by
  unfold Sides.meanSquare normal Corners.second Corners.first Corners.mixed
  dsimp only
  ring

private theorem transverse (x y z u v : ℝ) :
    (y*v - z*u)^2 ≤ (x^2 + y^2 + z^2) * (u^2 + v^2) := by
  rw [show (x^2 + y^2 + z^2) * (u^2 + v^2) =
    (y*v - z*u)^2 + ((x*u)^2 + (x*v)^2 + (y*u + z*v)^2) by ring]
  exact le_add_of_nonneg_right (by positivity)

/-- Each mixed difference occurs on two pairs of faces. Together they
form a cross product, which avoids a factor of two in the CFL condition. -/
private theorem mixed (x y z a b c : ℝ) :
    (y*c - z*b)^2 + (z*a - x*c)^2 + (x*b - y*a)^2 ≤
      (x^2 + y^2 + z^2) * (a^2 + b^2 + c^2) := by
  rw [show (x^2 + y^2 + z^2) * (a^2 + b^2 + c^2) =
    (y*c - z*b)^2 + (z*a - x*c)^2 + (x*b - y*a)^2 + (x*a + y*b + z*c)^2 by ring]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem curl_bound (h : Axes ℝ) (e : Axes Corners) :
    magnetic (curl h e) ≤ 4 * rate h * electric e := by
  have a := transverse h.x h.y h.z e.y.first e.z.second
  have b := transverse h.y h.z h.x e.z.first e.x.second
  have c := transverse h.z h.x h.y e.x.first e.y.second
  have d := mixed h.x h.y h.z e.x.mixed e.y.mixed e.z.mixed
  have m : 0 ≤ rate h * (e.x.mean^2 + e.y.mean^2 + e.z.mean^2) := by
    unfold rate
    positivity
  simp only [magnetic, curl, normal_square, electric, Corners.split, rate]
  unfold rate at m
  linarith only [a, b, c, d, m]

def alternating (a : ℝ) : Corners := ⟨a, -a, -a, a⟩

/-- An alternating mode perpendicular to the inverse spacings attains
the bound. A parallel mode gives zero curl. -/
theorem sharp (h : Axes ℝ) (a b c : ℝ) :
    let e := Axes.mk (alternating a) (alternating b) (alternating c)
    magnetic (curl h e) = 4 * (rate h * electric e - (h.x*a + h.y*b + h.z*c)^2) := by
  simp only [magnetic, curl, normal, Sides.meanSquare, rate, electric, alternating,
    Corners.meanSquare]
  ring

namespace Sides

def advance (b c : Sides) (dt : ℝ) : Sides :=
  ⟨b.lo - dt * c.lo, b.hi - dt * c.hi⟩

/-- Average the two staggered products, with B supplied half a step behind E. -/
def paired (b next : Sides) := (b.lo * next.lo + b.hi * next.hi) / 2

def center (b c : Sides) (dt : ℝ) : Sides :=
  ⟨b.lo - dt * c.lo / 2, b.hi - dt * c.hi / 2⟩

open Aeneas.Std Aeneas.Std.Result in
theorem captured (b c : Sides) (area dt : ℝ) :
    (do
      let lo ← Energy.sweep (area * b.lo) (-dt * area * c.lo)
      let hi ← Energy.sweep (area * b.hi) (-dt * area * c.hi)
      ok ((lo.2 + hi.2) / 2)) = ok (area^2 * b.paired (b.advance c dt)) := by
  simp only [Energy.staggered, bind_tc_ok]
  congr 1
  simp only [paired, advance]
  ring

theorem split (b c : Sides) (dt : ℝ) :
    b.paired (b.advance c dt) = (b.center c dt).meanSquare - dt^2 / 4 * c.meanSquare := by
  unfold paired advance center meanSquare
  dsimp only
  ring

end Sides

def paired (b next : Axes Sides) :=
  b.x.paired next.x + b.y.paired next.y + b.z.paired next.z

/-- Each actual cell contributes a quarter of each edge and half of each
face. At an opening no exterior cell contributes the missing share. -/
structure Cell where
  e : Axes Corners
  b : Axes Sides
  permittivity : ℝ
  reluctivity : ℝ

namespace Cell

def next (u : Cell) (h : Axes ℝ) (dt : ℝ) : Axes Sides :=
  let c := curl h u.e
  ⟨u.b.x.advance c.x dt, u.b.y.advance c.y dt, u.b.z.advance c.z dt⟩

def centered (u : Cell) (h : Axes ℝ) (dt : ℝ) : Axes Sides :=
  let c := curl h u.e
  ⟨u.b.x.center c.x dt, u.b.y.center c.y dt, u.b.z.center c.z dt⟩

def energy (u : Cell) (h : Axes ℝ) (dt volume : ℝ) :=
  volume / 2 * (u.permittivity * electric u.e + u.reluctivity * paired u.b (u.next h dt))

/-- Exact correction to the energy of the centered fields. -/
theorem correction (u : Cell) (h : Axes ℝ) (dt volume : ℝ) :
    u.energy h dt volume = volume / 2 *
      (u.permittivity * electric u.e + u.reluctivity * magnetic (u.centered h dt) -
       u.reluctivity * (dt^2 / 4) * magnetic (curl h u.e)) := by
  simp only [energy, next, paired, centered, magnetic, Sides.split]
  ring

theorem lower (u : Cell) (h : Axes ℝ) (dt volume least most : ℝ)
    (vol : 0 ≤ volume) (eps : least ≤ u.permittivity)
    (rel : 0 ≤ u.reluctivity) (cap : u.reluctivity ≤ most) :
    volume / 2 * ((least - most * dt^2 * rate h) * electric u.e +
      u.reluctivity * magnetic (u.centered h dt)) ≤ u.energy h dt volume := by
  rw [correction]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have en : 0 ≤ electric u.e := by unfold electric Corners.meanSquare; positivity
  have hn : 0 ≤ rate h := by unfold rate; positivity
  have a := mul_le_mul_of_nonneg_left (curl_bound h u.e)
    (show 0 ≤ u.reluctivity * (dt^2 / 4) by positivity)
  have b := mul_le_mul_of_nonneg_right cap
    (show 0 ≤ dt^2 * rate h * electric u.e by positivity)
  linarith only [a, b, mul_le_mul_of_nonneg_right eps en]

end Cell

/-- The CFL margin controls the electric field. The centered magnetic
energy enters in full, even when a staggered product is negative. -/
theorem controls {I : Type} [Fintype I] (u : I → Cell) (h : Axes ℝ)
    (dt volume least most : ℝ) (vol : 0 ≤ volume)
    (eps : ∀ i, least ≤ (u i).permittivity)
    (rel : ∀ i, 0 ≤ (u i).reluctivity) (cap : ∀ i, (u i).reluctivity ≤ most)
    (cfl : most * dt^2 * rate h < least) :
    let lower := volume / 2 *
      ((least - most * dt^2 * rate h) * (∑ i, electric (u i).e) +
        ∑ i, (u i).reluctivity * magnetic ((u i).centered h dt))
    0 ≤ lower ∧ lower ≤ ∑ i, (u i).energy h dt volume := by
  intro lower
  unfold lower
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    have margin := sub_pos.mpr cfl
    have nu := rel i
    unfold electric Corners.meanSquare magnetic Sides.meanSquare
    positivity
  · exact Finset.sum_le_sum fun i _ => (u i).lower h dt volume least most vol (eps i) (rel i) (cap i)

/-- Local incidence of stored samples. Repeated indices include periodic
identifications. Omitted components and tangential wall edges read zero. -/
structure Mesh (I E F : Type) where
  edge : I → Fin 3 → Fin 4 → E
  face : I → Fin 3 → Fin 2 → F

namespace Mesh

variable {I E F : Type}

def edges (g : Mesh I E F) (e : E → ℝ) (i : I) : Axes Corners :=
  let row := fun a => e ∘ g.edge i a
  let get := fun a => Corners.mk (row a 0) (row a 1) (row a 2) (row a 3)
  ⟨get 0, get 1, get 2⟩

def faces (g : Mesh I E F) (b : F → ℝ) (i : I) : Axes Sides :=
  let get := fun a => Sides.mk (b (g.face i a 0)) (b (g.face i a 1))
  ⟨get 0, get 1, get 2⟩

def cell (g : Mesh I E F) (e : E → ℝ) (b : F → ℝ) (eps nu : I → ℝ) (i : I) : Cell :=
  ⟨g.edges e i, g.faces b i, eps i, nu i⟩

private theorem electric_mean (g : Mesh I E F) (e : E → ℝ) (i : I) :
    electric (g.edges e i) = (∑ a, ∑ p, (e (g.edge i a p))^2) / 4 := by
  simp only [electric, edges, Corners.meanSquare, Function.comp_apply,
    Fin.sum_univ_three, Fin.sum_univ_four]
  ring

private theorem paired_mean (g : Mesh I E F) (b next : F → ℝ) (i : I) :
    paired (g.faces b i) (g.faces next i) =
      (∑ a, ∑ p, b (g.face i a p) * next (g.face i a p)) / 2 := by
  simp only [paired, faces, Sides.paired, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

variable [Fintype I] {K : Type} [DecidableEq K] {n : Nat}

/-- Each incidence contributes a fixed share, even for boundary samples. -/
def weight (slot : I → Fin 3 → Fin n → K) (m : I → ℝ) (k : K) :=
  ∑ i, ∑ a, ∑ p, if slot i a p = k then m i / n else 0

private theorem distribute [Fintype K] (slot : I → Fin 3 → Fin n → K)
    (m : I → ℝ) (v : K → ℝ) :
    ∑ k, weight slot m k * v k = ∑ i, m i * ((∑ a, ∑ p, v (slot i a p)) / n) := by
  simp only [weight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, ← mul_div_assoc, ← div_mul_eq_mul_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

def energy (g : Mesh I E F) (e : E → ℝ) (b next : F → ℝ) (eps nu : I → ℝ)
    (volume : ℝ) :=
  volume / 2 * ((∑ k, weight g.edge eps k * (e k)^2) +
    ∑ j, weight g.face nu j * (b j * next j))

/-- With one consistent new induction per face, summing by stored edge
and face gives exactly the cell sum bounded in `controls`. -/
theorem assemble (g : Mesh I E F) (e : E → ℝ) (b next : F → ℝ) (eps nu : I → ℝ)
    (h : Axes ℝ) (dt volume : ℝ)
    (faraday : ∀ i, g.faces next i = (g.cell e b eps nu i).next h dt) :
    g.energy e b next eps nu volume = ∑ i, (g.cell e b eps nu i).energy h dt volume := by
  rw [energy, distribute g.edge eps (fun k => (e k)^2), distribute g.face nu (fun j => b j * next j),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Cell.energy, ← faraday i]
  simp only [cell, electric_mean, paired_mean, Nat.cast_ofNat]

theorem nonnegative (g : Mesh I E F) (e : E → ℝ) (b next : F → ℝ) (eps nu : I → ℝ)
    (h : Axes ℝ) (dt volume least most : ℝ) (vol : 0 ≤ volume)
    (floor : ∀ i, least ≤ eps i) (rel : ∀ i, 0 ≤ nu i) (cap : ∀ i, nu i ≤ most)
    (cfl : most * dt^2 * rate h < least)
    (faraday : ∀ i, g.faces next i = (g.cell e b eps nu i).next h dt) :
    0 ≤ g.energy e b next eps nu volume := by
  rw [g.assemble e b next eps nu h dt volume faraday]
  have bound := controls (g.cell e b eps nu) h dt volume least most vol floor rel cap cfl
  exact bound.1.trans bound.2

end Mesh

end
end Max.Field.Courant

/-- info: 'Max.Field.Courant.Sides.captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Courant.Sides.captured

/-- info: 'Max.Field.Courant.curl_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Courant.curl_bound

/-- info: 'Max.Field.Courant.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Courant.sharp

/-- info: 'Max.Field.Courant.Cell.correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Courant.Cell.correction

/-- info: 'Max.Field.Courant.controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Courant.controls

/-- info: 'Max.Field.Courant.Mesh.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Courant.Mesh.nonnegative
