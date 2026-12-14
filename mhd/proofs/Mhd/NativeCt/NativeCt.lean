import Mhd.Hall.HallAdjoint

/-!
# Periodic staggered constrained transport

Triples store the three orientations at a common lower-vertex index. The vertex-to-edge
map `grad`, edge-to-face map `curl`, and face-to-cell map `div` use forward incidence.
Their transposes return contributions to the original lower and upper anchors. Face
velocities and integrated magnetic face fluxes are separate inputs. Magnetic energy
weights, edge resistance, the face-to-edge motional map, and its edge-to-face Lorentz
load retain their geometric factors as exact integer numerators.
-/

namespace Mhd.NativeCt

open Mhd.HallAdjoint.Periodic (Wraps cartesian)

abbrev TripleOf (R : Type*) := R × R × R
abbrev Triple := TripleOf ℤ
abbrev Field (Site : Type*) (R : Type := ℤ) := Site → TripleOf R
abbrev FieldOf (R : Type) (Site : Type*) := Field Site R

variable {R : Type} {Site : Type*}

namespace Field

def x (v : Field Site R) (s : Site) : R := (v s).1
def y (v : Field Site R) (s : Site) : R := (v s).2.1
def z (v : Field Site R) (s : Site) : R := (v s).2.2

def ofComponents (a b c : Site → R) : FieldOf R Site := fun s ↦ (a s, b s, c s)

@[simp] theorem x_ofComponents (a b c : Site → R) : x (ofComponents a b c) = a := rfl
@[simp] theorem y_ofComponents (a b c : Site → R) : y (ofComponents a b c) = b := rfl
@[simp] theorem z_ofComponents (a b c : Site → R) : z (ofComponents a b c) = c := rfl

end Field

/-- Forward signed endpoint incidence. -/
def d [CommRing R] (s : Equiv.Perm Site) (f : Site → R) (v : Site) : R := f (s v) - f v

/-- Transposed incidence returns the incoming value minus the outgoing one. -/
def dT [CommRing R] (s : Equiv.Perm Site) : (Site → R) → Site → R := d s.symm

def grad [CommRing R] (w : Wraps Site) (f : Site → R) : FieldOf R Site :=
  Field.ofComponents (d w.x f) (d w.y f) (d w.z f)

def curl [CommRing R] (w : Wraps Site) (e : FieldOf R Site) : FieldOf R Site :=
  Field.ofComponents (d w.y (Field.z e) - d w.z (Field.y e)) (d w.z (Field.x e) - d w.x (Field.z e)) (d w.x (Field.y e) - d w.y (Field.x e))

def div [CommRing R] (w : Wraps Site) (b : FieldOf R Site) : Site → R := d w.x (Field.x b) + d w.y (Field.y b) + d w.z (Field.z b)

def curlT [CommRing R] (w : Wraps Site) (b : FieldOf R Site) : FieldOf R Site :=
  Field.ofComponents (dT w.z (Field.y b) - dT w.y (Field.z b)) (dT w.x (Field.z b) - dT w.z (Field.x b))
    (dT w.y (Field.x b) - dT w.x (Field.y b))

def gradT [CommRing R] (w : Wraps Site) (i : FieldOf R Site) : Site → R := dT w.x (Field.x i) + dT w.y (Field.y i) + dT w.z (Field.z i)

private theorem d_sub (s : Equiv.Perm Site) (f g : Site → ℤ) :
    d s (f - g) = d s f - d s g := by
  funext v
  simp only [d, Pi.sub_apply]
  abel

private theorem d_commute {s t : Equiv.Perm Site} (h : Commute s t) (f : Site → ℤ) :
    d s (d t f) = d t (d s f) := by
  have swap (v : Site) : s (t v) = t (s v) := DFunLike.congr_fun h.eq v
  funext v
  simp only [d, swap]
  abel

theorem curl_grad (w : Wraps Site) (f : Site → ℤ) : curl w (grad w f) = 0 := by
  simp only [curl, grad, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    d_commute w.xy, d_commute w.xz, d_commute w.yz, sub_self]
  rfl

theorem div_curl (w : Wraps Site) (e : Field Site) : div w (curl w e) = 0 := by
  simp only [div, curl, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    d_sub, d_commute w.xy, d_commute w.xz, d_commute w.yz]
  abel

private theorem dT_sub (s : Equiv.Perm Site) (f g : Site → ℤ) :
    dT s (f - g) = dT s f - dT s g := d_sub s.symm f g

private theorem dT_commute {s t : Equiv.Perm Site} (h : Commute s t) (f : Site → ℤ) :
    dT s (dT t f) = dT t (dT s f) := d_commute (show Commute s.symm t.symm from h.inv_inv) f

theorem gradT_curlT (w : Wraps Site) (b : Field Site) : gradT w (curlT w b) = 0 := by
  simp only [gradT, curlT, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    dT_sub, dT_commute w.xy, dT_commute w.xz, dT_commute w.yz]
  abel

/-- Multiply a scalar field by a spatially constant coefficient. -/
def scale [CommRing R] (k : R) (f : Site → R) (s : Site) : R := k * f s

def axisScale [CommRing R] (a : TripleOf R) (u : FieldOf R Site) : FieldOf R Site :=
  Field.ofComponents (scale a.1 (Field.x u)) (scale a.2.1 (Field.y u)) (scale a.2.2 (Field.z u))

/-- Areas normal to each Cartesian axis in a cell with side lengths `h`. -/
def faceArea [CommRing R] (h : TripleOf R) : TripleOf R := (h.2.1 * h.2.2, h.2.2 * h.1, h.1 * h.2.1)

/-- Multiplying `h_i / A_i` by the common cell volume gives `h_i²`. -/
def hodge [CommRing R] (h : TripleOf R) (b : FieldOf R Site) : FieldOf R Site :=
  axisScale (h.1 ^ 2, h.2.1 ^ 2, h.2.2 ^ 2) b

def current [CommRing R] (w : Wraps Site) (h : TripleOf R) (b : FieldOf R Site) : FieldOf R Site := curlT w (hodge h b)

theorem current_charge (w : Wraps Site) (h : Triple) (b : Field Site) :
    gradT w (current w h b) = 0 := gradT_curlT ..

/-- Twice the backward velocity average from two native faces to an edge. -/
def sumBackward [CommRing R] (s : Equiv.Perm Site) (f : Site → R) (v : Site) : R := f v + f (s.symm v)

/-- Twice the forward edge average used by the transposed motional stencil. -/
def sumForward [CommRing R] (s : Equiv.Perm Site) (f : Site → R) (v : Site) : R := f v + f (s v)

def motionComponent [CommRing R] (hi gj gk : R) (sj sk : Equiv.Perm Site) (uj uk : Site → R) : Site → R :=
  scale hi (scale gk (sumBackward sk uj) - scale gj (sumBackward sj uk))

/-- Twice the circulation `M u` induced by the uniform guide on the three positive edges. -/
def motion [CommRing R] (w : Wraps Site) (h guide : TripleOf R) (u : FieldOf R Site) : FieldOf R Site :=
  Field.ofComponents
    (motionComponent h.1 guide.2.1 guide.2.2 w.y w.z (Field.y u) (Field.z u))
    (motionComponent h.2.1 guide.2.2 guide.1 w.z w.x (Field.z u) (Field.x u))
    (motionComponent h.2.2 guide.1 guide.2.1 w.x w.y (Field.x u) (Field.y u))

def lorentzComponent [CommRing R] (hj hk gj gk : R) (sj sk : Equiv.Perm Site) (ij ik : Site → R) : Site → R :=
  scale (hj * gk) (sumForward sk ij) - scale (hk * gj) (sumForward sj ik)

/-- The signed dual-to-face load `-2 Mᵀ i` before division by mass. -/
def lorentz [CommRing R] (w : Wraps Site) (h guide : TripleOf R) (i : FieldOf R Site) : FieldOf R Site :=
  Field.ofComponents
    (lorentzComponent h.2.1 h.2.2 guide.2.1 guide.2.2 w.y w.z (Field.y i) (Field.z i))
    (lorentzComponent h.2.2 h.1 guide.2.2 guide.1 w.z w.x (Field.z i) (Field.x i))
    (lorentzComponent h.1 h.2.1 guide.1 guide.2.1 w.x w.y (Field.x i) (Field.y i))

def motionalRate [CommRing R] (w : Wraps Site) (h guide : TripleOf R) (u : FieldOf R Site) : FieldOf R Site :=
  curl w (motion w h guide u)

def resistiveRate [CommRing R] (w : Wraps Site) (h : TripleOf R) (i : FieldOf R Site) : FieldOf R Site :=
  -curl w (hodge h i)

def velocityDivergence [CommRing R] (w : Wraps Site) (h : TripleOf R) (u : FieldOf R Site) : Site → R :=
  div w (axisScale (faceArea h) u)

/-- The positive transpose `(D A)ᵀ p` for the signed mechanical pressure work. -/
def pressureForce [CommRing R] (w : Wraps Site) (h : TripleOf R) (p : Site → R) : FieldOf R Site :=
  axisScale (faceArea h) (Field.ofComponents (dT w.x p) (dT w.y p) (dT w.z p))

/-- One velocity component of the negative area-weighted normal operator. -/
def viscousComponent [CommRing R] (w : Wraps Site) (a : TripleOf R) (f : Site → R) : Site → R :=
  -(scale (a.1 ^ 2) (dT w.x (d w.x f)) + scale (a.2.1 ^ 2) (dT w.y (d w.y f)) +
    scale (a.2.2 ^ 2) (dT w.z (d w.z f)))

def viscousForce [CommRing R] (w : Wraps Site) (h : TripleOf R) (u : FieldOf R Site) : FieldOf R Site :=
  let a := faceArea h
  Field.ofComponents (viscousComponent w a (Field.x u)) (viscousComponent w a (Field.y u)) (viscousComponent w a (Field.z u))

/-- The native signed Euclidean pairing of orientation components at a single index. -/
def dot (a b : Triple) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- One site's forward-difference contribution to the positive viscous loss. -/
def viscousLossAt (w : Wraps Site) (h : Triple) (u : Field Site) (s : Site) : ℤ :=
  let a := faceArea h
  let dx := u (w.x s) - u s
  let dy := u (w.y s) - u s
  let dz := u (w.z s) - u s
  a.1 ^ 2 * dot dx dx + a.2.1 ^ 2 * dot dy dy + a.2.2 ^ 2 * dot dz dz

section Pairing

variable [Fintype Site]

def scalarPair (f g : Site → ℤ) : ℤ := ∑ v, f v * g v

def pair (u v : Field Site) : ℤ :=
  ∑ s, ((u s).1 * (v s).1 + (u s).2.1 * (v s).2.1 + (u s).2.2 * (v s).2.2)

theorem pair_components (u v : Field Site) :
    pair u v = scalarPair u.x v.x + scalarPair u.y v.y + scalarPair u.z v.z := by
  simp only [pair, scalarPair, Field.x, Field.y, Field.z, Finset.sum_add_distrib]

theorem pair_comm (u v : Field Site) : pair u v = pair v u := by
  simp only [pair, mul_comm]

private theorem scalarPair_sub_left (f g a : Site → ℤ) :
    scalarPair (f - g) a = scalarPair f a - scalarPair g a := by
  simp only [scalarPair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem scalarPair_sub_right (a f g : Site → ℤ) :
    scalarPair a (f - g) = scalarPair a f - scalarPair a g := by
  simp only [scalarPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem scalarPair_add_right (a f g : Site → ℤ) :
    scalarPair a (f + g) = scalarPair a f + scalarPair a g := by
  simp only [scalarPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem scalarPair_neg_right (a f : Site → ℤ) : scalarPair a (-f) = -scalarPair a f := by
  simp only [scalarPair, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private theorem scalarPair_scale_left (k : ℤ) (f g : Site → ℤ) :
    scalarPair (scale k f) g = k * scalarPair f g := by
  simp only [scalarPair, scale, Finset.mul_sum, mul_assoc]

private theorem scalarPair_scale_right (k : ℤ) (f g : Site → ℤ) :
    scalarPair f (scale k g) = k * scalarPair f g := by
  simp only [scalarPair, scale, Finset.mul_sum, mul_left_comm]

theorem pair_neg_right (a f : Field Site) : pair a (-f) = -pair a f := by
  simp only [pair, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add,
    Finset.sum_neg_distrib]

private theorem sum_shift (s : Equiv.Perm Site) (f g : Site → ℤ) :
    (∑ v, f v * g (s v)) = ∑ v, f (s.symm v) * g v := by
  simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp s (fun v ↦ f (s.symm v) * g v)

theorem d_adjoint (s : Equiv.Perm Site) (f g : Site → ℤ) :
    scalarPair f (d s g) = scalarPair (dT s f) g := by
  simp only [scalarPair, dT, d, mul_sub, sub_mul, Finset.sum_sub_distrib, sum_shift s f g]

private theorem dT_adjoint (s : Equiv.Perm Site) (f g : Site → ℤ) :
    scalarPair f (dT s g) = scalarPair (d s f) g := by
  simpa only [dT, Equiv.symm_symm] using d_adjoint s.symm f g

private theorem sumBackward_adjoint (s : Equiv.Perm Site) (f g : Site → ℤ) :
    scalarPair f (sumBackward s g) = scalarPair (sumForward s f) g := by
  simp only [scalarPair, sumBackward, sumForward, mul_add, add_mul, Finset.sum_add_distrib,
    sum_shift s.symm f g, Equiv.symm_symm]

theorem curl_adjoint (w : Wraps Site) (b e : Field Site) :
    pair b (curl w e) = pair (curlT w b) e := by
  simp only [pair_components, curl, curlT, Field.x_ofComponents, Field.y_ofComponents,
    Field.z_ofComponents, scalarPair_sub_left, scalarPair_sub_right, d_adjoint]
  ring

theorem motion_lorentz (w : Wraps Site) (h guide : Triple) (u i : Field Site) :
    pair i (motion w h guide u) + pair (lorentz w h guide i) u = 0 := by
  simp only [pair_components, motion, motionComponent, lorentz, lorentzComponent,
    Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents, scalarPair_sub_left,
    scalarPair_sub_right, scalarPair_scale_left, scalarPair_scale_right, sumBackward_adjoint]
  ring

/-- Motional magnetic work cancels the mechanical Lorentz work for every velocity and flux. -/
theorem motional_work (w : Wraps Site) (h guide : Triple) (u b : Field Site) :
    pair (hodge h b) (motionalRate w h guide u) + pair u (lorentz w h guide (current w h b)) = 0 := by
  rw [motionalRate, curl_adjoint, pair_comm u]
  exact motion_lorentz w h guide u (current w h b)

/-- The loss uses the very same oriented edge current as the resistive induction rate. -/
theorem resistive_work (w : Wraps Site) (h : Triple) (b : Field Site) :
    let i := current w h b
    pair (hodge h b) (resistiveRate w h i) + pair i (hodge h i) = 0 := by
  intro i
  rw [resistiveRate, pair_neg_right, curl_adjoint]
  exact neg_add_cancel _

theorem pressure_work (w : Wraps Site) (h : Triple) (u : Field Site) (p : Site → ℤ) :
    pair u (pressureForce w h p) = scalarPair p (velocityDivergence w h u) := by
  rw [pair_comm]
  simp only [pair_components, pressureForce, velocityDivergence, div, axisScale,
    Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents, scalarPair_add_right,
    d_adjoint, scalarPair_scale_left, scalarPair_scale_right]

/-- Area-squared sum of forward-difference squares for one velocity component. -/
def viscousComponentLoss (w : Wraps Site) (a : Triple) (f : Site → ℤ) : ℤ :=
  a.1 ^ 2 * scalarPair (d w.x f) (d w.x f) + a.2.1 ^ 2 * scalarPair (d w.y f) (d w.y f) +
    a.2.2 ^ 2 * scalarPair (d w.z f) (d w.z f)

def viscousLoss (w : Wraps Site) (h : Triple) (u : Field Site) : ℤ :=
  let a := faceArea h
  viscousComponentLoss w a u.x + viscousComponentLoss w a u.y + viscousComponentLoss w a u.z

theorem viscous_work (w : Wraps Site) (h : Triple) (u : Field Site) :
    pair u (viscousForce w h u) + viscousLoss w h u = 0 := by
  simp only [pair_components, viscousForce, viscousComponent, viscousLoss, viscousComponentLoss,
    Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents, scalarPair_neg_right,
    scalarPair_add_right, scalarPair_scale_right, dT_adjoint]
  ring

theorem sum_viscousLossAt (w : Wraps Site) (h : Triple) (u : Field Site) :
    (∑ s, viscousLossAt w h u s) = viscousLoss w h u := by
  simp only [viscousLossAt, viscousLoss, viscousComponentLoss, dot, d, Field.x, Field.y,
    Field.z, scalarPair, Prod.fst_sub, Prod.snd_sub, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Each unit factor multiplies both measurements of its own work. This permits different
physical units for exchange, Joule dissipation, pressure, and viscosity. -/
theorem weighted_work (w : Wraps Site) (h guide : Triple) (u b : Field Site) (p : Site → ℤ)
    (exchange resistance pressure viscosity : ℚ) :
    let i := current w h b
    exchange * (pair (hodge h b) (motionalRate w h guide u) : ℚ) +
      resistance * (pair (hodge h b) (resistiveRate w h i) : ℚ) +
      exchange * (pair u (lorentz w h guide i) : ℚ) +
      pressure * (pair u (pressureForce w h p) : ℚ) +
      viscosity * (pair u (viscousForce w h u) : ℚ) =
      pressure * (scalarPair p (velocityDivergence w h u) : ℚ) -
        resistance * (pair i (hodge h i) : ℚ) - viscosity * (viscousLoss w h u : ℚ) := by
  dsimp only
  rw [eq_neg_of_add_eq_zero_left (motional_work w h guide u b),
    eq_neg_of_add_eq_zero_left (resistive_work w h b), pressure_work,
    eq_neg_of_add_eq_zero_left (viscous_work w h u)]
  push_cast
  ring

private theorem squares_nonneg (f : Site → ℤ) : 0 ≤ scalarPair f f :=
  Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (f v)

private theorem weighted_squares_nonneg (a : Triple) (f g k : Site → ℤ) :
    0 ≤ a.1 ^ 2 * scalarPair f f + a.2.1 ^ 2 * scalarPair g g + a.2.2 ^ 2 * scalarPair k k :=
  add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (squares_nonneg _))
    (mul_nonneg (sq_nonneg _) (squares_nonneg _))) (mul_nonneg (sq_nonneg _) (squares_nonneg _))

theorem joule_nonneg (h : Triple) (i : Field Site) : 0 ≤ pair i (hodge h i) := by
  simp only [pair_components, hodge, axisScale, Field.x_ofComponents, Field.y_ofComponents,
    Field.z_ofComponents, scalarPair_scale_right]
  exact weighted_squares_nonneg h i.x i.y i.z

theorem viscousLoss_nonneg (w : Wraps Site) (h : Triple) (u : Field Site) :
    0 ≤ viscousLoss w h u := by
  have nonneg (f : Site → ℤ) : 0 ≤ viscousComponentLoss w (faceArea h) f :=
    weighted_squares_nonneg (faceArea h) (d w.x f) (d w.y f) (d w.z f)
  exact add_nonneg (add_nonneg (nonneg u.x) (nonneg u.y)) (nonneg u.z)

end Pairing

/-- The sum of positively oriented magnetic faces across an x-normal Cartesian cut. -/
def periodX {nx ny nz : ℕ} (u : Field (Fin nx × Fin ny × Fin nz)) (x : Fin nx) : ℤ :=
  ∑ yz : Fin ny × Fin nz, u.x (x, yz)

def periodY {nx ny nz : ℕ} (u : Field (Fin nx × Fin ny × Fin nz)) (y : Fin ny) : ℤ :=
  ∑ xz : Fin nx × Fin nz, u.y (xz.1, y, xz.2)

def periodZ {nx ny nz : ℕ} (u : Field (Fin nx × Fin ny × Fin nz)) (z : Fin nz) : ℤ :=
  ∑ xy : Fin nx × Fin ny, u.z (xy.1, xy.2, z)

private theorem sum_d [Fintype Site] (s : Equiv.Perm Site) (f : Site → ℤ) : (∑ v, d s f v) = 0 := by
  simp only [d, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]

private theorem cut_boundary [Fintype Site] (sj sk : Equiv.Perm Site) (f g : Site → ℤ) :
    (∑ v, (d sj f v - d sk g v)) = 0 := by
  simp only [Finset.sum_sub_distrib, sum_d, sub_self]

theorem periodX_curl {nx ny nz : ℕ} (e : Field (Fin nx × Fin ny × Fin nz)) (x : Fin nx) :
    periodX (curl (cartesian nx ny nz) e) x = 0 :=
  cut_boundary ((finRotate ny).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (finRotate nz))
    (fun yz ↦ e.z (x, yz)) (fun yz ↦ e.y (x, yz))

theorem periodY_curl {nx ny nz : ℕ} (e : Field (Fin nx × Fin ny × Fin nz)) (y : Fin ny) :
    periodY (curl (cartesian nx ny nz) e) y = 0 :=
  cut_boundary ((Equiv.refl _).prodCongr (finRotate nz)) ((finRotate nx).prodCongr (Equiv.refl _))
    (fun xz ↦ e.x (xz.1, y, xz.2)) (fun xz ↦ e.z (xz.1, y, xz.2))

theorem periodZ_curl {nx ny nz : ℕ} (e : Field (Fin nx × Fin ny × Fin nz)) (z : Fin nz) :
    periodZ (curl (cartesian nx ny nz) e) z = 0 :=
  cut_boundary ((finRotate nx).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (finRotate ny))
    (fun xy ↦ e.y (xy.1, xy.2, z)) (fun xy ↦ e.x (xy.1, xy.2, z))

/-- Adding a circulation preserves the initial divergence at every cell. -/
theorem div_add_curl (w : Wraps Site) (b e : Field Site) : div w (b + curl w e) = div w b := by
  have distribute (v k : Field Site) : div w (v + k) = div w v + div w k := by
    funext s
    simp only [div, d, Field.x, Field.y, Field.z, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    abel
  rw [distribute, div_curl, add_zero]

theorem periods_add_curl {nx ny nz : ℕ} (b e : Field (Fin nx × Fin ny × Fin nz)) :
    let v := curl (cartesian nx ny nz) e
    (∀ x, periodX (b + v) x = periodX b x) ∧ (∀ y, periodY (b + v) y = periodY b y) ∧
      (∀ z, periodZ (b + v) z = periodZ b z) := by
  have addX (f g : Field (Fin nx × Fin ny × Fin nz)) (x : Fin nx) :
      periodX (f + g) x = periodX f x + periodX g x := by
    simp only [periodX, Field.x, Pi.add_apply, Prod.fst_add, Finset.sum_add_distrib]
  have addY (f g : Field (Fin nx × Fin ny × Fin nz)) (y : Fin ny) :
      periodY (f + g) y = periodY f y + periodY g y := by
    simp only [periodY, Field.y, Pi.add_apply, Prod.snd_add, Prod.fst_add, Finset.sum_add_distrib]
  have addZ (f g : Field (Fin nx × Fin ny × Fin nz)) (z : Fin nz) :
      periodZ (f + g) z = periodZ f z + periodZ g z := by
    simp only [periodZ, Field.z, Pi.add_apply, Prod.snd_add, Finset.sum_add_distrib]
  exact ⟨fun x ↦ by rw [addX, periodX_curl, add_zero], fun y ↦ by rw [addY, periodY_curl, add_zero],
    fun z ↦ by rw [addZ, periodZ_curl, add_zero]⟩

/-- Both signed numerator rates can be combined after clearing their physical unit denominators. -/
theorem rates_as_curl (w : Wraps Site) (h guide : Triple) (u i : Field Site) (a b : ℤ) :
    axisScale (a, a, a) (motionalRate w h guide u) + axisScale (b, b, b) (resistiveRate w h i) =
      curl w (axisScale (a, a, a) (motion w h guide u) - axisScale (b, b, b) (hodge h i)) := by
  let m := motion w h guide u
  let r := hodge h i
  change axisScale (a, a, a) (curl w m) + axisScale (b, b, b) (-curl w r) =
    curl w (axisScale (a, a, a) m - axisScale (b, b, b) r)
  funext s
  ext <;> simp only [curl, axisScale, scale, Field.ofComponents, Field.x, Field.y, Field.z, d,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_neg, Prod.snd_neg] <;> ring

theorem curl_neg (w : Wraps Site) (e : Field Site) : curl w (-e) = -curl w e := by
  funext s
  ext <;> simp only [curl, Field.ofComponents, Field.x, Field.y, Field.z, d, Pi.sub_apply,
    Pi.neg_apply, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem div_update (w : Wraps Site) (h guide : Triple) (flux u i : Field Site) (a b : ℤ) :
    div w (flux + (axisScale (a, a, a) (motionalRate w h guide u) +
      axisScale (b, b, b) (resistiveRate w h i))) = div w flux := by
  rw [rates_as_curl, div_add_curl]

theorem periods_update {nx ny nz : ℕ} (h guide : Triple) (flux u i : Field (Fin nx × Fin ny × Fin nz))
    (a b : ℤ) :
    let w := cartesian nx ny nz
    let change := axisScale (a, a, a) (motionalRate w h guide u) + axisScale (b, b, b) (resistiveRate w h i)
    (∀ x, periodX (flux + change) x = periodX flux x) ∧
    (∀ y, periodY (flux + change) y = periodY flux y) ∧
    (∀ z, periodZ (flux + change) z = periodZ flux z) := by
  dsimp only
  rw [rates_as_curl]
  exact periods_add_curl ..

end Mhd.NativeCt
