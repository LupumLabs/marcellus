import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Hall rates on a periodic collocated grid

The edge/face identity records the metric adjoints needed for Hall cancellation.
The periodic model uses unit masses and spacing. It derives the adjoints of its
centered curl and its three-point gather from finite-sum reindexing.
-/

namespace Mhd.HallAdjoint

noncomputable section

abbrev Triple := ℝ × ℝ × ℝ

def dot (u v : Triple) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def hallCross (k : ℝ) (u v : Triple) : Triple :=
  (k * (u.2.1 * v.2.2 - u.2.2 * v.2.1), k * (u.2.2 * v.1 - u.1 * v.2.2),
   k * (u.1 * v.2.1 - u.2.1 * v.1))

@[simp] theorem dot_hall_left (k : ℝ) (u v : Triple) : dot u (hallCross k u v) = 0 := by
  dsimp [dot, hallCross]
  ring

@[simp] theorem dot_hall_right (k : ℝ) (u v : Triple) : dot v (hallCross k u v) = 0 := by
  dsimp [dot, hallCross]
  ring

section Metric

variable {E F Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype Q]

/-- `D` maps edges to faces, `J` is its metric adjoint, and `P` pairs face flux
with edge potential. The scatter uses the gather's weighted adjoint. -/
theorem metricEnergyHelicity (D : E →ₗ[ℝ] F) (J P : F →ₗ[ℝ] E)
    (G : E →ₗ[ℝ] (Q → Triple)) (S : (Q → Triple) →ₗ[ℝ] E) (w k : Q → ℝ)
    (hJ : ∀ (f : F) (e : E), inner ℝ f (D e) = inner ℝ (J f) e)
    (hP : ∀ a e : E, inner ℝ a (P (D e)) = inner ℝ (P (D a)) e)
    (hG : ∀ (e : E) (v : Q → Triple), inner ℝ e (S v) = ∑ q, w q * dot (G e q) (v q))
    (a : E) :
    let b := D a
    let h := fun q ↦ hallCross (k q) (G (J b) q) (G (P b) q)
    let e := S h
    inner ℝ b (-D e) = 0 ∧ inner ℝ (-e) (P b) + inner ℝ a (P (-D e)) = 0 := by
  intro b h e
  have current : inner ℝ (J b) e = 0 := by
    change inner ℝ (J b) (S h) = 0
    rw [hG]
    simp [h]
  have flux : inner ℝ (P b) e = 0 := by
    change inner ℝ (P b) (S h) = 0
    rw [hG]
    simp [h]
  constructor
  · rw [inner_neg_right, hJ, current, neg_zero]
  · rw [inner_neg_left, real_inner_comm (P b) e, flux, map_neg, inner_neg_right, hP]
    change -0 + -inner ℝ (P b) e = 0
    simp [flux]

theorem metricGaugeInvariant (D : E →ₗ[ℝ] F) (P : F →ₗ[ℝ] E)
    (hP : ∀ a e : E, inner ℝ a (P (D e)) = inner ℝ (P (D a)) e)
    (a z : E) (hz : D z = 0) :
    inner ℝ (a + z) (P (D a)) = inner ℝ a (P (D a)) := by
  rw [inner_add_left, hP z a, hz, map_zero]
  simp

end Metric

namespace Periodic

variable {Site : Type*}

/-- The three forward wraps and their commutation on the periodic lattice. -/
structure Wraps (Site : Type*) where
  x : Equiv.Perm Site
  y : Equiv.Perm Site
  z : Equiv.Perm Site
  xy : Commute x y
  xz : Commute x z
  yz : Commute y z

/-- One modular increment in each coordinate of the rectangular grid. -/
def cartesian (nx ny nz : ℕ) : Wraps (Fin nx × Fin ny × Fin nz) where
  x := (finRotate nx).prodCongr (Equiv.refl _)
  y := (Equiv.refl _).prodCongr ((finRotate ny).prodCongr (Equiv.refl _))
  z := (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (finRotate nz))
  xy := Equiv.ext fun _ ↦ rfl
  xz := Equiv.ext fun _ ↦ rfl
  yz := Equiv.ext fun _ ↦ rfl

abbrev Field (Site : Type*) := Site → Triple

namespace Field

def x (u : Field Site) (q : Site) : ℝ := (u q).1
def y (u : Field Site) (q : Site) : ℝ := (u q).2.1
def z (u : Field Site) (q : Site) : ℝ := (u q).2.2

def ofComponents (a b c : Site → ℝ) : Field Site := fun q ↦ (a q, b q, c q)

@[simp] theorem x_ofComponents (a b c : Site → ℝ) : (ofComponents a b c).x = a := rfl
@[simp] theorem y_ofComponents (a b c : Site → ℝ) : (ofComponents a b c).y = b := rfl
@[simp] theorem z_ofComponents (a b c : Site → ℝ) : (ofComponents a b c).z = c := rfl

end Field

def difference (s : Equiv.Perm Site) (f : Site → ℝ) (q : Site) : ℝ :=
  (f (s q) - f (s.symm q)) / 2

def average (s : Equiv.Perm Site) (f : Site → ℝ) (q : Site) : ℝ :=
  (f (s.symm q) + 2 * f q + f (s q)) / 4

def curl (w : Wraps Site) (u : Field Site) : Field Site :=
  Field.ofComponents (difference w.y u.z - difference w.z u.y)
    (difference w.z u.x - difference w.x u.z) (difference w.x u.y - difference w.y u.x)

/-- Componentwise x gather with weights (1, 2, 1)/4. -/
def gather (w : Wraps Site) (u : Field Site) : Field Site :=
  Field.ofComponents (average w.x u.x) (average w.x u.y) (average w.x u.z)

theorem curl_add (w : Wraps Site) (u v : Field Site) :
    curl w (u + v) = curl w u + curl w v := by
  ext q <;> simp [curl, Field.ofComponents, Field.x, Field.y, Field.z, difference] <;> ring

theorem curl_neg (w : Wraps Site) (u : Field Site) : curl w (-u) = -curl w u := by
  ext q <;> simp [curl, Field.ofComponents, Field.x, Field.y, Field.z, difference] <;> ring

theorem curl_constant (w : Wraps Site) (guide : Triple) :
    curl w (fun _ ↦ guide) = 0 := by
  ext q <;> simp [curl, Field.ofComponents, Field.x, Field.y, Field.z, difference]

def gradient (w : Wraps Site) (f : Site → ℝ) : Field Site :=
  Field.ofComponents (difference w.x f) (difference w.y f) (difference w.z f)

def divergence (w : Wraps Site) (u : Field Site) : Site → ℝ :=
  difference w.x u.x + difference w.y u.y + difference w.z u.z

private theorem difference_sub (s : Equiv.Perm Site) (f g : Site → ℝ) :
    difference s (f - g) = difference s f - difference s g := by
  funext q
  simp only [difference, Pi.sub_apply]
  ring

private theorem difference_commute {s t : Equiv.Perm Site} (h : Commute s t) (f : Site → ℝ) :
    difference s (difference t f) = difference t (difference s f) := by
  have swap {r v : Equiv.Perm Site} (c : Commute r v) (q : Site) : r (v q) = v (r q) :=
    DFunLike.congr_fun c.eq q
  have backwardForward : Commute s.symm t := h.inv_left
  have forwardBackward : Commute s t.symm := h.inv_right
  have backwardBackward : Commute s.symm t.symm := h.inv_inv
  funext q
  simp only [difference]
  rw [swap h q, swap backwardForward q, swap forwardBackward q, swap backwardBackward q]
  ring

theorem divergence_curl (w : Wraps Site) (u : Field Site) :
    divergence w (curl w u) = 0 := by
  simp only [divergence, curl, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    difference_sub, difference_commute w.xy, difference_commute w.xz, difference_commute w.yz]
  abel

theorem curl_gradient (w : Wraps Site) (f : Site → ℝ) : curl w (gradient w f) = 0 := by
  simp only [curl, gradient, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    difference_commute w.xy, difference_commute w.xz, difference_commute w.yz, sub_self]
  rfl

/-- Magnetic field with a prescribed constant guide. -/
def magneticField (w : Wraps Site) (a : Field Site) (guide : Triple) : Field Site :=
  curl w a + fun _ ↦ guide

theorem current_with_guide (w : Wraps Site) (a : Field Site) (guide : Triple) :
    curl w (magneticField w a guide) = curl w (curl w a) := by
  rw [magneticField, curl_add, curl_constant, add_zero]

theorem divergence_magneticField (w : Wraps Site) (a : Field Site) (guide : Triple) :
    divergence w (magneticField w a guide) = 0 := by
  have cancel (b : Field Site) :
      divergence w (b + fun _ ↦ guide) = divergence w b := by
    funext q
    simp [divergence, Field.x, Field.y, Field.z, difference]
  rw [magneticField, cancel, divergence_curl]

/-- Current is the centered curl. The same stencil gathers current and flux
and scatters the pointwise Hall electric field. -/
def electricField (w : Wraps Site) (k : Site → ℝ) (b : Field Site) : Field Site :=
  gather w (fun q ↦ hallCross (k q) (gather w (curl w b) q) (gather w b q))

def potentialRate (w : Wraps Site) (k : Site → ℝ) (b : Field Site) : Field Site :=
  -electricField w k b

def magneticRate (w : Wraps Site) (k : Site → ℝ) (b : Field Site) : Field Site :=
  -curl w (electricField w k b)

theorem curl_potentialRate (w : Wraps Site) (k : Site → ℝ) (b : Field Site) :
    curl w (potentialRate w k b) = magneticRate w k b := curl_neg ..

theorem divergence_magneticRate (w : Wraps Site) (k : Site → ℝ) (b : Field Site) :
    divergence w (magneticRate w k b) = 0 := by
  rw [← curl_potentialRate, divergence_curl]

variable [Fintype Site]

def pair (u v : Field Site) : ℝ := ∑ q, dot (u q) (v q)

private def scalarPair (f g : Site → ℝ) : ℝ := ∑ q, f q * g q

private theorem pair_components (u v : Field Site) :
    pair u v = scalarPair u.x v.x + scalarPair u.y v.y + scalarPair u.z v.z := by
  simp only [pair, dot, scalarPair, Field.x, Field.y, Field.z, Finset.sum_add_distrib]

private theorem sum_shift (s : Equiv.Perm Site) (f g : Site → ℝ) :
    (∑ q, f q * g (s q)) = ∑ q, f (s.symm q) * g q := by
  simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp s (fun q ↦ f (s.symm q) * g q)

private theorem difference_skew (s : Equiv.Perm Site) (f g : Site → ℝ) :
    scalarPair f (difference s g) = -scalarPair (difference s f) g := by
  simp only [scalarPair, difference, mul_div_assoc', mul_sub, div_mul_eq_mul_div,
    sub_mul, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [sum_shift s, sum_shift s.symm]
  simp only [Equiv.symm_symm]
  ring

private theorem average_adjoint (s : Equiv.Perm Site) (f g : Site → ℝ) :
    scalarPair f (average s g) = scalarPair (average s f) g := by
  simp only [scalarPair, average, two_mul, mul_div_assoc', mul_add, div_mul_eq_mul_div,
    add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [sum_shift s, sum_shift s.symm]
  simp only [Equiv.symm_symm]
  ring

private theorem scalarPair_sub_left (f g h : Site → ℝ) :
    scalarPair (f - g) h = scalarPair f h - scalarPair g h := by
  simp only [scalarPair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem scalarPair_sub_right (f g h : Site → ℝ) :
    scalarPair f (g - h) = scalarPair f g - scalarPair f h := by
  simp only [scalarPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem curl_adjoint (w : Wraps Site) (u v : Field Site) :
    pair u (curl w v) = pair (curl w u) v := by
  simp only [pair_components, curl, Field.x_ofComponents, Field.y_ofComponents,
    Field.z_ofComponents, scalarPair_sub_left, scalarPair_sub_right, difference_skew]
  ring

theorem gather_adjoint (w : Wraps Site) (u v : Field Site) :
    pair u (gather w v) = pair (gather w u) v := by
  simp only [pair_components, gather, Field.x_ofComponents, Field.y_ofComponents,
    Field.z_ofComponents, average_adjoint]

private theorem pair_comm (u v : Field Site) : pair u v = pair v u := by
  unfold pair
  apply Finset.sum_congr rfl
  intro q _
  simp only [dot, mul_comm]

private theorem pair_neg_left (u v : Field Site) : pair (-u) v = -pair u v := by
  simp only [pair, dot, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, neg_mul,
    ← neg_add, Finset.sum_neg_distrib]

private theorem pair_neg_right (u v : Field Site) : pair u (-v) = -pair u v := by
  rw [pair_comm, pair_neg_left, pair_comm v u]

private theorem pair_add_left (u v h : Field Site) :
    pair (u + v) h = pair u h + pair v h := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [dot, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

private theorem pair_add_right (u v h : Field Site) :
    pair u (v + h) = pair u v + pair u h := by
  rw [pair_comm, pair_add_left, pair_comm v u, pair_comm h u]

theorem electricField_orthogonal (w : Wraps Site) (k : Site → ℝ) (b : Field Site) :
    pair (curl w b) (electricField w k b) = 0 ∧ pair b (electricField w k b) = 0 := by
  unfold electricField
  constructor <;> rw [gather_adjoint] <;> simp [pair]

/-- The semidiscrete rate of half the squared magnetic norm vanishes for every flux. -/
theorem energy_rate (w : Wraps Site) (k : Site → ℝ) (b : Field Site) :
    pair b (magneticRate w k b) = 0 := by
  rw [magneticRate, pair_neg_right, curl_adjoint, (electricField_orthogonal w k b).1, neg_zero]

theorem guide_energy_rate (w : Wraps Site) (k : Site → ℝ) (a : Field Site) (guide : Triple) :
    let b := magneticField w a guide
    pair b (magneticRate w k b) = 0 := energy_rate ..

/-- Ordinary periodic helicity is paired with flux in the image of curl. -/
theorem helicity_rate (w : Wraps Site) (k : Site → ℝ) (a : Field Site) :
    let b := curl w a
    pair (potentialRate w k b) b + pair a (magneticRate w k b) = 0 := by
  intro b
  rw [potentialRate, magneticRate, pair_neg_left, pair_neg_right,
    curl_adjoint w a (electricField w k b), pair_comm (electricField w k b) b]
  change -pair b (electricField w k b) + -pair b (electricField w k b) = 0
  simp [(electricField_orthogonal w k b).2]

theorem helicity_gauge (w : Wraps Site) (a z : Field Site) (hz : curl w z = 0) :
    pair (a + z) (curl w (a + z)) = pair a (curl w a) := by
  rw [curl_add, hz, add_zero, pair_add_left, curl_adjoint w z a, hz]
  simp [pair, dot]

theorem helicity_rate_gauge (w : Wraps Site) (k : Site → ℝ) (a z : Field Site)
    (hz : curl w z = 0) :
    let b := curl w a
    pair (potentialRate w k b) b + pair (a + z) (magneticRate w k b) = 0 := by
  simpa only [curl_add, hz, add_zero] using helicity_rate w k (a + z)

/-- A constant shift of periodic potential detects the mean flux of the guide. -/
theorem guide_helicity_shift (w : Wraps Site) (a : Field Site) (guide shift : Triple) :
    let b := magneticField w a guide
    pair (a + fun _ ↦ shift) b = pair a b + (Fintype.card Site : ℝ) * dot shift guide := by
  intro b
  rw [pair_add_left]
  congr 1
  change pair (fun _ ↦ shift) (curl w a + fun _ ↦ guide) = _
  rw [pair_add_right, curl_adjoint, curl_constant]
  simp [pair, dot, mul_add]

end Periodic

end

end Mhd.HallAdjoint
