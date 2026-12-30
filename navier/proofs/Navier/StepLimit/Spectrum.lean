import Navier.StepLimit.Forms
import Navier.StepLimit.Stability
import Navier.StaggeredCapture.Driving

/-! Frozen diagonal blocks. Pressure is eliminated only on closed,
solenoidal modes. The affine wall, force and target terms cancel. -/

namespace Navier.StepLimit

open Finset Navier.StaggeredCapture Navier.RK3Capture

set_option autoImplicit false
noncomputable section

variable {A C D : Type} [Fintype A] [Fintype C] [Fintype D]

/-- Real and imaginary parts of the eigen-equation for eigenvalue `-a + i b`. -/
def modeEq (a b x y f g : ℝ) : Prop := f = -a * x - b * y ∧ g = b * x - a * y

private theorem test (a b : ℝ) (x y f g : C → ℝ)
    (h : ∀ i, modeEq a b (x i) (y i) (f i) (g i)) :
    -(pairing x f + pairing y g) = a * mass x y ∧
      pairing x g - pairing y f = b * mass x y := by
  simp only [pairing, mass, ← sum_add_distrib, ← sum_neg_distrib, ← sum_sub_distrib, mul_sum]
  constructor <;> apply sum_congr rfl <;> intro i _ <;> rw [(h i).1, (h i).2] <;> ring

def InBox (V A a b : ℝ) : Prop := 0 ≤ a ∧ a ≤ V ∧ |b| ≤ A

private theorem box_of_sector {V A M a b : ℝ} (h : Sector V A M (a * M) (b * M))
    (nonzero : 0 < M) : InBox V A a b := by
  have im := h.wave
  rw [abs_mul, abs_of_pos nonzero] at im
  exact ⟨nonneg_of_mul_nonneg_left h.passive nonzero,
    (mul_le_mul_iff_left₀ nonzero).mp h.decay, (mul_le_mul_iff_left₀ nonzero).mp im⟩

private theorem gather (V W : ℝ) (M X Y : A → ℝ) (h : ∀ j, Sector V W (M j) (X j) (Y j)) :
    Sector V W (∑ j, M j) (∑ j, X j) (∑ j, Y j) := by
  constructor
  · exact sum_nonneg fun j _ => (h j).passive
  · rw [mul_sum]
    exact sum_le_sum fun j _ => (h j).decay
  · rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (h j).wave)

variable {m : Mesh A C} (w : Walls m) (u : A → C → ℝ)
  (speed : A → ℝ) (sol : m.Solenoidal u) (hu : ∀ b i, |u b i| ≤ speed b)

include sol hu in
/-- Both prescribed wall fluxes disappear in the linear part, even at zero
diffusivity. Held values still contribute the half-spacing damping. -/
theorem scalar_box (sides : A → Side × Side) (k : ℝ) (hk : 0 ≤ k)
    (x y : C → ℝ) (a b : ℝ) (nonzero : 0 < mass x y)
    (eq : ∀ i, modeEq a b (x i) (y i)
      (w.scalarRate sides k u x i - w.scalarRate sides k u 0 i)
      (w.scalarRate sides k u y i - w.scalarRate sides k u 0 i)) :
    InBox (viscous m k) (advective m speed) a b := by
  let L := frozen m (w.scalarLinks sides) k id u 0
  have linear (z : C → ℝ) (i : C) :
      w.scalarRate sides k u z i - w.scalarRate sides k u 0 i = L z i := by
    have zero : m.transport id u 0 i = 0 := by simp [Mesh.transport, Mesh.incoming, flux]
    simp only [Walls.scalarRate, zero, L, frozen, Pi.zero_apply, zero_mul]
    ring
  simp only [linear] at eq
  obtain ⟨re, im⟩ := test a b x y (L x) (L y) eq
  have bound := component_bounds m (w.scalarLinks sides) k id (fun _ _ => rfl)
    u sol speed hu hk 0 0 (by simp) x y
  dsimp only at bound
  rw [add_zero, re, im] at bound
  exact box_of_sector bound nonzero

variable [DecidableEq A] (ends : Ends A) (nu : ℝ) (drags : Drags D A C)

def projected (z : A → C → ℝ) (p : C → ℝ) (j : A) : C → ℝ :=
  let links := w.velocityLinks ends j
  w.moving j fun i =>
    m.transport (m.prev j) u (z j) i +
    (m.diffusion links nu (z j) i - m.diffusion links nu 0 i) +
    (drags.force z j i - drags.force 0 j i) - m.gradient p j i

private def component (z : A → C → ℝ) (j : A) : C → ℝ :=
  frozen m (w.velocityLinks ends j) nu (m.prev j) u (fun i => ∑ d, drags.rate d j i) (z j)

private theorem orthogonal (v z : A → C → ℝ) (p : C → ℝ)
    (closed : w.Closed v) (div : m.Solenoidal v) :
    work v (projected w u ends nu drags z p) = work v (component w u ends nu drags z) := by
  have linear (j : A) : projected w u ends nu drags z p j =
      w.moving j fun i => component w u ends nu drags z j i - m.gradient p j i := by
    dsimp only [projected]
    apply congrArg (w.moving j)
    funext i
    simp only [component, frozen, Drags.force_split, Pi.zero_apply]
    ring
  have split (j : A) : pairing (v j)
      (fun i => component w u ends nu drags z j i - m.gradient p j i) =
      pairing (v j) (component w u ends nu drags z j) - pairing (v j) (m.gradient p j) := by
    simp only [pairing, mul_sub, sum_sub_distrib]
  simp only [work, linear, w.moving_work v closed, split, sum_sub_distrib, m.gradient_adjoint]
  simp [pairing, show ∀ i, m.divergence v i = 0 from div]

include sol hu in
/-- `K` bounds the sum at each face. Drag targets do not enter the
eigenvalues. No disjointness of supports or assumption about the pressure
solver is required beyond the projected eigen-equation. -/
theorem velocity_box (hnu : 0 ≤ nu)
    (K : ℝ) (hd : ∀ j i, ∑ d, drags.rate d j i ≤ K)
    (x y : A → C → ℝ) (p q : C → ℝ) (a b : ℝ)
    (xc : w.Closed x) (yc : w.Closed y) (xs : m.Solenoidal x) (ys : m.Solenoidal y)
    (nonzero : 0 < ∑ j, mass (x j) (y j))
    (eq : ∀ j i, modeEq a b (x j i) (y j i)
      (projected w u ends nu drags x p j i) (projected w u ends nu drags y q j i)) :
    InBox (viscous m nu + K) (advective m speed) a b := by
  let L := component w u ends nu drags
  let f := projected w u ends nu drags x p
  let g := projected w u ends nu drags y q
  have forms (j : A) := test a b (x j) (y j) (f j) (g j) (eq j)
  have re : -(work x f + work y g) = a * ∑ j, mass (x j) (y j) := by
    rw [work, work, ← sum_add_distrib, ← sum_neg_distrib, mul_sum]
    exact sum_congr rfl fun j _ => (forms j).1
  have im : work x g - work y f = b * ∑ j, mass (x j) (y j) := by
    rw [work, work, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ => (forms j).2
  simp only [f, g, orthogonal w u ends nu drags x _ _ xc xs,
    orthogonal w u ends nu drags y _ _ yc ys] at re im
  have bounds (j : A) : Sector (viscous m nu + K) (advective m speed) (mass (x j) (y j))
      (-(pairing (x j) (L x j) + pairing (y j) (L y j)))
      (pairing (x j) (L y j) - pairing (y j) (L x j)) :=
    component_bounds m _ nu (m.prev j) (m.commute j) u sol speed hu hnu _ K
      (fun i => ⟨sum_nonneg fun d _ => drags.nonneg d j i, hd j i⟩) _ _
  have bound := gather _ _ _ _ _ bounds
  rw [sum_neg_distrib, sum_add_distrib, sum_sub_distrib] at bound
  apply box_of_sector _ nonzero
  rw [← re, ← im]
  exact bound

omit [Fintype C] [DecidableEq A] in
/-- Both frozen blocks fit the same box used in the admission theorem.
The growth allowance can enlarge its imaginary extent. -/
theorem within_limit (r : Rates) (k K a b : ℝ)
    (v : max (viscous m nu + K) (viscous m k) ≤ r.damping)
    (u0 : advective m speed ≤ r.advection)
    (mode : InBox (viscous m nu + K) (advective m speed) a b ∨
            InBox (viscous m k) (advective m speed) a b) :
    InBox r.damping r.wave a b := by
  rcases mode with ⟨lo, hi, im⟩ | ⟨lo, hi, im⟩
  · exact ⟨lo, hi.trans ((le_max_left _ _).trans v), im.trans (u0.trans r.waves)⟩
  · exact ⟨lo, hi.trans ((le_max_right _ _).trans v), im.trans (u0.trans r.waves)⟩
end
/-- info: 'Navier.StepLimit.scalar_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalar_box

/-- info: 'Navier.StepLimit.velocity_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms velocity_box

/-- info: 'Navier.StepLimit.within_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms within_limit

end Navier.StepLimit
