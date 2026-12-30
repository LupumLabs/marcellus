import Navier.StaggeredCapture.Row
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Centred transport on a finite rectangular grid. Each cell owns the lower
face on every axis. At a wall the cyclic seam represents the two fixed faces
together: zero normal velocity, and zero through-flux for tangential rows. -/

namespace Navier.StaggeredCapture

open Finset

set_option autoImplicit false
noncomputable section

/-- Indexed by axis and cell. Translation commutes on a Cartesian product,
including across a seam. `g` is inverse spacing. -/
structure Mesh (A C : Type) where
  next : A → Equiv.Perm C
  commute : ∀ a b i, (next a).symm (next b i) = next b ((next a).symm i)
  g : A → ℝ

variable {A C : Type} [Fintype A] [Fintype C]

def pairing (x y : C → ℝ) : ℝ := ∑ i, x i * y i

/-- Discrete summation by parts with an arbitrary directed face flux. -/
theorem summation_by_parts (s : Equiv.Perm C) (test f : C → ℝ) :
    ∑ i, test i * (f i - f (s i)) =
    ∑ i, (test i - test (s.symm i)) * f i := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  exact Fintype.sum_equiv s _ _ (by intro i; simp)

namespace Mesh

variable (m : Mesh A C)

def prev (a : A) : C → C := (m.next a).symm

def divergence (u : A → C → ℝ) (i : C) : ℝ :=
  ∑ b, difference (m.g b) (u b i) (u b (m.next b i))

def gradient (p : C → ℝ) (b : A) (i : C) : ℝ :=
  difference (m.g b) (p (m.prev b i)) (p i)

/-- On a fixed wall face the force slot is skipped by Rust. Its test velocity
is zero, so the unrestricted difference contributes zero work there too. -/
theorem gradient_adjoint (u : A → C → ℝ) (p : C → ℝ) :
    ∑ b, pairing (u b) (m.gradient p b) = -pairing p (m.divergence u) := by
  unfold pairing gradient divergence difference
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun (i : C) (b : A) =>
    p i * (m.g b * (u b (m.next b i) - u b i))), ← sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  calc
    _ = ∑ i, (p i - p ((m.next b).symm i)) * (m.g b * u b i) := by
      unfold prev
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [← summation_by_parts (m.next b) p (fun i => m.g b * u b i), ← sum_neg_distrib]
      apply sum_congr rfl
      intros
      ring

/-- `offset = id` pairs a scalar face carrier with itself. `prev a` takes
the two carriers straddling the face of component `a`. -/
def incoming (offset : C → C) (u : A → C → ℝ) (x : C → ℝ) (b : A) (i : C) : ℝ :=
  flux (m.g b) (u b (offset i)) (u b i) (x (m.prev b i)) (x i)

def transport (offset : C → C) (u : A → C → ℝ) (x : C → ℝ) (i : C) : ℝ :=
  ∑ b, (m.incoming offset u x b i - m.incoming offset u x b (m.next b i))

omit [Fintype A] [Fintype C] in
/-- The two fluxes in each summand are exactly the two in the extracted
row. The upper face's lower sample is the current cell. -/
theorem transport_row (offset : C → C) (u : A → C → ℝ) (x : C → ℝ) (b : A) (i : C) :
    let j := m.next b i
    NavierStaggeredCapture.stencil.convection copyReal addReal subReal mulReal
      ⟨[x (m.prev b i), x i, x j], by rfl⟩
      ⟨[u b (offset i), u b i], by rfl⟩ ⟨[u b (offset j), u b j], by rfl⟩ (1/4 * m.g b) =
    Aeneas.Std.Result.ok (m.incoming offset u x b i - m.incoming offset u x b j) := by
  dsimp only
  rw [convection_spec]
  simp only [incoming, prev, Equiv.symm_apply_apply]

theorem transport_work (offset : C → C) (u : A → C → ℝ) (x y : C → ℝ) :
    pairing x (m.transport offset u y) =
      ∑ b, ∑ i, (x i - x (m.prev b i)) * m.incoming offset u y b i := by
  unfold pairing transport
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => summation_by_parts (m.next b) x _

theorem scalar_mass (u : A → C → ℝ) (x : C → ℝ) :
    ∑ i, m.transport id u x i = 0 := by
  simpa only [pairing, one_mul, sub_self, zero_mul, sum_const_zero] using
    m.transport_work id u (fun _ => 1) x


/-- The average of the primal divergences is the divergence seen by a
staggered component. For a scalar the two terms coincide. -/
theorem skew_defect (offset : C → C)
    (commutes : ∀ b i, offset (m.next b i) = m.next b (offset i))
    (u : A → C → ℝ) (x y : C → ℝ) :
    pairing x (m.transport offset u y) + pairing y (m.transport offset u x) =
      -∑ i, x i * y i * ((m.divergence u (offset i) + m.divergence u i) / 2) := by
  rw [transport_work, transport_work, ← sum_add_distrib]
  simp only [divergence, ← sum_add_distrib, div_eq_mul_inv, sum_mul, mul_sum]
  conv_rhs =>
    arg 1
    rw [sum_comm]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  let v := fun i => m.g b * ((u b (offset i) + u b i) / 2)
  calc
    _ = ∑ i, (x i * y i - x (m.prev b i) * y (m.prev b i)) * v i := by
      apply sum_congr rfl
      intros
      unfold incoming flux v
      ring
    _ = _ := by
      unfold prev
      rw [← summation_by_parts (m.next b) (fun i => x i * y i) v, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      unfold v difference
      rw [commutes]
      ring

def Solenoidal (u : A → C → ℝ) : Prop := ∀ i, m.divergence u i = 0

theorem skew (offset : C → C)
    (commutes : ∀ b i, offset (m.next b i) = m.next b (offset i))
    (u : A → C → ℝ) (h : m.Solenoidal u) (x y : C → ℝ) :
    pairing x (m.transport offset u y) = -pairing y (m.transport offset u x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [skew_defect m offset commutes]
  simp [show ∀ i, m.divergence u i = 0 from h]

theorem no_transport_work (offset : C → C)
    (commutes : ∀ b i, offset (m.next b i) = m.next b (offset i))
    (u : A → C → ℝ) (h : m.Solenoidal u) (x : C → ℝ) :
    pairing x (m.transport offset u x) = 0 := by
  exact eq_zero_of_neg_eq (m.skew offset commutes u h x x).symm

/-- `add_convection` and `subtract_gradient` together do no work. -/
theorem inviscid_energy (u : A → C → ℝ) (h : m.Solenoidal u) (p : C → ℝ) :
    ∑ a, pairing (u a) (fun i => m.transport (m.prev a) u (u a) i - m.gradient p a i) = 0 := by
  have split (a : A) : pairing (u a) (fun i =>
      m.transport (m.prev a) u (u a) i - m.gradient p a i) =
      -pairing (u a) (m.gradient p a) := by
    have adv := m.no_transport_work (m.prev a) (m.commute a) u h (u a)
    simpa only [pairing, mul_sub, sum_sub_distrib, zero_sub] using
      congrArg (fun z => z - pairing (u a) (m.gradient p a)) adv
  simp only [split, sum_neg_distrib, gradient_adjoint, neg_neg]
  simp [pairing, show ∀ i, m.divergence u i = 0 from h]

end Mesh
end
end Navier.StaggeredCapture
