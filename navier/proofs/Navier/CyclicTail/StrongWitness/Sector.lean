import Navier.CyclicTail.StrongWitness
import Navier.CyclicTail.FiveInvariant

/-! Reflection and cyclic reduction for the two nonsymmetric-stencil Gram tests.
Relative reflections must be retained here. Two-step paths can couple a mode
to its reflection across a coordinate plane. -/

namespace Navier.CyclicTail.Lattice.StrongTest.Witness

open scoped InnerProductSpace
open ContinuousLinearMap Five

set_option autoImplicit false

noncomputable section

theorem action (x : Lattice) (k : Wave) :
    drift x k = ∑ j, ∑ s, block k j s (x (neighbor k j s)) :=
  drift_action x k

section Symmetry

variable (r : Fin 3) (e : Sector)
variable {x y : Lattice}

private theorem kept (h : carried r e x y) :
    carried r e (dual 5 (atAmplitude 20) x) (dual 5 (atAmplitude 20) y) :=
  carried_inside r e 5 (carried_adj_amp r e h)

private theorem outgoing (h : carried r e x y) :
    carried r e (directed 5 (atAmplitude 20) x) (directed 5 (atAmplitude 20) y) :=
  carried_out r e (carried_add r e (carried_adj_amp r e h) (carried_amp r e (kept r e h)))

/-- The false branch checks the inverse norm, the true branch the directed boundary. -/
def form (boundaryTest : Bool) (u v : Lattice) : ℝ :=
  let H := atAmplitude 20
  let mass := ⟪dual 5 H u, dual 5 H v⟫_ℝ
  if boundaryTest then (441 / 625) * mass - ⟪directed 5 H u, directed 5 H v⟫_ℝ
  else mass - (16 / 49) * ⟪u, v⟫_ℝ

end Symmetry

def signedForm (b : Bool) : SignedForm where
  form := form b
  scale := by
    intro a c u v
    cases b <;> simp [form, real_inner_smul_left, real_inner_smul_right] <;> ring
  sum_left := by
    intro ι S f v
    cases b <;> simp [form, map_sum, sum_inner, Finset.mul_sum, Finset.sum_sub_distrib]
  sum_right := by
    intro ι S f v
    cases b <;> simp [form, map_sum, inner_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  invariant := by
    intro r e x y v w h g
    dsimp only [form]
    rw [carried_inner r e h g, carried_inner r e (kept r e h) (kept r e g),
      carried_inner r e (outgoing r e h) (outgoing r e g)]

def kernel (b : Bool) (u v : Key) : ℝ := form b (impulse u) (impulse v)

/-- Signed relative-reflection formula with the unnormalized orbit masses. -/
def entry (b : Bool) (σ : Sector) (u v : Key) : ℝ :=
  (mult u.1 : ℝ) * mult v.1 / 8 * ∑ f : Sector, amp σ f v * kernel b u (reflect f v)

theorem column_form (b : Bool) (σ τ : Sector) (u v : Key) :
    form b (column σ u) (column τ v) = if σ = τ then entry b σ u v else 0 := by
  exact (signedForm b).column_form σ τ u v

/-- A finite quadratic-form test for just one representative and one of the two forms. -/
def Positive (b : Bool) (σ : Sector) : Prop :=
  ∀ (S : Finset Key), (∀ u ∈ S, valid σ u) → ∀ x : Key → ℝ,
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, entry b σ u v * x u * x v

private theorem covered_nonneg {b : Bool} (h : ∀ σ, representative σ → Positive b σ)
    {u : Lattice} (hu : u ∈ Five.covered) : 0 ≤ form b u u := by
  exact (signedForm b).covered_nonneg h hu

private theorem tail_dual (x : Lattice) :
    dual 5 (atAmplitude 20) (exterior 2 x) = exterior 2 (dual 5 (atAmplitude 20) x) := by
  have comm (y : Lattice) : exterior 2 (inside 5 y) = inside 5 (exterior 2 y) := by
    refine lp.ext (funext fun k => ?_)
    simp only [inside, sub_apply, id_apply, exterior_apply, lp.coeFn_sub, Pi.sub_apply]
    split_ifs <;> simp
  simp only [dual, comp_apply, comm, atAmplitude, map_add, map_smul, adjoint_id, id_apply,
    add_apply, smul_apply, adjoint_drift_exterior_two, exterior_two_adjoint_drift]

private theorem outer (x : Lattice) : exterior 5 (exterior 2 x) = exterior 5 x := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply, exterior_apply, exterior_apply]
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    exact if_pos ⟨i, by omega⟩
  · rfl

private theorem tail_boundary (x : Lattice) :
    directed 5 (atAmplitude 20) (exterior 2 x) = directed 5 (atAmplitude 20) x := by
  simp only [directed, comp_apply, add_apply, tail_dual]
  generalize dual 5 (atAmplitude 20) x = y
  simp only [atAmplitude, map_add, map_smul, adjoint_id, id_apply, add_apply, smul_apply,
    adjoint_drift_exterior_two, drift_exterior_two, outer]

private theorem low (x : Lattice) :
    inside 2 (dual 5 (atAmplitude 20) x) = inside 2 x := by
  have hin (y : Lattice) : inside 2 (inside 5 y) = inside 2 y := by
    have h : exterior 2 (exterior 5 y) = exterior 5 y := by
      apply ext_inner_right ℝ
      intro z
      rw [exterior_inner, exterior_inner, outer, exterior_inner]
    simp only [inside, sub_apply, id_apply, map_sub, h]
    abel
  have hz : inside 2 (adjoint drift x) = 0 := by simp [inside, exterior_two_adjoint_drift]
  rw [dual, comp_apply, hin]
  simp only [atAmplitude, map_add, map_smul, adjoint_id, id_apply, add_apply, smul_apply,
    hz, smul_zero, add_zero]

/-- Two tests on each of the four reflection representatives suffice.
Modes in the deleted low cube contribute identity mass and zero directed boundary. -/
theorem sparse (h : ∀ b σ, representative σ → Positive b σ) : Sparse 5 (atAmplitude 20) := by
  constructor
  · intro x hx
    have d := covered_nonneg (h false) (retained_mem x hx)
    simp only [form, Bool.false_eq_true, ↓reduceIte, real_inner_self_eq_norm_sq, tail_dual] at d
    rw [split_mass 2 x, split_mass 2 (dual _ _ x), low x]
    linarith only [d, sq_nonneg ‖inside 2 x‖]
  · intro x hx
    have d := covered_nonneg (h true) (retained_mem x hx)
    simp only [form, ↓reduceIte, real_inner_self_eq_norm_sq, tail_dual, tail_boundary] at d
    rw [split_mass 2 (dual _ _ x)]
    linarith only [d, sq_nonneg ‖inside 2 (dual 5 (atAmplitude 20) x)‖]

theorem record (h : ∀ b σ, representative σ → Positive b σ) :
    ∃ S : Lattice →L[ℝ] Lattice, Record S := (sparse h).record

end
end Navier.CyclicTail.Lattice.StrongTest.Witness

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Witness.record' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Witness.record
