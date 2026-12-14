import Navier.Analysis.ShearColumnPairTail
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A single transverse convolution for both scalar evolutions

The finite scalar set need not be a rectangle. Velocity lives on the
full difference set, including drift. The coefficient norm counts both
conjugates, so physical energies and pairings carry a factor 1/2.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin

open scoped InnerProductSpace ComplexConjugate
open Pair Complex

set_option autoImplicit false
noncomputable section

structure Velocity where
  y : Index → ℂ
  z : Index → ℂ
  real_y : ∀ j, y (-j) = conj (y j)
  real_z : ∀ j, z (-j) = conj (z j)
  divergence : ∀ j, (j.1 : ℂ) * y j + (j.2 : ℂ) * z j = 0

/-- Transport from scalar input m into output j, including the factor i. -/
def Velocity.edge (v : Velocity) (j m : Index) :=
  I * ((m.1 : ℂ) * v.y (j-m) + (m.2 : ℂ) * v.z (j-m))

theorem Velocity.on_output (v : Velocity) (j m : Index) :
    v.edge j m = I * ((j.1 : ℂ) * v.y (j-m) + (j.2 : ℂ) * v.z (j-m)) := by
  have h := v.divergence (j-m)
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at h
  unfold edge
  congr 1
  linear_combination -h

theorem Velocity.reverse (v : Velocity) (j m : Index) :
    conj (v.edge m j) = -v.edge j m := by
  rw [v.on_output m j, ← neg_sub j m, v.real_y, v.real_z]
  simp [edge]

/-- The scalar mean is absent. Both signs of the source and observation
are retained so that their projections are exact. -/
structure Band where
  waves : Finset Index
  mean : (0,0) ∉ waves
  flip : ∀ j ∈ waves, -j ∈ waves
  source : (0,1) ∈ waves
  sensor : (1,1) ∈ waves

namespace Band

abbrev Field (S : Band) := EuclideanSpace ℂ S.waves

variable (S : Band)

def transport (v : Velocity) : S.Field →ₗ[ℝ] S.Field where
  toFun x := WithLp.toLp 2 fun j => ∑ m : S.waves, v.edge j m * x m
  map_add' x y := by
    ext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext j
    simp [Finset.mul_sum, mul_left_comm, Complex.real_smul]

def damping : S.Field →ₗ[ℝ] S.Field where
  toFun x := WithLp.toLp 2 fun j => (gap j : ℝ) • x j
  map_add' x y := by ext j; simp [smul_add]
  map_smul' r x := by ext j; simp [mul_left_comm]

def generator (v : Velocity) := S.transport v - S.damping

theorem skew (v : Velocity) (x y : S.Field) :
    ⟪x, S.transport v y⟫_ℝ = -⟪S.transport v x, y⟫_ℝ := by
  have complex : ⟪x, S.transport v y⟫_ℂ = -⟪S.transport v x, y⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, transport, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [v.reverse]
    ring
  have convert (u w : S.Field) : ⟪u,w⟫_ℝ = (⟪u,w⟫_ℂ).re := by
    simp only [PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => real_inner_eq_re_inner ℂ (u i) (w i)
  rw [convert, convert (S.transport v x), complex, neg_re]

theorem damp (x y : S.Field) :
    ⟪x, S.damping y⟫_ℝ = ∑ j : S.waves, (gap j : ℝ) * ⟪x j, y j⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => real_inner_smul_right (x j) (y j) (gap j : ℝ)

theorem dissipation (v : Velocity) (x : S.Field) :
    ⟪x, S.generator v x⟫_ℝ = -∑ j : S.waves, (gap j : ℝ) * ‖x j‖^2 := by
  have h := S.skew v x x
  rw [real_inner_comm x (S.transport v x)] at h
  simp only [generator, LinearMap.sub_apply, inner_sub_right, damp, real_inner_self_eq_norm_sq]
  linarith only [h]

theorem dissipative (v : Velocity) (x : S.Field) : ⟪x, S.generator v x⟫_ℝ ≤ 0 := by
  rw [S.dissipation]
  apply neg_nonpos.mpr
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg _ (sq_nonneg _)
  suffices 0 ≤ gap j by exact_mod_cast this
  rcases j with ⟨⟨a,b⟩,hj⟩
  change 0 ≤ a^2 + b^2 - 1
  have nz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    rw [h.1,h.2] at hj
    exact S.mean hj
  rcases nz with ha|hb
  · have := sq_pos_of_ne_zero ha
    have := sq_nonneg b
    omega
  have := sq_pos_of_ne_zero hb
  have := sq_nonneg a
  omega

theorem adjoint (v : Velocity) (x y : S.Field) :
    ⟪x, S.generator v y⟫_ℝ = ⟪-S.transport v x - S.damping x, y⟫_ℝ := by
  simp only [generator, LinearMap.sub_apply, inner_sub_right, inner_sub_left, inner_neg_left,
    S.skew v x y, S.damp]
  rw [real_inner_comm y (S.damping x), S.damp]
  simp_rw [real_inner_comm (x _)]

def base : S.Field :=
  PiLp.single 2 ⟨(0,1), S.source⟩ (-6 * I) +
  PiLp.single 2 ⟨-(0,1), S.flip _ S.source⟩ (6 * I)

def detector : S.Field :=
  PiLp.single 2 ⟨(1,1), S.sensor⟩ 1 +
  PiLp.single 2 ⟨-(1,1), S.flip _ S.sensor⟩ 1

theorem base_gap : S.damping S.base = 0 := by
  ext j
  simp only [base, map_add, damping, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply,
    PiLp.single_apply, PiLp.zero_apply]
  split_ifs <;> subst_vars <;> norm_num [gap]

/-- These are the two shifts of the physical forcing 12 B_z cos z. -/
theorem base_row (v : Velocity) (j : S.waves) :
    S.transport v S.base j = 6 * (v.z (j.val - (0,1)) + v.z (j.val + (0,1))) := by
  simp only [base, map_add, transport, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply,
    PiLp.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [Velocity.edge, sub_neg_eq_add]
  ring_nf
  simp [I_sq]
  exact congrArg v.z (sub_neg_eq_add j.val (0,1))

theorem observation (x : S.Field) :
    ⟪S.detector,x⟫_ℝ =
      (x ⟨(1,1), S.sensor⟩).re + (x ⟨-(1,1), S.flip _ S.sensor⟩).re := by
  rw [detector, inner_add_left]
  have obs (i : S.waves) : ⟪PiLp.single 2 i 1,x⟫_ℝ = (x i).re := by
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    · simp
  rw [obs, obs]

theorem orthogonal : ⟪S.detector,S.base⟫_ℝ = 0 := by
  rw [S.observation]
  norm_num [base, PiLp.single_apply, Subtype.ext_iff, Prod.ext_iff]

end Band
end
end Navier.Shear.Nonlinear.Column.Galerkin

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.dissipation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.dissipation

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.base_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.base_row
