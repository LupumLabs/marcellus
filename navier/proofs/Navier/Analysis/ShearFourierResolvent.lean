import Navier.Analysis.ShearFourierDiagonal
import Navier.Analysis.ShearFourierShift

/-!
# Exact triangular inversion of the maintained shear

The second shear interaction vanishes even with the heat integral between
the two shifts. The direction must be the same at both interactions.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

private def projectRow (k : K) : Series T →ₗ[ℝ] Path T where
  toFun x := ⟨fun t => proj k (x k t),
    (proj k).continuous_of_finiteDimensional.comp (x k).continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ => map_add (proj k) _ _
  map_smul' c _ := ContinuousMap.ext fun _ => map_smul (proj k) c _

private theorem projectRow_le (x : Series T) (k : K) : ‖projectRow k x‖ ≤ ‖x k‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (proj_le k _).trans ((x k).norm_coe_le_norm t)

def pressure : Series T →ₗ[ℝ] Series T :=
  assemble projectRow fun x => (series_summable x).of_nonneg_of_le
    (fun _ => norm_nonneg _) (projectRow_le x)

theorem pressure_apply (x : Series T) (k : K) (t) : pressure x k t = proj k (x k t) := rfl

theorem pressure_le (x : Series T) : ‖pressure x‖ ≤ ‖x‖ :=
  (norm_le_of_rows (pressure x) (fun k => ‖x k‖) (series_summable x)
    (projectRow_le x)).trans_eq (tsum_norm x)

theorem pressure_mem {x : Series T} (hx : Hermitian x) : pressure x ∈ domain T := by
  constructor
  · intro k t
    rw [pressure_apply, proj_reflect, hx, pressure_apply]
  · intro k t
    rw [pressure_apply, proj_proj]

theorem shift_mem (b : Bool) {x : Series T} (hx : Hermitian x) : shift b x ∈ domain T := by
  refine ⟨hx.shift b, ?_⟩
  intro k t
  rw [shift_apply, map_add, proj_edge, proj_edge]

theorem Hermitian.decode {x : Series T} (hx : Hermitian x) : Hermitian (decode x) :=
  hx.coeff_apply

variable (hT : T ∈ Icc (0.598 : ℝ) 0.7) (b : Bool)

/-- Invert the shear perturbation after solving the diagonal problem. -/
def resolve : Series T →ₗ[ℝ] Series T :=
  LinearMap.id + (response hT b).comp ((shift b).comp decode)

theorem resolve_eq (x : Series T) :
    resolve hT b x = x + response hT b (shift b (decode x)) := rfl

theorem resolve_le (x : Series T) : ‖resolve hT b x‖ ≤ 18 * ‖x‖ := by
  have h := response_weighted hT b _ (shift_weighted_summable b _ (decode_summable x))
  have u := shift_weighted_le b _ (decode_summable x)
  rw [decode_norm] at u
  rw [resolve_eq]
  refine (norm_add_le _ _).trans ?_
  linarith only [h, u, norm_nonneg x]

theorem resolve_mem {x : Series T} (hx : x ∈ domain T) : resolve hT b x ∈ domain T :=
  (domain T).add_mem hx (response_mem hT b (shift_mem b hx.1.decode))

theorem shift_response_shift (x : Series T) :
    shift b (decode (response hT b (shift b x))) = 0 := by
  have kill (k j : K) (t) : edge b k (coeff j (response hT b (shift b x)) t) = 0 := by
    rw [response_coeff, heatForce_comm hT b j (edge b k) _ 0 (by
      intro s
      rw [shift_apply, map_add, edge_edge, edge_edge, add_zero]
      rfl), map_zero]
    rfl
  apply lp.ext
  funext k
  apply ContinuousMap.ext
  intro t
  rw [shift_apply, decode_apply, decode_apply, kill, kill, add_zero]
  rfl

theorem shift_resolve (x : Series T) :
    shift b (decode (resolve hT b x)) = shift b (decode x) := by
  rw [resolve_eq, map_add, map_add, shift_response_shift, add_zero]

def linear : Series T →ₗ[ℝ] Series T := (resolve hT b).comp (thermal hT b)

def duhamel : Series T →ₗ[ℝ] Series T :=
  (resolve hT b).comp ((response hT b).comp pressure)

theorem linear_le (x : Series T) : ‖linear hT b x‖ ≤ 18 * ‖x‖ :=
  (resolve_le hT b _).trans (mul_le_mul_of_nonneg_left (thermal_le hT b x) (by norm_num))

theorem duhamel_le (x : Series T) : ‖duhamel hT b x‖ ≤ 18 * ‖x‖ :=
  (resolve_le hT b _).trans (mul_le_mul_of_nonneg_left
    ((response_le hT b _).trans (pressure_le x)) (by norm_num))

theorem linear_mem {x : Series T} (hx : x ∈ domain T) : linear hT b x ∈ domain T :=
  resolve_mem hT b (thermal_mem hT b hx)

theorem duhamel_mem {x : Series T} (hx : Hermitian x) : duhamel hT b x ∈ domain T :=
  resolve_mem hT b (response_mem hT b (pressure_mem hx))

theorem linear_start (x : Series T) (k : K) :
    coeff k (linear hT b x) (heatTime hT b) = coeff k x (heatTime hT b) := by
  rw [linear, LinearMap.comp_apply, resolve_eq, map_add, ContinuousMap.add_apply,
    thermal_coeff, heatFree_start, response_coeff, heatForce_start, add_zero]

theorem duhamel_start (x : Series T) (k : K) :
    coeff k (duhamel hT b x) (heatTime hT b) = 0 := by
  rw [duhamel, LinearMap.comp_apply, LinearMap.comp_apply, resolve_eq, map_add,
    ContinuousMap.add_apply, response_coeff, response_coeff, heatForce_start,
    heatForce_start, add_zero]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.resolve_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.resolve_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.shift_response_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.shift_response_shift

/-- info: 'Navier.Shear.Nonlinear.Fourier.duhamel_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.duhamel_le
