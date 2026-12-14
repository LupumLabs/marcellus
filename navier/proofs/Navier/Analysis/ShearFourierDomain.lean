import Navier.Analysis.ShearFourierReality
import Navier.Analysis.ShearFourierShiftEdge
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The closed, real, mean-free solenoidal trajectory space

Reality couples opposite modes. The pressure constraint acts separately
at each mode and deletes the mean. Both survive limits in the Wiener norm.
-/

namespace Navier.Shear.Nonlinear.Fourier

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

def Transverse (x : Series T) : Prop := ∀ k t, proj k (x k t) = x k t

def domain (T : ℝ) : Submodule ℝ (Series T) where
  carrier := {x | Hermitian x ∧ Transverse x}
  zero_mem' := by
    exact ⟨fun _ _ => map_zero reflect, fun k _ => map_zero (proj k)⟩
  add_mem' {x y} hx hy := by
    refine ⟨hx.1.add hy.1, ?_⟩
    intro k t
    change proj k (x k t + y k t) = x k t + y k t
    rw [map_add, hx.2 k t, hy.2 k t]
  smul_mem' c x hx := by
    refine ⟨hx.1.smul c, ?_⟩
    intro k t
    change proj k (c • x k t) = c • x k t
    rw [map_smul, hx.2 k t]

abbrev Trajectory (T : ℝ) := ↥(domain T)

theorem domain_closed (T : ℝ) : IsClosed (domain T : Set (Series T)) := by
  have ev (k : K) (t) : Continuous (fun x : Series T => x k t) :=
    (ContinuousMap.evalCLM ℝ t : Path T →L[ℝ] Vec).continuous.comp (lp.lipschitzWith_one_eval (E := fun _ : K => Path T) 1 k).continuous
  change IsClosed ({x : Series T | Hermitian x} ∩ {x : Series T | Transverse x})
  unfold Hermitian Transverse
  simp only [Set.setOf_forall]
  exact (isClosed_iInter fun k => isClosed_iInter fun t => isClosed_eq
    (reflect.continuous_of_finiteDimensional.comp (ev k t)) (ev _ _)).inter
    (isClosed_iInter fun k => isClosed_iInter fun t => isClosed_eq
      ((proj k).continuous_of_finiteDimensional.comp (ev k t)) (ev k t))

instance (T : ℝ) : CompleteSpace (Trajectory T) :=
  (domain_closed T).completeSpace_coe

theorem Transverse.coeff_apply {x : Series T} (hx : Transverse x) (k : K) (t) :
    proj k (coeff k x t) = coeff k x t := by
  change proj k ((wt k)⁻¹ • x k t) = (wt k)⁻¹ • x k t
  rw [map_smul, hx k t]

theorem domain_of_coeff {x : Series T}
    (real : ∀ k t, reflect (coeff k x t) = coeff (-k) x t)
    (sol : ∀ k t, proj k (coeff k x t) = coeff k x t) : x ∈ domain T := by
  have inv (k) (t) : x k t = wt k • coeff k x t :=
    (smul_inv_smul₀ (wt_pos k).ne' (x k t)).symm
  constructor
  · intro k t
    rw [inv k, inv (-k), map_smul, real, wt_neg]
  · intro k t
    rw [inv k, map_smul, sol]

/-- Assemble a linear map from its absolutely summable rows. -/
def assemble (f : K → Series T →ₗ[ℝ] Path T)
    (hs : ∀ x, Summable fun k => ‖f k x‖) : Series T →ₗ[ℝ] Series T where
  toFun x := seriesOf (fun k => f k x) (hs x)
  map_add' x y := lp.ext (funext fun k => map_add (f k) x y)
  map_smul' c x := lp.ext (funext fun k => map_smul (f k) c x)

def decode : Series T →ₗ[ℝ] Series T :=
  assemble coeff fun x => (series_summable x).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => coeff_le k x)

theorem decode_apply (x : Series T) (k : K) : decode x k = coeff k x := rfl

theorem decode_summable (x : Series T) : Summable fun k => wt k * ‖decode x k‖ := by
  simpa only [decode_apply, mul_comm (wt _), coeff_norm] using series_summable x

theorem decode_norm (x : Series T) : (∑' k, wt k * ‖decode x k‖) = ‖x‖ := by
  simp only [decode_apply, mul_comm (wt _), coeff_norm, tsum_norm]

theorem norm_le_of_rows (x : Series T) (f : K → ℝ) (hs : Summable f)
    (h : ∀ k, ‖x k‖ ≤ f k) : ‖x‖ ≤ ∑' k, f k := by
  rw [← tsum_norm]
  exact (series_summable x).tsum_le_tsum h hs

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.domain_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.domain_closed
