import Max.Hypotheses.PolyMax.Doubling.Contraction
import Max.Hypotheses.PolyMax.Doubling.Recurrence

/-! # The power sums of the physical field

Normalize each jet by the odd factors and the radius. The potential has
one node per site. A real component of the field has two copies of each
node, irrespective of cancellations, collisions of nodes, or signs.
-/

namespace Max.Hypotheses.PolyMax

open Complex Electrostatics Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {x : Space}

/-- Differentiating a weighted power sum creates confluent terms. -/
theorem Doubling.Recurrence.derivative_sum {a w : ι → Space → ℂ}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (hw : ∀ i, DifferentiableAt ℝ (w i) x)
    {ρ : ℝ} (bound : ∀ i, ‖w i x‖ ≤ ρ) (b : Space) :
    Doubling.Recurrence ρ (2 * Fintype.card ι)
      (fun k => fderiv ℝ (fun y => ∑ i, a i y * w i y ^ k) x b) := by
  convert! Doubling.Recurrence.confluent_sum (fun i => fderiv ℝ (a i) x b)
    (fun i => a i x * fderiv ℝ (w i) x b) (z := fun i => w i x) bound using 1
  funext k
  rw [fderiv_fun_sum (A := fun i y => a i y * w i y ^ k)
    (fun i _ => (ha i).mul ((hw i).pow k)), sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul (d := fun y => w i y ^ k) (ha i) ((hw i).pow k), fderiv_fun_pow k (hw i)]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

namespace NullDirection

open Doubling

variable (z : NullDirection) {p : ι → Space} {t : ℝ}

/-- The two orthonormal coordinates give a nonexpanding complex projection. -/
theorem coord_norm_le (unit : ‖z.u‖ = 1) (y : Space) : ‖z.coord y‖ ≤ ‖y‖ := by
  have hv := z.equal_norm.symm.trans unit
  have pos := real_inner_self_nonneg (x :=
    y - (inner ℝ z.u y) • z.u - (inner ℝ z.v y) • z.v)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at pos
  rw [real_inner_comm z.u y, real_inner_comm z.v y, real_inner_comm z.u z.v,
    z.orthogonal, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, unit, hv] at pos
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [coord_apply]
  nlinarith

/-- The sign changes because `node` uses the vector from site to center. -/
def scaledNode (t : ℝ) (a x : Space) := -(t : ℂ) * z.node x a

theorem scaledNode_bound (unit : ‖z.u‖ = 1) (ht : 0 < t) {a : Space}
    (far : 8*t ≤ dist x a) : ‖z.scaledNode t a x‖ ≤ 1/8 := by
  have pos : 0 < dist x a := by linarith
  have hn : ‖z.coord (x-a)‖ ≤ dist x a := by
    rw [dist_eq_norm]
    exact z.coord_norm_le unit _
  rw [scaledNode, node_eq, norm_mul, norm_neg, norm_div, norm_pow,
    Complex.norm_of_nonneg ht.le, Complex.norm_of_nonneg pos.le]
  field_simp
  nlinarith

private theorem scaledNode_diff (t : ℝ) {a : Space} (ne : x ≠ a) :
    DifferentiableAt ℝ (z.scaledNode t a) x := by
  change DifferentiableAt ℝ (fun y => -(t : ℂ) * z.node y a) x
  simp only [node_eq]
  have hd : ContDiffAt ℝ 1 (fun y => (dist y a : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.dist ℝ contDiffAt_const ne)
  have hz : ContDiffAt ℝ 1 (fun y => z.coord (y-a)) x :=
    z.coord.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  simp only [div_eq_mul_inv]
  exact ((hz.mul ((hd.pow 2).inv (pow_ne_zero _
    (ofReal_ne_zero.mpr (dist_ne_zero.mpr ne))))).differentiableAt one_ne_zero).const_mul _

/-- The scaled spherical moment of the potential at radius `t`. -/
def potentialMoment (p : ι → Space) (q : ι → ℝ) (x : Space) (t : ℝ) (k : ℕ) : ℂ :=
  (-(t : ℂ)) ^ k / factor 0 k *
    z.contract ofRealCLM k (iteratedFDeriv ℝ k (Kelvin.potential p q) x)

/-- The scaled spherical moment of a fixed real field component. -/
def componentMoment (p : ι → Space) (q : ι → ℝ) (x : Space) (b : Space) (t : ℝ) (k : ℕ) : ℂ :=
  (-(t : ℂ)) ^ k / factor 0 k *
    z.contract (realComponent b) k (iteratedFDeriv ℝ k (field p q) x)

theorem potentialMoment_eq (away : ∀ i, x ≠ p i) (q : ι → ℝ) (t : ℝ) (k : ℕ) :
    z.potentialMoment p q x t k =
      ∑ i, (q i / dist x (p i) : ℝ) * z.scaledNode t (p i) x ^ k := by
  rw [potentialMoment, z.contract_potential away, ← mul_assoc,
    div_mul_cancel₀ _ (factor_ne_zero 0 k), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [scaledNode, mul_pow]; ring

theorem potential_recurrence (unit : ‖z.u‖ = 1) (ht : 0 < t)
    (far : ∀ i, 8*t ≤ dist x (p i)) (q : ι → ℝ) :
    Recurrence (1/8) (Fintype.card ι) (z.potentialMoment p q x t) := by
  have away (i : ι) : x ≠ p i := dist_pos.mp (by linarith [far i])
  rw [show z.potentialMoment p q x t = _ from funext (z.potentialMoment_eq away q t)]
  exact Recurrence.power_sum _ (fun i => z.scaledNode_bound unit ht (far i))

theorem componentMoment_eq (away : ∀ i, x ≠ p i) (q : ι → ℝ) (b : Space) (t : ℝ) (k : ℕ) :
    z.componentMoment p q x b t k =
      fderiv ℝ (fun y => ∑ i, (q i / dist y (p i) : ℝ) * z.scaledNode t (p i) y ^ k) x (-b) := by
  have near : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
    eventually_all.mpr fun i => isOpen_ne.mem_nhds (away i)
  have ev : (fun y => z.potentialMoment p q y t k) =ᶠ[𝓝 x]
      fun y => ∑ i, (q i / dist y (p i) : ℝ) * z.scaledNode t (p i) y ^ k :=
    near.mono fun y hy => z.potentialMoment_eq hy q t k
  rw [← ev.fderiv_eq, componentMoment, z.contract_component away]
  unfold potentialMoment
  have hs : DifferentiableAt ℝ (iteratedFDeriv ℝ k (Kelvin.potential p q)) x := by
    have h : ContDiffAt ℝ ∞ (Kelvin.potential p q) x := by
      apply ContDiffAt.sum
      intro i _
      exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
        (dist_ne_zero.mpr (away i))
    exact h.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
  rw [fderiv_const_mul (a := fun y =>
    z.contract ofRealCLM k (iteratedFDeriv ℝ k (Kelvin.potential p q) y))
      ((z.contract ofRealCLM k).differentiableAt.comp x hs)]
  rfl

theorem component_recurrence (unit : ‖z.u‖ = 1) (ht : 0 < t)
    (far : ∀ i, 8*t ≤ dist x (p i)) (q : ι → ℝ) (b : Space) :
    Recurrence (1/8) (2 * Fintype.card ι) (z.componentMoment p q x b t) := by
  have away (i : ι) : x ≠ p i := dist_pos.mp (by linarith [far i])
  rw [show z.componentMoment p q x b t = _ from funext (z.componentMoment_eq away q b t)]
  refine Recurrence.derivative_sum (a := fun i y => (q i / dist y (p i) : ℝ))
    (w := fun i => z.scaledNode t (p i)) ?_ (fun i => z.scaledNode_diff t (away i))
      (fun i => z.scaledNode_bound unit ht (far i)) _
  intro i
  have hc : ContDiffAt ℝ 1 (fun y => q i / dist y (p i)) x :=
    contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
      (dist_ne_zero.mpr (away i))
  exact ofRealCLM.differentiableAt.comp x (hc.differentiableAt one_ne_zero)

end NullDirection
end
end Max.Hypotheses.PolyMax
