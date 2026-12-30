import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscLift

/-! # Physical graph containment and the complex bias height

The complex abscissa is real on every observed point of the
affine line. Distinct physical observations have distinct abscissae.
The scalar height subtracts the bias at the chart center, so its
maximum measures variation and does not pay for a constant offset.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscGraph

open Electrostatics BranchComplexVector BranchComplexField BranchPairsRayOscFrame
open BranchPairsRayOscLift
open BranchComplexChart (box ratios keep)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c y : Space} {z : ℂ} {C : Frame p q x c L} (D : Lift C)

def param (C : Frame p q x c L) (y : Space) := (position C y : ℂ)

def target (C : Frame p q x c L) (z : ℂ) := z • embed C.e

def curve (z : ℂ) := D.P.symm (target C z)

def response (_ : Frame p q x c L) (w : V) :=
  dot (embed c) (lift (fderiv ℝ (field p q) x) w + remainder p q x w) / (‖c‖^2 : ℝ)

def pull (w : V) := response C (D.P.symm w)

def bias (z : ℂ) := pull D (target C z)

omit [NeZero n] in
theorem norm_target (C : Frame p q x c L) (z : ℂ) : ‖target C z‖ ≤ ‖z‖ := by
  rw [target,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((size C.e).trans_eq C.unit)

theorem cover (near : ‖z‖ ≤ box p x L/4) : ‖target C z‖ ≤ box p x L/4 :=
  (norm_target C _).trans near

theorem inside (near : ‖z‖ ≤ box p x L/4) : ‖curve D z‖ < box p x L :=
  BranchComplexInverse.inside D (cover near)

theorem bound (near : ‖z‖ ≤ box p x L/4) : ‖curve D z‖ ≤ 2*‖z‖ :=
  (BranchComplexInverse.bound D (cover near)).trans
    (mul_le_mul_of_nonneg_left (norm_target C z) (by norm_num))

theorem smooth (near : ‖z‖ ≤ box p x L/4) : DifferentiableAt ℂ (pull D) (target C z) := by
  have dc := BranchComplexInverse.smooth D (cover (C := C) near)
  have dr := BranchComplexBounds.smooth C.off q (ratios L) (keep (inside D near))
  have df := ((lift (fderiv ℝ (field p q) x)).differentiableAt.comp _ dc).add
    (dr.comp (f := (D.P.symm : V → V)) (target C z) dc)
  unfold pull response dot
  simp only [div_eq_mul_inv]
  refine DifferentiableAt.mul ?_ (differentiableAt_const _)
  apply DifferentiableAt.fun_sum
  intro i _
  exact (differentiableAt_const _).mul ((differentiableAt_pi.mp df) i)

theorem hol (near : ‖z‖ ≤ box p x L/4) : DifferentiableAt ℂ (bias D) z :=
  (smooth D near).comp z (differentiableAt_id.smul_const (embed C.e))

theorem graph (hit : OnLine p q x c y) (near : dist y x < box p x L) :
    curve D (param C y) = embed (y-x) := by
  have mem : embed (y-x) ∈ D.P.source := by
    rw [D.source,Metric.mem_ball,dist_zero_right]
    exact (size _).trans_lt (by rwa [← dist_eq_norm])
  rw [curve,target,param,← BranchPairsRayOscLift.real C hit,← congrFun D.coe _]
  exact D.P.left_inv mem

theorem inj (D : Lift C) {a b : Space} (ha : OnLine p q x c a)
    (hb : OnLine p q x c b) (la : dist a x < box p x L)
    (lb : dist b x < box p x L) (eq : param C a = param C b) : a = b := by
  have same := (graph D ha la).symm.trans ((congrArg (curve D) eq).trans (graph D hb lb))
  exact sub_left_inj.mp (embed_injective same)

omit [NeZero n] in
theorem real (C : Frame p q x c L) (h : Space) :
    response C (embed h) = ((⟪c,field p q (x+h)-field p q x⟫ / ‖c‖^2 : ℝ) : ℂ) := by
  rw [response,BranchComplexVector.real,BranchComplexField.physical C.off,← map_add,
    add_sub_cancel,BranchComplexVector.physical,Complex.ofReal_div]

theorem identify {r : ℝ} (eq : field p q y - field p q x = r • c)
    (near : dist y x < box p x L) : bias D (param C y) = (r : ℂ) := by
  change response C (curve D (param C y)) = _
  rw [graph D ⟨r,eq⟩ near,real,add_sub_cancel,eq,real_inner_smul_right,
    real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr C.ray))]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscGraph
