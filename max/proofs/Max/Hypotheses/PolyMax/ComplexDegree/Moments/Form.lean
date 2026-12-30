import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Trace
import Max.Hypotheses.PolyMax.Annulus.Equations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Balanced quotients with two inverse factors per radius -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n : ℕ} {P : (Fin n → ℂ) → ℂ} {r : Fin n → ℂ}

/-- The denominator is fixed. Lower orders are represented by cancellation. -/
def quotient (P : (Fin n → ℂ) → ℂ) (r : Fin n → ℂ) : ℂ :=
  P r / ∏ i, (r i)^2

structure Form (P : (Fin n → ℂ) → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ P Set.univ
  homogeneous : ∀ (c : ℂ) r, P (c • r) = c^(2*n) * P r

def evaluate (P : (Fin n → ℂ) → ℂ) (z : Lift.Point n) := quotient P (Lift.radii z)

theorem Form.analytic_eval (h : Form P) {p : Fin n → Space} {a : Fin n → ℂ}
    {z : Lift.Point n} (hz : Lift.system p a z = 0) : AnalyticAt ℂ (evaluate P) z := by
  have an (i) : AnalyticAt ℂ (fun w : Lift.Point n => Lift.radii w i) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Lift.Coord n => ℂ) (.inr i)).analyticAt z).inv
      (Lift.active hz i)
  have v : AnalyticAt ℂ Lift.radii z := analyticAt_pi_iff.mpr an
  exact ((h.analytic _ (Set.mem_univ _)).comp v).div
    (Finset.analyticAt_fun_prod univ fun i _ => (an i).pow 2)
    (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Lift.nonzero hz i))

theorem Form.scale (h : Form P) {c : ℂ} (hc : c ≠ 0) (r : Fin n → ℂ) :
    quotient P (c • r) = quotient P r := by
  simp only [quotient,h.homogeneous,Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hc)

theorem scale_flip (c : ℂ) (s : Fin n → Bool) (r : Fin n → ℂ) :
    c • Path.flip s r = Path.flip s (c • r) := by
  funext i
  simp only [Path.flip,Pi.smul_apply,smul_eq_mul,mul_left_comm]

private theorem move (i : Fin n) (r : Fin n → ℂ) :
    ‖Path.flip (switch i) r‖ ≤ ‖r‖ ∧
      ‖r - Path.flip (switch i) r‖ ≤ 2 * ‖r i‖ := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    cases h : switch i j <;> simpa [Path.flip,h] using norm_le_pi_norm r j
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * ‖r i‖)).mpr
  intro j
  by_cases ne : j = i
  · subst j; simp [Path.flip,switch,← two_mul]
  simp [Path.flip,switch,ne]

/-- A uniform bound and a first-order estimate for the part odd in one label. -/
theorem Form.control (h : Form P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Fin n → ℂ, ‖r‖ ≤ 1 → ‖P r‖ ≤ C ∧
      ∀ i, ‖P r - P (Path.flip (switch i) r)‖ ≤ C * ‖r i‖ := by
  have compact := isCompact_closedBall (0 : Fin n → ℂ) 1
  have cd : ContDiff ℂ 1 P := h.analytic.contDiff
  obtain ⟨K,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
    cd.locallyLipschitz.locallyLipschitzOn
  obtain ⟨A,le⟩ := compact.bddAbove_image cd.continuous.norm.continuousOn
  refine ⟨max A (K*2),le_max_of_le_right (by positivity),fun r hr => ?_⟩
  have hr' : r ∈ Metric.closedBall 0 1 := by simpa using hr
  refine ⟨le_max_of_le_left (le ⟨r,hr',rfl⟩),fun i => ?_⟩
  have m := move i r
  have l := lip.dist_le_mul r hr' (Path.flip (switch i) r) (by simpa using m.1.trans hr)
  rw [dist_eq_norm,dist_eq_norm] at l
  refine l.trans ((mul_le_mul_of_nonneg_left m.2 K.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

def factor (r : Fin n → ℂ) (i : Fin n) : ℝ := (‖r i‖^2)⁻¹

theorem norm_quotient (P : (Fin n → ℂ) → ℂ) (r : Fin n → ℂ) :
    ‖quotient P r‖ = ‖P r‖ * ∏ i, factor r i := by
  simp only [quotient,norm_div,norm_prod,norm_pow,factor,prod_inv_distrib]
  rw [div_eq_mul_inv]

theorem norm_odd (P : (Fin n → ℂ) → ℂ) (r : Fin n → ℂ) (i : Fin n) :
    ‖quotient P r - quotient P (Path.flip (switch i) r)‖ =
      ‖P r - P (Path.flip (switch i) r)‖ * ∏ j, factor r j := by
  have sq (j) : (Path.flip (switch i) r j)^2 = (r j)^2 := by
    cases h : switch i j <;> simp [Path.flip,h]
  simp only [quotient,sq,← sub_div,norm_div,norm_prod,norm_pow,
    factor,prod_inv_distrib]
  rw [div_eq_mul_inv]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
