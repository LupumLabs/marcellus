import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentPatch
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairSplit
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeFive

/-! # One patch radius for the entire split family

The support estimate holds whenever |t|, u and |Au| are sufficiently
small, with u nonnegative. The separate charge scale A is unbounded.
The conclusion at this stage makes no regularity or injectivity claim.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSplit

open RaySignedPlan RaySignedEmbed RayBiasSites RayPairSplit RayExposeLocal RayExposeFive
open RayExposeExtend Metric Filter Topology
set_option autoImplicit false
noncomputable section

variable {A t u : ℝ}

def shift (t u w : ℝ) (i : Fin 5) :=
  charges t i - if i = 3 then (2+u)*w else 0

def base (t u w : ℝ) : Fin 6 → ℝ := Fin.cons 0 (shift t u w)

def edge (A u : ℝ) : Plan 6 1 := ⟨fun _ => 0,fun _ => (3 : Fin 5).succ,
  fun _ => -A*(1+u)^2⟩

theorem retained (t u w : ℝ) : Extends Fin.succ sites (shift t u w) (P u) (base t u w) := by
  refine ⟨Fin.succ_injective _,fun _ => by simp [P],fun _ => by simp [base],?_⟩
  intro i h
  cases i using Fin.cases with
  | zero => simp [base]
  | succ j => exact False.elim (h ⟨j,rfl⟩)

theorem charges_eq (A t u : ℝ) : Q A t u = add (base t u (A*u)) (edge A u) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Q,add,base,edge]
  | succ j =>
    have eq : j.succ = 4 ↔ j = 3 := by fin_cases j <;> decide
    simp [Q,add,base,edge,shift,eq]
    split <;> ring

theorem size (A : ℝ) (up : 0 ≤ u) :
    moment (P u) (edge A u) = 2*|A*u| * (1+u)^2 := by
  have δ : dist (P u 0) (P u (3 : Fin 5).succ) = u * 2 := by
    rw [P,Fin.cons_zero,Fin.cons_succ,dist_eq_norm,add_smul,one_smul,
      add_sub_cancel_left,norm_smul,Real.norm_of_nonneg up,← dist_zero_left,radius]
    rfl
  simp only [moment,edge,Finset.univ_unique,Finset.sum_singleton,δ,abs_mul,abs_neg,
    abs_of_nonneg up,abs_of_nonneg (sq_nonneg (1+u))]
  ring

theorem gap (up : 0 ≤ u) (i : Fin 6) : 2*(1/2) ≤ dist 0 (P u i) := by
  cases i using Fin.cases with
  | zero => rw [distance up]; linarith
  | succ j => simpa only [P,Fin.cons_succ,mul_one_div,div_self (by norm_num : (2:ℝ) ≠ 0)]
      using (old j).1

abbrev Params := ℝ × ℝ × ℝ

def params (z : Params) : Input 5 := (sites,shift z.1 z.2.1 z.2.2)

theorem joint :
    ∃ ρ > 0, ∀ᶠ z : Params in 𝓝 0, ∀ A : ℝ, 0 ≤ z.2.1 → z.2.2 = A*z.2.1 →
      Region (P z.2.1) (Q A z.1 z.2.1) (closedBall 0 ρ) model := by
  obtain ⟨ρ,rp,ε,ep,h⟩ := RayMomentPatch.stable (q := charges 0) (M := model)
    RayBiasSites.off rfl rfl (by norm_num : (0:ℝ) < 1/2)
  have c : Continuous params := by
    refine continuous_const.prodMk (continuous_pi fun i => ?_)
    have move : Continuous (fun z : Params => charges z.1 i) :=
      ((continuous_apply i).comp varying).comp continuous_fst
    simp only [shift]
    split <;> fun_prop
  have eq : params 0 = (sites,charges 0) := by
    simp [params]
    funext i
    simp [shift]
  rw [← eq] at h
  have small : ∀ᶠ z : Params in 𝓝 0, 2*|z.2.2| * (1+z.2.1)^2 < ε :=
    (show Continuous (fun z : Params => 2*|z.2.2| * (1+z.2.1)^2) by
      fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using ep))
  refine ⟨ρ,rp,?_⟩
  filter_upwards [small,c.continuousAt.eventually h] with z hz ok
  intro A up val
  rw [charges_eq,← val]
  apply ok _ _ _ _ _ _ (retained ..) (gap up)
  rwa [size A up,← val]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSplit
