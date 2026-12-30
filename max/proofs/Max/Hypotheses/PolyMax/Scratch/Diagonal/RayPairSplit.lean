import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasCharge
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeExtend
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldRich

/-! # Splitting a positive site into a close signed pair

Keep strength 1+A at the old outer axial site. Put strength
−A(1+u)² at (1+u) times that site. This preserves the zero at
the origin exactly. At u=0 the entire physical field is unchanged,
including its values at the sites under the totalized convention.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairSplit

open Electrostatics RayBiasSites RayExposeExtend Filter Topology

set_option autoImplicit false
noncomputable section

variable {A t u : ℝ}

def P (u : ℝ) : Fin 6 → Space := Fin.cons ((1+u) • sites 3) sites

def Q (A t u : ℝ) : Fin 6 → ℝ := Fin.cons (-A*(1+u)^2)
  (fun i : Fin 5 => charges t i + if i = 3 then A else 0)

def data (A t u : ℝ) : Input 6 := (P u,Q A t u)

theorem continuous (A : ℝ) : Continuous (fun z : ℝ × ℝ => data A z.1 z.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [P,Fin.cons_zero]; fun_prop
    | succ j => simp only [P,Fin.cons_succ]; fun_prop
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp only [Q,Fin.cons_zero]; fun_prop
  | succ j =>
    simp only [Q,Fin.cons_succ]
    exact ((((continuous_apply j).comp varying).comp continuous_fst).add continuous_const)

theorem old (i : Fin 5) : 1 ≤ dist 0 (sites i) ∧ dist 0 (sites i) ≤ 2 := by
  rw [radius]
  fin_cases i <;> norm_num [radii]

theorem distance (up : 0 ≤ u) : dist 0 (P u 0) = (1+u)*2 := by
  rw [P,Fin.cons_zero,dist_zero_left,norm_smul,Real.norm_of_nonneg
    (show 0 ≤ 1+u by linarith),← dist_zero_left,radius]
  rfl

theorem off (up : 0 ≤ u) (i : Fin 6) : (0:Space) ≠ P u i := by
  cases i using Fin.cases with
  | zero => exact dist_pos.mp (by rw [distance up]; positivity)
  | succ j => simpa only [P,Fin.cons_succ] using RayBiasSites.off j

theorem injective (up : 0 < u) : Function.Injective (P u) := by
  have ne (i : Fin 5) : P u 0 ≠ P u i.succ := by
    apply mt (congrArg (dist (0:Space)))
    rw [distance up.le,P,Fin.cons_succ]
    linarith only [up,(old i).2]
  intro i j eq
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact False.elim (ne _ eq)
  · exact False.elim (ne _ eq.symm)
  simp only [P,Fin.cons_succ] at eq
  rw [RayBiasSites.inj eq]

theorem active (ap : 0 < A) (short : t < 1/16) (up : 0 ≤ u) (i : Fin 6) :
    Q A t u i ≠ 0 := by
  cases i using Fin.cases with
  | zero =>
    rw [Q,Fin.cons_zero]
    exact mul_ne_zero (neg_ne_zero.mpr ap.ne') (by positivity)
  | succ j =>
    rw [Q,Fin.cons_succ]
    apply ne_of_gt
    exact add_pos_of_pos_of_nonneg (pos short j) (by split <;> positivity)

theorem net (A t : ℝ) : ∑ i, Q A t 0 i = 31/8 - 2*t := by
  rw [Fin.sum_univ_succ]
  simp only [Q,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib]
  rw [Fin.sum_univ_five]
  norm_num [charges,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  ring

theorem field_sum (A t u : ℝ) (x : Space) :
    field (P u) (Q A t u) x = field sites (charges t) x +
      (A / dist x (sites 3)^3) • (x-sites 3) +
      (-A*(1+u)^2 / dist x (P u 0)^3) • (x-P u 0) := by
  rw [field,Fin.sum_univ_succ,field]
  simp only [weight,Q,Fin.cons_zero,Fin.cons_succ,P]
  rw [add_comm]
  congr 1
  simp only [add_div,add_smul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (3 : Fin 5)]
  · simp
  · intro i _ hi
    simp [hi]
  simp

theorem identical (A t : ℝ) : field (P 0) (Q A t 0) = field sites (charges t) := by
  funext x
  rw [field_sum]
  simp [P,neg_div]

theorem zero (A t : ℝ) (up : 0 ≤ u) : field (P u) (Q A t u) 0 = 0 := by
  have live : 1+u ≠ 0 := by positivity
  rw [field_sum,RayBiasSites.zero,distance up,radius (3:Fin 5),
    show radii 3 = 2 from rfl,P,Fin.cons_zero]
  rw [zero_sub,zero_sub,← smul_neg,smul_smul,zero_add,← add_smul]
  convert zero_smul ℝ (-(sites 3)) using 2
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairSplit
