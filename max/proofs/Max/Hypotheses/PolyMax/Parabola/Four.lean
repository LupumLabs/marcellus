import Max.Hypotheses.PolyMax.Parabola.Turn
import Max.Hypotheses.PolyMax.Projective.Level.Cut

/-! # Four charges on the parabola

With four nodes the weights that kill 1, t and t² form a line. Two
solutions of the three rows then have proportional values at the nodes
and lie in one pencil with the nodal quartic. Its cubic coefficient is
minus the sum of the parameters. If the sum is not zero there is at most
one physical quartic. If it is zero the nodal quartic moves every
physical quartic to first order inside the rows, so every equilibrium
off the plane is degenerate.
-/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments Finset

variable {t c : Fin 4 → ℝ} {Q R : ℝ[X]} {x : Space}

/-- Two solutions of the three rows have proportional values at the four nodes. -/
theorem node_values (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0)
    (hQ : Q ∈ Phase.rows t c (3/2) 2 3) (hR : R ∈ Phase.rows t c (3/2) 2 3) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ j, Q.eval (t j) = κ * R.eval (t j) := by
  obtain ⟨-,-,posQ,rowsQ⟩ := hQ
  obtain ⟨-,-,posR,rowsR⟩ := hR
  have pQ (j) : 0 < Q.eval (t j) ^ (3/2 : ℝ) := Real.rpow_pos_of_pos (posQ _) _
  have pR (j) : 0 < R.eval (t j) ^ (3/2 : ℝ) := Real.rpow_pos_of_pos (posR _) _
  let w : Fin 4 → ℝ := fun j => c j / Q.eval (t j) ^ (3/2 : ℝ)
  let z : Fin 4 → ℝ := fun j => c j / R.eval (t j) ^ (3/2 : ℝ)
  have w0 : w 0 ≠ 0 := div_ne_zero (nz 0) (pQ 0).ne'
  let ρ := z 0 / w 0
  have prop : (fun j => z j - ρ * w j) = 0 := by
    refine Level.vanish (d := 3) inj (fun m hm => ?_) (S := univ.erase 0) (by simp)
      fun j hj => ?_
    · calc ∑ j, (z j - ρ * w j) * t j ^ m
          = ∑ j, c j * t j ^ m / R.eval (t j) ^ (3/2 : ℝ) -
              ρ * ∑ j, c j * t j ^ m / Q.eval (t j) ^ (3/2 : ℝ) := by
            rw [mul_sum,← sum_sub_distrib]
            exact sum_congr rfl fun j _ => by
              simp only [w,z]
              ring
        _ = 0 := by rw [rowsQ m hm,rowsR m hm,mul_zero,sub_zero]
    · have first : j = 0 := by simpa using hj
      simp [first,ρ,w0]
  have eq (j) : Q.eval (t j) ^ (3/2 : ℝ) = ρ * R.eval (t j) ^ (3/2 : ℝ) := by
    have h : c j / R.eval (t j) ^ (3/2 : ℝ) - ρ * (c j / Q.eval (t j) ^ (3/2 : ℝ)) = 0 :=
      congrFun prop j
    have a := (pQ j).ne'
    have b := (pR j).ne'
    have scaled : c j * (Q.eval (t j) ^ (3/2 : ℝ) - ρ * R.eval (t j) ^ (3/2 : ℝ)) =
        (c j / R.eval (t j) ^ (3/2 : ℝ) - ρ * (c j / Q.eval (t j) ^ (3/2 : ℝ))) *
          (R.eval (t j) ^ (3/2 : ℝ) * Q.eval (t j) ^ (3/2 : ℝ)) := by
      field_simp
    rw [h,zero_mul] at scaled
    exact sub_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_left (nz j))
  have hρ : 0 < ρ := by
    have h : ρ = Q.eval (t 0) ^ (3/2 : ℝ) / R.eval (t 0) ^ (3/2 : ℝ) := by
      rw [eq 0,mul_div_assoc,div_self (pR 0).ne',mul_one]
    rw [h]
    exact div_pos (pQ 0) (pR 0)
  have back {y : ℝ} (hy : 0 < y) : (y ^ (3/2 : ℝ)) ^ (2/3 : ℝ) = y := by
    rw [← Real.rpow_mul hy.le]
    norm_num
  refine ⟨ρ ^ (2/3 : ℝ),Real.rpow_pos_of_pos hρ _,fun j => ?_⟩
  rw [← back (posQ (t j)),eq j,Real.mul_rpow hρ.le (pR j).le,back (posR (t j))]

private theorem nodal_natDegree (t : Fin 4 → ℝ) : (Lagrange.nodal univ t).natDegree = 4 := by
  rw [Lagrange.natDegree_nodal]
  rfl

private theorem nodal_lead (t : Fin 4 → ℝ) : (Lagrange.nodal univ t).coeff 4 = 1 := by
  have lead := (Lagrange.nodal_monic (s := univ) (v := t)).coeff_natDegree
  rwa [nodal_natDegree] at lead

/-- The cubic coefficient of the nodal quartic is minus the sum of the parameters. -/
theorem nodal_cubic (t : Fin 4 → ℝ) : (Lagrange.nodal univ t).coeff 3 = -∑ j, t j :=
  prod_X_sub_C_coeff_card_pred univ t (by simp)

/-- Monic quartics with proportional values at the four nodes lie in one
pencil with the nodal quartic. -/
theorem pencil (inj : Function.Injective t) (mQ : Q.Monic) (dQ : Q.natDegree = 4)
    (mR : R.Monic) (dR : R.natDegree = 4) {κ : ℝ}
    (val : ∀ j, Q.eval (t j) = κ * R.eval (t j)) :
    Q = C κ * R + C (1-κ) * Lagrange.nodal univ t := by
  rw [← sub_eq_zero]
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := univ) (v := t)
    inj.injOn ?_ fun j _ => ?_
  · rw [card_univ,Fintype.card_fin,degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul]
    rcases hm.lt_or_eq with gt | rfl
    · rw [coeff_eq_zero_of_natDegree_lt (dQ.trans_lt gt),
        coeff_eq_zero_of_natDegree_lt (dR.trans_lt gt),
        coeff_eq_zero_of_natDegree_lt ((nodal_natDegree t).trans_lt gt)]
      ring
    · have lQ := mQ.coeff_natDegree
      have lR := mR.coeff_natDegree
      rw [dQ] at lQ
      rw [dR] at lR
      rw [lQ,lR,nodal_lead]
      ring
  · rw [eval_sub,eval_add,eval_mul,eval_mul,eval_C,eval_C,
      Lagrange.eval_nodal_at_node (mem_univ j),val j]
    ring

/-- Four nonzero charges at distinct parameters that do not sum to zero
have at most one physical quartic. -/
theorem four_unique (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (sum : ∑ j, t j ≠ 0) :
    (physical t c).encard ≤ 1 := by
  refine Set.encard_le_one_iff.mpr fun Q R hQ hR => ?_
  obtain ⟨κ,-,val⟩ := node_values inj nz hQ.1 hR.1
  have line := pencil inj hQ.1.1 hQ.1.2.1 hR.1.1 hR.1.2.1 val
  have cubic := congrArg (fun P => P.coeff 3) line
  simp only [coeff_add,coeff_C_mul,hQ.2.1,hR.2.1,nodal_cubic,mul_zero,zero_add] at cubic
  have unit : κ = 1 := by
    have h : (1-κ) * ∑ j, t j = 0 := by linarith
    linarith [(mul_eq_zero.mp h).resolve_right sum]
  rw [line,unit,sub_self,C_0,zero_mul,add_zero,C_1,one_mul]

/-- They have at most two equilibria off the plane of the parabola. -/
theorem four_bound (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (sum : ∑ j, t j ≠ 0) :
    (outside t c).encard ≤ 2 := by
  rw [outside_count]
  calc 2 * (physical t c).encard ≤ 2 * 1 := mul_le_mul_right (four_unique inj nz sum) 2
    _ = 2 := mul_one 2

/-- When the four parameters sum to zero every equilibrium off the plane is
degenerate. The strengths are arbitrary. -/
theorem four_degenerate (sum : ∑ j, t j = 0) (h : x ∈ outside t c) :
    ¬HasNondegenerateHessianAt (potential c (site ∘ t)) x := by
  intro nd
  obtain ⟨-,⟨-,-,pos,rows⟩,-,-⟩ := mem_outside_iff.mp h
  have small : (Lagrange.nodal univ t - quartic x).natDegree ≤ 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    obtain ⟨mQ,dQ⟩ := shape x
    have lQ := mQ.coeff_natDegree
    rw [dQ] at lQ
    rw [coeff_sub]
    obtain rfl | rfl | gt : m = 3 ∨ m = 4 ∨ 4 < m := by omega
    · rw [nodal_cubic,sum,neg_zero,cubic_zero,sub_zero]
    · rw [nodal_lead,lQ,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt ((nodal_natDegree t).trans_lt gt),
        coeff_eq_zero_of_natDegree_lt (dQ.trans_lt gt),sub_zero]
  have flat : ∀ m < 3,
      Level.drift t c (3/2) (quartic x) (Lagrange.nodal univ t - quartic x) m = 0 := by
    intro m hm
    have term (j : Fin 4) :
        c j * (Lagrange.nodal univ t - quartic x).eval (t j) * t j ^ m /
            (quartic x).eval (t j) ^ ((3/2 : ℝ) + 1) =
          -(c j * t j ^ m / (quartic x).eval (t j) ^ (3/2 : ℝ)) := by
      have p := (Real.rpow_pos_of_pos (pos (t j)) (3/2)).ne'
      have q := (pos (t j)).ne'
      rw [eval_sub,Lagrange.eval_nodal_at_node (mem_univ j),zero_sub,Real.rpow_add_one q]
      field_simp
    rw [Level.drift,sum_congr rfl fun j _ => term j,sum_neg_distrib,rows m hm,neg_zero,mul_zero]
  have zero := (hessian_iff_drift h).mp nd _ small flat
  have at0 := pos (t 0)
  rw [← sub_eq_zero.mp zero,Lagrange.eval_nodal_at_node (mem_univ 0)] at at0
  exact lt_irrefl _ at0

/-- Four charges on the parabola whose equilibria off the plane are all
nondegenerate have at most two of them. -/
theorem four_regular (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0)
    (nd : ∀ x ∈ outside t c, HasNondegenerateHessianAt (potential c (site ∘ t)) x) :
    (outside t c).encard ≤ 2 := by
  by_cases sum : ∑ j, t j = 0
  · have none : outside t c = ∅ :=
      Set.eq_empty_of_forall_notMem fun x h => four_degenerate sum h (nd x h)
    rw [none,Set.encard_empty]
    exact zero_le
  · exact four_bound inj nz sum

end
end Max.Hypotheses.PolyMax.Parabola
