import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairOutside

/-! # Every nearest choice sees the whole signed array

In the inner eighth, the distance cutoff around any nearest source
contains all six labels. The signed net is greater than one while
the unsigned slope includes the contribution of a unit charge.
Thus both physical scales have absolute size at least one sixteenth.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairGauge

open Electrostatics RayPairSplit RayPairSample RayPairOutside Resolution.SplitScale
open RaySplit RayAtlas RayClusterLoss Finset

set_option autoImplicit false
noncomputable section

variable {x : Space} {A t u B : ℝ} {i : Fin 6} {s : Finset (Fin 6)}

theorem radius (v : Valid A t u) (i : Fin 6) :
    1 ≤ dist 0 (P u i) ∧ dist 0 (P u i) ≤ 9/4 := by
  cases i using Fin.cases with
  | zero =>
    rw [distance v.sep.le]
    constructor <;> linarith only [v.sep,v.near]
  | succ j =>
    rw [P,Fin.cons_succ]
    exact ⟨(old j).1,(old j).2.trans (by norm_num)⟩

theorem whole (v : Valid A t u) (close : ‖x‖ < 1/8) (h : Layout (P u) x (P u i) s) :
    s = univ := by
  apply eq_univ_of_forall
  intro j
  by_contra miss
  have lt := h.far j (mem_compl.mpr miss)
  have a := dist_triangle 0 x (P u i)
  have c := dist_triangle (P u i) 0 (P u j)
  rw [dist_zero_left x] at a
  rw [dist_comm _ 0] at c
  linarith only [a,c,lt,close,(radius v i).1,(radius v j).2]

theorem upper (close : ‖x‖ < 1/8) (u : ℝ) :
    dist x (P u (Fin.succ (0:Fin 5))) ≤ 2 := by
  have h := dist_triangle x 0 (P u (Fin.succ (0:Fin 5)))
  rw [dist_zero_right,anchor] at h
  linarith

theorem unsigned (v : Valid A t u) (close : ‖x‖ < 1/8) :
    1/16 ≤ gap (P u) x * Conditioned.slope (P u) (Q A t u) x := by
  have low : 1/2 ≤ gap (P u) x := by
    apply le_inf'
    intro j _
    have d := dist_triangle 0 x (P u j)
    rw [dist_zero_left x] at d
    linarith only [d,close,(radius v j).1]
  have lower : 1/8 ≤ Conditioned.slope (P u) (Q A t u) x := by
    let k := Fin.succ (0:Fin 5)
    apply le_trans _ (single_le_sum (f := fun j => |Q A t u j| / dist x (P u j)^3)
      (fun _ _ => by positivity) (mem_univ k))
    have p : 0 < dist x (P u k) := (by norm_num : (0:ℝ) < 1/2).trans_le
      (low.trans (nearest (P u) x k))
    have one : Q A t u k = 1 := by
      simp [Q,k,RayBiasSites.charges,show (0:Fin 5) ≠ 3 by decide]
    rw [one,abs_one,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ dist_nonneg (upper close u) 3]
  exact (by norm_num : (1:ℝ)/16 = 1/2*(1/8)).trans_le
    (mul_le_mul low lower (by norm_num) (by positivity))

theorem signed (v : Valid A t u) (close : ‖x‖ < 1/8) (h : Layout (P u) x (P u i) s) :
    1/16 ≤ RayDipoleFee.scale (P u) (Q A t u) (P u i) s x := by
  have net : 1 < RayDipoleInside.net (Q A t u) s := by
    rw [whole v close h]
    exact v.net
  have d := pow_le_pow_left₀ dist_nonneg ((h.least _).trans (upper close u)) 2
  refine le_trans ?_ (le_max_left ..)
  rw [le_div_iff₀ (pow_pos h.pos _)]
  linarith only [d,net,le_abs_self (RayDipoleInside.net (Q A t u) s)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairGauge
