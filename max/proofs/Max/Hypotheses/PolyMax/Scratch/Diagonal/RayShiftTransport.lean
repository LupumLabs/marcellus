import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftDrift

/-! # One signed charge estimate for all grid choices

The comparison uses the unmoved absolute slope plus the signed
transfer charge at inverse fourth order. The plan, observation and
chosen moment are independent inputs. Every fixed cone with its
shift computes both sides of the linear identity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftTransport

open RayRationalFrame RayShiftFrame RayShiftNodes RayShiftMoment RayShiftDrift
open RaySignedPair RayMomentField Resolution.SplitScale RaySeriesPower Finset
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {f : Chart n} {x : Space} {β : ℝ}

theorem linear (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n)
    (β : ℝ) (r : Row n) (x : Space) :
    moment p q f β r x = ∑ i, q i * kernel p f β x r.1 r.2 i := by
  rw [moment,term,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [coeff,kernel,row,RayShiftDecay.delta,if_true,Bool.false_eq_true,if_false]
  ring

theorem transport (p : Fin n → Space) (q : Fin n → ℝ) (T : RaySignedPlan.Plan n l)
    (f : Chart n) (β : ℝ) (r : Row n) (x : Space) :
    moment p (RaySignedPlan.add q T) f β r x - moment p q f β r x =
      ∑ j, T.strength j * (kernel p f β x r.1 r.2 (T.left j) -
        kernel p f β x r.1 r.2 (T.right j)) := by
  rw [linear,linear]
  simp only [RaySignedPlan.add,add_mul,sum_mul,sum_add_distrib,add_sub_cancel_left]
  rw [sum_comm]
  simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]

variable [NeZero n]

theorem nearest_eq (h : Fits p f x) : gap p x = dist x (p f.1) :=
  le_antisymm (nearest ..) (le_inf' _ _ fun i _ => h.near i)

theorem moved (h : Fits p f x) (sm : Small β) (q : Fin n → ℝ)
    (T : RaySignedPlan.Plan n l) (r : Row n) :
    |moment p (RaySignedPlan.add q T) f β r x - moment p q f β r x| ≤
      907875 * gap p x * edges p T x 3 := by
  rw [transport,edges,mul_sum,nearest_eq h]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun j _ => ?_
  have rp : 0 < radius x (p (T.left j)) (p (T.right j)) := lt_min (rpos h _) (rpos h _)
  have change := signed h sm rp (min_le_left ..) (min_le_right ..) r.1 r.2
  rw [abs_mul,← mul_div_assoc,le_div_iff₀ (pow_pos rp _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left change (abs_nonneg _)).trans_eq (by ring)

theorem absolute (h : Fits p f x) (sm : Small β) (q : Fin n → ℝ) (r : Row n) :
    |moment p q f β r x| ≤ 225 * gap p x * slope p q x := by
  rw [linear,Conditioned.slope,mul_sum,nearest_eq h]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,← mul_div_assoc,le_div_iff₀ (pow_pos (rpos h _) _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (small h sm i r.1 r.2) (abs_nonneg _)).trans_eq (by ring)

theorem ceiling (h : Fits p f x) (sm : Small β) (q : Fin n → ℝ)
    (T : RaySignedPlan.Plan n l) :
    Ceiling p (RaySignedPlan.add q T) f β x
      (gap p x * (225 * slope p q x + 907875 * edges p T x 3)) := by
  intro r
  have le := abs_sub_le (moment p (RaySignedPlan.add q T) f β r x)
    (moment p q f β r x) 0
  rw [sub_zero,sub_zero] at le
  exact le.trans ((add_le_add (moved h sm q T r) (absolute h sm q r)).trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftTransport
