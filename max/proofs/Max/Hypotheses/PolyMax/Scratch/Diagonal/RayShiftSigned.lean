import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCorrection

/-! # The full pivot compared with all signed movement plans

The anchor may carry the full observed signal. Its difference
from this signal costs at most the nearest distance times the
signed transport budget. Consequently a relative small-field
threshold on the pivot transfers to any later signed plan.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSigned

open Electrostatics RayRationalFrame RayShiftPivot RayShiftNodes RayShiftAnchor
open RayShiftCorrection RaySignedPair RayMomentField Resolution.SplitScale Finset
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {f : Chart n}
  {x : Space} {a : Key n} {T : RaySignedPlan.Plan n l} {F : ℝ}

def loss (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (x : Space) (k : Fin 3) :=
  field p q x k - anchor p q f k x

theorem linear (h : Fits p f x) (q : Fin n → ℝ) (k : Fin 3) :
    loss p q f x k = ∑ i, q i * kernel p f x k i := by
  rw [loss,field,WithLp.ofLp_sum,Finset.sum_apply,anchor,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hp := RayShiftFrame.positive h.pos i
  have rp := rpos h i
  simp only [kernel,row,cut,RayShiftNodes.rate,if_true,PiLp.smul_apply,smul_eq_mul,weight]
  field_simp

theorem transport (h : Fits p f x) (q : Fin n → ℝ) (T : RaySignedPlan.Plan n l)
    (k : Fin 3) :
    loss p (RaySignedPlan.add q T) f x k - loss p q f x k =
      ∑ j, T.strength j * (kernel p f x k (T.left j) - kernel p f x k (T.right j)) := by
  rw [linear h,linear h]
  simp only [RaySignedPlan.add,add_mul,sum_mul,sum_add_distrib,add_sub_cancel_left]
  rw [sum_comm]
  simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]

variable [NeZero n]

theorem moved (h : Fits p f x) (q : Fin n → ℝ) (T : RaySignedPlan.Plan n l) (k : Fin 3) :
    |loss p (RaySignedPlan.add q T) f x k - loss p q f x k| ≤
      83 * gap p x * edges p T x 3 := by
  rw [transport h,edges,mul_sum,RayShiftTransport.nearest_eq h]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun j _ => ?_
  have rp : 0 < radius x (p (T.left j)) (p (T.right j)) := lt_min (rpos h _) (rpos h _)
  have change := signed h rp (min_le_left ..) (min_le_right ..) k
  rw [abs_mul,← mul_div_assoc,le_div_iff₀ (pow_pos rp _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left change (abs_nonneg _)).trans_eq (by ring)

theorem fixed (h : Fits p f x) (q : Fin n → ℝ) (k : Fin 3) :
    |loss p q f x k| ≤ 14 * gap p x * slope p q x := by
  rw [linear h,Conditioned.slope,mul_sum,RayShiftTransport.nearest_eq h]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,← mul_div_assoc,le_div_iff₀ (pow_pos (rpos h _) _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (small h i k) (abs_nonneg _)).trans_eq (by ring)

theorem charge (h : Fits p f x) (eq : RaySignedPlan.add q T = Q) (k : Fin 3) :
    |anchor p Q f k x| ≤ |field p Q x k| +
      gap p x * (14 * slope p q x + 83 * edges p T x 3) := by
  have a := abs_sub_le (loss p Q f x k) (loss p q f x k) 0
  rw [sub_zero,sub_zero] at a
  have b := moved h q T k
  rw [eq] at b
  have e : anchor p Q f k x = field p Q x k - loss p Q f x k := by simp [loss]
  conv_lhs => rw [e]
  apply (abs_sub ..).trans
  exact add_le_add le_rfl (a.trans ((add_le_add b (fixed h q k)).trans_eq (by ring)))

theorem upper (h : Ready p Q a x) (cap : ∀ k, |field p Q x k| ≤ F)
    (eq : RaySignedPlan.add q T = Q) :
    pivot p Q a x ≤ F + gap p x * (225 * slope p q x + 907875 * edges p T x 3) := by
  rw [max_eq h]
  rcases tag : a.2.2.1 with k|r
  · refine (charge h.cone eq k).trans (add_le_add (cap k) ?_)
    have gp : 0 < gap p x := (RayShiftTransport.nearest_eq h.cone).symm ▸ rpos h.cone a.1.1
    have sp : 0 ≤ slope p q x := sum_nonneg fun _ _ => by positivity
    have ep : 0 ≤ edges p T x 3 := sum_nonneg fun _ _ => by
      unfold radius
      positivity
    gcongr <;> norm_num
  have hi := RayShiftTransport.ceiling h.cone (RayShiftGrid.small a.2.1) q T r
  rw [eq] at hi
  exact hi.trans (le_add_of_nonneg_left ((abs_nonneg _).trans (cap 0)))

theorem convert (h : Ready p Q a x) (cap : ∀ k, |field p Q x k| ≤ field p Q x 0)
    (eq : RaySignedPlan.add q T = Q) (A : ℝ) (test : A * field p Q x 0 ≤ pivot p Q a x) :
    (A-1) * field p Q x 0 ≤ gap p x * (225 * slope p q x + 907875 * edges p T x 3) := by
  linarith only [test,upper h cap eq]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSigned
