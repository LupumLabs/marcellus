import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDrift
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentField

/-! # One signed approximation pays every transport plan

A plan may be chosen after the observation and after the rational
model. Each moved strength is charged at the nearer endpoint to
order four, independently of the number of edges, shared endpoints
or repetition of bases. The unmoved array may be identically zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesTransport

open RaySeriesFrame RaySeriesDrift RaySignedPair RayRationalFrame RayMomentField
open Resolution.SplitScale RaySeriesPower Finset
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {f : Chart n} {a : Key n} {x : Space}
  {q : Fin n → ℝ} {T : RaySignedPlan.Plan n l}

theorem linear (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (r : Row n) (x : Space) :
    moment p q f r x = ∑ i, q i * kernel p f x r.1 r.2 i := by
  rw [moment,term]
  exact sum_congr rfl fun i _ => by rw [factor,kernel,row]; ring

theorem transport (p : Fin n → Space) (q : Fin n → ℝ) (T : RaySignedPlan.Plan n l)
    (f : Chart n) (r : Row n) (x : Space) :
    moment p (RaySignedPlan.add q T) f r x - moment p q f r x =
      ∑ j, T.strength j * (kernel p f x r.1 r.2 (T.left j) -
        kernel p f x r.1 r.2 (T.right j)) := by
  rw [linear,linear]
  simp only [RaySignedPlan.add,add_mul,sum_mul,sum_add_distrib,add_sub_cancel_left]
  rw [sum_comm]
  simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]

theorem signed [NeZero n] (cone : Fits p f x) (q : Fin n → ℝ)
    (T : RaySignedPlan.Plan n l) (r : Row n) :
    |moment p (RaySignedPlan.add q T) f r x - moment p q f r x| ≤
      490 * gap p x * edges p T x 3 := by
  have g : gap p x = dist x (p f.1) :=
    le_antisymm (nearest p x f.1) (le_inf' _ _ fun i _ => cone.near i)
  rw [transport,edges,mul_sum,g]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun j _ => ?_
  have pos (i) := cone.pos.trans_le (cone.lower.trans (cone.near i))
  have rp : 0 < radius x (p (T.left j)) (p (T.right j)) := lt_min (pos _) (pos _)
  have change := shift cone rp (min_le_left ..) (min_le_right ..) r.1 r.2
  rw [abs_mul,← mul_div_assoc,le_div_iff₀ (pow_pos rp _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left change (abs_nonneg _)).trans_eq (by ring)

theorem sharper [NeZero n] (h : Ready p (RaySignedPlan.add q T) a x) :
    pivot p (RaySignedPlan.add q T) a x ≤
      gap p x * (10 * slope p q x + 490 * edges p T x 3) := by
  let r := a.2.1
  rw [RaySeries.max_eq h]
  have low := (RaySeriesScale.bound q h.cone r).trans
    (mul_le_mul_of_nonneg_left (RayRationalField.upper q h.cone) (by norm_num))
  have high := signed h.cone q T r
  have le := abs_sub_le (moment p (RaySignedPlan.add q T) a.1 r x)
    (moment p q a.1 r x) 0
  rw [sub_zero,sub_zero] at le
  exact le.trans ((add_le_add high low).trans_eq (by ring))

theorem simultaneous [NeZero n] (p : Fin n → Space) (Q : Fin n → ℝ) (d : ℕ) :
    ∃ M : Key n → JointApprox.Model (RaySeriesModel.Slot n),
      (∀ a, JointApprox.Low (M a) (2^16*n*(n+d+1))) ∧
      ∀ x, (∀ i, x ≠ p i) → Electrostatics.field p Q x ≠ 0 →
        ∃ a E, Ready p Q a x ∧ JointApprox.Fits (M a) (1/2^d) p Q x E ∧
          ∀ (m : ℕ) (q : Fin n → ℝ) (T : RaySignedPlan.Plan n m),
            RaySignedPlan.add q T = Q →
            JointProbe.ratio (M a).G x ≤
              gap p x * (10 * slope p q x + 490 * edges p T x 3) := by
  obtain ⟨M,low,ok⟩ := RaySeries.actual p Q d
  refine ⟨M,low,?_⟩
  intro y off nz
  obtain ⟨a,E,ready,fits,eq⟩ := ok y off nz
  refine ⟨a,E,ready,fits,?_⟩
  intro m q T hit
  rw [eq,← hit]
  exact sharper (hit.symm ▸ ready)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesTransport
