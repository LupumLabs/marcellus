import Mhd.Kyp.Hall.Locality.DefectFrontierLipschitzMix
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local Lipschitz continuity of the minimum rate

A witness at rate q with relative margin ε gives a closed interval of
radius ε/(8q) in the feasible contrast set. On this entire interval
the minimum rate has Lipschitz constant 4q²/ε. The argument allows nonunique optimal matrices.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
noncomputable section

open Mhd.HallCycle Filter Topology

variable {m R : ℕ} [NeZero (2*m)] {p : Prop} {c q ε : ℝ} {D : Storage m}

/-- A quantitative two-point estimate from one strictly feasible trial.
The same witness also certifies feasibility on the entire interval. -/
theorem Margin.two_point (h : Margin c q ε D) (hd : Local p R D)
    (hq : 0 < q) (he : 0 < ε) (hm : 3 ≤ m) :
    (∀ a, |a-c| ≤ ε/(8*q) → q ∈ weakSet p m R a) ∧
    ∀ a b, |a-c| ≤ ε/(8*q) → |b-c| ≤ ε/(8*q) →
      |sInf (weakSet p m R a) - sInf (weakSet p m R b)| ≤ 4*q^2/ε*|a-b| := by
  have ht (a : ℝ) (ha : |a-c| ≤ ε/(8*q)) : q ∈ weakSet p m R a :=
    ⟨hq,D,hd,(h.half hd.symm hq he ha).weak (by positivity)⟩
  refine ⟨ht,fun a b ha hb => ?_⟩
  have h₁ := (h.half hd.symm hq he ha).compare hd (by positivity) hm (c := b) ⟨q,ht b hb⟩
  have h₂ := (h.half hd.symm hq he hb).compare hd (by positivity) hm (c := a) ⟨q,ht a ha⟩
  rw [abs_sub_comm b a] at h₂
  have hs : 2*q^2/(ε/2) = 4*q^2/ε := by ring
  rw [hs] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

/-- At each feasible contrast a single relative margin supplies a local
Lipschitz certificate. This holds for any chosen rate above the minimum. -/
theorem lipschitz_certificate (hm : 3 ≤ m) (hn : (weakSet p m R c).Nonempty)
    (hq : sInf (weakSet p m R c) < q) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ a, |a-c| ≤ ε/(8*q) → q ∈ weakSet p m R a) ∧
      ∀ a b, |a-c| ≤ ε/(8*q) → |b-c| ≤ ε/(8*q) →
        |sInf (weakSet p m R a) - sInf (weakSet p m R b)| ≤ 4*q^2/ε*|a-b| := by
  obtain ⟨hp,D,hd,h⟩ := (intervals hm hn).2.symm.subset hq
  obtain ⟨ε,he,hε⟩ := strict_margin h
  exact ⟨ε,he,hε.two_point hd hp he hm⟩

/-- The minimum positive rate is locally Lipschitz in the contrast,
separately with and without a live preservation constraint. -/
theorem locally_lipschitz_minimum (hm : 3 ≤ m) (p : Prop) (R : ℕ) :
    LocallyLipschitzOn {c | (weakSet p m R c).Nonempty}
      (fun c => sInf (weakSet p m R c)) := by
  intro c hn
  change (weakSet p m R c).Nonempty at hn
  let q := sInf (weakSet p m R c) + 1
  have hq : sInf (weakSet p m R c) < q := by unfold q; linarith
  have hp := (attained hm hn).1.trans hq
  obtain ⟨ε,he,_,h⟩ := lipschitz_certificate hm hn hq
  refine ⟨⟨4*q^2/ε,by positivity⟩,Metric.closedBall c (ε/(8*q)),
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (by positivity)),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  rw [Metric.mem_closedBall,Real.dist_eq] at ha hb
  rw [Real.dist_eq,Real.dist_eq]
  exact h a b ha hb

end
end Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
