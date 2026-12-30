import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinJet

/-! # Both first arrivals on a strictly concave time graph

Two zeros separated by a positive value bracket its unique peak.
The open end of each incoming interval is the only point where
the scalar speed vanishes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinHill

open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {r a b z : ℝ} {f : ℝ → ℝ}

structure Bend (f : ℝ → ℝ) (r : ℝ) : Prop where
  cont : ContinuousOn f (Icc (-r) r)
  down : StrictAntiOn (deriv f) (Icc (-r) r)

structure Peak (f : ℝ → ℝ) (r z : ℝ) : Prop extends Bend f r where
  mem : z ∈ Icc (-r) r
  flat : deriv f z = 0

structure Breaks (f : ℝ → ℝ) (r : ℝ) : Prop where
  neg : f (-r) < 0
  pos : 0 < f 0
  endNeg : f r < 0

structure Pair (f : ℝ → ℝ) (r a b : ℝ) : Prop where
  left : a ∈ Icc (-r) r
  right : b ∈ Icc (-r) r
  low : a < 0
  high : 0 < b
  first : f a = 0
  last : f b = 0

theorem peak (hr : 0 < r) (d : Bend f r) (s : Breaks f r) :
    ∃ z, Peak f r z := by
  have h : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  obtain ⟨z,hz,hi⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h⟩ d.cont
  have pos : 0 < f z := s.pos.trans_le (hi h)
  have lo := hz.1.lt_of_ne (by rintro e; rw [← e] at pos; exact s.neg.not_gt pos)
  have up := hz.2.lt_of_ne (by rintro e; rw [e] at pos; exact s.endNeg.not_gt pos)
  exact ⟨z,d,hz,(hi.isLocalMax (Icc_mem_nhds lo up)).deriv_eq_zero⟩

theorem pair (hr : 0 < r) (d : Bend f r) (s : Breaks f r) :
    ∃ a b, Pair f r a b := by
  have l : -r ≤ 0 := by linarith
  have il : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc le_rfl hr.le
  have ir : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc l le_rfl
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc l (d.cont.mono il)
    (show (0:ℝ) ∈ Icc (f (-r)) (f 0) from ⟨s.neg.le,s.pos.le⟩)
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc' hr.le (d.cont.mono ir)
    (show (0:ℝ) ∈ Icc (f r) (f 0) from ⟨s.endNeg.le,s.pos.le⟩)
  exact ⟨a,b,il ha,ir hb,ha.2.lt_of_ne (by rintro rfl; exact s.pos.ne ea.symm),
    hb.1.lt_of_ne (by rintro e; rw [← e] at eb; exact s.pos.ne eb.symm),ea,eb⟩

namespace Peak

theorem rising (p : Peak f r z) : StrictMonoOn f (Icc (-r) z) := by
  have sub : Icc (-r) z ⊆ Icc (-r) r := Icc_subset_Icc le_rfl p.mem.2
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (p.cont.mono sub)
  rw [interior_Icc]
  intro x hx
  exact p.flat ▸ p.down (sub (Ioo_subset_Icc_self hx)) p.mem hx.2

theorem falling (p : Peak f r z) : StrictAntiOn f (Icc z r) := by
  have sub : Icc z r ⊆ Icc (-r) r := Icc_subset_Icc p.mem.1 le_rfl
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (p.cont.mono sub)
  rw [interior_Icc]
  intro x hx
  exact p.flat ▸ p.down p.mem (sub (Ioo_subset_Icc_self hx)) hx.1

theorem top (p : Peak f r z) {x : ℝ} (h : x ∈ Icc (-r) r) : f x ≤ f z := by
  rcases le_total x z with le|le
  · exact p.rising.monotoneOn ⟨h.1,le⟩ ⟨p.mem.1,le_rfl⟩ le
  exact p.falling.antitoneOn ⟨le_rfl,p.mem.2⟩ ⟨le,h.2⟩ le

theorem middle (p : Peak f r z) (s : Breaks f r) (q : Pair f r a b) : a < z ∧ z < b := by
  have h : 0 < r := q.high.trans_le q.right.2
  constructor
  · by_contra! bad
    have le := p.falling.antitoneOn ⟨bad,q.left.2⟩ ⟨bad.trans q.low.le,h.le⟩ q.low.le
    exact s.pos.not_ge (le.trans_eq q.first)
  by_contra! bad
  have le := p.rising.monotoneOn ⟨by linarith,q.high.le.trans bad⟩ ⟨q.right.1,bad⟩ q.high.le
  exact s.pos.not_ge (le.trans_eq q.last)

end Peak

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinHill
