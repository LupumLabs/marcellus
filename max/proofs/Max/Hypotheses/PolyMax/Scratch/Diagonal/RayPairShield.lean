import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairSplit

/-! # The same compact barrier while site positions vary

Start with a field rejecting all small nonnegative heights in a
compact family of directions. Sites may coincide at that limit.
One input neighborhood yields the desired radius bound simultaneously
for all the directions, with no common truncation radius required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairShield

open Electrostatics SignSpread.FoldParameter RayExposeExtend RayBiasCurve
open RayBiasTrap RayBiasShield RayBiasReach RayPairSplit RayAngle
open Metric Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {d : Space} {r R η : ℝ}

theorem variation {y : X} (off : ∀ i, y.2 ≠ p i) (q : Fin n → ℝ) (d : Space) :
    ContinuousAt (fun a : (Input n × Space) × X => force a.1.1.1 a.1.1.2 a.1.2 a.2)
      (((p,q),d),y) := by
  have c : ContinuousAt (fun z : Input n × Space => field z.1.1 z.1.2 z.2)
      ((p,q),y.2) := (RayExposeExtend.smooth off q).continuousAt
  have a : ContinuousAt (fun z : (Input n × Space) × X => (z.1.1,z.2.2))
      (((p,q),d),y) := continuousAt_fst.fst.prodMk continuousAt_snd.snd
  have b : ContinuousAt (fun z : (Input n × Space) × X => z.2.1 • z.1.2)
      (((p,q),d),y) := continuousAt_snd.fst.smul continuousAt_fst.snd
  exact (c.comp (f := fun z : (Input n × Space) × X => (z.1.1,z.2.2)) a).sub b

theorem stay (wall : blocked p q d r) (off : ∀ y ∈ shell r, ∀ i, y.2 ≠ p i) :
    ∀ᶠ a : Input n × Space in 𝓝 ((p,q),d), blocked a.1.1 a.1.2 a.2 r := by
  have compact : IsCompact (shell r) :=
    (isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_fst)
  let U (a : Input n × Space) (y : X) := force a.1.1 a.1.2 a.2 y ≠ 0
  have h (y) (hy : y ∈ shell r) :
      ∀ᶠ z : (Input n × Space) × X in 𝓝 (((p,q),d),y), U z.1 z.2 :=
    (variation (off y hy) q d).eventually_ne (wall y hy)
  exact compact.eventually_forall_of_forall_eventually (P := U) h

theorem protect (away : ∀ i, 1 ≤ dist 0 (p i)) (base : Reject p q d) (pos : 0 < R) :
    ∀ᶠ a : Input n × Space in 𝓝 ((p,q),d), Protected a.1.1 a.1.2 a.2 R := by
  have off (i) := dist_pos.mp (zero_lt_one.trans_le (away i))
  obtain ⟨r,rp,short,tight,wall⟩ := (RayBiasShield.protect off base pos).self_of_nhds
  have safe (y) (hy : y ∈ shell r) (i) : y.2 ≠ p i := by
    have le : dist y.2 0 ≤ r := by
      have h := mem_sphere.mp hy.1
      rw [Prod.dist_eq] at h
      exact (le_max_right ..).trans_eq h
    intro eq
    rw [eq,dist_comm] at le
    exact short.not_ge ((away i).trans le)
  filter_upwards [stay wall safe] with a ha
  exact ⟨r,rp,short,tight,ha⟩

theorem radius (i : Fin 6) : 1 ≤ dist 0 (P 0 i) ∧ dist 0 (P 0 i) ≤ 2 := by
  cases i using Fin.cases with
  | zero => rw [distance le_rfl]; norm_num
  | succ j => simpa only [P,Fin.cons_succ] using old j

theorem strip (A : ℝ) (high : 0 < η) (small : 0 < R) :
    ∀ᶠ w : Input 6 in 𝓝 (data A 0 0), ∀ a ∈ RayBiasReach.strip η,
      Protected w.1 w.2 (dir a) R := by
  have cd : Continuous dir := by unfold dir; fun_prop
  have compact : IsCompact (dir '' RayBiasReach.strip η) :=
    (isCompact_Icc.prod isCompact_Icc).image cd
  have reject (d) (hd : d ∈ dir '' RayBiasReach.strip η) :
      Reject (P 0) (Q A 0 0) d := by
    obtain ⟨a,ha,rfl⟩ := hd
    unfold Reject force
    rw [identical]
    exact RayBiasReach.reject (high.trans_le ha.2.1)
  have good : ∀ᶠ w : Input 6 in 𝓝 (data A 0 0),
      ∀ d ∈ dir '' RayBiasReach.strip η, Protected w.1 w.2 d R :=
    compact.eventually_forall_of_forall_eventually
      (fun d hd => protect (fun i => (radius i).1) (reject d hd) small)
  filter_upwards [good] with w h
  exact fun _ ha => h _ (mem_image_of_mem dir ha)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairShield
