import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairGauge

/-! # Actual starts reach the low-signal region across a common strip

Choose the radius and field cutoffs, the angular strip and a maximum
level K in advance. A large enough split works. Then arbitrarily small
positive t followed by arbitrarily small positive u give distinct sites
and the same single regular zero for every direction tested.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairReach

open Electrostatics RayPairSample RayPairSplit RayPairQuiet RayExposeExtend
open RayAngle RayBiasReach RayDirection RayAtlas Set Metric Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

variable {A t u B δ η : ℝ} {K : ℕ}

def tiny (p : Fin 6 → Space) (q : Fin 6 → ℝ) (B δ : ℝ) :=
  {x | ‖x‖ < 1/8 ∧ ‖x‖ < δ ∧ ‖field p q x‖ < δ ∧ B * ‖field p q x‖ < 1/16}

theorem measurable (p : Fin 6 → Space) (q : Fin 6 → ℝ) (B δ : ℝ) :
    MeasurableSet (tiny p q B δ) := by
  have hf := (RayReached.field_measurable p q).norm
  exact (measurableSet_lt measurable_norm measurable_const).inter
    ((measurableSet_lt measurable_norm measurable_const).inter
      ((measurableSet_lt hf measurable_const).inter
        (measurableSet_lt (measurable_const.mul hf) measurable_const)))

theorem radius (A B : ℝ) (small : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ v in 𝓝 (data A 0 0),
      ∀ x : Space, ‖x‖ < R → x ∈ tiny v.1 v.2 B δ := by
  have norm : ContinuousAt (fun v : Input 6 × Space => ‖v.2‖) (data A 0 0,0) :=
    continuousAt_snd.norm
  have force : ContinuousAt (fun v : Input 6 × Space => ‖field v.1.1 v.1.2 v.2‖)
      (data A 0 0,0) :=
    (RayExposeExtend.smooth (RayPairSplit.off le_rfl) (Q A 0 0)).continuousAt.norm
  have zero : field (P 0) (Q A 0 0) 0 = 0 := RayPairSplit.zero A 0 le_rfl
  have h : ∀ᶠ v : Input 6 × Space in 𝓝 (data A 0 0,0), v.2 ∈ tiny v.1.1 v.1.2 B δ :=
    (norm.eventually (gt_mem_nhds (by simp))).and
      ((norm.eventually (gt_mem_nhds (by simpa))).and
        ((force.eventually (gt_mem_nhds (by simpa only [data,zero,norm_zero]))).and
          ((continuousAt_const.mul force).eventually
            (gt_mem_nhds (by norm_num [data,zero])))))
  obtain ⟨R,pos,ok⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨R,pos,?_⟩
  filter_upwards [ball_mem_nhds (data A 0 0) pos] with v hv x hx
  apply ok (y := (v,x))
  rw [Prod.dist_eq,max_lt_iff,dist_zero_right]
  exact ⟨hv,hx⟩

structure Patch (A t u : ℝ) (K : ℕ) (B δ η : ℝ) : Prop where
  valid : Valid A t u
  quiet : Quiet K (P u) (Q A t u)
  hit : ∀ a ∈ strip η, ∃ x, Accessible (dir a) valid.sample x ∧
    x ∈ tiny (P u) (Q A t u) B δ

theorem actual (K : ℕ) (B : ℝ) (small : 0 < δ) (up : 0 < η) :
    ∀ᶠ A in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), Patch A t u K B δ η := by
  filter_upwards [baseline K,eventually_gt_atTop (0:ℝ)] with A quiet ap
  obtain ⟨R,rp,ok⟩ := radius A B small
  have h := (stable quiet).and (ok.and (RayPairShield.strip A up rp))
  filter_upwards [RayPairSample.actual ap,transfer h] with t valid near
  filter_upwards [valid,near] with u v data
  obtain ⟨q,short,all⟩ := data
  refine ⟨v,q,fun a ha => ?_⟩
  obtain ⟨x,hit,xr⟩ := RayBiasShield.inside v.inj v.active v.sample 0 rfl
    (RayAngle.live a) (all a ha)
  exact ⟨x,hit,short _ xr⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairReach
