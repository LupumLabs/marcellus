import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCoord
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderLift

/-! # Follow the signed section from an original root

The comparison balls have a common radius for all donors at a given
base point. The implicit function theorem applies through time zero.
This supplies no lower bound on the physical time available.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSection

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set Filter Topology
open JointWeakDeleteSpine JointMixedSliceMap JointMixedSliceGain JointMixedSliceSpeed
open JointMixedSliceBarrier JointOrderScale JointOrderCoord

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {K : Set Space} {x u : Space} {k : Axis}

def Solves (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ) (x u : Space) :=
  ‖u‖ ≤ limit p x (m+1) ∧ model p q Q k (base p q Q x) u = 0

theorem zero (h : x ∈ zone p q Q k m) (root : Equilibrium p q x) :
    Solves p q Q k m x 0 := by
  refine ⟨by rw [norm_zero]; exact (mul_pos (frac_pos _) (gap_pos h.1.1)).le,?_⟩
  simpa [model,atPoint,base,load] using root.2

theorem interior (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (h : x ∈ zone p q Q k m) (hu : Solves p q Q k m x u) : ‖u‖ < limit p x (m+1) := by
  have good := safety h.1.1 live act
  have strong : Strong p q (Q-q) x k (scaleTime p q (Q-q) x) (m+1) := h.2.le
  have eq : load q Q 0 = q := by simp [load]
  have safe' : Safe p (load q Q 0) (Q-q) x (slope p q x / slope p (Q-q) x)
      (scaleTime p q (Q-q) x) := by rwa [eq]
  exact strict safe' (by rwa [eq]) (by rw [eq]; exact h.1) hu.1 hu.2

theorem one (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (h : x ∈ zone p q Q k m) (root : Equilibrium p q x) : ∃! u, Solves p q Q k m x u := by
  have good := safety h.1.1 live act
  have strong : Strong p q (Q-q) x k (scaleTime p q (Q-q) x) (m+1) := h.2.le
  have eq : load q Q 0 = q := by simp [load]
  have safe' : Safe p (load q Q 0) (Q-q) x (slope p q x / slope p (Q-q) x)
      (scaleTime p q (Q-q) x) := by rwa [eq]
  exact ⟨0,zero h root,fun u hu => JointMixedSliceBarrier.unique safe'
    (by rwa [eq]) (by rw [eq]; exact root.2) hu.1 hu.2⟩

theorem section_exists (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (cp : IsCompact K) (pc : IsPreconnected K) (sub : K ⊆ zone p q Q k m)
    (hx : x ∈ K) (root : Equilibrium p q x) :
    ∃ g : K → Space, Continuous g ∧ ∀ y u, Solves p q Q k m y.val u ↔ g y = u := by
  haveI := isCompact_iff_compactSpace.mp cp
  haveI := isPreconnected_iff_preconnectedSpace.mp pc
  let V := fun y : K => base p q Q y.val
  let size := fun y : K => limit p y.val (m+1)
  have cv : Continuous V := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (continuousAt_const.prodMk_nhds continuous_subtype_val.continuousAt).prodMk_nhds
      ((cont (sub y.property).1.1 act q).comp continuous_subtype_val.continuousAt)
  have cs : Continuous size := continuous_const.mul
    ((RayLayers.gap_cont p).comp continuous_subtype_val)
  apply JointOrderLift.lift (fun y : K => Solves p q Q k m y.val) _ _ ⟨x,hx⟩
    (one live act (sub hx) root)
  · obtain ⟨y,_,best⟩ := isCompact_univ.exists_isMaxOn ⟨⟨x,hx⟩,mem_univ _⟩ cs.continuousOn
    refine (isCompact_univ.prod (isCompact_closedBall (0:Space) (size y))).of_isClosed_subset
      (isClosed_iff_frequently.mpr ?_) ?_
    · rintro ⟨z,u⟩ freq
      have bound : ‖u‖ ≤ size z :=
        isClosed_iff_frequently.mp (isClosed_le continuous_snd.norm (cs.comp continuous_fst)) _
          (freq.mono fun _ h => h.1)
      have off := (control live act (sub z.property) bound).1
      have ct : ContinuousAt (fun w : K × Space => model p q Q k (V w.1) w.2) (z,u) :=
        (smooth k off q Q).continuousAt.comp (x := (z,u))
          (g := Function.uncurry (model p q Q k)) (f := fun w : K × Space => (V w.1,w.2))
          (((cv.comp continuous_fst).prodMk continuous_snd).continuousAt)
      refine ⟨bound,?_⟩
      exact isClosed_singleton.mem_of_frequently_of_tendsto
        (freq.mono fun _ h => h.2) ct
    rintro ⟨z,u⟩ h
    exact ⟨mem_univ _,by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact h.1.trans (best (mem_univ z))⟩
  intro y u hu
  obtain ⟨off,reg⟩ := control live act (sub y.property) hu.1
  obtain ⟨f,fu,cf,ok,uniq⟩ := JetPersistence.persistence_unique_at (smooth k off q Q) hu.2 reg
  have cg : ContinuousAt (f ∘ V) y := cf.comp (f := V) cv.continuousAt
  have close : ‖(f ∘ V) y‖ < size y := by
    change ‖f (base p q Q y.val)‖ < _
    rw [fu]
    exact interior live act (sub y.property) hu
  refine ⟨f ∘ V,fu,cg,?_,?_⟩
  · filter_upwards [cg.norm.eventually_lt cs.continuousAt close,
      cv.continuousAt.eventually ok] with z small valid
    exact ⟨small.le,valid.1⟩
  have ct : Continuous (fun w : K × Space => (V w.1,w.2)) :=
    (cv.comp continuous_fst).prodMk continuous_snd
  filter_upwards [ct.continuousAt.eventually uniq] with w yes h
  exact yes.mp h.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSection
