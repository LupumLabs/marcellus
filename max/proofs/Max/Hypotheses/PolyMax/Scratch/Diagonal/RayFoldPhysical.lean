import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSlope
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSlim

/-! # A single test at a physical critical point pays the entire ball

The eligibility test is expressed in the actual first derivative and
cubic. It imposes no restriction on the spatial force, the signs, or
the number and orientation of angular sheets. In particular the cap
includes critical positions that themselves fail the eligibility test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPhysical

open Electrostatics Conditioned Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayFoldSignal RayFoldChord RayFoldSlim RayAtlas Metric Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n L b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e : Space} {C : ℝ} {S : Set Space}

theorem patch (h : Data p q c L C e) (sub : S ⊆ closedBall c (reach p c L))
    (crit : ∀ x ∈ S, Discriminant.critical p q x) :
    ∃ k, Slim p q S k (16*reach p c L) (RayFoldSlope.gain p q c L) := by
  obtain ⟨k,pick⟩ := RayFoldAxis.largest h.signal.axis.1
  have rp := reach_pos h.off L
  have sp := slope_pos h.active h.off
  refine ⟨k,by positivity,by unfold RayFoldSlope.gain; positivity,?_,?_,?_⟩
  · intro x hx y hy
    linarith only [RayFoldSlope.length (sub hx) (sub hy)]
  · intro x hx y hy
    exact RayFoldSlope.stretch h (sub hx) (sub hy) (crit x hx) (crit y hy)
  intro x hx
  have near := mem_closedBall.mp (sub hx)
  rw [dist_comm] at near
  obtain ⟨a,axis,small⟩ := RayFoldAxis.tilt h.active h.off h.signal near (crit x hx)
  exact ⟨a,axis,RayFoldAxis.broad h.signal pick small,fun _ hy =>
    RayFoldSlope.normal h.active h.off (sub hx) (sub hy) axis⟩

theorem local_charge (h : Data p q c L C e) (sub : S ⊆ closedBall c (reach p c L))
    (legal : S ⊆ Domain p q) (A : Atlas S) : RayApart.charge p q S ≤ 24576 := by
  obtain ⟨k,test⟩ := patch h sub (fun _ hx => (legal hx).1)
  exact charge test legal A

theorem local_mass (h : Data p q c L C e) (legal : S ⊆ Domain p q) (A : Atlas S) :
    RaySpatial.mass p q A (closedBall c (reach p c L)) ≤ 24576 := by
  rw [RaySpatial.apply A legal measurableSet_closedBall]
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  exact local_charge h inter_subset_right (inter_subset_left.trans legal)
    (RayIntegral.trim A inter_subset_left (ms.inter measurableSet_closedBall))

structure Constants (C : ℝ) (b : ℕ) : Prop where
  pos : 0 < C
  cap : RayClusterHessian.Cap C
  shift : C ≤ 2^b
  change : ∀ {N : ℕ} [NeZero N] {u : Fin N → Space} {w : Fin N → ℝ} {x : Space}
    {k : ℕ}, (∃ i, w i ≠ 0) → (∀ i, x ≠ u i) → ∀ y, dist x y ≤ reach u x k →
      2^k * (gap u x * ‖H u w y - H u w x‖) ≤ C * slope u w x

theorem universal : ∃ C b, Constants C b := by
  obtain ⟨D,one,cap⟩ := RayClusterHessian.uniform
  obtain ⟨B,ctl⟩ := BranchCuspBounds.uniform
  obtain ⟨b,le⟩ := pow_unbounded_of_one_lt (max D B) (by norm_num : (1:ℝ) < 2)
  refine ⟨max D B,b,lt_of_lt_of_le (one_pos.trans_le one) (le_max_left ..),
    RayClusterHessian.mono cap (le_max_left ..),le.le,?_⟩
  intro N _ u w x k active off y hy
  exact ((ctl active off k).changeH y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (slope_pos active off).le)

theorem localize (hc : Constants C b) (active : ∃ i, q i ≠ 0) (h : passes p q L c) :
    ∃ e, Data p q c (L+b) C e := by
  obtain ⟨crit,e,ok⟩ := h
  have v := raise active crit.1 ok hc.shift
  refine ⟨e,v,active,crit.1,fun z hz => ?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ) < 2^(L+b) by positivity)
    (gap_pos crit.1))
  linarith only [hc.change active crit.1 z hz,v.rise]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPhysical
