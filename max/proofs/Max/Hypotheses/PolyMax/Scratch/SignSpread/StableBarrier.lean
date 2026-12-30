import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableCompact
import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableStop

/-! # Closed space-time windows robust under arbitrary small moves

First secure the wall for an interval around the reference time and
then select the last slice strictly inside the empty side. The last
slice is fixed before perturbation. No common spatial or temporal
radius is asserted for unrelated singular points.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableBarrier

open Electrostatics Set Filter Topology Metric StableChart StableCompact StableStop Transport

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {i : Fin n} {t : unitInterval} {z : Space}
  {R : ℝ} {S : Set unitInterval}

theorem after (trace : TraceReversal.Local A.1 A.2 i z t 1 R) :
    ∀ᶠ s in 𝓝[>] t, ∀ y ∈ ball z R, ¬ Equilibrium A.1 (move A.2 i s) y := by
  unfold TraceReversal.Local at trace
  filter_upwards [trace.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s e lt
  have neg : 1 * ((t:ℝ)-(s:ℝ)) < 0 := by rw [one_mul]; exact sub_neg.mpr lt
  have empty : TraceReversal.physical A.1 A.2 i s R z = ∅ := by
    apply encard_eq_zero.mp
    exact e.2.trans (by rw [if_neg (not_lt_of_ge neg.le),if_pos neg])
  intro y hy eq
  exact (show y ∉ TraceReversal.physical A.1 A.2 i s R z by simp [empty]) ⟨hy,eq⟩

theorem trap (lt : t < 1) (hs : S ∈ 𝓝 t)
    (off : ∀ y ∈ closedBall z R, ∀ j, y ≠ A.1 j)
    (clear : ∀ y ∈ sphere z R, ¬ Equilibrium A.1 (move A.2 i t) y)
    (trace : TraceReversal.Local A.1 A.2 i z t 1 R) :
    ∃ a b, Icc a b ∈ 𝓝 t ∧ Icc a b ⊆ S ∧
      ∀ᶠ B in 𝓝 A, Window B.1 B.2 i a b z R := by
  have wall := avoid (A := A) (i := i) (t := t) (isCompact_sphere z R)
    (fun y hy => off y (sphere_subset_closedBall hy)) clear
  obtain ⟨U,ua,T,tt,sub⟩ := mem_nhds_prod_iff.mp wall
  obtain ⟨a,c,_,near,within⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem tt hs)
  haveI : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,lt⟩
  obtain ⟨b,empty,bc,gt⟩ := ((after (A := A) trace).and
    ((Filter.Eventually.filter_mono nhdsWithin_le_nhds near).and self_mem_nhdsWithin)).exists
  have endpt : ∀ y ∈ closedBall z R, ¬ Equilibrium A.1 (move A.2 i b) y := by
    intro y hy
    rcases (mem_closedBall.mp hy).lt_or_eq with l|e
    · exact empty y (mem_ball.mpr l)
    exact sub (show (A,b) ∈ U ×ˢ T from
      ⟨mem_of_mem_nhds ua,(within bc).1⟩) y (mem_sphere.mpr e)
  have last := avoid (A := A) (i := i) (t := b) (isCompact_closedBall z R) off endpt
  have cap : Icc a b ⊆ T ∩ S := (Icc_subset_Icc_right bc.2).trans within
  refine ⟨a,b,?_,cap.trans inter_subset_right,?_⟩
  · exact mem_of_superset (inter_mem near (Iic_mem_nhds (show t < b from gt)))
      fun _ h => ⟨h.1.1,h.2⟩
  have atb : Continuous (fun a : P n => (a,b)) := by fun_prop
  filter_upwards [ua,away (A := A) (isCompact_closedBall z R) off,
    (atb.continuousAt (x := A)).eventually last] with B hB safe final
  exact ⟨safe,fun s sb => sub (show (B,s) ∈ U ×ˢ T from ⟨hB,(cap sb).1⟩),final⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableBarrier
