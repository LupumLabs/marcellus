import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendPath
import Max.Hypotheses.PolyMax.SignSpread.StableCompact
import Max.Hypotheses.PolyMax.Challenge.Stability

/-! # A compact barrier gives actual loss

The regular component starts inside the chosen compact box.
Its maximal time in the closure is attained. It cannot leave through
the sides or reach the final time slice. No fold or global regularity
of the intervening fields is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendGuard

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set
open BranchPairsRaySendPath

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {a : Data n} {i j : Fin n} {x : Space} {b ε : ℝ} {K : Set Space}

def clear (a : Data n) (i j : Fin n) (b : ℝ) (K : Set Space) :=
  ∀ s ∈ Icc (0:ℝ) b, ∀ y ∈ K, (∀ k, y ≠ a.1 k) ∧
    (field a.1 (mix a.2 i j s) y = 0 → s < b ∧ y ∈ interior K)

def force (i j : Fin n) (w : Data n × ℝ × Space) :=
  field w.1.1 (mix w.1.2 i j w.2.1) w.2.2

theorem smooth {w : Data n × ℝ × Space} (off : ∀ k, w.2.2 ≠ w.1.1 k) (i j : Fin n) :
    ContinuousAt (force i j) w := by
  let F (a : Data n × ℝ × Space) := ((a.1.1,mix a.1.2 i j a.2.1),a.2.2)
  have ct : Continuous F := by
    unfold F mix
    have cm : Continuous (fun q : Fin n → ℝ => merge q i j) := by
      apply continuous_pi
      intro k
      simp only [merge,RaySignedPlan.add,edge,Fin.sum_univ_one]
      split_ifs <;> fun_prop
    fun_prop
  exact (Challenge.joint_smooth (mix w.1.2 i j w.2.1) off).continuousAt.comp
    (f := F) ct.continuousAt

theorem stable (ck : IsCompact K) (h : clear a i j b K) :
    ∀ᶠ c in 𝓝 a, clear c i j b K := by
  let test (w : Data n × ℝ × Space) := (∀ k, w.2.2 ≠ w.1.1 k) ∧
    (force i j w = 0 → w.2.1 < b ∧ w.2.2 ∈ interior K)
  suffices ∀ᶠ c in 𝓝 a, ∀ z ∈ Icc (0:ℝ) b ×ˢ K, test (c,z) from
    this.mono fun _ hc s hs y hy => hc (s,y) ⟨hs,hy⟩
  apply SignSpread.StableCompact.uniform (test := test) (isCompact_Icc.prod ck)
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  obtain ⟨off,guard⟩ := h s hs y hy
  refine Eventually.and (eventually_all.mpr fun k => ?_) ?_
  · exact (continuous_snd.snd.continuousAt.ne_iff_eventually_ne
      ((continuous_apply k).comp continuous_fst.fst).continuousAt).mp (off k)
  by_cases zero : force i j (a,s,y) = 0
  · obtain ⟨lt,inside⟩ := guard zero
    exact ((continuous_snd.fst.continuousAt.eventually (gt_mem_nhds lt)).and
      (continuous_snd.snd.continuousAt.eventually (isOpen_interior.eventually_mem inside))).mono
        fun _ h _ => h
  exact ((smooth (w := (a,s,y)) off i j).eventually_ne zero).mono fun _ h z => (h z).elim

theorem stop (cp : IsCompact K) (h : clear a i j b K) (bp : 0 < b) (be : b ≤ ε)
    (bs : b ≤ 1) (root : Nondegenerate a.1 a.2 x) (inside : x ∈ K) :
    Loses a.1 a.2 i j x ε := by
  let V : Set unitInterval := {t | (t:ℝ) ≤ b}
  let U : Set unitInterval := {t | (t:ℝ) < b}
  have cv : IsCompact V := (isClosed_le continuous_subtype_val continuous_const).isCompact
  have op : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
  let S := arc root i j
  have cn : IsPreconnected S :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have contact (z : unitInterval × Space) (hit : z ∈ closure S)
      (mem : z ∈ V ×ˢ K) :
      Equilibrium a.1 (along a.2 i j z.1) z.2 ∧ z ∈ U ×ˢ interior K := by
    obtain ⟨off,guard⟩ := h z.1 ⟨z.1.2.1,mem.1⟩ z.2 mem.2
    have ct : Continuous (fun u : unitInterval × Space => (a,(u.1:ℝ),u.2)) := by fun_prop
    have eq : force i j (a,(z.1:ℝ),z.2) = 0 := by
      by_contra ne
      have away := ct.continuousAt.eventually
        ((smooth (w := (a,(z.1:ℝ),z.2)) off i j).eventually_ne ne)
      obtain ⟨_,⟨v,_,rfl⟩,bad⟩ := ((mem_closure_iff_frequently.mp hit).and_eventually away).exists
      exact bad v.property.1.2
    exact ⟨⟨off,eq⟩,guard eq⟩
  have base := initial root i j
  have sub : U ×ˢ interior K ⊆ V ×ˢ K := fun z hh =>
    ⟨le_of_lt (show (z.1:ℝ) < b from hh.1),interior_subset hh.2⟩
  have enclosure := closure_minimal sub (cv.prod cp).isClosed
  have cap : S ⊆ U ×ˢ interior K :=
    cn.subset_of_closure_inter_subset (op.prod isOpen_interior)
      ⟨_,base,(contact _ (subset_closure base) ⟨bp.le,inside⟩).2⟩
      (fun z hz => (contact z (subset_closure hz.2) (enclosure hz.1)).2)
  have inK := (closure_mono cap).trans enclosure
  have compact := (cv.prod cp).of_isClosed_subset isClosed_closure inK
  obtain ⟨⟨t,y⟩,lim,top⟩ := compact.exists_isMaxOn ⟨_,subset_closure base⟩
    continuous_fst.continuousOn
  obtain ⟨eq,lt,_⟩ := contact _ lim (inK lim)
  have early : t < 1 := (show (t:ℝ) < b from lt).trans_le bs
  obtain ⟨tp,sing,range⟩ := max_time lim early (fun _ hu => top hu)
  exact ⟨root,t,y,tp,lt_of_lt_of_le lt be,early,eq,sing,lim,range⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendGuard
