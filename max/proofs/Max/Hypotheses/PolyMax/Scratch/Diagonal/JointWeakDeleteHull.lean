import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteQuota

/-! # Passing to the exact limit of the moving components

Fix one anchor x. Intersect the closures over all positive margins.
The result is compact and preconnected. This argument allows the
limiting component to touch a pole. It requires no regularity of
a root on the limiting set or at any intermediate time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteHull

open Electrostatics Filter Set Topology
open JointWeakDeleteChord

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {u v : ℝ} {x y : Space}

def patch (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) (u : ℝ) :=
  closure (connectedComponentIn (sweep p q Q u) x)

def hull (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :=
  ⋂ u ∈ Ioi (0:ℝ), patch p q Q x u

theorem nested (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :
    Monotone (patch p q Q x) :=
  fun _ _ le => closure_mono (connectedComponentIn_mono x (JointWeakDeleteChord.mono _ _ _ le))

theorem mem : y ∈ hull p q Q x ↔ ∀ u > 0, y ∈ patch p q Q x u :=
  mem_iInter₂

theorem inside (hy : y ∈ hull p q Q x) (big : 0 < u) : y ∈ closure (sweep p q Q u) :=
  closure_mono (connectedComponentIn_subset _ _) ((mem.mp hy) u big)

theorem closed (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :
    IsClosed (hull p q Q x) :=
  isClosed_biInter fun _ _ => isClosed_closure

theorem finite_bound (p : Fin n → Space) (mass : (∑ k, q k) ≠ 0)
    (net : (∑ k, Q k) = ∑ k, q k) (x : Space) : IsCompact (hull p q Q x) :=
  (compact p mass net 1).of_isClosed_subset (closed _ _ _ _) (fun _ h => inside h zero_lt_one)

theorem capture (mass : (∑ k, q k) ≠ 0) (net : (∑ k, Q k) = ∑ k, q k)
    {V : Set Space} (op : IsOpen V) (sub : hull p q Q x ⊆ V) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), patch p q Q x u ⊆ V := by
  have small : ∀ᶠ u in 𝓝 (0:ℝ), ∀ y ∈ closure (sweep p q Q 1),
      y ∈ patch p q Q x u → y ∈ V := by
    apply (compact p mass net 1).eventually_forall_of_forall_eventually
    intro y _
    by_cases hy : y ∈ hull p q Q x
    · exact (continuousAt_snd.eventually (op.eventually_mem (sub hy))).mono fun _ a _ => a
    rw [mem] at hy
    push Not at hy
    obtain ⟨v,big,out⟩ := hy
    have c : IsClosed (patch p q Q x v) := isClosed_closure
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds big),
      continuousAt_snd.eventually (c.isOpen_compl.eventually_mem out)] with z near miss h
    exact (miss (nested p q Q x (show z.1 < v from near).le h)).elim
  filter_upwards [mem_nhdsWithin_of_mem_nhds small,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with u h sm y hy
  exact h y (closure_mono (connectedComponentIn_subset _ _)
    (nested p q Q x (show u < 1 from sm).le hy)) hy

theorem connected (mass : (∑ k, q k) ≠ 0) (net : (∑ k, Q k) = ∑ k, q k) (x : Space) :
    IsPreconnected (hull p q Q x) := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (closed _ _ _ _)).mpr
  intro U V cu cv cover sep
  obtain ⟨A,B,oa,ob,ua,vb,apart⟩ := normal_separation cu cv sep
  obtain ⟨u,big,h⟩ := Filter.nonempty_of_mem (inter_mem
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))
    (capture mass net (oa.union ob) (cover.trans (union_subset_union ua vb))))
  have pre : IsPreconnected (patch p q Q x u) :=
    isPreconnected_connectedComponentIn.closure
  have all : hull p q Q x ⊆ patch p q Q x u := fun _ hy => (mem.mp hy) u big
  rcases isPreconnected_iff_subset_of_disjoint.mp pre A B oa ob h
      (by rw [apart.inter_eq,inter_empty]) with first | second
  · exact Or.inl fun y hy => (cover hy).resolve_right fun bad =>
      Set.disjoint_left.mp apart (first (all hy)) (vb bad)
  exact Or.inr fun y hy => (cover hy).resolve_left fun bad =>
    Set.disjoint_left.mp apart (ua bad) (second (all hy))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteHull
