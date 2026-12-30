import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Zorn

/-! # Minimal compact connections and cuts with at most one point

Inside a compact connected witness joining two points, take a minimal
such witness. If two closed pieces cover it, meet in at most one point
and the second contains both ends, the second already contains the
whole witness. This needs neither a path nor a parametrization.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedContinuum

open Set Topology Filter

set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {a b : X} {K A B : Set X}

omit [T2Space X] in
private theorem cut (pc : IsPreconnected K) (closed : IsClosed K)
    (left : IsClosed A) (right : IsClosed B) (cover : K ⊆ A ∪ B)
    (small : (K ∩ (A ∩ B)).Subsingleton) : IsPreconnected (K ∩ B) := by
  have aux (U V : Set X) (cu : IsClosed U) (cv : IsClosed V)
      (sub : K ∩ B ⊆ U ∪ V) (dis : Disjoint U V)
      (empty : ∀ x ∈ K ∩ (A ∩ B), x ∉ V) : K ∩ B ⊆ U ∨ K ∩ B ⊆ V := by
    have all : K ⊆ (A ∪ U) ∪ (B ∩ V) := by
      intro x hx
      rcases cover hx with h|h
      · exact .inl (.inl h)
      rcases sub ⟨hx,h⟩ with k|k
      · exact .inl (.inr k)
      exact .inr ⟨h,k⟩
    have sep : K ∩ ((A ∪ U) ∩ (B ∩ V)) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,(h|h),hb,hv⟩
      · exact empty x ⟨hx,h,hb⟩ hv
      exact disjoint_left.mp dis h hv
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp pc _ _
        (left.union cu) (right.inter cv) all sep with l|r
    · refine .inl fun x hx => (sub hx).resolve_right fun v => ?_
      exact empty x ⟨hx.1,(l hx.1).resolve_right fun u => disjoint_left.mp dis u v,hx.2⟩ v
    exact .inr fun x hx => (r hx.1).2
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (closed.inter right)).mpr
  intro U V cu cv sub dis
  by_cases h : ∃ x ∈ K ∩ (A ∩ B), x ∈ V
  · obtain ⟨x,hx,v⟩ := h
    exact (aux V U cv cu (by rwa [union_comm]) dis.symm
      fun y hy u => disjoint_left.mp dis ((small hy hx) ▸ u) v).symm
  exact aux U V cu cv sub dis fun x hx v => h ⟨x,hx,v⟩

private theorem nested [NormalSpace X] {c : Set (Set X)} (nonempty : c.Nonempty)
    (chain : IsChain (· ⊆ ·) c) (cp : ∀ T ∈ c, IsCompact T)
    (pc : ∀ T ∈ c, IsPreconnected T) : IsPreconnected (⋂₀ c) := by
  haveI : Nonempty c := nonempty.to_subtype
  have cl : IsClosed (⋂₀ c) := isClosed_sInter fun T hT => (cp T hT).isClosed
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed cl).mpr
  intro U V cu cv cover dis
  obtain ⟨P,Q,op,oq,up,vq,apart⟩ := normal_separation cu cv dis
  have get : ∃ T ∈ c, T ⊆ P ∪ Q := by
    by_contra! fail
    let F (T : c) := T.val ∩ (P ∪ Q)ᶜ
    have directed : Directed (· ⊇ ·) F := by
      intro T S
      rcases chain.total T.property S.property with h|h
      · exact ⟨T,Subset.rfl,inter_subset_inter h Subset.rfl⟩
      exact ⟨S,inter_subset_inter h Subset.rfl,Subset.rfl⟩
    have inhabited (T : c) : (F T).Nonempty := by
      obtain ⟨x,hx,no⟩ := not_subset.mp (fail T.val T.property)
      exact ⟨x,hx,no⟩
    have compact (T : c) : IsCompact (F T) :=
      (cp _ T.property).inter_right (op.union oq).isClosed_compl
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F directed inhabited compact (fun T => (compact T).isClosed)
    have all : x ∈ ⋂₀ c := mem_sInter.mpr fun T hT => (mem_iInter.mp hx ⟨T,hT⟩).1
    exact (mem_iInter.mp hx (Classical.arbitrary c)).2 (union_subset_union up vq (cover all))
  obtain ⟨T,hT,sub⟩ := get
  rcases IsPreconnected.subset_or_subset op oq apart sub (pc T hT) with l|r
  · exact .inl fun x hx => (cover hx).resolve_right fun v =>
      disjoint_left.mp apart (l (mem_sInter.mp hx T hT)) (vq v)
  exact .inr fun x hx => (cover hx).resolve_left fun u =>
    disjoint_left.mp apart (up u) (r (mem_sInter.mp hx T hT))

structure MinimalJoin (a b : X) (K : Set X) : Prop where
  compact : IsCompact K
  con : IsPreconnected K
  first : a ∈ K
  last : b ∈ K
  least : ∀ T ⊆ K, IsCompact T → IsPreconnected T → a ∈ T → b ∈ T → K ⊆ T

theorem extract [NormalSpace X] (cp : IsCompact K) (pc : IsPreconnected K)
    (ha : a ∈ K) (hb : b ∈ K) : ∃ T ⊆ K, MinimalJoin a b T := by
  let W := {T : Set X | IsCompact T ∧ IsPreconnected T ∧ a ∈ T ∧ b ∈ T}
  have test : ∀ c ⊆ W, IsChain (· ⊆ ·) c → c.Nonempty → ∃ T ∈ W, ∀ S ∈ c, T ⊆ S := by
    intro c sub ch ne
    obtain ⟨S,hS⟩ := ne
    have all (T) (hT : T ∈ c) : ⋂₀ c ⊆ T := fun _ h => mem_sInter.mp h _ hT
    have compact (T) (hT : T ∈ c) : IsCompact T := (sub hT).1
    exact ⟨_,⟨(compact S hS).of_isClosed_subset
      (isClosed_sInter fun T hT => (compact T hT).isClosed) (all S hS),
      nested ⟨_,hS⟩ ch compact (fun _ hT => (sub hT).2.1),
      mem_sInter.mpr fun _ h => (sub h).2.2.1,mem_sInter.mpr fun _ h => (sub h).2.2.2⟩,all⟩
  obtain ⟨T,sub,⟨c,p,h,k⟩,least⟩ :=
    zorn_superset_nonempty W test K ⟨cp,pc,ha,hb⟩
  exact ⟨T,sub,c,p,h,k,fun _ st ct pt ht kt => least ⟨ct,pt,ht,kt⟩ st⟩

theorem MinimalJoin.keep (m : MinimalJoin a b K)
    (left : IsClosed A) (right : IsClosed B) (cover : K ⊆ A ∪ B)
    (small : (K ∩ (A ∩ B)).Subsingleton) (ha : a ∈ B) (hb : b ∈ B) : K ⊆ B :=
  (m.least _ inter_subset_left (m.compact.inter_right right)
    (cut m.con m.compact.isClosed left right cover small) ⟨m.first,ha⟩ ⟨m.last,hb⟩).trans
      inter_subset_right

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedContinuum
