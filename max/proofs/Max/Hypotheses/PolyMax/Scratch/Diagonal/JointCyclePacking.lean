import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleCut

/-! # Removing a bounded number of edges to obtain a circulation

A common bound b on the net flow across every cut pays for all
edges into a sink. Deleting those edges preserves the same bound.
Repeat on the remainder of a largest balanced family.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCyclePacking

open JointCycleCut Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {E V : Type*} {s t : E → V} {F G : Finset E} {b : ℕ}

theorem split [DecidableEq E] (s : E → V) (h : G ⊆ F) (P : V → Prop) :
    count s (F \ G) P + count s G P = count s F P := by
  have eq : (F \ G).filter (fun e => P (s e)) =
      (F.filter fun e => P (s e)) \ (G.filter fun e => P (s e)) := by
    ext e
    simp only [mem_filter,mem_sdiff]
    tauto
  unfold count
  rw [eq,card_sdiff_add_card_eq_card (filter_subset_filter _ h)]

theorem le_count {P Q : V → Prop} (h : ∀ x ∈ F, P (s x) → x ∈ G ∧ Q (s x)) :
    count s F P ≤ count s G Q :=
  card_le_card fun x hx => mem_filter.mpr (h x (mem_filter.mp hx).1 (mem_filter.mp hx).2)

theorem count_full {P : V → Prop} (h : ∀ x ∈ F, P (s x)) : count s F P = F.card :=
  congrArg card (filter_eq_self.mpr h)

theorem sink [DecidableEq V] (h : Budget s t F b) {v : V}
    (live : v ∈ F.image t) (last : v ∉ F.image s) :
    ∃ G ⊂ F, F.card ≤ G.card + b ∧ (G.image t).card < (F.image t).card ∧ Budget s t G b := by
  let G := F.filter fun e => t e ≠ v
  have sub : G ⊆ F := filter_subset ..
  obtain ⟨e,he,hv⟩ := mem_image.mp live
  have out (x) (hx : x ∈ F) : s x ≠ v := fun eq => last (mem_image.mpr ⟨x,hx,eq⟩)
  have price := h (· ≠ v)
  have full : count s F (· ≠ v) = F.card := count_full out
  have left : count t F (· ≠ v) = G.card := by
    apply congrArg card
    ext x
    simp [G]
  rw [full,left] at price
  refine ⟨G,(ssubset_iff_of_subset sub).mpr ⟨e,he,fun m => (mem_filter.mp m).2 hv⟩,price,
    card_lt_card ((ssubset_iff_of_subset (image_mono t sub)).mpr ⟨v,?_,?_⟩),?_⟩
  · exact mem_image.mpr ⟨e,he,hv⟩
  · intro bad
    obtain ⟨x,hx,eq⟩ := mem_image.mp bad
    exact (mem_filter.mp hx).2 eq
  intro P
  let Q := fun x => P x ∧ x ≠ v
  have lower : count s G P ≤ count s F Q := by
    exact le_count (fun x hx h => ⟨sub hx,h,out x (sub hx)⟩)
  have upper : count t F Q ≤ count t G P := by
    exact le_count (fun _ hx h => ⟨mem_filter.mpr ⟨hx,h.2⟩,h.1⟩)
  exact lower.trans ((h Q).trans (Nat.add_le_add_right upper _))

theorem forest [DecidableEq V] (h : Budget s t F b)
    (bare : ∀ G ⊆ F, G.Nonempty → ¬ Balanced s t G) :
    F.card ≤ (F.image t).card * b := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ne
    · simp
    by_cases sub : F.image t ⊆ F.image s
    · obtain ⟨G,hG,nz,good⟩ := circuit ne sub
      exact (bare G hG nz good).elim
    obtain ⟨v,live,last⟩ := not_subset.mp sub
    obtain ⟨G,less,removed,dec,bound⟩ := sink h live last
    have small := ih G less bound (fun A ha => bare A (ha.trans less.1))
    apply removed.trans
    exact (Nat.add_le_add_right small b).trans ((Nat.succ_mul _ b).symm.le.trans
      (Nat.mul_le_mul_right b dec))

theorem pack [DecidableEq E] [DecidableEq V] (h : Budget s t F b) :
    ∃ G ⊆ F, Balanced s t G ∧ (F \ G).card ≤ (F.image t).card * b := by
  let A := F.powerset.filter (Balanced s t)
  have z : ∅ ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => by simp [count]⟩
  obtain ⟨G,hG,high⟩ := A.exists_max_image card ⟨∅,z⟩
  obtain ⟨sub,good⟩ := mem_filter.mp hG
  have le := mem_powerset.mp sub
  have cost : Budget s t (F \ G) b := by
    intro P
    have := split s le P
    have := split t le P
    have := good P
    have := h P
    omega
  refine ⟨G,le,good,(forest cost ?_).trans (Nat.mul_le_mul_right _ (card_le_card
    (image_mono t sdiff_subset)))⟩
  intro H inc nz yes
  have dis : Disjoint G H := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (inc hy)).2 hx
  have sum (u : E → V) (P) : count u (G ∪ H) P = count u G P + count u H P := by
    unfold count
    rw [filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset ..) (filter_subset ..) dis)]
  have ext : G ∪ H ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset le (inc.trans sdiff_subset)),fun P => ?_⟩
    rw [sum,sum,good P,yes P]
  have size := high _ ext
  rw [card_union_of_disjoint dis] at size
  have := card_pos.mpr nz
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCyclePacking
