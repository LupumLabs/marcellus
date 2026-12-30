import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScales

/-! # A simultaneous budget at all selected transfer precisions -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScalePrice

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointMixedStar
open JointMixedNetwork JointMixedRegions JointMixedScales
open scoped Classical

set_option autoImplicit false
noncomputable section

theorem labels :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → I ⊆ senders j →
      ∀ (T : Finset Space) (k : ℕ) (S : Tests), ∃ A : Finset (Mark n),
        (∀ a, ∀ e ∈ pairs p q j T I, incident p q j T S a e → a ∈ A) ∧
        (∑ a ∈ A, cap n k a) ≤ k*T.card + I.card * (K*n) * cost S := by
  obtain ⟨K,inv⟩ := inventory
  refine ⟨K,?_⟩
  intro n _ p q j I r big hi T k S
  have data (a : ℕ × ℕ) (i) (h : i ∈ I) := inv (p := p) (r.prepared.active i)
    (show Directed q i j from ⟨(Finset.mem_erase.mp (hi h)).1,big i⟩) a.1
  choose! A size mem using data
  let B (a : ℕ × ℕ) : Finset (Edge n) := I.sigma (A a)
  let Z : Finset (Tag n) := S.sigma B
  refine ⟨T.disjSum Z,?_,?_⟩
  · intro a e he use
    cases a with
    | inl x =>
      exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mp
        (show x ∈ JointMixedMinority.starts T e.2 from use)).1
    | inr z =>
      obtain ⟨hz,eq,w,_,s,hw⟩ := (show atFold p q j S z e from use)
      have h : z.2.1 ∈ I := eq ▸ (Finset.mem_sigma.mp he).1
      exact Finset.inr_mem_disjSum.mpr (Finset.mem_sigma.mpr
        ⟨hz,Finset.mem_sigma.mpr ⟨h,(mem z.1 _ h _).mpr ⟨w,s,hw⟩⟩⟩)
  have bd (a : ℕ × ℕ) : (B a).card ≤ I.card * (K*n*(a.1+1)^3) := by
    rw [show B a = I.sigma (A a) from rfl,Finset.card_sigma]
    exact (Finset.sum_le_sum (size a)).trans_eq (by rw [Finset.sum_const,smul_eq_mul])
  rw [Finset.sum_disjSum]
  change (∑ _x ∈ T, k) + (∑ z ∈ Z, z.1.2) ≤ _
  rw [Finset.sum_const,smul_eq_mul,mul_comm T.card]
  apply Nat.add_le_add_left
  unfold Z cost
  rw [Finset.sum_sigma,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  change (∑ _e ∈ B a, a.2) ≤ _
  rw [Finset.sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right a.2 (bd a)).trans_eq (by ring)

/-- The same thinning argument works on a prescribed subfamily.
No removed edge needs to be introduced again. -/
theorem extend_on :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → I ⊆ senders j →
      ∀ (T : Finset Space) (k : ℕ) (S : Tests), ∀ {β : Type}
        (P : β → Finset (Edge n) → Edge n → Prop) (fee : β → ℕ) (B : Finset β),
        (∀ b, ∀ U V : Finset (Edge n), U ⊆ V → ∀ e, P b U e → P b V e) →
        (∀ b, ∀ e ∈ pairs p q j T I, P b (pairs p q j T I) e → b ∈ B) →
        ∀ G ⊆ pairs p q j T I, ∃ F ⊆ G, AtScales p q j T I k S F ∧
          JointMixedPatterns.Dense P fee F ∧
          G.card ≤ F.card + (k*T.card + I.card * (K*n) * cost S + ∑ b ∈ B, fee b) := by
  obtain ⟨K,all⟩ := labels
  obtain ⟨L,once⟩ := JointMixedQuiet.price
  refine ⟨K+L,?_⟩
  intro n _ p q j I r big hi T k S β P fee B mono extra G inc
  obtain ⟨A,cover,pay⟩ := all r big hi T k S
  let U := S.biUnion (JointMixedQuiet.seen p q j T I)
  let V := G \ U
  let Q : Mark n ⊕ β → Finset (Edge n) → Edge n → Prop :=
    Sum.elim (fun a _ => incident p q j T S a) P
  let f : Mark n ⊕ β → ℕ := Sum.elim (cap n k) fee
  have monotone : ∀ b, ∀ W Z : Finset (Edge n), W ⊆ Z → ∀ e, Q b W e → Q b Z e := by
    rintro (a|b)
    · exact fun _ _ _ _ h => h
    exact mono b
  have tags : ∀ b, ∀ e ∈ V, Q b V e → b ∈ A.disjSum B := by
    rintro (a|b) e he h
    · exact Finset.inl_mem_disjSum.mpr (cover a e (inc (Finset.mem_sdiff.mp he).1) h)
    exact Finset.inr_mem_disjSum.mpr
      (extra b e (inc (Finset.mem_sdiff.mp he).1) (mono b _ _ (Finset.sdiff_subset.trans inc) e h))
  obtain ⟨F,sub,dense,h⟩ := JointMixedPatterns.price Q monotone f V _ tags
  rw [Finset.sum_disjSum] at h
  have ordinary : JointMixedPeel.DenseAt (incident p q j T S) (cap n k) F :=
    fun a => dense (.inl a)
  have other : JointMixedPatterns.Dense P fee F := fun b => dense (.inr b)
  have quiet : ∀ e ∈ F, ∀ a ∈ S, 0 < a.2 → ¬ JointMixedQuiet.Flag p q e.1 j a.1 e.2 := by
    intro e he
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp (sub he)
    exact JointMixedQuiet.quiet (Finset.mem_sigma.mp (inc mem)).1
      (Finset.mem_sigma.mp (inc mem)).2 miss
  refine ⟨F,sub.trans Finset.sdiff_subset,
    stable hi ((sub.trans Finset.sdiff_subset).trans inc) quiet ordinary,other,?_⟩
  have charged : U.card ≤ I.card * (L*n) * cost S := once r big hi T S
  have size : G.card ≤ V.card + U.card := Finset.card_le_card_sdiff_add_card
  have le : ∑ a ∈ A, f (.inl a) ≤ _ := pay
  exact size.trans ((Nat.add_le_add (h.trans (Nat.add_le_add_left (Nat.add_le_add_right le _) _))
    charged).trans_eq (by simp only [f,Sum.elim_inr]; ring))

theorem extend :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → I ⊆ senders j →
      ∀ (T : Finset Space) (k : ℕ) (S : Tests), ∀ {β : Type}
        (P : β → Finset (Edge n) → Edge n → Prop) (fee : β → ℕ) (B : Finset β),
        (∀ b, ∀ U V : Finset (Edge n), U ⊆ V → ∀ e, P b U e → P b V e) →
        (∀ b, ∀ e ∈ pairs p q j T I, P b (pairs p q j T I) e → b ∈ B) →
        ∃ F, AtScales p q j T I k S F ∧ JointMixedPatterns.Dense P fee F ∧
          (pairs p q j T I).card ≤ F.card +
            (k*T.card + I.card * (K*n) * cost S + ∑ b ∈ B, fee b) := by
  obtain ⟨K,thin⟩ := extend_on
  refine ⟨K,?_⟩
  intro n _ p q j I r big hi T k S β P fee B mono extra
  obtain ⟨F,_,ok⟩ := thin r big hi T k S P fee B mono extra _ (Finset.Subset.refl _)
  exact ⟨F,ok⟩

theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → I ⊆ senders j →
      ∀ (T : Finset Space) (k : ℕ) (S : Tests), ∃ F, AtScales p q j T I k S F ∧
        (pairs p q j T I).card ≤ F.card + (k*T.card + I.card * (K*n) * cost S) := by
  obtain ⟨K,h⟩ := extend
  refine ⟨K,?_⟩
  intro n _ p q j I r big hi T k S
  obtain ⟨F,ok,_,le⟩ := h r big hi T k S (fun (_ : Empty) _ _ => False) (fun _ => 0) ∅
    (fun x => nomatch x) (fun x => nomatch x)
  exact ⟨F,ok,by simpa using le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScalePrice
