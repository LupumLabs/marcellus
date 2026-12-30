import Max.Hypotheses.PolyMax.OneSite

/-! # One displacement for a finite family of charge assignments

At opposite displacements, the two counts on each sheet average at least
the old count on that sheet. The family can contain repeated assignments.
One sign preserves the sum for any prescribed nonnegative weights.
-/

namespace Max.Hypotheses.PolyMax.Sheet

open OneSite Electrostatics Filter Topology Set MeasureTheory

set_option autoImplicit false
noncomputable section

private theorem two_per_point {S T : Set Space} (fin : S.Finite) (finite : T.Finite)
    {U : Space → Set Space} (sep : S.PairwiseDisjoint U)
    (pairs : ∀ a : S, ∃ y ∈ U a.val ∩ T, ∃ z ∈ U a.val ∩ T, y ≠ z) :
    2 * S.ncard ≤ T.ncard := by
  letI := fin.fintype
  letI := finite.fintype
  choose y hy z hz ne using pairs
  let x : S × Bool → T := fun a =>
    if a.2 then ⟨y a.1,(hy a.1).2⟩ else ⟨z a.1,(hz a.1).2⟩
  have mem (a : S × Bool) : (x a).val ∈ U a.1.val := by
    unfold x
    split
    · exact (hy _).1
    · exact (hz _).1
  have inj : Function.Injective x := by
    rintro ⟨a,i⟩ ⟨b,k⟩ eq
    have ab : a = b := by
      by_contra different
      have h := sep a.property b.property (Subtype.val_injective.ne different)
      exact Set.disjoint_left.mp h (mem (a,i)) (eq.symm ▸ mem (b,k))
    subst b
    have val := congrArg Subtype.val eq
    cases i <;> cases k
    · rfl
    · exact ((ne a) val.symm).elim
    · exact ((ne a) val).elim
    · rfl
  simpa only [Fintype.card_prod, Fintype.card_bool, Set.fintypeCard_eq_ncard, mul_comm]
    using Fintype.card_le_of_injective x inj

variable {n : ℕ} {J : Type*} [Fintype J] {p : Fin n → Space} {q : J → Fin n → ℝ}

private theorem count_opposite {w : Fin n → ℝ} {j : Fin n} {e : Space} {t : ℝ}
    (ht : 0 < t) {D : Set Space} {U : Space → Set Space}
    (sep : (isolatedLocus p w).PairwiseDisjoint U)
    (hits : ∀ a : isolatedLocus p w, PairedHit p w j (U a.val ∩ D) e t)
    (reg : ∀ h ∈ ({t • e, -(t • e)} : Set Space), ∀ x,
      Equilibrium (move p j h) w x → Nondegenerate (move p j h) w x) :
    2 * (isolatedLocus p w).ncard ≤
      (isolatedLocus (move p j (t • e)) w ∩ D).ncard +
      (isolatedLocus (move p j (-(t • e))) w ∩ D).ncard := by
  let R (h : Space) := isolatedLocus (move p j h) w ∩ D
  have fin (h : Space) : (R h).Finite :=
    (isolated_equilibria_finite _ _).1.inter_of_left _
  have includeRoot (h : Space) (hh : h ∈ ({t • e, -(t • e)} : Set Space)) (y : Space)
      (hy : y ∈ D) (ey : Equilibrium (move p j h) w y) : y ∈ R h :=
    ⟨⟨ey,(reg h hh y ey).isolated.mono fun _ iso eq => iso eq.2⟩,hy⟩
  have locate (y : Space) (hy : y ∈ D)
      (ey : ∃ s : ℝ, |s| = t ∧ Equilibrium (move p j (s • e)) w y) :
      y ∈ R (t • e) ∪ R (-(t • e)) := by
    obtain ⟨s,hs,eq⟩ := ey
    rcases (abs_eq ht.le).mp hs with rfl | rfl
    · exact Or.inl (includeRoot _ (by simp) _ hy eq)
    rw [neg_smul] at eq
    exact Or.inr (includeRoot _ (by simp) _ hy eq)
  refine le_trans ?_ (Set.ncard_union_le (R (t • e)) (R (-(t • e))))
  refine two_per_point (isolated_equilibria_finite p w).1 ((fin _).union (fin _)) sep ?_
  intro a
  obtain ⟨y,hy,z,hz,ne,ey,ez⟩ := hits a
  exact ⟨y,⟨hy.1,locate y hy.2 ey⟩,z,⟨hz.1,locate z hz.2 ez⟩,ne⟩

/-- A single arbitrarily small displacement and its negative work simultaneously
on every sheet, even if the stronger sign depends on the sheet. The two counts
are localized to a prescribed neighborhood of the old isolated locus on each
sheet. Both signs may meet an additional full-measure condition. -/
theorem regularize_opposite (hp : Function.Injective p) (j : Fin n) (hq : ∀ z, q z j ≠ 0)
    {δ : ℝ} (hd : 0 < δ) {D : J → Set Space}
    (near : ∀ z, ∀ x ∈ isolatedLocus p (q z), D z ∈ 𝓝 x)
    {P : Space → Prop} (good : ∀ᵐ h ∂volume, P h) :
    ∃ h : Space, h ≠ 0 ∧ ‖h‖ < δ ∧
      (∀ v ∈ ({h, -h} : Set Space), Function.Injective (move p j v) ∧ P v ∧
        ∀ z x, Equilibrium (move p j v) (q z) x → Nondegenerate (move p j v) (q z) x) ∧
      ∀ z, 2 * (isolatedLocus p (q z)).ncard ≤
        (isolatedLocus (move p j h) (q z) ∩ D z).ncard +
        (isolatedLocus (move p j (-h)) (q z) ∩ D z).ncard := by
  let S (z : J) := isolatedLocus p (q z)
  have fin (z : J) : (S z).Finite := (isolated_equilibria_finite p (q z)).1
  choose U op sep using fun z => (fin z).t2_separation
  have pairs : ∀ᵐ e ∂volume, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z, ∀ a : S z,
      PairedHit p (q z) j (U z a.val ∩ D z) e t := by
    have each (z : J) : ∀ᵐ e ∂volume, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : S z,
        PairedHit p (q z) j (U z a.val ∩ D z) e t := by
      letI := (fin z).fintype
      have all := ae_all_iff.mpr fun a : S z => paired_hit hp (hq z) _ a.property _
        (inter_mem ((op z a.val).2.mem_nhds (op z a.val).1) (near z _ a.property))
      exact all.mono fun _ h => eventually_all.mpr h
    exact (ae_all_iff.mpr each).mono fun _ h => eventually_all.mpr h
  have small : ∀ᶠ h in 𝓝 (0 : Space), ‖h‖ < δ ∧ Function.Injective (move p j h) :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using hd)).and (eventually_injective hp j)
  obtain ⟨e,t,ht,hits,both⟩ := Opposite.choose_scale
    (good.and (ae_all_iff.mpr fun z => ae_regular p (hq z))) pairs small
  obtain ⟨ne,⟨lt,inj⟩,pos⟩ := both t (abs_of_pos ht)
  obtain ⟨_,⟨_,inj'⟩,neg⟩ := both (-t) (by rw [abs_neg, abs_of_pos ht])
  rw [neg_smul] at inj' neg
  have ok (v : Space) (hv : v ∈ ({t • e, -(t • e)} : Set Space)) :
      Function.Injective (move p j v) ∧ P v ∧
      ∀ z x, Equilibrium (move p j v) (q z) x → Nondegenerate (move p j v) (q z) x := by
    rcases Set.mem_insert_iff.mp hv with rfl | he
    · exact ⟨inj,pos⟩
    rw [Set.mem_singleton_iff] at he
    exact he.symm ▸ And.intro inj' neg
  exact ⟨t • e,ne,lt,ok,fun z =>
    count_opposite ht (sep z) (hits z) (fun v hv => (ok v hv).2.2 z)⟩

/-- One sign can be selected for any prescribed nonnegative sheet weights.
Zero weights allow testing only a subfamily while regularizing every sheet. -/
theorem regularize_weighted (hp : Function.Injective p) (j : Fin n) (hq : ∀ z, q z j ≠ 0)
    {δ : ℝ} (hd : 0 < δ) {D : J → Set Space}
    (near : ∀ z, ∀ x ∈ isolatedLocus p (q z), D z ∈ 𝓝 x)
    {P : Space → Prop} (good : ∀ᵐ h ∂volume, P h) (w : J → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ h : Space, h ≠ 0 ∧ ‖h‖ < δ ∧ Function.Injective (move p j h) ∧ P h ∧
      (∀ z x, Equilibrium (move p j h) (q z) x → Nondegenerate (move p j h) (q z) x) ∧
      (∑ z, w z * (isolatedLocus p (q z)).ncard) ≤
        ∑ z, w z * (isolatedLocus (move p j h) (q z) ∩ D z).ncard := by
  obtain ⟨h,ne,lt,ok,both⟩ := regularize_opposite hp j hq hd near good
  let A := ∑ z, w z * (isolatedLocus p (q z)).ncard
  let B (v : Space) := ∑ z, w z * (isolatedLocus (move p j v) (q z) ∩ D z).ncard
  have avg : A + A ≤ B h + B (-h) := by
    unfold A B
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw z)
    have hz := both z
    rw [two_mul] at hz
    exact_mod_cast hz
  by_cases win : A ≤ B h
  · obtain ⟨inj,extra,reg⟩ := ok h (by simp)
    exact ⟨h,ne,lt,inj,extra,reg,win⟩
  obtain ⟨inj,extra,reg⟩ := ok (-h) (by simp)
  refine ⟨-h,neg_ne_zero.mpr ne,by simpa using lt,inj,extra,reg,?_⟩
  change A ≤ B (-h)
  exact le_of_not_gt fun lose => avg.not_gt (add_lt_add (lt_of_not_ge win) lose)

/-- Move one prescribed site of a finite family of charge assignments.
All equilibria on every sheet become regular. The sum of isolated counts
over the family is preserved or increased, counting repeated sheets separately. -/
theorem regularize_family (hp : Function.Injective p) (j : Fin n) (hq : ∀ z, q z j ≠ 0) :
    ∃ b : Fin n → Space, Function.Injective b ∧
      (∀ z x, Equilibrium b (q z) x → Nondegenerate b (q z) x) ∧
      (∑ z, (isolatedLocus p (q z)).ncard) ≤ ∑ z, (isolatedLocus b (q z)).ncard := by
  obtain ⟨h,_,_,inj,_,reg,count⟩ := regularize_weighted hp j hq zero_lt_one
    (D := fun _ => univ) (fun _ _ _ => univ_mem)
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨move p j h,inj,reg,?_⟩
  simp only [one_mul, Set.inter_univ] at count
  exact_mod_cast count

end
end Max.Hypotheses.PolyMax.Sheet
