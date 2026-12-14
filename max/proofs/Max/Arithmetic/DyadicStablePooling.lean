import Max.Arithmetic.DyadicStableFilter

/-!
# Two members suffice for any nonempty pool

For a stable sum U the gap between U and its image under the shift is
at most two. Choose members spanning this gap, then use nilpotence to
lift generation to all of U.
-/

namespace Max.Arithmetic.DyadicPencil

open Module Submodule

set_option autoImplicit false

noncomputable section

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {s : End K E} {a b : E}

private theorem adjoin_le (P : Submodule K E) (v : E) :
    finrank K (P ⊔ K ∙ v : Submodule K E) ≤ finrank K P + 1 := by
  by_cases hv : v ∈ P
  · rw [sup_of_le_left (show K ∙ v ≤ P by rwa [span_singleton_le_iff_mem])]
    omega
  exact (finrank_sup_span_singleton hv).le

private theorem gap_le_two (hg : orbit s a ⊔ orbit s b = ⊤) (U : Submodule K E) :
    finrank K U ≤ finrank K (U.map s) + 2 := by
  let P := LinearMap.range s
  have full : P ⊔ K ∙ a ⊔ K ∙ b = ⊤ := by
    have sub (v : E) : orbit s v ≤ P ⊔ K ∙ v := by
      rw [orbit_le]
      rintro (_ | i)
      · rw [pow_zero, End.one_apply]
        exact (show K ∙ v ≤ P ⊔ K ∙ v from le_sup_right) (mem_span_singleton_self v)
      rw [pow_succ', End.mul_apply]
      exact (show P ≤ P ⊔ K ∙ v from le_sup_left) ⟨_, rfl⟩
    exact eq_top_iff.mpr (hg ▸ sup_le ((sub a).trans le_sup_left)
      ((sub b).trans (sup_le_sup_right le_sup_left _)))
  have bound := adjoin_le (P ⊔ K ∙ a) b
  rw [full, finrank_top] at bound
  let f := s.comp U.subtype
  have sub : (LinearMap.ker f).map U.subtype ≤ LinearMap.ker s := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have small := Submodule.finrank_mono sub
  rw [← (equivMapOfInjective U.subtype U.subtype_injective _).finrank_eq] at small
  have rank := LinearMap.finrank_range_add_finrank_ker f
  have image : LinearMap.range f = U.map s := by
    unfold f
    rw [LinearMap.range_comp, range_subtype]
  rw [image] at rank
  have := adjoin_le P a
  have eq : finrank K P + finrank K (LinearMap.ker s) = finrank K E :=
    s.finrank_range_add_finrank_ker
  omega

variable [Nonempty ι]

private theorem fill_gap (P : ι → Submodule K E) (R : Submodule K E)
    (hr : R ≤ ⨆ i, P i) (dim : finrank K ↥(⨆ i, P i) ≤ finrank K R + 2) :
    ∃ i j, (⨆ k, P k) ≤ R ⊔ (P i ⊔ P j) := by
  by_cases h : ∀ i, P i ≤ R
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, i, (iSup_le h).trans le_sup_left⟩
  obtain ⟨i, hi⟩ := not_forall.mp h
  by_cases g : ∀ j, P j ≤ R ⊔ P i
  · exact ⟨i, i, by rw [sup_idem]; exact iSup_le g⟩
  obtain ⟨j, hj⟩ := not_forall.mp g
  have h₁ := finrank_lt_finrank_of_lt (show R < R ⊔ P i from
    lt_of_le_not_ge le_sup_left fun h => hi (le_sup_right.trans h))
  have h₂ := finrank_lt_finrank_of_lt (show R ⊔ P i < R ⊔ P i ⊔ P j from
    lt_of_le_not_ge le_sup_left fun h => hj (le_sup_right.trans h))
  have sub := sup_le (sup_le hr (le_iSup P i)) (le_iSup P j)
  have := Submodule.finrank_mono sub
  refine ⟨i, j, ?_⟩
  rw [← sup_assoc]
  exact (eq_of_le_of_finrank_eq sub (by omega)).ge

omit [FiniteDimensional K E] in
private theorem lift_gap {U R : Submodule K E} (stable : R ≤ R.comap s)
    (gap : U ≤ U.map s ⊔ R) {m : ℕ} (kill : ∀ x ∈ U, (s ^ m) x ∈ R) : U ≤ R := by
  induction m with
  | zero => intro x hx; simpa using kill x hx
  | succ m ih =>
    apply ih
    intro x hx
    obtain ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩ := mem_sup.mp (gap hx)
    rw [map_add, ← End.mul_apply, ← pow_succ]
    refine R.add_mem (kill y hy) ?_
    clear ih kill
    induction m with
    | zero => simpa using hz
    | succ m ih => rw [pow_succ', End.mul_apply]; exact stable ih

/-- In a nilpotent pencil, two members of any nonempty family of
invariant subspaces generate its sum. The indices may coincide. -/
theorem stable_pool_pair (ha : Dies s a) (hb : Dies s b) (hg : orbit s a ⊔ orbit s b = ⊤)
    (P : ι → Submodule K E) (hs : ∀ i, P i ≤ (P i).comap s) :
    ∃ i j, (⨆ k, P k) = P i ⊔ P j := by
  let U := ⨆ i, P i
  have closed : U.map s ≤ U :=
    map_le_iff_le_comap.mpr (iSup_le fun i => (hs i).trans (comap_mono (le_iSup P i)))
  obtain ⟨i, j, gap⟩ := fill_gap P (U.map s) closed (gap_le_two hg U)
  refine ⟨i, j, le_antisymm ?_ (sup_le (le_iSup P i) (le_iSup P j))⟩
  have st : P i ⊔ P j ≤ (P i ⊔ P j).comap s :=
    sup_le ((hs i).trans (comap_mono le_sup_left)) ((hs j).trans (comap_mono le_sup_right))
  apply lift_gap st gap (m := max (length s a) (length s b))
  intro x _
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp (show x ∈ orbit s a ⊔ orbit s b by simp [hg])
  rw [map_add, kill_orbit _ _ ((length_le_iff _ _ ha _).mp (le_max_left _ _)) hu,
    kill_orbit _ _ ((length_le_iff _ _ hb _).mp (le_max_right _ _)) hv, add_zero]
  exact zero_mem _

namespace Evaluation.Deletion

variable {n : ℕ} {h : ℤ}

/-- Two actual members suffice, even if no member contains a filter. -/
theorem intermediate_pool_pair (N : ι → Submodule ℤ (Space n)) (hs : ∀ i, Intermediate n h (N i)) :
    ∃ i j, (⨆ k, N k) = N i ⊔ N j := by
  choose P hp using fun i => (hs i).exists_preimage
  have stable (i : ι) : P i ≤ (P i).comap (delta n h) :=
    (intermediate_preimage _).mp ((hp i).symm ▸ hs i)
  obtain ⟨i, j, he⟩ := stable_pool_pair ⟨_, kill_alpha n h⟩ ⟨_, kill_beta n h⟩
    (generated n h) P stable
  refine ⟨i, j, le_antisymm (iSup_le fun k => ?_) (sup_le (le_iSup N i) (le_iSup N j))⟩
  rw [← hp k, ← hp i, ← hp j, ← preimage_sup, preimage_le_iff, ← he]
  exact le_iSup P k

/-- A determinant bound survives arbitrary pooling exactly when it
survives every pair, including a repeated member. -/
theorem pooled_bound_iff (N : ι → Submodule ℤ (Space n)) (hs : ∀ i, Intermediate n h (N i))
    (b : ℕ) :
    (∀ v : DyadicBlock.Index n → Space n, (∀ l, v l ∈ ⨆ k, N k) →
      (2 : ℤ) ^ b ∣ (Matrix.of v).det) ↔
    ∀ i j, ∀ v : DyadicBlock.Index n → Space n, (∀ l, v l ∈ N i ⊔ N j) →
      (2 : ℤ) ^ b ∣ (Matrix.of v).det := by
  constructor
  · exact fun h i j v hv => h v fun l => sup_le (le_iSup N i) (le_iSup N j) (hv l)
  intro ok
  obtain ⟨i, j, he⟩ := intermediate_pool_pair N hs
  rw [he]
  exact ok i j

end Evaluation.Deletion

end
end Max.Arithmetic.DyadicPencil
