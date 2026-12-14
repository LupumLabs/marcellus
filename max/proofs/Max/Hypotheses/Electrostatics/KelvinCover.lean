import Max.Hypotheses.Electrostatics.KelvinMerge

/-! # Fourfold contacts on eight coordinates

Two different fourfold contacts of unpaired coordinates share at most
one index. Three would require at least nine indices. A single contact
leaves four paired indices, while two contacts must be disjoint. In
either case the complementary support carries another relation.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Module

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {W : Submodule ℂ (ι → ℂ)} {u v x : ι → ℂ}

omit [Fintype ι] in
private theorem reverse_pair (hx : x ∈ W) (nx : ∀ i, x i ≠ 0) {i j : ι}
    (pair : ∀ w ∈ W, w j = 0 → w i = 0) :
    ∀ w ∈ W, w i = 0 → w j = 0 := by
  intro w hw wi
  have h := pair _ (W.sub_mem (W.smul_mem (w j) hx) (W.smul_mem (x j) hw))
    (by simp [mul_comm])
  simpa [wi, nx] using h

omit [Fintype ι] in
private theorem partner (hx : x ∈ W) (nx : ∀ i, x i ≠ 0) {i : ι}
    (paired : ¬ Free W i) :
    ∃ j ≠ i, ¬ Free W j ∧ (∀ w ∈ W, w i = 0 → w j = 0) ∧ (∀ w ∈ W, w j = 0 → w i = 0) := by
  unfold Free at paired
  push Not at paired
  obtain ⟨j, ji, pair⟩ := paired
  have rev := reverse_pair hx nx pair
  refine ⟨j, ji, ?_, rev, pair⟩
  intro free
  obtain ⟨w, hw, wi, wj⟩ := free i ji.symm
  exact wj (rev w hw wi)

private theorem overlap [DecidableEq ι] (dim : finrank ℂ W = 3)
    (hx : x ∈ W) (nx : ∀ i, x i ≠ 0) (hu : u ∈ W) (nu : u ≠ 0) (hv : v ∈ W)
    (free : ∀ i ∈ zeros u, Free W i) (diff : ¬ zeros u ⊆ zeros v) :
    (zeros u ∩ zeros v).card ≤ 1 := by
  by_contra! large
  obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.mp large
  obtain ⟨ui, vi⟩ := Finset.mem_inter.mp hi
  obtain ⟨uj, vj⟩ := Finset.mem_inter.mp hj
  let L := W ⊓ LinearMap.ker (LinearMap.proj j : (ι → ℂ) →ₗ[ℂ] ℂ)
  let K := L ⊓ LinearMap.ker (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ)
  have lt : L < W := lt_of_le_not_ge inf_le_left (fun h => nx j (h hx).2)
  have lt' : K < L := by
    obtain ⟨w, hw, wj, wi⟩ := free i ui j ij.symm
    exact lt_of_le_not_ge inf_le_left (fun h => wi (h (show w ∈ L from ⟨hw, wj⟩)).2)
  have line : ℂ ∙ u = K := by
    have mem : u ∈ K := ⟨⟨hu, show u j = 0 from mem_zeros.mp uj⟩, show u i = 0 from mem_zeros.mp ui⟩
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    rw [finrank_span_singleton nu]
    have h := Submodule.finrank_lt_finrank_of_lt lt
    have h' := Submodule.finrank_lt_finrank_of_lt lt'
    omega
  have mem : v ∈ K := ⟨⟨hv, show v j = 0 from mem_zeros.mp vj⟩, show v i = 0 from mem_zeros.mp vi⟩
  rw [← line, Submodule.mem_span_singleton] at mem
  obtain ⟨c, rfl⟩ := mem
  apply diff
  intro k hk
  exact mem_zeros.mpr (by rw [Pi.smul_apply, mem_zeros.mp hk, smul_zero])

private theorem outside [DecidableEq ι] (dim : finrank ℂ W = 3)
    (hx : x ∈ W) (nx : ∀ i, x i ≠ 0) {B : Finset ι} (size : B.card = 4)
    (paired : ∀ i, i ∈ B ↔ ¬Free W i) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i ∈ B, v i = 0 := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  obtain ⟨l, lj, pl, pair, _⟩ := partner hx nx ((paired j).mp hj)
  obtain ⟨k, hk, h⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({l, j} : Finset ι).card < B.card by rw [Finset.card_pair lj, size]; decide)
  obtain ⟨v, hv, nv, vj, vk⟩ := common_zero dim j k
  have vl := pair _ hv vj
  refine ⟨v, hv, nv, ?_⟩
  intro i hi
  by_contra vi
  obtain ⟨m, mi, pm, _, force⟩ := partner hx nx ((paired i).mp hi)
  have vm : v m ≠ 0 := fun e => vi (force _ hv e)
  let D : Finset ι := insert k {l, j}
  have sub : D ⊆ B := Finset.insert_subset hk (Finset.insert_subset ((paired l).mpr pl)
    (Finset.singleton_subset_iff.mpr hj))
  have card : D.card = 3 := by unfold D; rw [Finset.card_insert_of_notMem h, Finset.card_pair lj]
  have van (r) (hr : r ∈ D) : v r = 0 := by
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have small : (B \ D).card ≤ 1 := by rw [Finset.card_sdiff_of_subset sub, size, card]
  exact mi (Finset.card_le_one.mp small m
    (Finset.mem_sdiff.mpr ⟨(paired m).mpr pm, fun e => vm (van _ e)⟩) i
    (Finset.mem_sdiff.mpr ⟨hi, fun e => vi (van _ e)⟩))

/-- A cover of the unpaired coordinates by fourfold contacts gives a
test vector supported inside the zeros of any member of the cover. -/
theorem complementary_test (size : Fintype.card ι = 8) (dim : finrank ℂ W = 3)
    (hx : x ∈ W) (nx : ∀ i, x i ≠ 0)
    (cover : ∀ i, Free W i → ∃ u ∈ W, u ≠ 0 ∧ i ∈ zeros u ∧ (zeros u).card = 4 ∧
      ∀ j ∈ zeros u, Free W j)
    (hu : u ∈ W) (card : (zeros u).card = 4) (free : ∀ i ∈ zeros u, Free W i) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i, v i ≠ 0 → u i = 0 := by
  classical
  by_cases h : ∃ i ∉ zeros u, Free W i
  · obtain ⟨i, out, fi⟩ := h
    obtain ⟨v, hv, nv, vi, cv, fv⟩ := cover i fi
    have ov := overlap dim hx nx hv nv hu fv (fun sub => out (sub vi))
    have tot := Finset.card_union_add_card_inter (zeros v) (zeros u)
    let D := zeros v ∪ zeros u
    have lower : 7 ≤ D.card := by unfold D; omega
    have full : D = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro k
      by_contra hk
      have all (j) (hj : j ∈ D) : Free W j :=
        (Finset.mem_union.mp hj).elim (fv j) (free j)
      have fk : Free W k := by
        by_contra pk
        obtain ⟨l, lk, pl, _⟩ := partner hx nx pk
        have bound : Dᶜ.card ≤ 1 := by rw [Finset.card_compl, size]; omega
        exact lk (Finset.card_le_one.mp bound l
          (Finset.mem_compl.mpr (fun e => pl (all l e))) k (Finset.mem_compl.mpr hk))
      obtain ⟨z, hz, nz, zk, cz, fz⟩ := cover k fk
      have zv := overlap dim hx nx hz nz hv fz (fun sub => hk (Finset.mem_union_left _ (sub zk)))
      have zu := overlap dim hx nx hz nz hu fz (fun sub => hk (Finset.mem_union_right _ (sub zk)))
      have bound : (zeros z ∩ D).card ≤ 2 := by
        rw [show D = _ from rfl, Finset.inter_union_distrib_left]
        exact (Finset.card_union_le ..).trans (by omega)
      have cnt := Finset.card_inter_add_card_union (zeros z) D
      have top := Finset.card_le_univ (zeros z ∪ D)
      omega
    refine ⟨v, hv, nv, fun j vj => ?_⟩
    have mem : j ∈ D := full.symm ▸ Finset.mem_univ _
    exact mem_zeros.mp ((Finset.mem_union.mp mem).resolve_left (fun e => vj (mem_zeros.mp e)))
  push Not at h
  have n : (zeros u)ᶜ.card = 4 := by rw [Finset.card_compl, size, card]
  have p (i) : i ∈ (zeros u)ᶜ ↔ ¬Free W i := by
    rw [Finset.mem_compl]
    exact ⟨h i, fun hi mem => hi (free _ mem)⟩
  obtain ⟨v, hv, nv, van⟩ := outside dim hx nx n p
  exact ⟨v, hv, nv, fun i vi => mem_zeros.mp (by_contra fun e => vi (van i (Finset.mem_compl.mpr e)))⟩

end Max.Hypotheses.Electrostatics.SevenSystem
