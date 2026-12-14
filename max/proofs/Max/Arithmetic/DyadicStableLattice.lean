import Max.Arithmetic.DyadicFilterLattice
import Max.Arithmetic.DyadicStablePencil

/-!
# All translation-stable lattices at an exact determinant threshold

Between the value span plus doubles and the full ambient lattice, the
number of stable lattices grows geometrically, stays level between two
chain lengths, then decreases by reflection.
-/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Submodule

set_option autoImplicit false

noncomputable section

variable {n V k : ℕ} {h : ℤ} {N : Submodule ℤ (Space n)}

/-- Keep the value columns and all doubles, and close under translation. -/
def Intermediate (n : ℕ) (h : ℤ) (N : Submodule ℤ (Space n)) : Prop :=
  N ≤ lattice n h ∧ (∀ x, column n h 0 x ∈ N) ∧
    (∀ v : lattice n h, v.val + v.val ∈ N) ∧ N ≤ N.comap (translate n)

/-- Exact determinant profile, with k bits above the ambient depth. -/
def AtCost (n V k : ℕ) (N : Submodule ℤ (Space n)) : Prop :=
  ∀ j : ℕ, (∀ v : DyadicBlock.Index n → Space n, (∀ i, v i ∈ N) →
    (2 : ℤ) ^ j ∣ (Matrix.of v).det) ↔ j ≤ ambientDepth n V + k

def stableLattices (n V k : ℕ) : Set (Submodule ℤ (Space n)) :=
  {N | Intermediate n (2 ^ V) N ∧ AtCost n V k N}

theorem mem_lattice_preimage (P : Submodule Binary (Q n h)) (v : lattice n h) :
    v.val ∈ preimage n h P ↔ reduce n h v ∈ P := by
  constructor
  · rintro ⟨w, hw, he⟩
    have : w = v := Subtype.ext he
    subst w
    exact hw
  exact fun hv => ⟨v, hv, rfl⟩

private theorem preimage_injective (n : ℕ) (h : ℤ) : Function.Injective (preimage n h) := by
  intro P R he
  ext y
  obtain ⟨v, rfl⟩ := (relations n h).mkQ_surjective y
  change reduce n h v ∈ P ↔ reduce n h v ∈ R
  rw [← mem_lattice_preimage, he, mem_lattice_preimage]

theorem intermediate_preimage (P : Submodule Binary (Q n h)) :
    Intermediate n h (preimage n h P) ↔ P ≤ P.comap (delta n h) := by
  constructor
  · rintro ⟨_, _, _, hs⟩ y hy
    obtain ⟨v, rfl⟩ := (relations n h).mkQ_surjective y
    change reduce n h v ∈ P at hy
    change delta n h (reduce n h v) ∈ P
    rw [delta_reduce]
    apply P.sub_mem _ hy
    rw [← mem_lattice_preimage]
    exact hs ((mem_lattice_preimage P v).mpr hy)
  intro hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩
    exact v.property
  · intro x
    apply (mem_lattice_preimage P (generator n h 0 x)).mpr
    change residue n h 0 x ∈ P
    rw [residue_zero]
    exact zero_mem _
  · intro v
    apply (mem_lattice_preimage P (v + v)).mpr
    rw [map_add, double_zero]
    exact zero_mem _
  rintro _ ⟨v, hv, rfl⟩
  apply (mem_lattice_preimage P (shift n h v)).mpr
  have hd : delta n h (reduce n h v) ∈ P := hs hv
  rw [delta_reduce] at hd
  simpa only [sub_add_cancel] using P.add_mem hd (show reduce n h v ∈ P from hv)

/-- Every integral intermediate lattice comes from the binary quotient. -/
theorem Intermediate.exists_preimage (hN : Intermediate n h N) :
    ∃ P : Submodule Binary (Q n h), preimage n h P = N := by
  let L := N.comap (lattice n h).subtype
  have hl : relations n h ≤ L := by
    rw [relations, sup_le_iff, Submodule.span_le, Submodule.span_le,
      Set.range_subset_iff, Set.range_subset_iff]
    exact ⟨hN.2.1, hN.2.2.1⟩
  let P := AddSubgroup.toZModSubmodule 2 (L.map (reduce n h)).toAddSubgroup
  refine ⟨P, le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, ⟨w, hw, he⟩, rfl⟩
    have hm : w - v ∈ L := by
      apply hl
      apply (Quotient.mk_eq_zero (relations n h)).mp
      change reduce n h (w - v) = 0
      rw [map_sub, he, sub_self]
    have := L.sub_mem hw hm
    rw [sub_sub_cancel] at this
    exact this
  intro x hx
  let v : lattice n h := ⟨x, hN.1 hx⟩
  exact (mem_lattice_preimage P v).mpr ⟨v, hx, rfl⟩

theorem atCost_preimage (hn : 1 ≤ n) (hv : 3 ≤ V)
    (P : Submodule Binary (Q n (2 ^ V))) :
    AtCost n V k (preimage n (2 ^ V) P) ↔ finrank Binary (Q n (2 ^ V) ⧸ P) = k := by
  have profile (j : ℕ) :
      (∀ v : DyadicBlock.Index n → Space n, (∀ i, v i ∈ preimage n (2 ^ V) P) →
        (2 : ℤ) ^ j ∣ (Matrix.of v).det) ↔
        j ≤ ambientDepth n V + finrank Binary (Q n (2 ^ V) ⧸ P) := by
    rw [← index_iff, preimage_index, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact depth_iff_index hn hv _
  unfold AtCost
  simp only [profile]
  constructor
  · intro he
    have := (he _).mp le_rfl
    have := (he _).mpr le_rfl
    omega
  rintro rfl j
  rfl

private def latticeEquiv (hn : 1 ≤ n) (hv : 3 ≤ V) (k : ℕ) :
    StableAt (delta n (2 ^ V)) k ≃ stableLattices n V k := by
  let f : StableAt (delta n (2 ^ V)) k → stableLattices n V k := fun P =>
    ⟨preimage n (2 ^ V) P.val, (intermediate_preimage P.val).mpr P.property.1,
      (atCost_preimage hn hv P.val).mpr P.property.2⟩
  apply Equiv.ofBijective f
  constructor
  · exact fun _ _ he => Subtype.ext (preimage_injective _ _ (congrArg Subtype.val he))
  rintro ⟨N, hN, hk⟩
  obtain ⟨P, rfl⟩ := hN.exists_preimage
  exact ⟨⟨P, (intermediate_preimage _).mp hN, (atCost_preimage hn hv _).mp hk⟩, rfl⟩

private theorem lengths (hn : 1 ≤ n) (hv : 3 ≤ V) :
    q n (2 ^ V) ≤ p n (2 ^ V) ∧ simplified n (2 ^ V) ≤ p n (2 ^ V) := by
  have hq : q n (2 ^ V) ≤ p n (2 ^ V) := by
    rcases hv.eq_or_lt with rfl | ht
    · change q n 8 ≤ p n 8
      rw [(three_axes hn).1, (three_axes hn).2]
    exact ((deletion_iff _ _).mp (deletion_cost hn ht)).1
  have hs : simplified n (2 ^ V) ≤ q n (2 ^ V) := by
    rw [simplified, ← channel_zero]
    exact channel_cost_le _
  exact ⟨hq, hs.trans hq⟩

/-- Exact count at every possible cost, including both ends of the interval. -/
theorem stable_lattice_count (hn : 1 ≤ n) (hv : 3 ≤ V)
    (hk : k ≤ finrank Binary (Q n (2 ^ V))) :
    Nat.card (stableLattices n V k) =
      2 ^ (min (min k (simplified n (2 ^ V))) (finrank Binary (Q n (2 ^ V)) - k) + 1) - 1 := by
  have hq := (lengths hn hv).1
  have hs := simplified_add n (2 ^ V)
  have he := stable_count (show Dies _ _ from ⟨_, kill_alpha n (2 ^ V)⟩)
    ⟨_, kill_beta n (2 ^ V)⟩ (generated _ _) hk
  unfold p q at hq
  unfold p at hs
  rw [max_eq_left hq, ← hs, Nat.add_sub_cancel, Nat.card_zmod, Nat.geomSum_eq (by decide),
    Nat.div_one] at he
  rw [← Nat.card_congr (latticeEquiv hn hv k), ← hs]
  exact he

theorem stable_lattices_empty (hn : 1 ≤ n) (hv : 3 ≤ V)
    (hk : finrank Binary (Q n (2 ^ V)) < k) : stableLattices n V k = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro N hN
  obtain ⟨P, _, he⟩ := (latticeEquiv hn hv k).symm ⟨N, hN⟩
  have := P.finrank_quotient_add_finrank
  omega

/-- The entire plateau of maximum counts is determined by the chain lengths. -/
theorem stable_peak_iff (hn : 1 ≤ n) (hv : 3 ≤ V) :
    Nat.card (stableLattices n V k) = 2 ^ (simplified n (2 ^ V) + 1) - 1 ↔
      simplified n (2 ^ V) ≤ k ∧ k ≤ p n (2 ^ V) := by
  have hs := simplified_add n (2 ^ V)
  have hp : 0 < 2 ^ simplified n (2 ^ V) := by positivity
  by_cases hk : k ≤ finrank Binary (Q n (2 ^ V))
  · rw [stable_lattice_count hn hv hk]
    let m := min (min k (simplified n (2 ^ V))) (finrank Binary (Q n (2 ^ V)) - k)
    change 2 ^ (m + 1) - 1 = _ ↔ _
    rw [pow_succ, pow_succ]
    have hm : 0 < 2 ^ m := by positivity
    have := (Nat.pow_right_injective (by decide : 2 ≤ 2)).eq_iff
      (a := m) (b := simplified n (2 ^ V))
    unfold m at *
    omega
  rw [stable_lattices_empty hn hv (by omega), Nat.card_eq_fintype_card, Fintype.card_eq_zero,
    pow_succ]
  omega

theorem simplified_census (hn : 1 ≤ n) (hv : 3 ≤ V) :
    Nat.card (stableLattices n V (simplified n (2 ^ V))) =
      2 ^ (simplified n (2 ^ V) + 1) - 1 :=
  (stable_peak_iff hn hv).mpr ⟨le_rfl, (lengths hn hv).2⟩

/-- Even when deletion fails, both actual and simplified thresholds
support the same maximal number of stable lattices. -/
theorem coupled_census (hn : 1 ≤ n) (hv : 3 ≤ V) :
    Nat.card (stableLattices n V (coupled n (2 ^ V))) =
      2 ^ (simplified n (2 ^ V) + 1) - 1 := by
  apply (stable_peak_iff hn hv).mpr
  have hc : coupled n (2 ^ V) ≤ q n (2 ^ V) := by
    rw [coupled, ← channel_one]
    exact channel_cost_le _
  refine ⟨?_, hc.trans (lengths hn hv).1⟩
  rcases hv.eq_or_lt with rfl | ht
  · change simplified n 8 ≤ coupled n 8
    rw [three_cost hn]
    omega
  exact (deletion_cost hn ht).le

private theorem cost_same (hn : 1 ≤ n) (hv : 3 ≤ V) (ok : 4 ≤ V ∨ Even n) :
    simplified n (2 ^ V) = coupled n (2 ^ V) := by
  rcases hv.eq_or_lt with rfl | ht
  · change simplified n 8 = coupled n 8
    rw [three_cost hn, Nat.even_iff.mp (ok.resolve_left (by decide)), Nat.add_zero]
  exact deletion_cost hn ht

theorem filtered_subset (hn : 1 ≤ n) (hv : 3 ≤ V) (ok : 4 ≤ V ∨ Even n) :
    Set.range (filteredSpan n (2 ^ V)) ⊆ stableLattices n V (simplified n (2 ^ V)) := by
  rintro _ ⟨F, rfl⟩
  refine ⟨(intermediate_preimage _).mpr (orbit_stable _), (atCost_preimage hn hv _).mpr ?_⟩
  rw [channel_cost hn hv, ← cost_same hn hv ok, ite_self]

/-- At the common threshold the filters account for one more lattice
than all the remaining stable lattices combined. -/
theorem outside_count (hn : 1 ≤ n) (hv : 3 ≤ V) (ok : 4 ≤ V ∨ Even n) :
    Nat.card ↥(stableLattices n V (simplified n (2 ^ V)) \
      Set.range (filteredSpan n (2 ^ V))) = 2 ^ simplified n (2 ^ V) - 1 := by
  have hF := span_count hn hv ok
  have hS := simplified_census hn hv
  have hp : 0 < 2 ^ simplified n (2 ^ V) := by positivity
  change (Set.range (filteredSpan n (2 ^ V))).ncard = _ at hF
  change (stableLattices n V (simplified n (2 ^ V))).ncard = _ at hS
  change Set.ncard _ = _
  rw [Set.ncard_sdiff (filtered_subset hn hv ok) (Set.finite_of_ncard_pos (hF.symm ▸ hp)),
    hF, hS, pow_succ]
  omega

private theorem census_succ (hn : 1 ≤ n) (hv : 3 ≤ V)
    (hk : k ≤ finrank Binary (Q n (2 ^ V))) :
    Nat.card (stableLattices n V k) + 1 =
      2 ^ (min (min k (simplified n (2 ^ V))) (finrank Binary (Q n (2 ^ V)) - k) + 1) := by
  rw [stable_lattice_count hn hv hk, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]

/-- The diagonal alone detects the least rank period, even at depth three. -/
theorem full_census_iff (hn : 1 ≤ n) (hv : 3 ≤ V) :
    Nat.card (stableLattices n V n) + 1 = 2 ^ (n + 1) ↔ period V ∣ n := by
  constructor
  · intro he
    have hd : n ≤ finrank Binary (Q n (2 ^ V)) := by
      by_contra! hl
      rw [stable_lattices_empty hn hv hl, Nat.card_eq_fintype_card, Fintype.card_eq_zero,
        pow_succ] at he
      omega
    rw [census_succ hn hv hd, (Nat.pow_right_injective (by decide : 2 ≤ 2)).eq_iff] at he
    have hs : simplified n (2 ^ V) ≤ q n (2 ^ V) := by
      rw [simplified, ← channel_zero]
      exact channel_cost_le _
    have hq := q_le n (2 ^ V)
    have hl : n ≤ simplified n (2 ^ V) := by omega
    rcases hv.eq_or_lt with rfl | ht
    · have hc : coupled n 8 ≤ n := by
        rw [coupled, ← channel_one]
        exact (channel_cost_le _).trans (q_le _ _)
      rw [three_cost hn] at hc
      change 2 ∣ n
      change n ≤ simplified n 8 at hl
      clear * - hl hc
      omega
    exact (q_full_iff ht).mp (by omega)
  intro hm
  obtain ⟨hp, _, _, hd⟩ := (full_ranks_iff hn hv).mpr hm
  have hs := simplified_add n (2 ^ V)
  rw [census_succ hn hv (by omega)]
  congr 1
  omega

/-- Shifting order and cost together by t multiplies the count plus one
by 2^t for the entire census exactly at multiples of the rank period. -/
theorem census_period_iff {t : ℕ} (hv : 3 ≤ V) :
    (∀ n, 1 ≤ n → ∀ k, k ≤ finrank Binary (Q n (2 ^ V)) →
      Nat.card (stableLattices (t + n) V (t + k)) + 1 =
        2 ^ t * (Nat.card (stableLattices n V k) + 1)) ↔ period V ∣ t := by
  have ht : 1 ≤ period V := Nat.one_le_pow _ _ (by decide)
  constructor
  · intro h
    have hd := ((full_ranks_iff ht hv).mpr dvd_rfl).2.2.2
    have he := h _ ht _ (show period V ≤ finrank Binary (Q (period V) (2 ^ V)) by omega)
    rw [(full_census_iff ht hv).mpr dvd_rfl, ← pow_add, ← add_assoc] at he
    exact (Nat.dvd_add_iff_left dvd_rfl).mpr ((full_census_iff (by omega) hv).mp he)
  rintro ⟨j, rfl⟩ n hn k hk
  have hr := period_returns hv
  have hz : (2 : ℤ) ^ V ≠ 0 := by positivity
  have lengths : finrank Binary (Q (period V * j + n) (2 ^ V)) =
        2 * (period V * j) + finrank Binary (Q n (2 ^ V)) ∧
      simplified (period V * j + n) (2 ^ V) = period V * j + simplified n (2 ^ V) := by
    induction j with
    | zero => rw [Nat.mul_zero, zero_add, Nat.mul_zero, zero_add, zero_add]; exact ⟨rfl, rfl⟩
    | succ j ih =>
      rw [Nat.mul_succ, add_comm (period V * j), add_assoc, dimension_return hz hr,
        simplified_return hz hr, ih.1, ih.2]
      omega
  obtain ⟨hd, hs⟩ := lengths
  rw [census_succ (by omega) hv (by omega), census_succ hn hv hk, ← pow_add, hd, hs]
  congr 1
  omega

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
