import Max.Hypotheses.PolyMax.Conditioned.Directional.Bands

/-! # Global signed count with independent dyadic observation scales -/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Packing.Charts Finset Set

set_option autoImplicit false
noncomputable section

private theorem arithmetic (n L : ℕ) (hn : 0 < n) :
    budget n (22*L + cost n 60 60) ≤ (4000000*(n+L))^3 := by
  unfold budget
  apply Nat.pow_le_pow_left
  unfold order cost
  omega

/-- No sign, height, genericity or separation hypotheses on the array.
Only the counted roots must be regular. The total precision loss at a
root may grow linearly with the local gap depth. -/
theorem count : ∃ C : ℕ, ∀ {n L : ℕ} (p : Fin n → Space) (q : Fin n → ℝ)
    (T : Finset Space), (∀ x ∈ T, Eligible p q L x) →
      T.card ≤ C * n * (n+L)^3 := by
  classical
  obtain ⟨M,cov⟩ := cover
  refine ⟨31 * M * 4000000^3,fun {n L} p q T ok => ?_⟩
  rcases T.eq_empty_or_nonempty with empty|⟨w,hw⟩
  · simp [empty]
  have hn : 0 < n := Nat.zero_lt_of_lt (ok w hw).choose_spec.choose.isLt
  have away (x) (hx : x ∈ T) : ∀ i, x ≠ p i := by
    obtain ⟨_,_,_,_,_,_,_,_,test,_⟩ := ok x hx
    exact test.regular.1.1
  have local_bound (c : Chart Space) (U : Finset Space) (sub : U ⊆ T)
      (fit : ∀ x ∈ U, ∃ r, Fits (univ.image p) c x r) :
      U.card ≤ M * budget n (22*L+cost n 60 60) := by
    obtain ⟨S,le,all⟩ := cov p c
    let part (s : Block n) := U.filter (s.Covers p q (22*L+cost n 60 60))
    have inc : U ⊆ S.biUnion part := by
      intro x hx
      obtain ⟨r,h⟩ := fit x hx
      obtain ⟨s,hs,a⟩ := all h (ok x (sub hx))
      exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hx,a⟩⟩
    calc
      _ ≤ ∑ s ∈ S, (part s).card := (Finset.card_le_card inc).trans card_biUnion_le
      _ ≤ ∑ _s ∈ S, budget n (22*L+cost n 60 60) :=
        sum_le_sum fun s _ => Block.count (s := s) (p := p) (q := q) _
          fun _ hx => (mem_filter.mp hx).2
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ le
  refine (count_sites hn p away local_bound).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M (arithmetic n L hn))).trans_eq ?_
  ring

/-- The same bound on the full selected locus, without a finiteness assumption. -/
theorem encard : ∃ C : ℕ, ∀ {n : ℕ} (L : ℕ) (p : Fin n → Space) (q : Fin n → ℝ),
    {x | Eligible p q L x}.encard ≤ ↑(C*n*(n+L)^3 : ℕ) := by
  obtain ⟨C,c⟩ := count
  refine ⟨C,fun {n} L p q => ?_⟩
  by_contra! lt
  have next : ((C*n*(n+L)^3 + 1 : ℕ) : ℕ∞) ≤ {x | Eligible p q L x}.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr lt
  obtain ⟨S,sub,eq⟩ := exists_subset_encard_eq next
  have fin := finite_of_encard_eq_coe eq
  rw [fin.encard_eq_coe_toFinset_card, Nat.cast_inj] at eq
  have le := c (L := L) p q fin.toFinset fun _ hx => sub (fin.mem_toFinset.mp hx)
  omega

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
