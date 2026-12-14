import Max.Hypotheses.Electrostatics.SevenIncidence

/-! # Excluding a projective line of weights

Consider seven nonzero coefficients and a three-dimensional weight space
in which every nonzero vector has at most three zero entries. On a projective
line carrying infinitely many solutions, each coordinate vanishes at just
one point. Three disjoint contacts are forced, and at least two must be
pairs. Each pair is proportional on the whole plane by the gradient test.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Module

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {W L : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}

/-- If two contacts share a zero, their cubed limits lie in the same
one-dimensional kernel in `L`. Thus a new zero forces disjointness. -/
private theorem separate (dim : finrank ℂ W = 3) (lt : L < W) (A B : Contact W L a)
    {i : ι} (hi : i ∈ zeros B.s) (out : i ∉ zeros A.s) :
    Disjoint (zeros A.s) (zeros B.s) := by
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  let f : (ι → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj j
  let K := L ⊓ f.ker
  have proper : K < L := by
    refine lt_of_le_not_ge inf_le_left fun h => ?_
    have z : cube (B.t 0) j = 0 := (h (B.mem 0)).2
    exact (B.sol 0).ne j (cube_zero.mp z)
  have inB : cube B.s ∈ K := ⟨B.cube_mem, cube_zero.mpr (mem_zeros.mp hj')⟩
  have line : ℂ ∙ cube B.s = K := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr inB)
    rw [finrank_span_singleton B.cube_ne]
    have lower := Submodule.finrank_lt_finrank_of_lt proper
    have upper := Submodule.finrank_lt_finrank_of_lt lt
    omega
  have inA : cube A.s ∈ K := ⟨A.cube_mem, cube_zero.mpr (mem_zeros.mp hj)⟩
  rw [← line, Submodule.mem_span_singleton] at inA
  obtain ⟨c, hc⟩ := inA
  apply out
  rw [mem_zeros, ← cube_zero, ← hc, Pi.smul_apply, cube_zero.mpr (mem_zeros.mp hi), smul_zero]

private theorem pair (ha : ∀ i, a i ≠ 0) (A : Contact W L a) (card : (zeros A.s).card = 2) :
    ∀ i ∈ zeros A.s, ∀ j ∈ zeros A.s, ∀ w ∈ W, w i = 0 → w j = 0 := by
  classical
  intro i hi j hj w hw hz
  by_contra ne
  obtain ⟨k, hk, hkj, hn⟩ := A.no_isolate ha hj hw ne
  have eq : ({k, j} : Finset ι) = zeros A.s := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [card, Finset.card_pair hkj])
    exact Finset.insert_subset hk (Finset.singleton_subset_iff.mpr hj)
  rw [← eq, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact hn hz
  · exact ne hz

/-- Infinite projective variation in a proper linear subspace is impossible
for seven nonzero coefficients and a sparse three-dimensional weight space. -/
theorem no_line (size : Fintype.card ι = 7) (dim : finrank ℂ W = 3)
    (hs : Sparse W) (ha : ∀ i, a i ≠ 0) (lt : L < W) (hm : Many W L a) : False := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  obtain ⟨A, hi⟩ := contact hm i
  have ua := A.small hs lt.le
  obtain ⟨j, _, oj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (zeros A.s).card < (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
  obtain ⟨B, hj⟩ := contact hm j
  have ab := separate dim lt A B hj oj
  have ub := B.small hs lt.le
  obtain ⟨k, _, ok⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (zeros A.s ∪ zeros B.s).card < (Finset.univ : Finset ι).card by
      rw [Finset.card_union_of_disjoint ab, Finset.card_univ]
      omega)
  obtain ⟨C, hk⟩ := contact hm k
  have ac := separate dim lt A C hk (fun h => ok (Finset.mem_union_left _ h))
  have bc := separate dim lt B C hk (fun h => ok (Finset.mem_union_right _ h))
  have total := Finset.card_le_univ (zeros A.s ∪ zeros B.s ∪ zeros C.s)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac, bc⟩),
    Finset.card_union_of_disjoint ab] at total
  have la := A.large ha hi
  have lb := B.large ha hj
  have lc := C.large ha hk
  have two (X Y : Contact W L a) (dis : Disjoint (zeros X.s) (zeros Y.s))
      (cx : (zeros X.s).card = 2) (cy : (zeros Y.s).card = 2) : False :=
    no_two_pairs dim hs cx cy dis (pair ha X cx) (pair ha Y cy)
  by_cases ca : (zeros A.s).card = 2
  · by_cases cb : (zeros B.s).card = 2
    · exact two A B ab ca cb
    exact two A C ac ca (by omega)
  exact two B C bc (by omega) (by omega)

end Max.Hypotheses.Electrostatics.SevenSystem
