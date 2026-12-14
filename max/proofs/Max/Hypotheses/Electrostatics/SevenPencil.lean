import Max.Hypotheses.Electrostatics.SevenIncidence

/-! # A triple of proportional coordinates in a pencil of weights

Assume infinitely many projective solutions with nonzero coefficients and
at most three zeros per nonzero weight vector in the space. In dimension
at most two, a contact with a vanishing coordinate spans its kernel.
The zero set is an entire proportionality class. The gradient test forces at
least two members per class. An odd number of coordinates forces a triple.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Module

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {W : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}

/-- In a weight pencil, a nonzero vector killing an active coordinate
spans the entire kernel of that coordinate. -/
theorem pencil_zero (dim : finrank ℂ W ≤ 2)
    {x u : ι → ℂ} (hx : x ∈ W) (hu : u ∈ W) (nu : u ≠ 0)
    {i j : ι} (xi : x i ≠ 0) (ui : u i = 0) (uj : u j = 0)
    {w : ι → ℂ} (hw : w ∈ W) (wi : w i = 0) : w j = 0 := by
  let f : (ι → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
  let K := W ⊓ f.ker
  have proper : K < W :=
    lt_of_le_not_ge inf_le_left fun h => xi (h hx).2
  have mem : u ∈ K := ⟨hu, ui⟩
  have eq : ℂ ∙ u = K := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    rw [finrank_span_singleton nu]
    have lt := Submodule.finrank_lt_finrank_of_lt proper
    omega
  have wk : w ∈ K := ⟨hw, wi⟩
  rw [← eq, Submodule.mem_span_singleton] at wk
  obtain ⟨c, rfl⟩ := wk
  rw [Pi.smul_apply, uj, smul_zero]

private theorem same_kernel (dim : finrank ℂ W ≤ 2) (C : Contact W W a)
    {i j : ι} (hi : i ∈ zeros C.s) (hj : j ∈ zeros C.s)
    {w : ι → ℂ} (hw : w ∈ W) (wi : w i = 0) : w j = 0 :=
  pencil_zero dim (C.mem 0) C.cube_mem C.cube_ne (pow_ne_zero 3 ((C.sol 0).ne i))
    (cube_zero.mpr (mem_zeros.mp hi)) (cube_zero.mpr (mem_zeros.mp hj)) hw wi

private theorem triple_contact (odd : Odd (Fintype.card ι)) (dim : finrank ℂ W ≤ 2)
    (hs : Sparse W) (ha : ∀ i, a i ≠ 0) (hm : Many W W a) :
    ∃ C : Contact W W a, (zeros C.s).card = 3 := by
  classical
  choose C hc using contact hm
  let S := Finset.univ.image (fun i => zeros (C i).s)
  have cover : S.biUnion id = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), hc i⟩
  have sub (i j k : ι) (hi : k ∈ zeros (C i).s) (hj : k ∈ zeros (C j).s) :
      zeros (C i).s ⊆ zeros (C j).s := by
    intro m hm
    apply mem_zeros.mpr
    apply cube_zero.mp
    exact same_kernel dim (C i) hi hm (C j).cube_mem (cube_zero.mpr (mem_zeros.mp hj))
  have dis : (S : Set (Finset ι)).PairwiseDisjoint id := by
    intro A hA B hB ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro k hi hj
    exact ne (Finset.Subset.antisymm (sub i j k hi hj) (sub j i k hj hi))
  by_contra! none
  have pair (A : Finset ι) (hA : A ∈ S) : (id A).card = 2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    have upper := (C i).small hs le_rfl
    have lower := (C i).large ha (hc i)
    have missing := none (C i)
    simp only [id_eq]
    omega
  have count := Finset.card_biUnion dis
  rw [cover, Finset.card_univ, Finset.sum_congr rfl pair, Finset.sum_const, smul_eq_mul] at count
  obtain ⟨n, hn⟩ := odd
  omega

/-- In a seven-coordinate pencil, three distinct coordinates must vanish
together on the entire weight space whenever one of them does. -/
theorem pencil_triple (size : Fintype.card ι = 7) (dim : finrank ℂ W ≤ 2)
    (hs : Sparse W) (ha : ∀ i, a i ≠ 0) (hm : Many W W a) :
    ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ w ∈ W, w i = 0 → w j = 0 ∧ w k = 0 := by
  obtain ⟨C, hC⟩ := triple_contact (by rw [size]; exact ⟨3, rfl⟩) dim hs ha hm
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ :=
    Finset.two_lt_card.mp (show 2 < (zeros C.s).card by omega)
  exact ⟨i, j, k, hij, hik, hjk, fun _ hw wi =>
    ⟨same_kernel dim C hi hj hw wi, same_kernel dim C hi hk hw wi⟩⟩

end Max.Hypotheses.Electrostatics.SevenSystem
