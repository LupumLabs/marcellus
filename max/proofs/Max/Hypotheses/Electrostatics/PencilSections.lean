import Max.Hypotheses.Electrostatics.SectionCover
import Max.Hypotheses.Electrostatics.SevenPencil

/-! # Two complementary sections from a pencil of physical weights

A boundary support in the pencil omits an entire proportionality
class. Three different supports would cover every site at least twice.
Three pairwise intersections can account for at most six sites.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem Module

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {c : V} {S : Set V}

private theorem fixed_off_support {W : Submodule ℂ (ι → ℂ)} (rank : finrank ℂ W ≤ 2)
    (hq : ∀ i, q i ≠ 0) (ex : ∀ x ∈ S, Exceptional p q x)
    (sub : ∀ x ∈ S, (fun i => (weight p q x i : ℂ)) ∈ W)
    {u : ι → ℂ} (hu : u ∈ W) (nu : u ≠ 0) {i j : ι} (ui : u i = 0) (uj : u j = 0)
    (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
    weight p q y i / weight p q y j = weight p q x i / weight p q x j := by
  have nz (z) (hz : z ∈ S) : weight p q z j ≠ 0 :=
    div_ne_zero (hq _) (pow_ne_zero _ (dist_ne_zero.mpr ((ex z hz).1.1 j)))
  have test := pencil_zero rank (sub x hx) hu nu (Complex.ofReal_ne_zero.mpr (nz x hx)) uj ui
    (W.sub_mem (W.smul_mem (weight p q x j : ℂ) (sub y hy))
      (W.smul_mem (weight p q y j : ℂ) (sub x hx))) (by simp [mul_comm])
  rw [div_eq_div_iff (nz y hy) (nz x hx)]
  apply Complex.ofReal_injective
  simpa [sub_eq_zero, mul_comm] using test

variable [FiniteDimensional ℝ V]

/-- No sparsity or general-position assumption on the plane sections.
The rank bound is needed only on the given infinite subset. -/
theorem pencil_sections [DecidableEq ι] (size : 6 < Fintype.card ι)
    (dim : finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (hc : Center p c)
    (ex : ∀ x ∈ S, Exceptional p q x) (inf : S.Infinite)
    (rank : finrank ℝ (Submodule.span ℝ (weight p q '' S)) ≤ 2) :
    (∃ A, ChargedSection p q A ∧ ChargedSection p q Aᶜ ∧ TwoScales p q A) ∧
    ∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T) ∧ ∀ x ∈ T, Exceptional p q x := by
  let W := complexify (Submodule.span ℝ (weight p q '' S))
  have low : finrank ℂ W ≤ 2 := (finrank_complexify _).trans_le rank
  have sub (x) (hx : x ∈ S) : (fun i => (weight p q x i : ℂ)) ∈ W := by
    refine ⟨?_, ?_⟩
    · simp only [Complex.ofReal_re]
      exact Submodule.subset_span (Set.mem_image_of_mem _ hx)
    simp only [Complex.ofReal_im]
    exact Submodule.zero_mem _
  have boundary (i : ι) :
      ∃ A, ChargedSection p q A ∧ i ∉ A ∧ ∃ u ∈ W, u ≠ 0 ∧ ∀ k, u k = 0 ↔ k ∉ A := by
    obtain ⟨j, many⟩ := infinite_ratio hq span ex inf i
    have rev : ((fun x => weight p q x i / weight p q x j) '' S).Infinite := by
      intro small
      apply many
      simpa only [Set.image_image, inv_div] using small.image (fun t => t⁻¹)
    obtain ⟨A, hA, aj, out, u, hu, su⟩ := ChargedSection.separate_on dim hp hq hc ex sub rev
    exact ⟨A, hA, out, u, hu, fun h => (su j).mpr aj (by rw [h]; rfl),
      fun k => by simp [← su k]⟩
  have active (l : ι) : ∃ x ∈ W, x l ≠ 0 := by
    obtain ⟨x, hx⟩ := inf.nonempty
    exact ⟨_, sub x hx, Complex.ofReal_ne_zero.mpr
      (div_ne_zero (hq _) (pow_ne_zero _ (dist_ne_zero.mpr ((ex x hx).1.1 l))))⟩
  have cross {A B : Finset ι} {u v : ι → ℂ} (hu : u ∈ W) (hv : v ∈ W) (nv : v ≠ 0)
      (su : ∀ l, u l = 0 ↔ l ∉ A) (sv : ∀ l, v l = 0 ↔ l ∉ B)
      {k} (ak : k ∈ A) (bk : k ∉ B) (l) (al : l ∉ A) : l ∈ B := by
    by_contra bl
    obtain ⟨x, hx, nx⟩ := active l
    exact (su k).mp (pencil_zero low hx hv nv nx ((sv l).mpr bl)
      ((sv k).mpr bk) hu ((su l).mpr al)) ak
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨A, hA, ai, u, hu, nu, su⟩ := boundary i
  obtain ⟨j, aj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) hA.four)
  obtain ⟨B, hB, bj, v, hv, nv, sv⟩ := boundary j
  have cover := cross hu hv nv su sv aj bj
  have ab : A ≠ B := fun h => bj (h ▸ aj)
  have dis (k) (ak : k ∈ A) (bk : k ∈ B) : False := by
    obtain ⟨C, hC, ck, w, hw, nw, sw⟩ := boundary k
    have all : Finset.univ ⊆ A ∩ B ∪ A ∩ C ∪ B ∩ C := by
      intro l _
      simp only [Finset.mem_union, Finset.mem_inter]
      by_cases al : l ∈ A
      · by_cases bl : l ∈ B
        · exact .inl (.inl ⟨al, bl⟩)
        exact .inl (.inr ⟨al, cross hv hw nw sv sw bk ck l bl⟩)
      exact .inr ⟨cover l al, cross hu hw nw su sw ak ck l al⟩
    have total := Finset.card_le_card all
    rw [Finset.card_univ] at total
    have := Finset.card_union_le (A ∩ B ∪ A ∩ C) (B ∩ C)
    have first := Finset.card_union_le (A ∩ B) (A ∩ C)
    have a := hA.intersection dim hp hc hB ab
    have b := hA.intersection dim hp hc hC (fun h => ck (h ▸ ak))
    have d := hB.intersection dim hp hc hC (fun h => ck (h ▸ bk))
    omega
  have eq : B = Aᶜ := by
    ext k
    rw [Finset.mem_compl]
    exact ⟨fun h kA => dis k kA h, cover k⟩
  have fixed (l) (al : l ∈ A) := fixed_off_support low hq ex sub hv nv
    ((sv l).mpr (dis l al)) ((sv j).mpr bj)
  refine ⟨⟨A, hA, eq ▸ hB, TwoScales.of_fixed_ratios hq span aj ai ex inf fixed ?_⟩, ?_⟩
  · exact fun l al => fixed_off_support low hq ex sub hu nu
      ((su l).mpr al) ((su i).mpr ai)
  have four := hA.four
  obtain ⟨k, hk, l, hl, kl⟩ := Finset.one_lt_card.mp
    (show 1 < (A.erase j).card by rw [Finset.card_erase_of_mem aj]; omega)
  exact ChargedSection.whole_of_fixed dim hp hq
    (Finset.mem_erase.mp hk).1.symm (Finset.mem_erase.mp hl).1.symm kl inf ex
    (fixed k (Finset.mem_of_mem_erase hk)) (fixed l (Finset.mem_of_mem_erase hl))

end Max.Hypotheses.Electrostatics
