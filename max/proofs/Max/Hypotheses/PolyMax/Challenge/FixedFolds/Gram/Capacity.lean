import Max.Hypotheses.PolyMax.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! # Counting free parameters of a four-site configuration

Work inside the algebraic matroid of the reals. Its flats are precisely
the subfields closed under real algebraic extensions.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram

open Set

set_option autoImplicit false
noncomputable section

open AlgebraicIndependent

variable {p : Fin 4 → Space} {s : Set (Fin 4 × Fin 3)}

private theorem capacity (hs : 11 ≤ s.ncard)
    (ind : AlgebraicIndependent ℚ (fun i : s => p i.val.1 i.val.2)) (S : Set ℝ)
    (gen : ∀ K : IntermediateField ℚ ℝ, S ⊆ K → (∀ a : ℝ, IsAlgebraic K a → a ∈ K) →
      ∀ i j, IsAlgebraic K (p i j)) :
    11 ≤ (matroid ℚ ℝ).eRk S := by
  let M := matroid ℚ ℝ
  obtain ⟨T,heq,hT⟩ := matroid_isFlat_iff.mp (Matroid.isFlat_closure (M := M) S)
  have closed (a : ℝ) (ha : IsAlgebraic T a) : a ∈ T := by
    change a ∈ (T : Set ℝ)
    rw [heq]
    exact hT a ha
  let K : IntermediateField ℚ ℝ :=
    { T with inv_mem' := fun {a} ha =>
        closed _ (IsAlgebraic.inv (show IsAlgebraic T a from
          isAlgebraic_algebraMap (⟨a,ha⟩ : T))) }
  have sub : S ⊆ K := show S ⊆ (T : Set ℝ) from heq.symm ▸ M.subset_closure S
  let f (i : s) := p i.val.1 i.val.2
  have independent : M.Indep (range f) := ind.to_subtype_range
  have inside : range f ⊆ M.closure S := by
    rintro _ ⟨i,rfl⟩
    exact hT _ (gen K sub closed i.val.1 i.val.2)
  have le := independent.encard_le_eRk_of_subset inside
  rw [Matroid.eRk_closure_eq,← (finite_range f).cast_ncard_eq,
    ncard_range_of_injective ind.injective,Nat.card_coe_set_eq] at le
  exact le_trans (by exact_mod_cast hs : (11 : ℕ∞) ≤ s.ncard) le

private theorem size {ι : Type} [Finite ι] (b : ι → ℝ) : (range b).encard ≤ Nat.card ι := by
  rw [← image_univ]
  exact (encard_image_le b univ).trans (by rw [← (toFinite univ).cast_ncard_eq,ncard_univ])

/-- Ten parameters cannot carry eleven independent site coordinates. -/
theorem dependent (hs : 11 ≤ s.ncard)
    (ind : AlgebraicIndependent ℚ (fun i : s => p i.val.1 i.val.2))
    {ι : Type} [Finite ι] (b : ι → ℝ) (hm : Nat.card ι ≤ 10)
    (alg : ∀ K : IntermediateField ℚ ℝ, (∀ i, b i ∈ K) → ∀ i j, IsAlgebraic K (p i j)) :
    False := by
  have le := capacity hs ind (range b) fun K sub _ =>
    alg K (fun i => sub (mem_range_self i))
  have upper := le.trans (((matroid ℚ ℝ).eRk_le_encard _).trans (size b))
  have : 11 ≤ Nat.card ι := by exact_mod_cast upper
  omega

/-- Five invariants are independent when six extra parameters suffice
to reconstruct a generic four-site array up to algebraic choices. -/
theorem five (hs : 11 ≤ s.ncard)
    (ind : AlgebraicIndependent ℚ (fun i : s => p i.val.1 i.val.2))
    (g : Fin 5 → ℝ) (b : Fin 6 → ℝ)
    (gen : ∀ K : IntermediateField ℚ ℝ, (∀ i, g i ∈ K) → (∀ i, b i ∈ K) →
      (∀ a : ℝ, IsAlgebraic K a → a ∈ K) → ∀ i j, IsAlgebraic K (p i j)) :
    AlgebraicIndependent ℚ g := by
  let M := matroid ℚ ℝ
  have le := capacity hs ind (range g ∪ range b) fun K sub =>
    gen K (fun i => sub (.inl (mem_range_self i))) (fun i => sub (.inr (mem_range_self i)))
  have low : 5 ≤ M.eRk (range g) := by
    have h : 11 ≤ M.eRk (range g) + 6 := le.trans
      ((M.eRk_union_le_eRk_add_encard _ _).trans (add_le_add_right (show (range b).encard ≤ 6 by simpa using size b) _))
    apply (ENat.add_le_add_iff_right (show (6 : ℕ∞) ≠ ⊤ by simp)).mp
    exact le_trans (by norm_num : (5 : ℕ∞) + 6 ≤ 11) h
  have eq : (range g).encard = 5 := le_antisymm (by simpa using size g)
    (low.trans (M.eRk_le_encard _))
  have inj : Function.Injective g := by
    apply injOn_univ.mp
    apply (toFinite univ).injOn_of_encard_image_eq
    simpa using eq
  apply AlgebraicIndependent.of_subtype_range inj
  have hi : M.Indep (range g) := (Matroid.indep_iff_eRk_eq_encard_of_finite
    (finite_range g)).mpr (le_antisymm (M.eRk_le_encard _) (by rw [eq]; exact low))
  exact hi

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram
