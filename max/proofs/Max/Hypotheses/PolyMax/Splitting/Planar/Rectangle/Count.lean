import Max.Hypotheses.PolyMax.Splitting.Planar.Rectangle.Zoom

/-! # Counting successful rectangles under a common perturbation

In one chart the quadrant signs are recoverable from an interior point.
Different charts land in disjoint neighborhoods. Thus the family of
successful tests injects into the perturbed root set.
-/

namespace Max.Hypotheses.PolyMax.Rectangle

open Set Filter Topology Stencil
open scoped Classical

set_option autoImplicit false
noncomputable section

private theorem side_eq {ε η : Bool} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (eq : side ε * x = side η * y) : ε = η := by
  cases ε <;> cases η <;> simp [side] at * <;> linarith

variable {ι A E : Type*} [Fintype ι] [TopologicalSpace A] {q : A}

/-- A successful rectangle need not occur at every old point. Only the
total number of successes matters. -/
theorem count (root : A → E → Prop) (wins : ι → Bool → Bool → Prop)
    {a b : ι → ℝ} {chart : ι → ℝ × ℝ → E} {U : ι → Set E} (pos : ∀ i, 0 ≤ a i)
    (sep : Pairwise (fun i j => Disjoint (U i) (U j)))
    (into : ∀ i, MapsTo (chart i) (Icc (-b i) (b i) ×ˢ Icc (-1:ℝ) 1) (U i))
    (inj : ∀ i, InjOn (chart i) (Icc (-b i) (b i) ×ˢ Icc (-1:ℝ) 1))
    (card : Fintype.card ι ≤ Fintype.card {x : ι × Bool × Bool // wins x.1 x.2.1 x.2.2})
    (hit : ∀ i ε η, wins i ε η → ∀ᶠ r in 𝓝 q,
      ∃ z ∈ Ioo (a i) (b i) ×ˢ Ioo (0:ℝ) 1,
        root r (chart i (side ε * z.1,side η * z.2))) :
    ∀ᶠ r in 𝓝 q, ∃ y : ι → E, Function.Injective y ∧
      ∀ i, root r (y i) ∧ y i ∈ ⋃ j, U j := by
  let W := {x : ι × Bool × Bool // wins x.1 x.2.1 x.2.2}
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  have hits (x : W) := hit _ _ _ x.property
  filter_upwards [eventually_all.mpr hits] with r h
  choose z openBox roots using h
  let w (x : W) := turn x.val.2.1 x.val.2.2 (z x)
  let y (x : W) := chart x.val.1 (w x)
  have box (x : W) : w x ∈ Icc (-b x.val.1) (b x.val.1) ×ˢ Icc (-1:ℝ) 1 :=
    turn_maps (pos x.val.1) _ _ ⟨Ioo_subset_Icc_self (openBox x).1,
      Ioo_subset_Icc_self (openBox x).2⟩
  have loc (x : W) : y x ∈ U x.val.1 := into _ (box x)
  have one : Function.Injective y := by
    intro x x' eq
    have base : x.val.1 = x'.val.1 := by
      by_contra ne
      exact Set.disjoint_left.mp (sep ne) (loc x) (eq.symm ▸ loc x')
    have equal : w x = w x' := by
      apply inj x.val.1 (box x) (by rw [base]; exact box x')
      change chart x.val.1 (w x) = chart x'.val.1 (w x') at eq
      exact eq.trans (by rw [base])
    apply Subtype.ext
    refine Prod.ext base (Prod.ext ?_ ?_)
    · exact side_eq ((pos _).trans_lt (openBox x).1.1)
        ((pos _).trans_lt (openBox x').1.1) (congrArg Prod.fst equal)
    · exact side_eq (openBox x).2.1 (openBox x').2.1 (congrArg Prod.snd equal)
  exact ⟨y ∘ e,one.comp e.injective,fun i => ⟨roots (e i),mem_iUnion.mpr ⟨_,loc (e i)⟩⟩⟩

end
end Max.Hypotheses.PolyMax.Rectangle
