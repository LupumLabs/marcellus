import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStrip

/-! # The exact admissible widths for three increments

For widths b, forming the eight signed cofactor sums gives a sharp
threshold. The determinant is compared against their largest norm.
Signs are taken at the same three labels. Singular triples are excluded
by the zero-width test at each actual equilibrium.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteWidth

open Electrostatics JointWeakDeletePlane JointWeakDeleteMenu JointWeakDeleteCofactor
open JointWeakDeleteStrip JointWeakDeleteVertex RayPruneProjectionAtom NormedSpace Finset
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {c : ℝ}
  {v : Fin 3 → Space} {b : Fin 3 → ℝ}

def corner (b : Fin 3 → ℝ) (s : Fin 3 → Bool) := fun i => if s i then b i else -b i

theorem sharp (nz : (rows v).det ≠ 0) (nn : ∀ a, 0 ≤ b a) :
    Fits v b univ ↔ ∃ s : Fin 3 → Bool, |(rows v).det| ≤ ‖solve v (corner b s)‖ := by
  constructor
  · rintro ⟨e,he,unit⟩
    have cp : IsCompact (box v b univ) :=
      compact (Function.Embedding.refl _) (fun _ => mem_univ _) nz
    obtain ⟨u,hu,best⟩ := cp.exists_isMaxOn ⟨e,he⟩ continuous_norm.continuousOn
    have all : tight v b univ u = univ :=
      eq_of_subset_of_card_le (filter_subset ..) (by simpa using active hu best)
    let s := fun a => decide (0 ≤ ⟪v a,u⟫)
    have eq : corner b s = fun a => ⟪v a,u⟫ := by
      funext a
      have h := (mem_filter.mp (show a ∈ tight v b univ u by rw [all]; exact mem_univ _)).2
      simp only [corner,s,decide_eq_true_eq]
      split_ifs with pos
      · exact h.symm.trans (abs_of_nonneg pos)
      rw [← h,abs_of_neg (lt_of_not_ge pos),neg_neg]
    refine ⟨s,?_⟩
    rw [eq,restore,norm_smul,Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (unit.symm.trans_le (best he))
  rintro ⟨s,le⟩
  have pos := (abs_pos.mpr nz).trans_le le
  refine ⟨_,?_,norm_normalize (norm_pos_iff.mp pos)⟩
  intro i _
  have abs : |corner b s i| = b i := by
    unfold corner
    split <;> simp [abs_of_nonneg (nn i)]
  rw [NormedSpace.normalize,real_inner_smul_right,projection,abs_mul,
    abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,abs_mul,abs]
  exact mul_le_mul_of_nonneg_right le (nn _)

theorem iff_width (base : Thick p q 0) (nn : 0 ≤ c) :
    Thick p q c ↔ ∀ x, Equilibrium p q x → ∀ j (i : Fin 3 ↪ Fin n), (∀ a, i a ≠ j) →
      ∀ s : Fin 3 → Bool, ‖solve (shift p q x j ∘ i) (corner (fun _ => c) s)‖ <
        |(rows (shift p q x j ∘ i)).det| := by
  have nz (x : Space) (h : Equilibrium p q x) (j : Fin n) (i : Fin 3 ↪ Fin n)
      (miss : ∀ a, i a ≠ j) : (rows (shift p q x j ∘ i)).det ≠ 0 :=
    live le_rfl base h (Finset.Subset.refl (univ.erase j)) i
      (fun a => mem_erase.mpr ⟨miss a,mem_univ _⟩)
  constructor
  · intro th x root j i miss s
    by_contra! le
    obtain ⟨e,he,unit⟩ := (sharp (nz x root j i miss) (fun _ => nn)).mpr ⟨s,le⟩
    let T := hits p q x j (fun _ => c) (univ.erase j) e
    have mem (a) : i a ∈ T := by
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨miss a,mem_univ _⟩,?_⟩
      rw [← change]
      exact he a (mem_univ _)
    let g : Fin 3 → T := fun a => ⟨_,mem a⟩
    have inj : Function.Injective g := fun _ _ eq => i.injective (congrArg Subtype.val eq)
    have high : 3 ≤ T.card := by simpa using Fintype.card_le_of_injective g inj
    exact (show ¬ (3 ≤ 2) by decide) (high.trans (th x root e unit j))
  intro h
  apply thick
  intro x root e unit j i miss
  by_contra! le
  have fit : Fits (shift p q x j ∘ i) (fun _ => c) univ :=
    ⟨e,fun a _ => by rw [Function.comp_apply,shift,change]; exact le a,unit⟩
  obtain ⟨s,hit⟩ := (sharp (nz x root j i miss) (fun _ => nn)).mp fit
  exact (h _ root j i miss s).not_ge hit

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteWidth
