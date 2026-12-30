import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteVertex

/-! # A finite menu of normals for an arbitrary specified subset

Three labels and three signs encode a candidate by cofactors.
For a subset of size at least three in general position these tests
are equivalent to feasibility over all unit normals. This permits
both the subset and the widths to depend on previous observations.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMenu

open NormedSpace JointWeakDeleteCofactor JointWeakDeleteVertex
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {v : Fin n → Space} {b : Fin n → ℝ} {T : Finset (Fin n)}

abbrev Code (n : ℕ) := (Fin 3 ↪ Fin n) × (Fin 3 → Bool)

def level (b : Fin n → ℝ) (t : Code n) (a : Fin 3) :=
  if t.2 a then b (t.1 a) else -b (t.1 a)

def raw (v : Fin n → Space) (b : Fin n → ℝ) (t : Code n) :=
  solve (v ∘ t.1) (level b t)

def normal (v : Fin n → Space) (b : Fin n → ℝ) (t : Code n) :=
  NormedSpace.normalize (raw v b t)

def Live (v : Fin n → Space) (T : Finset (Fin n)) :=
  ∀ i : Fin 3 ↪ Fin n, (∀ a, i a ∈ T) → (rows (v ∘ i)).det ≠ 0

def Fits (v : Fin n → Space) (b : Fin n → ℝ) (T : Finset (Fin n)) :=
  ∃ e ∈ box v b T, ‖e‖ = 1

theorem count (n : ℕ) : Fintype.card (Code n) ≤ 8*n^3 := by
  rw [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)

theorem triple (many : 3 ≤ T.card) :
    ∃ i : Fin 3 ↪ Fin n, ∀ a, i a ∈ T := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card T by
      rwa [Fintype.card_coe,Fintype.card_fin])
  exact ⟨⟨fun a => (f a).val,Subtype.val_injective.comp f.injective⟩,fun a => (f a).property⟩

theorem encode {u : Space} (hu : u ∈ box v b T) (best : IsMaxOn norm (box v b T) u) :
    ∃ t : Code n, (∀ a, t.1 a ∈ T) ∧ raw v b t = (rows (v ∘ t.1)).det • u := by
  obtain ⟨i,h⟩ := triple (active hu best)
  let s : Fin 3 → Bool := fun a => decide (0 ≤ ⟪v (i a),u⟫)
  have eq : level b (i,s) = fun a => ⟪v (i a),u⟫ := by
    funext a
    have e := (Finset.mem_filter.mp (h a)).2
    simp only [level,s,decide_eq_true_eq]
    split_ifs with pos
    · exact (abs_of_nonneg pos).symm.trans e |>.symm
    rw [← e,abs_of_neg (lt_of_not_ge pos),neg_neg]
  refine ⟨(i,s),fun a => (Finset.mem_filter.mp (h a)).1,?_⟩
  rw [raw,eq]
  exact restore (v ∘ i) u

theorem detect (many : 3 ≤ T.card) (live : Live v T) (fit : Fits v b T) :
    ∃ t : Code n, (∀ a, t.1 a ∈ T) ∧
      |(rows (v ∘ t.1)).det| ≤ ‖raw v b t‖ ∧
      ∀ i ∈ T, |⟪v i,raw v b t⟫| ≤ |(rows (v ∘ t.1)).det| * b i := by
  obtain ⟨e,he,unit⟩ := fit
  obtain ⟨i,mem⟩ := triple many
  obtain ⟨u,hu,best⟩ := (compact (b := b) i mem (live i mem)).exists_isMaxOn
    ⟨e,he⟩ continuous_norm.continuousOn
  obtain ⟨t,sub,eq⟩ := encode hu best
  have le : 1 ≤ ‖u‖ := unit.symm.trans_le (best he)
  refine ⟨t,sub,?_,?_⟩
  · rw [eq,norm_smul,Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) le
  intro a ha
  rw [eq,real_inner_smul_right,abs_mul]
  exact mul_le_mul_of_nonneg_left (hu _ ha) (abs_nonneg _)

theorem choose (many : 3 ≤ T.card) (live : Live v T) (fit : Fits v b T) :
    ∃ t : Code n, (∀ a, t.1 a ∈ T) ∧
      ‖normal v b t‖ = 1 ∧ normal v b t ∈ box v b T := by
  obtain ⟨t,sub,le,h⟩ := detect many live fit
  have pos := (abs_pos.mpr (live _ sub)).trans_le le
  refine ⟨t,sub,norm_normalize (norm_pos_iff.mp pos),fun i hi => ?_⟩
  have small := h i hi
  have nn : 0 ≤ b i := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans small) (abs_pos.mpr (live _ sub))
  rw [normal,NormedSpace.normalize,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr pos),
    inv_mul_le_iff₀ pos]
  exact small.trans (mul_le_mul_of_nonneg_right le nn)

theorem fits_iff (many : 3 ≤ T.card) (live : Live v T) :
    Fits v b T ↔ ∃ t : Code n, (∀ a, t.1 a ∈ T) ∧
      ‖normal v b t‖ = 1 ∧ normal v b t ∈ box v b T :=
  ⟨choose many live,fun ⟨_,_,unit,mem⟩ => ⟨_,mem,unit⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMenu
