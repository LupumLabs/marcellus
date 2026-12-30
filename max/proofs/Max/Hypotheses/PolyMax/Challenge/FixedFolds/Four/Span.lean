import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Recover

/-! # The full-rank alternative -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

def Independent (e v w : Space) : Prop :=
  ∀ a b c : ℝ, a • v - b • w - c • e = 0 → a = 0 ∧ b = 0 ∧ c = 0

variable {p : Fin 4 → Space} {e x y v w : Space}

theorem full (aff : AffineIndependent ℝ p) {V : Submodule ℝ Space}
    (mem : ∀ i, x-p i ∈ V) : V = ⊤ := by
  have sub : vectorSpan ℝ (Set.range p) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change p i - p j ∈ V
    rw [show p i - p j = (x-p j)-(x-p i) by abel]
    exact V.sub_mem (mem j) (mem i)
  rw [← direction_affineSpan,aff.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by norm_num [Space]),AffineSubspace.direction_top] at sub
  exact top_unique sub

theorem independent (aff : AffineIndependent ℝ p)
    (loc : ∀ i, Site e v w (x-p i) (y-p i))
    (nh : ∀ i, h e v w (x-p i) (y-p i) ≠ 0) : Independent e v w := by
  let f : Fin 3 → Space := ![v,w,e]
  let V := Submodule.span ℝ (Set.range f)
  have hv : v ∈ V := Submodule.subset_span ⟨0,rfl⟩
  have hw : w ∈ V := Submodule.subset_span ⟨1,rfl⟩
  have he : e ∈ V := Submodule.subset_span ⟨2,rfl⟩
  have top : V = ⊤ := by
    refine full (x := x) aff ?_
    intro i
    apply (V.smul_mem_iff (nh i)).mp
    rw [(loc i).left]
    exact V.sub_mem (V.sub_mem (V.smul_mem _ hv) (V.smul_mem _ hw)) (V.smul_mem _ he)
  have li : LinearIndependent ℝ f := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,show Submodule.span ℝ (Set.range f) =
      ⊤ from top,finrank_top]
    norm_num [Space]
  intro a b c eq
  have sum : ∑ i, (![a,-b,-c] i) • f i = 0 := by
    simpa [f,Fin.sum_univ_three,sub_eq_add_neg] using eq
  have van := Fintype.linearIndependent_iff.mp li _ sum
  exact ⟨van 0,neg_eq_zero.mp (van 1),neg_eq_zero.mp (van 2)⟩

theorem Independent.diff (ind : Independent e v w) (ne : e ≠ 0) : pin e v ≠ ⟪e,v⟫^2 := by
  intro bad
  have eq : ‖e‖^2 • v - (0:ℝ) • w - ⟪e,v⟫ • e = 0 := by
    rw [zero_smul,sub_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,norm_smul,
      norm_smul,real_inner_smul_left,real_inner_smul_right,real_inner_comm e v,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    unfold pin at bad
    linear_combination ‖e‖^2 * bad
  exact (by positivity : ‖e‖^2 ≠ 0) (ind _ _ _ eq).1

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
