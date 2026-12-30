import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspTensor

/-! # Comparing two normalized jets

The same elementary product estimate applies to all the multilinear
contractions in the reduced quartic. The bound records both endpoint
sizes and the size of the difference after multiplication by D.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspPair

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {A B K L D C g s : ℝ} {u v : E}

/-- Both values have norm at most A, and the difference costs at most K/D for positive D. -/
structure Pair (D A K : ℝ) (u v : E) : Prop where
  first : ‖u‖ ≤ A
  last : ‖v‖ ≤ A
  diff : D * ‖u - v‖ ≤ K

theorem widen (a : Pair D A K u v) (size : A ≤ B) (diff : K ≤ L) : Pair D B L u v :=
  ⟨a.first.trans size,a.last.trans size,a.diff.trans diff⟩

theorem scaled [NormedSpace ℝ E] (hg : 0 < g) (hs : 0 < s)
    (first : g * ‖u‖ ≤ C*s) (last : g * ‖v‖ ≤ C*s)
    (diff : D * (g * ‖u-v‖) ≤ C*s) : Pair D C C ((g/s) • u) ((g/s) • v) := by
  have single (x : E) (h : g * ‖x‖ ≤ C*s) : ‖(g/s) • x‖ ≤ C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hg hs),div_mul_eq_mul_div]
    exact (div_le_iff₀ hs).mpr h
  refine ⟨single _ first,single _ last,?_⟩
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hg hs),
    div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hs]
  exact diff

private theorem product {a b m : ℝ} (hd : 0 ≤ D)
    (bound : m ≤ a*B + A*b) (first : D*a ≤ K) (last : D*b ≤ L)
    (a0 : 0 ≤ A) (b0 : 0 ≤ B) : D*m ≤ K*B + A*L := by
  linarith only [mul_le_mul_of_nonneg_left bound hd,mul_le_mul_of_nonneg_right first b0,
    mul_le_mul_of_nonneg_left last a0]

theorem evaluate [NormedSpace ℝ E] [NormedSpace ℝ F] {f h : E →L[ℝ] F}
    (hd : 0 ≤ D) (a : Pair D A K f h) (b : Pair D B L u v) :
    Pair D (A*B) (K*B + A*L) (f u) (h v) := by
  have a0 := (norm_nonneg _).trans a.first
  have b0 := (norm_nonneg _).trans b.first
  refine ⟨(f.le_opNorm _).trans (mul_le_mul a.first b.first (norm_nonneg _) a0),
    (h.le_opNorm _).trans (mul_le_mul a.last b.last (norm_nonneg _) a0),?_⟩
  refine product hd ?_ a.diff b.diff a0 b0
  rw [show f u - h v = (f-h) u + h (u-v) by rw [sub_apply,map_sub]; abel]
  exact (norm_add_le ..).trans (add_le_add
    (((f-h).le_opNorm _).trans (mul_le_mul_of_nonneg_left b.first (norm_nonneg _)))
    ((h.le_opNorm _).trans (mul_le_mul_of_nonneg_right a.last (norm_nonneg _))))

theorem pair {x y u v : Space} (hd : 0 ≤ D) (a : Pair D A K x y) (b : Pair D B L u v) :
    D * |⟪x,u⟫ - ⟪y,v⟫| ≤ K*B + A*L := by
  refine product hd ?_ a.diff b.diff
    ((norm_nonneg _).trans a.first) ((norm_nonneg _).trans b.first)
  rw [show ⟪x,u⟫ - ⟪y,v⟫ = ⟪x-y,u⟫ + ⟪y,u-v⟫ by rw [inner_sub_left,inner_sub_right]; ring]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b.first (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right a.last (norm_nonneg _))))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspPair
