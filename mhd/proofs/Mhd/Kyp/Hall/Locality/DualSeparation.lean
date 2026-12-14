import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Separation for affine inequalities

A storage functional exists if every finite convex combination of tests
with vanishing storage coefficient has strictly positive cost.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Dual
noncomputable section

open Set Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Carathéodory bounds the size of the compact simplices needed here. -/
private theorem compact_hull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let T (n : ℕ) := (fun a : (Fin n → ℝ) × (Fin n → E) => ∑ i, a.1 i • a.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ (univ.pi fun _ => s))
  have ht (n : ℕ) : IsCompact (T n) := by
    apply IsCompact.image
    · exact (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi fun _ => hs)
    fun_prop
  have he : convexHull ℝ s = ⋃ n : Fin (finrank ℝ E + 2), T n.val := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι,f,z,w,hz,hi,hw,hw',he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hl : Fintype.card ι ≤ finrank ℝ E + 1 :=
        hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
      refine ⟨⟨Fintype.card ι,Nat.lt_succ_of_le hl⟩,(w ∘ e,z ∘ e),⟨⟨fun i => (hw _).le,
        e.sum_comp w |>.trans hw'⟩,fun i _ => hz (mem_range_self _)⟩,?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans he
    rintro ⟨n,⟨w,z⟩,⟨⟨hw,hw'⟩,hz⟩,rfl⟩
    exact mem_convexHull_of_exists_fintype w z hw hw' (fun i => hz i (mem_univ _)) rfl
  rw [he]
  exact isCompact_iUnion fun n => ht _

/-- Normalize the separator on an extra test of unit cost and zero variation. -/
theorem separate {s : Set (E × ℝ)} (hs : IsCompact s)
    (h : ∀ z ∈ convexHull ℝ s, z.1 = 0 → 0 < z.2) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ z ∈ s, 0 < z.2 + f z.1 := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,by simp⟩
  let e : E × ℝ := (0,1)
  have hsep : (0 : E × ℝ) ∉ convexHull ℝ (insert e s) := by
    rw [convexHull_insert hne,convexJoin_singleton_left]
    intro h0
    simp only [mem_iUnion] at h0
    obtain ⟨z,hz,a,b,ha,hb,hab,he⟩ := h0
    have hf := congrArg Prod.fst he
    have hg := congrArg Prod.snd he
    simp [e] at hf hg
    rcases hf with rfl|hzero
    · simp at hg
      linarith
    have hp := h z hz hzero
    have : 0 < b := lt_of_le_of_ne hb fun h => by rw [← h] at hg; simp at hg; linarith
    exact (add_pos_of_nonneg_of_pos ha (mul_pos this hp)).ne' hg
  obtain ⟨g,u,hu,hg⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
    (compact_hull (hs.insert e)).isClosed hsep
  rw [map_zero] at hu
  have gp : 0 < g e := hu.trans (hg e (subset_convexHull ℝ _ (mem_insert _ _)))
  refine ⟨(g e)⁻¹ • (g.toLinearMap.comp (LinearMap.inl ℝ E ℝ)),?_⟩
  intro z hz
  have hpos := hu.trans (hg z (subset_convexHull ℝ _ (mem_insert_of_mem _ hz)))
  rw [show z = z.2 • e + (z.1,0) by simp [e],map_add,map_smul,smul_eq_mul] at hpos
  change 0 < z.2 + (g e)⁻¹ * g (z.1,0)
  rw [← div_eq_inv_mul,add_div' _ _ _ gp.ne',lt_div_iff₀ gp,zero_mul]
  exact hpos

end
end Mhd.Kyp.Hall.Model.Cycle.Dual
