import Mhd.Kyp.Hall.Locality.PhysicalAlternativeCone
import Mhd.Kyp.Hall.Locality.PhysicalAdjointMoments
import Mhd.Kyp.Hall.Locality.PhysicalBudgetMix

/-!
# Separating the affine sample image

The two Boolean indices select the two displayed blocks. Combining
designs preserves all degree bounds, even for unrestricted affine
parameters and at radius zero.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Separation
noncomputable section

open Sampled Polynomial

variable {m R : ℕ}

private def row (P : Block) : Row := ![P.a,P.b,P.c]

private def pencil (m : ℕ) (D : Design R) (j : Fin (m/2) × Bool) : Row :=
  let y := gap (m := m) j.1
  row ((if j.2 then A else B) y (D.u.eval y) (D.p.eval y) (D.w.eval y) (D.v.eval y))

private theorem pencil_mem (D : Design R) : pencil m D ∈ cone _ ↔
    ∀ i, D.Passes (gap (m := m) i) := by
  constructor
  · intro h i
    exact (test_iff_pd (gap_pos i)).mpr ⟨h (i,true),h (i,false)⟩
  intro h
  rintro ⟨i,_|_⟩
  · exact ((test_iff_pd (gap_pos i)).mp (h i)).2
  exact ((test_iff_pd (gap_pos i)).mp (h i)).1

theorem combine_eval (a b : ℝ) (D E : Design R) (y : ℝ) :
    (Design.combine a b D E).u.eval y = a*D.u.eval y+b*E.u.eval y ∧
    (Design.combine a b D E).p.eval y = a*D.p.eval y+b*E.p.eval y ∧
    (Design.combine a b D E).w.eval y = a*D.w.eval y+b*E.w.eval y ∧
    (Design.combine a b D E).v.eval y = a*D.v.eval y+b*E.v.eval y := by
  have he (p q : ℝ[X]) :
      (Polynomial.C a*p+Polynomial.C b*q).eval y = a*p.eval y+b*q.eval y := by simp
  exact ⟨he _ _,he _ _,he _ _,he _ _⟩

private theorem convex_image (m R : ℕ) :
    Convex ℝ (Set.range (pencil (R := R) m)) := by
  rintro _ ⟨D,rfl⟩ _ ⟨E,rfl⟩ a b _ _ hab
  refine ⟨Design.combine a b D E,?_⟩
  funext ⟨i,j⟩ k
  obtain ⟨hu,hp,hw,hv⟩ := combine_eval a b D E (gap (m := m) i)
  simp only [pencil,hu,hp,hw,hv,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show b = 1-a by linarith only [hab]]
  cases j <;> fin_cases k <;> simp [row,A,B] <;> ring

private theorem disjoint_image (h : ¬Fits m R) :
    Disjoint (cone _) (Set.range (pencil (R := R) m)) := by
  rw [Set.disjoint_left]
  rintro _ hp ⟨D,rfl⟩
  exact h ⟨D,(pencil_mem D).mp hp⟩

/-- Nonpositivity holds on the entire affine image, without restricting the coefficients. -/
theorem separate_designs (h : ¬Fits m R) :
    ∃ Z : Fin (m/2) → Multiplier, (∀ i, (Z i).PSD) ∧ 0 < totalTrace m Z ∧
      ∀ D : Design R, paired m Z D ≤ 0 := by
  let D₀ : Design R := ⟨0,0,0,0,.inl rfl,by simp,by simp,.inl rfl⟩
  obtain ⟨Y,hp,ht,hy⟩ := separate (convex_image m R)
    ⟨_,Set.mem_range_self D₀⟩ (disjoint_image h)
  refine ⟨fun i => ⟨Y (i,true),Y (i,false)⟩,fun i => ⟨hp _,hp _⟩,?_,fun D => ?_⟩
  · simp only [Fintype.sum_prod_type,Fintype.sum_bool] at ht
    exact ht
  have hd := hy _ (Set.mem_range_self D)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at hd
  exact hd

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Separation
