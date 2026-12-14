import Max.Hypotheses.Electrostatics.KernelJetsDecicOrbit
import Max.Hypotheses.Electrostatics.KernelJetsSymmetryOctic
import Max.Hypotheses.Electrostatics.KernelJetsThreshold
import Max.Hypotheses.Electrostatics.KernelJetsOrbitLayer

/-! # Obstructions with upper degree ten

The five orbits already lie on the meridians and the equator. The
quartic zonal moment is negative and the horizontal moment vanishes.
For the quadratic and sextic the leading sign forces zero orbit sums.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic

variable {s : ℝ}

theorem orbit_leading_signs {g : Ambient → ℝ} {p : ℝ → ℝ → ℝ} (hs : 0 ≤ s)
    (pg : ∀ a : UnitNode Ambient, ∑ i, g (node a i).val = p (a.val 2 ^ 2) (R a.val))
    (lead : ∀ u : UnitNode Ambient, u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ s → 0 ≤ g u.val) :
    0 ≤ p 1 0 ∧ 0 ≤ p 0 1 ∧ 0 ≤ p 0 (-1) := by
  have sign (a : UnitNode Ambient) (ha : a.val 2 ^ 2 = 1 ∨ a.val 2 ^ 2 = 0) :
      0 ≤ p (a.val 2 ^ 2) (R a.val) := by
    rw [← pg]
    refine Finset.sum_nonneg fun i _ => lead _ ?_
    rw [node_height]
    exact ha.imp_right (fun h => h.trans_le hs)
  refine ⟨?_,?_,?_⟩
  · simpa [R_apply] using
      sign ⟨EuclideanSpace.single 2 1, by simp⟩ (Or.inl (by simp))
  · simpa [R_apply] using
      sign ⟨EuclideanSpace.single 0 1, by simp⟩ (Or.inr (by simp))
  · let d : UnitNode Ambient := ⟨!₂[Real.sqrt (1/2), Real.sqrt (1/2), 0], by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        Matrix.cons_val_two, Real.sq_sqrt]⟩
    have hd := sign d (Or.inr (by norm_num [d, Matrix.cons_val_two]))
    norm_num [d, R_apply, Matrix.cons_val_two, Real.sq_sqrt] at hd
    exact hd

theorem no_four_ten (hs : 0 ≤ s) : ¬ StripPair 3 9 s := by
  rintro ⟨g,h,b,hg,hh,hb,sum,lead⟩
  obtain ⟨A,B,pg⟩ := orbit_four hg
  have pole := (orbit_leading_signs hs pg lead).1
  have pos := Decic.positive hh pg (fun a ha => hb.trans_le
    (sum a (ha.imp_right fun eq => eq.trans_le hs)))
  unfold symFour at pole pos
  linarith only [pole,pos]

theorem no_two_ten (hs : 0 ≤ s) : ¬ StripPair 1 9 s := by
  rintro ⟨g,h,b,hg,hh,hb,sum,lead⟩
  obtain ⟨A,pg⟩ := orbit_two hg
  have axis := (orbit_leading_signs (p := fun t _ => A * P₂ t) hs pg lead).2.1
  have pos := Decic.positive (p := fun t _ => A * P₂ t) hh pg (fun a ha => hb.trans_le
    (sum a (ha.imp_right fun eq => eq.trans_le hs)))
  unfold P₂ at axis pos
  linarith only [axis,pos]

theorem no_six_ten (hs : 0 ≤ s) : ¬ StripPair 5 9 s := by
  rintro ⟨g,h,b,hg,hh,hb,sum,lead⟩
  obtain ⟨C,D,pg⟩ := orbit_six hg
  obtain ⟨pole,axis,diag⟩ := orbit_leading_signs hs pg lead
  have pos := Decic.positive hh pg (fun a ha => hb.trans_le
    (sum a (ha.imp_right fun eq => eq.trans_le hs)))
  unfold symSix at pole axis diag pos
  linarith only [pole,axis,diag,pos]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
