import Max.Hypotheses.Electrostatics.KernelJetsOrbitSigns
import Max.Hypotheses.Electrostatics.KernelJetsSymmetryOctic
import Max.Hypotheses.Electrostatics.KernelJetsThreshold

/-! # Positive orbit obstructions to pairs using degree eight

Each positive linear combination is a finite measure on the indicated
zero set. It annihilates both full layers via the orbit projections.
The sextic plus octic obstruction needs an extra latitude.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

private theorem positive_sites {g h : Ambient → ℝ} {p f : ℝ → ℝ → ℝ} {s : ℝ}
    (pg : ∀ a : UnitNode Ambient, ∑ i, g (node a i).val = p (a.val 2 ^ 2) (R a.val))
    (ph : ∀ a : UnitNode Ambient, ∑ i, h (node a i).val = f (a.val 2 ^ 2) (R a.val))
    (outer : ∀ a : UnitNode Ambient, xy a.val = 0 ∨ a.val 2 ^ 2 ≤ s → 0 < g a.val + h a.val)
    (t q : ℝ) (valid : 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ (q = 1 ∨ t ≤ s)) :
    0 < p t (longitude t q) + f t (longitude t q) := by
  obtain ⟨ht,ht',hq,hq',site⟩ := valid
  rcases site with hq₁ | hts
  · exact orbit_positive pg ph (s := s) (fun a ha => outer a (ha.imp_right Eq.le))
      t q ht ht' hq hq' (Or.inl hq₁)
  · exact orbit_positive pg ph (s := t) (fun a site =>
      outer a (site.imp_right fun eq => eq.le.trans hts)) t q ht ht' hq hq' (Or.inr rfl)

theorem no_two_eight_small : ¬ StripPair 1 7 (1/10) := by
  rintro ⟨g,h,b,hg,hh,hb,sum,_⟩
  obtain ⟨A,pg⟩ := orbit_two hg
  obtain ⟨E,F,G,ph⟩ := orbit_eight hh
  have pos := positive_sites (p := fun t _ => A * P₂ t) pg ph (s := 1/10)
    (fun a ha => hb.trans_le (sum a ha))
  have a := pos 1 1 (by norm_num)
  have b := pos (1/3) 1 (by norm_num)
  have c := pos (1/5) 1 (by norm_num)
  have d := pos (3/5) 1 (by norm_num)
  have e := pos (1/10) (1/6) (by norm_num)
  norm_num [symEight, P₈, P₂, longitude] at a b c d e
  exact lt_irrefl (0:ℝ) (by
    linear_combination 2875*a + 12879*b + 13125*c + 10575*d + 12800*e)

theorem no_four_eight_small : ¬ StripPair 3 7 (1/10) := by
  rintro ⟨g,h,b,hg,hh,hb,sum,_⟩
  obtain ⟨A,B,pg⟩ := orbit_four hg
  obtain ⟨E,F,G,ph⟩ := orbit_eight hh
  have pos := positive_sites pg ph (s := 1/10) (fun a ha => hb.trans_le (sum a ha))
  have a := pos 1 1 (by norm_num)
  have b := pos (1/4) 1 (by norm_num)
  have c := pos (2/5) 1 (by norm_num)
  have d := pos (1/10) (1/3) (by norm_num)
  have e := pos (1/10) (1/4) (by norm_num)
  have f := pos (1/10) (1/8) (by norm_num)
  norm_num [symEight, symFour, P₈, longitude] at a b c d e f
  exact lt_irrefl (0:ℝ) (by
    linear_combination 16246*a + 42304*b + 16525*c + 17756*d + 46848*e + 4096*f)

theorem no_six_eight_small : ¬ StripPair 5 7 (1/10) := by
  rintro ⟨g,h,b,hg,hh,hb,sum,_⟩
  obtain ⟨C,D,pg⟩ := orbit_six hg
  obtain ⟨E,F,G,ph⟩ := orbit_eight hh
  have pos := positive_sites pg ph (s := 1/10) (fun a ha => hb.trans_le (sum a ha))
  have a := pos 0 1 (by norm_num)
  have b := pos 1 1 (by norm_num)
  have c := pos (1/5) 1 (by norm_num)
  have d := pos 0 (1/2) (by norm_num)
  have e := pos 0 (1/4) (by norm_num)
  have f := pos (1/10) (1/6) (by norm_num)
  norm_num [symEight, symSix, P₈, longitude] at a b c d e f
  exact lt_irrefl (0:ℝ) (by
    linear_combination 33600*a + 3113*b + 19125*c + 9504*d + 19968*e + 64000*f)

private theorem quartic_sites {g h : Ambient → ℝ} {p f : ℝ → ℝ → ℝ}
    (pg : ∀ a : UnitNode Ambient, ∑ i, g (node a i).val = p (a.val 2 ^ 2) (R a.val))
    (ph : ∀ a : UnitNode Ambient, ∑ i, h (node a i).val = f (a.val 2 ^ 2) (R a.val))
    (strict : ∀ a : UnitNode Ambient, xy a.val * (a.val 2 ^ 2 - 1/9) = 0 → 0 < g a.val + h a.val)
    (t q : ℝ) (valid : 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ (q = 1 ∨ t = 1/9)) :
    0 < p t (longitude t q) + f t (longitude t q) := by
  obtain ⟨ht,ht',hq,hq',site⟩ := valid
  exact orbit_positive pg ph (fun u hu => strict u (mul_eq_zero.mpr
    (hu.imp_right sub_eq_zero.mpr))) t q ht ht' hq hq' site

theorem two_eight_obstruction {g h : Ambient → ℝ} (hg : Band.Layer 1 g) (hh : Band.Layer 7 h) :
    ∃ u : UnitNode Ambient, xy u.val * (u.val 2 ^ 2 - 1/9) = 0 ∧ g u.val + h u.val ≤ 0 := by
  by_contra! strict
  obtain ⟨A,pg⟩ := orbit_two hg
  obtain ⟨E,F,G,ph⟩ := orbit_eight hh
  have pos := quartic_sites (p := fun t _ => A * P₂ t) pg ph strict
  have a := pos 1 1 (by norm_num)
  have b := pos (1/3) 1 (by norm_num)
  have c := pos (1/5) 1 (by norm_num)
  have d := pos (3/5) 1 (by norm_num)
  have e := pos (1/9) (1/4) (by norm_num)
  norm_num [symEight, P₈, P₂, longitude] at a b c d e
  exact lt_irrefl (0:ℝ) (by
    linear_combination 2537*a + 324*b + 4750*c + 1500*d + 6561*e)

/-- At the original exceptional latitude, raising only the second
degree from six to eight still cannot separate. -/
theorem four_eight_obstruction {g h : Ambient → ℝ} (hg : Band.Layer 3 g) (hh : Band.Layer 7 h) :
    ∃ u : UnitNode Ambient, xy u.val * (u.val 2 ^ 2 - 1/9) = 0 ∧ g u.val + h u.val ≤ 0 := by
  by_contra! strict
  obtain ⟨A,B,pg⟩ := orbit_four hg
  obtain ⟨E,F,G,ph⟩ := orbit_eight hh
  have pos := quartic_sites pg ph strict
  have a := pos 0 1 (by norm_num)
  have b := pos 1 1 (by norm_num)
  have c := pos (1/3) 1 (by norm_num)
  have d := pos (1/4) 1 (by norm_num)
  have e := pos (1/9) (1/2) (by norm_num)
  have f := pos (1/9) (1/4) (by norm_num)
  norm_num [symEight, symFour, P₈, longitude] at a b c d e f
  exact lt_irrefl (0:ℝ) (by
    linear_combination 3328*a + 304063*b + 383904*c + 589824*d + 107163*e + 1065798*f)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
