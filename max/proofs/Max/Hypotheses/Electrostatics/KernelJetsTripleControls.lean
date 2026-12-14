import Max.Hypotheses.Electrostatics.KernelJetsTripleSharp
import Max.Hypotheses.Electrostatics.KernelJetsOcticStrip

/-! # Sharpness controls for three layers -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Triple

set_option autoImplicit false
noncomputable section

open JetControl Cubic

private theorem inside : 3/26 ≤ tripleThreshold :=
  (triple_sign (by norm_num : (3:ℝ)/26 ≤ 1/8)).mp (by norm_num)

/-- The old witness already loses the second prefix on a diagonal
strictly inside the attainable strip. -/
theorem diagonal_failure :
    ∃ u : UnitNode Ambient, u.val 2 ^ 2 ≤ tripleThreshold ∧
      stripFour u.val + stripSix u.val = -23177/17576 := by
  obtain ⟨u,hz,hr,-⟩ := exists_longitude (t := 3/26) (q := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨u,hz.trans_le inside,?_⟩
  unfold stripFour stripSix P₄ P₆
  rw [show u.val 2 ^ 6 = (u.val 2 ^ 2)^3 by ring,
    show u.val 2 ^ 4 = (u.val 2 ^ 2)^2 by ring, hz, hr]
  norm_num [longitude]

/-- The total and second prefix still have margin one at 29/250.
Here the first prefix fails and no other controlled triple can work. -/
theorem first_failure :
    (∃ u : UnitNode Ambient, u.val 2 ^ 2 = 29/250 ∧ four u.val < 0) ∧
    ¬ ∃ i j k, i ≤ j ∧ j ≤ k ∧ StripTriple i j k (29/250) := by
  obtain ⟨u,hz,-⟩ := exists_longitude (t := 29/250) (q := 1)
    (by norm_num) (by norm_num) zero_le_one le_rfl
  refine ⟨⟨u,hz,?_⟩, mt triple_threshold.mp tripleThreshold_bounds.2.not_ge⟩
  norm_num [four, symFour, hz]

/-- Three meridian sites and two prefix sites force a positive order-eight
component. Their weighted sum cancels the sextic and the other octic modes. -/
private theorem five_sites {A C D E F G : ℝ} (ha : 0 ≤ A)
    (eq : 0 ≤ symFour A 0 0 1 + symSix C D 0 1)
    (diag : 0 ≤ symFour A 0 (3/26) (-(1-3/26)^2) + symSix C D (3/26) (-(1-3/26)^2))
    (mer : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 < symFour A 0 t ((1-t)^2) + symSix C D t ((1-t)^2) + symEight E F G t ((1-t)^2)) :
    0 < G := by
  have a := mer (1/6) (by norm_num) (by norm_num)
  have b := mer (1/2) (by norm_num) (by norm_num)
  have c := mer (3/5) (by norm_num) (by norm_num)
  unfold symEight P₈ at a b c
  unfold symFour symSix at a b c eq diag
  linarith only [a,b,c,eq,diag,ha]

/-- For every endpoint certificate in degrees four, six and eight, the
order-eight term survives averaging over signed horizontal permutations. -/
theorem order_eight_required {g h f : Ambient → ℝ} (hg : Band.Layer 3 g)
    (hh : Band.Layer 5 h) (hf : Band.Layer 7 f)
    (mer : ∀ u : UnitNode Ambient, xy u.val = 0 → 0 < g u.val + h u.val + f u.val)
    (signs : ∀ u : UnitNode Ambient, u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ tripleThreshold →
      0 ≤ g u.val ∧ 0 ≤ g u.val + h u.val) :
    ∃ E F G : ℝ, 0 < G ∧ ∀ u : UnitNode Ambient,
      ∑ i, f (node u i).val = symEight E F G (u.val 2 ^ 2) (R u.val) := by
  obtain ⟨A,B,pg⟩ := orbit_four hg
  obtain ⟨C,D,ph⟩ := orbit_six hh
  obtain ⟨E,F,G,pf⟩ := orbit_eight hf
  refine ⟨E,F,G,?_,pf⟩
  have ht : 0 ≤ tripleThreshold := by linarith [tripleThreshold_bounds.1]
  have hu : tripleThreshold ≤ 1 := by linarith [tripleThreshold_bounds.2]
  have pole := (orbit_leading_signs ht pg (fun u h => (signs u h).1)).1
  have ha : 0 ≤ A := by norm_num [symFour] at pole; exact pole
  have sign (t q : ℝ) (lo : 0 ≤ t) (hi : t ≤ tripleThreshold) (hq : 0 ≤ q) (hq' : q ≤ 1) :
      0 ≤ symFour A B t (longitude t q) ∧
      0 ≤ symFour A B t (longitude t q) + symSix C D t (longitude t q) := by
    obtain ⟨u,hz,hr,-⟩ := exists_longitude lo (hi.trans hu) hq hq'
    rw [← hr, ← hz, ← pg, ← ph, ← Finset.sum_add_distrib]
    have nonneg (i : Bool × Orbit.Signs) :=
      signs (node u i) (Or.inr (((node_height u i).trans hz).trans_le hi))
    exact ⟨Finset.sum_nonneg fun i _ => (nonneg i).1, Finset.sum_nonneg fun i _ => (nonneg i).2⟩
  have bz : B = 0 := by
    have a := (sign _ 1 ht le_rfl zero_le_one le_rfl).1
    have d := (sign _ (1/2) ht le_rfl (by norm_num) (by norm_num)).1
    simp only [symFour, tripleThreshold_root, zero_div, mul_zero, zero_add, longitude] at a d
    have pos := sq_pos_of_pos (show 0 < 1-tripleThreshold by linarith [tripleThreshold_bounds.2])
    apply (mul_eq_zero.mp (show B * (1-tripleThreshold)^2 = 0 by linarith only [a,d])).resolve_right
    exact pos.ne'
  subst B
  apply five_sites (C := C) (D := D) (E := E) (F := F) ha
  · simpa [longitude] using (sign 0 1 le_rfl ht zero_le_one le_rfl).2
  · have d := (sign _ (1/2) (by norm_num) inside (by norm_num) (by norm_num)).2
    norm_num [longitude] at d ⊢
    exact d
  · intro t lo hi
    obtain ⟨u,hz,hr,axis⟩ := exists_longitude lo hi zero_le_one (le_refl 1)
    have eq : R u.val = (1-t)^2 := by simpa [longitude] using hr
    rw [← eq, ← hz, ← pg, ← ph, ← pf, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    apply mer
    have supp := support u i (s := 2) (Or.inl (axis rfl))
    exact supp.resolve_right (by rw [node_height, hz]; linarith)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Triple
