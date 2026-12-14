import Max.Hypotheses.Electrostatics.KernelJetsContinuation
import Max.Hypotheses.Electrostatics.KernelJetsOcticLimit
import Max.Hypotheses.Electrostatics.KernelPlaneShift

/-! # The widest strips attainable by a pair of degrees through eight

The quadratic plus quartic and quadratic plus sextic obstructions use
only strict outer positivity. Averaging over antipodes reduces pairs
containing an odd degree to a single layer.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic

variable {i j : ℕ} {s t : ℝ} {g h : Ambient → ℝ}

theorem StripPair.mono (pair : StripPair i j s) (le : t ≤ s) : StripPair i j t := by
  obtain ⟨g,h,b,hg,hh,hb,sum,lead⟩ := pair
  exact ⟨g,h,b,hg,hh,hb,fun u hu => sum u (hu.imp_right (·.trans le)),
    fun u hu => lead u (hu.imp_right (·.trans le))⟩

/-- At squared height s use a diagonal orbit, and on the meridians
use squared heights 0, 1/3 and 2/3. All four weights are positive. -/
theorem two_four_obstruction (lo : 0 ≤ s) (hi : s ≤ 1/9)
    (hg : Band.Layer 1 g) (hh : Band.Layer 3 h) :
    ∃ u : UnitNode Ambient, xy u.val * (u.val 2 ^ 2 - s) = 0 ∧ g u.val + h u.val ≤ 0 := by
  by_contra! pos
  obtain ⟨E,pg⟩ := orbit_two hg
  obtain ⟨A,B,ph⟩ := orbit_four hh
  have test := orbit_positive (p := fun t _ => E * P₂ t) (f := symFour A B)
    (s := s) pg ph (fun u hu => pos u (mul_eq_zero.mpr (hu.imp_right sub_eq_zero.mpr)))
  have diag := test s (1/2) lo (by linarith) (by norm_num) (by norm_num) (Or.inr rfl)
  have mer (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :=
    test t 1 ht ht' zero_le_one le_rfl (Or.inl rfl)
  have a : 0 < 2 * (1 + 3*s - 6*s^2) := by nlinarith
  have b : 0 < 3 * (13*s^2 - 10*s + 1) := by nlinarith [sq_nonneg (1/9 - s)]
  have c : 0 < 6 - 6*s - 12*s^2 := by nlinarith
  have contra := add_pos (add_pos (mul_pos (by norm_num : (0:ℝ) < 4) diag)
    (mul_pos a (mer 0 le_rfl zero_le_one)))
    (add_pos (mul_pos b (mer (1/3) (by norm_num) (by norm_num)))
      (mul_pos c (mer (2/3) (by norm_num) (by norm_num))))
  unfold P₂ symFour longitude at contra
  linarith only [contra]

/-- Meridians alone suffice. The four orbits at squared heights
0, 1, 1/3, 2/3 have relative masses 100, 32, 63, 36. -/
theorem two_six_obstruction (hg : Band.Layer 1 g) (hh : Band.Layer 5 h) :
    ∃ u : UnitNode Ambient, xy u.val = 0 ∧ g u.val + h u.val ≤ 0 := by
  by_contra! pos
  obtain ⟨E,pg⟩ := orbit_two hg
  obtain ⟨C,D,ph⟩ := orbit_six hh
  have mer (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :=
    orbit_positive (p := fun t _ => E * P₂ t) (f := symSix C D) (s := -1) pg ph
      (fun u hu => pos u (hu.resolve_right (by linarith [sq_nonneg (u.val 2)])))
      t 1 ht ht' zero_le_one le_rfl (Or.inl rfl)
  unfold P₂ symSix longitude at mer
  linarith only [mer 0 le_rfl zero_le_one, mer 1 zero_le_one le_rfl,
    mer (1/3) (by norm_num) (by norm_num), mer (2/3) (by norm_num) (by norm_num)]

theorem no_two_four_small : ¬ StripPair 1 3 (1/10) := by
  rintro ⟨g,h,b,hg,hh,hb,sum,_⟩
  obtain ⟨u,zero,bad⟩ := two_four_obstruction (s := 1/10) (by norm_num) (by norm_num) hg hh
  exact bad.not_gt (hb.trans_le (sum u ((mul_eq_zero.mp zero).imp_right
    (fun he => (sub_eq_zero.mp he).le))))

theorem no_two_six {s : ℝ} : ¬ StripPair 1 5 s := by
  rintro ⟨g,h,b,hg,hh,hb,sum,_⟩
  obtain ⟨u,zero,bad⟩ := two_six_obstruction hg hh
  exact bad.not_gt (hb.trans_le (sum u (Or.inl zero)))

private theorem zero_layer (n : ℕ) : Band.Layer n (0 : Ambient → ℝ) := by
  refine ⟨Submodule.zero_mem _, fun f _ => ?_⟩
  simp [Band.pair]

private theorem odd_value (hg : Band.Layer i g) (odd : i % 2 = 0) (u : UnitNode Ambient) :
    g (-u.val) = -g u.val := by
  rw [HarmonicLayer.antipode (n := i+1) hg _ u.property,
    show i+1 = 2*(i/2)+1 by omega, pow_succ, pow_mul]
  norm_num

theorem no_single_layer (hg : Band.Layer i g) {b : ℝ} (hb : 0 < b)
    (outer : ∀ u : UnitNode Ambient, xy u.val = 0 ∨ u.val 2 ^ 2 ≤ 1/10 → b ≤ g u.val) :
    False := by
  have idx : 5 ≤ i ∨ i % 2 = 0 ∨ i = 1 ∨ i = 3 := by omega
  rcases idx with high | odd | rfl | rfl
  · let a : UnitNode Ambient := ⟨EuclideanSpace.single 0 1, by simp⟩
    have eq := high_leading_zero high hg (fun u hu => hb.le.trans (outer u (Or.inr hu))) a
    exact (hb.trans_le (outer a (Or.inl (by simp [a,xy,coord])))).ne' eq
  · let a : UnitNode Ambient := ⟨EuclideanSpace.single 2 1, by simp⟩
    have pos := outer a (Or.inl (by simp [a,xy,coord]))
    have neg : b ≤ g (-a.val) :=
      outer ⟨-a.val, (norm_neg _).trans a.property⟩ (Or.inl (by simp [a,xy,coord]))
    rw [odd_value hg odd a] at neg
    linarith
  · obtain ⟨u,zero,bad⟩ := two_four_obstruction (s := 1/10)
      (by norm_num) (by norm_num) hg (zero_layer 3)
    have good := outer u ((mul_eq_zero.mp zero).imp_right fun h => (sub_eq_zero.mp h).le)
    simp only [Pi.zero_apply, add_zero] at bad
    linarith
  · exact no_two_four_small ⟨_,_,b,zero_layer 1,hg,hb,by simpa using outer,fun _ _ => le_rfl⟩

/-- Adding the two antipodal inequalities kills the odd summand.
The other summand stays in its original layer, even if it too is odd. -/
theorem no_odd_summand (odd : i % 2 = 0)
    (hg : Band.Layer i g) (hh : Band.Layer j h)
    {b : ℝ} (hb : 0 < b)
    (outer : ∀ u : UnitNode Ambient, xy u.val = 0 ∨ u.val 2 ^ 2 ≤ 1/10 →
      b ≤ g u.val + h u.val) : False := by
  refine no_single_layer (hh.smul (1 + (-1 : ℝ)^(j+1))) (add_pos hb hb) ?_
  intro u hu
  have neg : b ≤ g (-u.val) + h (-u.val) :=
    outer ⟨-u.val, (norm_neg _).trans u.property⟩ (by simpa [xy,coord] using hu)
  rw [odd_value hg odd u, HarmonicLayer.antipode (n := j+1) hh _ u.property] at neg
  rw [Pi.smul_apply, smul_eq_mul]
  linarith only [neg,outer u hu]

/-- Allowing any pair of positive degrees through eight does not extend
the strip beyond the quartic plus sextic threshold. -/
theorem no_pair_through_eight (order : i ≤ j) (budget : j < 8) (lo : threshold ≤ s) :
    ¬ StripPair i j s := by
  intro pair
  have small := pair.mono (show 1/10 ≤ s by linarith [threshold_bounds.1])
  have cases : i % 2 = 0 ∨ j % 2 = 0 ∨ i = j ∨
      (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 7) ∨
      (i = 3 ∧ j = 5) ∨ (i = 3 ∧ j = 7) ∨ (i = 5 ∧ j = 7) := by omega
  rcases cases with odd | odd | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨g,h,b,hg,hh,hb,sum,_⟩ := small
    exact no_odd_summand odd hg hh hb sum
  · obtain ⟨g,h,b,hg,hh,hb,sum,_⟩ := small
    exact no_odd_summand odd hh hg hb (fun u hu => by
      rw [add_comm]
      exact sum u hu)
  · obtain ⟨g,h,b,hg,hh,hb,sum,_⟩ := small
    exact no_single_layer (hg.add hh) hb sum
  · exact no_two_four_small small
  · exact no_two_six small
  · exact no_two_eight_small small
  · exact lo.not_gt ((sharp_threshold (by linarith [threshold_bounds.1])).mp pair)
  · exact no_four_eight_small small
  · exact no_six_eight_small small

/-- Among pairs through degree eight, degrees four and six attain the
entire feasible range of nonnegative strip widths. -/
theorem pair_through_eight_iff (hs : 0 ≤ s) :
    (∃ i j, i ≤ j ∧ j < 8 ∧ StripPair i j s) ↔ s < threshold := by
  constructor
  · rintro ⟨i,j,order,budget,pair⟩
    exact lt_of_not_ge fun lo => no_pair_through_eight order budget lo pair
  · intro below
    exact ⟨3,5,by decide,by decide,below_threshold hs below⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
