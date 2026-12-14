import Max.Hypotheses.Electrostatics.KernelJetsTripleBounds
import Max.Hypotheses.Electrostatics.KernelJetsTripleUpper

/-! # The optimal controlled three-layer strip

The first partial sum touches zero at the endpoint. The other two
inequalities have slack even on a slightly larger strip.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic

namespace Triple

def four (u : Ambient) := symFour 1000 0 (u 2 ^ 2) (R u)
def six (u : Ambient) := symSix 303 277 (u 2 ^ 2) (R u)
def eight := (61 : ℝ) • octicZonal + (114 : ℝ) • octicFour + (58 : ℝ) • octicEight

theorem eight_layer : Band.Layer 7 eight :=
  ((octicZonal_layer.smul 61).add (octicFour_layer.smul 114)).add (octicEight_layer.smul 58)

theorem outer (u : UnitNode Ambient) (site : xy u.val = 0 ∨ u.val 2 ^ 2 ≤ 29/250) :
    1 ≤ four u.val + six u.val + eight u.val := by
  change 1 ≤ total (u.val 2 ^ 2) (R u.val)
  rcases site with mer | hs
  · change u.val 0 * u.val 1 = 0 at mer
    rw [R_apply]
    rcases mul_eq_zero.mp mer with hx | hy
    · simpa [hx] using meridian_bound (u.val 2 ^ 2)
    · simpa [hy] using meridian_bound (u.val 2 ^ 2)
  · exact strip_bound (sq_nonneg _) hs

theorem second (u : UnitNode Ambient) (site : u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ 29/250) :
    1 ≤ four u.val + six u.val := by
  obtain ⟨lo,hi⟩ := horizontal_bounds u
  rcases site with h | h
  · have zero : R u.val = 0 := by rw [h] at lo hi; linarith
    norm_num [four, six, symFour, symSix, h, zero]
  · exact prefix_bound (sq_nonneg _) h lo hi

theorem first (u : UnitNode Ambient) (site : u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ tripleThreshold) :
    0 ≤ four u.val := by
  unfold four symFour
  rcases site with h | h
  · norm_num [h]
  · have hi : u.val 2 ^ 2 ≤ 1/8 := by linarith [tripleThreshold_bounds.2]
    linarith only [(triple_sign hi).mpr h]

theorem attained {s : ℝ} (hs : s ≤ tripleThreshold) : StripTriple 3 5 7 s := by
  have le := hs.trans tripleThreshold_bounds.2.le
  refine ⟨four, six, eight, 1, symFour_layer _ _, symSix_layer _ _, eight_layer, zero_lt_one,
    fun u hu => outer u (hu.imp_right (·.trans le)), fun u hu => ?_⟩
  exact ⟨first u (hu.imp_right (·.trans hs)),
    zero_le_one.trans (second u (hu.imp_right (·.trans le)))⟩

end Triple

/-- No upper degree limit is needed. The endpoint belongs to the feasible set. -/
theorem triple_threshold {s : ℝ} :
    (∃ i j k, i ≤ j ∧ j ≤ k ∧ StripTriple i j k s) ↔ s ≤ tripleThreshold := by
  constructor
  · rintro ⟨i,j,k,_,jk,p⟩
    exact p.le_threshold jk
  · exact fun hs => ⟨3,5,7,by decide,by decide,Triple.attained hs⟩

theorem triple_budget_iff {s : ℝ} {D : ℕ} (budget : 8 ≤ D) :
    (∃ i j k, i ≤ j ∧ j ≤ k ∧ k < D ∧ StripTriple i j k s) ↔ s ≤ tripleThreshold := by
  constructor
  · rintro ⟨i,j,k,_,jk,_,p⟩
    exact p.le_threshold jk
  · exact fun hs => ⟨3,5,7,by decide,by decide,budget,Triple.attained hs⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
  {w : κ → ℝ} {v : ι → ℝ} {r : ℝ} {D n : ℕ} {F : Ambient → ℝ}

/-- The radial obstruction uses both prefix signs only on potential singular zeros. -/
theorem StripTriple.detect {i j k : ℕ} {s : ℝ} (p : StripTriple i j k s)
    (mom : TwoRadius x y w v r D) (ij : i ≤ j) (jk : j ≤ k) (budget : k < D)
    (hF : F ∈ space Ambient n) (strip : ∀ u : UnitNode Ambient, F u.val = 0 → u.val 2 ^ 2 ≤ s)
    (outer : ∀ a, 0 < w a → (xy * F) (x a).val = 0) :
    ∃ a, 0 < v a ∧ firstJet y (2+n) (restrict (mul_mem xy_mem hF)) a ≠ 0 := by
  obtain ⟨g,h,f,b,hg,hh,hf,hb,total,signs⟩ := p
  have bound (u : UnitNode Ambient) (zero : (xy * F) u.val = 0) :=
    total u ((mul_eq_zero.mp zero).imp_right (strip u))
  by_contra! hj
  refine mom.three_layer_obstruction hg hh hf ij jk budget hb
    (fun a ha => bound _ (outer a ha)) ?_
  intro a ha
  have jet := hj a ha
  obtain ⟨first,second⟩ := signs (y a) ((singular_site hF a jet).imp_right (strip _))
  exact ⟨first, second, bound _ (congrArg Prod.fst jet)⟩

theorem triple_detection (mom : TwoRadius x y w v r D) (budget : 8 ≤ D)
    (hF : F ∈ space Ambient n)
    (strip : ∀ u : UnitNode Ambient, F u.val = 0 → u.val 2 ^ 2 ≤ tripleThreshold)
    (outer : ∀ a, 0 < w a → (xy * F) (x a).val = 0) :
    ∃ a, 0 < v a ∧ firstJet y (2+n) (restrict (mul_mem xy_mem hF)) a ≠ 0 :=
  (Triple.attained le_rfl).detect mom (by decide) (by decide) budget hF strip outer

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
