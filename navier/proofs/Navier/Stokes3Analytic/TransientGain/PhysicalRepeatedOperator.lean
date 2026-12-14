import Navier.Stokes3Analytic.TransientGain.PhysicalRepeatedDomain

/-! Identification of the shifted coefficient generator with the repeated-torus
Navier–Stokes differential action and its real conjugate-paired evolution. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

open Set

noncomputable section

private theorem repeatedPlus_sub_plus (l m : Mode) :
    repeatedPlusMode l - repeatedPlusMode m = repeatedBaseMode (l - m) := by
  funext j
  fin_cases j <;> simp [repeatedPlusMode, repeatedBaseMode, Pi.sub_apply]; omega

private theorem repeatedPlus_sub_base (l m : Mode) :
    repeatedPlusMode l - repeatedBaseMode m = repeatedPlusMode (l - m) := by
  funext j
  fin_cases j <;> simp [repeatedPlusMode, repeatedBaseMode, Pi.sub_apply]; omega

private theorem repeatedBase_add_plus (l m : Mode) :
    repeatedBaseMode l + repeatedPlusMode m = repeatedPlusMode (l + m) := by
  funext j
  fin_cases j <;> simp [repeatedPlusMode, repeatedBaseMode, Pi.add_apply]; omega

private theorem repeatedDot_plus (l : Mode) (v : VelocityRow) :
    Bilinear.dot repeatedEquilibriumLengths (repeatedPlusMode l) v = shiftedDot l v := by
  simp only [Bilinear.dot, shiftedDot_apply, repeatedPlus_frequency]

private theorem repeatedDot_base (l : Mode) (v : VelocityRow) :
    Bilinear.dot repeatedEquilibriumLengths (repeatedBaseMode l) v = Bilinear.dot equilibriumLengths l v := by
  simp only [Bilinear.dot, repeatedBase_frequency]

private theorem repeatedPlus_ne_zero (l : Mode) : repeatedPlusMode l ≠ 0 := by
  intro h
  have hr : 64 * l 0 + 1 = 0 := congrFun h 0
  omega

private theorem repeatedKappaC_plus (l : Mode) :
    Bilinear.kappaC repeatedEquilibriumLengths (repeatedPlusMode l) = shiftedNormalC l := by
  ext j
  simp only [Bilinear.kappaC, shiftedNormalC, complexRow, PiLp.toLp_apply, repeatedPlus_frequency]

private theorem repeatedPlus_normSq (l : Mode) :
    ‖kappa repeatedEquilibriumLengths (repeatedPlusMode l)‖ ^ 2 = shiftedNormSq l := by
  rw [← Bilinear.norm_kappaC, repeatedKappaC_plus, shiftedNormSq_eq_norm]

private theorem repeatedLeray_plus (l : Mode) (v : VelocityRow) :
    Bilinear.leray repeatedEquilibriumLengths (repeatedPlusMode l) v = positiveProject l v := by
  rw [Bilinear.leray_eq_starProjection _ (repeatedPlus_ne_zero l), repeatedKappaC_plus]
  rfl

private theorem repeatedConvolve_advected (z : SelectedEquilibrium) (w : PositiveFibre) (l : Mode) :
    Bilinear.convolve repeatedEquilibriumLengths (repeatedEquilibrium z) (repeatedPlus w) (repeatedPlusMode l) =
      positiveAdvection z.coefficients w.val l := by
  unfold Bilinear.convolve positiveAdvection
  have hs : Function.support (Bilinear.term repeatedEquilibriumLengths (repeatedEquilibrium z)
      (repeatedPlus w) (repeatedPlusMode l)) ⊆ range repeatedPlusMode := by
    intro n hn
    by_contra! h
    exact hn (by simp [Bilinear.term, repeatedPlus_off w h])
  rw [← repeatedPlusMode.injective.tsum_eq hs]
  refine tsum_congr fun m => ?_
  simp only [Bilinear.term, repeatedPlus_sub_plus, repeatedEquilibrium_apply, repeatedDot_plus,
    repeatedPlus_apply, positiveAdvectionTerm]

private theorem repeatedConvolve_base (z : SelectedEquilibrium) (w : PositiveFibre) (l : Mode) :
    Bilinear.convolve repeatedEquilibriumLengths (repeatedPlus w) (repeatedEquilibrium z) (repeatedPlusMode l) =
      baseAdvection z.coefficients w.val l := by
  unfold Bilinear.convolve baseAdvection
  have hs : Function.support (Bilinear.term repeatedEquilibriumLengths (repeatedPlus w)
      (repeatedEquilibrium z) (repeatedPlusMode l)) ⊆ range repeatedBaseMode := by
    intro n hn
    by_contra! h
    exact hn (by simp [Bilinear.term, repeatedEquilibrium_off z h])
  rw [← repeatedBaseMode.injective.tsum_eq hs, ← (Equiv.subLeft l).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Bilinear.term, Equiv.subLeft_apply, repeatedPlus_sub_base, sub_sub_cancel,
    repeatedEquilibrium_apply, repeatedDot_base, repeatedPlus_apply, baseAdvectionTerm]

private theorem repeatedConvolve_off (z : SelectedEquilibrium) (w : PositiveFibre) {n : Mode}
    (hn : n ∉ range repeatedPlusMode) :
    Bilinear.convolve repeatedEquilibriumLengths (repeatedEquilibrium z) (repeatedPlus w) n = 0 ∧
      Bilinear.convolve repeatedEquilibriumLengths (repeatedPlus w) (repeatedEquilibrium z) n = 0 := by
  have translate (a b : Mode) (h : n = repeatedBaseMode a + repeatedPlusMode b) : False :=
    hn ⟨a + b, (repeatedBase_add_plus a b).symm.trans h.symm⟩
  constructor
  · unfold Bilinear.convolve
    suffices ∀ m, Bilinear.term repeatedEquilibriumLengths (repeatedEquilibrium z) (repeatedPlus w) n m = 0 by
      simp [this]
    intro m
    by_cases hm : m ∈ range repeatedPlusMode
    · obtain ⟨b, rfl⟩ := hm
      have h : n - repeatedPlusMode b ∉ range repeatedBaseMode := by
        rintro ⟨a, ha⟩
        apply translate a b
        rw [ha, sub_add_cancel]
      simp [Bilinear.term, repeatedEquilibrium_off z h, Bilinear.dot]
    · simp [Bilinear.term, repeatedPlus_off w hm]
  · unfold Bilinear.convolve
    suffices ∀ m, Bilinear.term repeatedEquilibriumLengths (repeatedPlus w) (repeatedEquilibrium z) n m = 0 by
      simp [this]
    intro m
    by_cases hm : m ∈ range repeatedBaseMode
    · obtain ⟨a, rfl⟩ := hm
      have h : n - repeatedBaseMode a ∉ range repeatedPlusMode := by
        rintro ⟨b, hb⟩
        apply translate a b
        rw [hb]
        abel
      simp [Bilinear.term, repeatedPlus_off w h, Bilinear.dot]
    · simp [Bilinear.term, repeatedEquilibrium_off z hm]

/-- On the entire positive strong domain, the two physical descriptions agree at every
repeated-cell output, including those outside the sector. -/
theorem repeatedLinearizedAction_positive (z : SelectedEquilibrium) (w : positiveStrongDomain) :
    repeatedLinearizedAction z (repeatedPlus w) = ⇑(repeatedPlus (positiveGenerator z w)) := by
  funext n
  by_cases hn : n ∈ range repeatedPlusMode
  · obtain ⟨l, rfl⟩ := hn
    simp only [repeatedLinearizedAction, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Momentum.lapCoeff, repeatedPlus_normSq, repeatedPlus_apply, positiveGenerator_apply, positiveGeneratorRow_eq,
      Bilinear.B, repeatedConvolve_advected, repeatedConvolve_base, repeatedLeray_plus,
      map_add, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, smul_smul]
    congr 2
    ring
  · have h := repeatedConvolve_off z w hn
    simp [repeatedLinearizedAction, Momentum.lapCoeff, Bilinear.B, repeatedPlus_off _ hn,
      h.1, h.2, Lattice.leray_zero]

/-- Repeated-torus solutions in the positive sector solve the ordinary projected equation
in the full coefficient Hilbert space at every positive time. -/
theorem repeatedPositive_strong_equation {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) (w : positiveStrongDomain) (t : ℝ) (ht : 0 < t) :
    ∃ v : FourierL2, HasDerivAt (fun s => repeatedPlus (flow.evolve s w)) v t ∧
      ⇑v = repeatedLinearizedAction z (repeatedPlus (flow.evolve t w)) := by
  obtain ⟨hw, hderiv⟩ := flow.strong_equation w t ht
  refine ⟨repeatedPlus (positiveGenerator z ⟨flow.evolve t w, hw⟩), ?_,
    (repeatedLinearizedAction_positive z ⟨flow.evolve t w, hw⟩).symm⟩
  exact (repeatedPlus.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hderiv

private def repeatedPlusStrong (w : positiveStrongDomain) : repeatedStrongDomain := by
  refine ⟨repeatedPlus w, (mem_repeatedStrongDomain _).mpr (memℓp_two_of_summable_sq ?_)⟩
  let g (l : Mode) := ‖Momentum.lapCoeff repeatedEquilibriumLengths (repeatedPlus w) l‖ ^ 2
  refine (repeatedPlusMode.injective.summable_iff (f := g) (fun l hl => by
    simp [g, Momentum.lapCoeff, repeatedPlus_off _ hl])).mp ?_
  have hw : Memℓp (shiftedLaplacian (w : PositiveFibre).val) 2 := w.property
  change Summable (fun l => ‖Momentum.lapCoeff repeatedEquilibriumLengths (repeatedPlus w) (repeatedPlusMode l)‖ ^ 2)
  simpa only [Momentum.lapCoeff, repeatedPlus_normSq, repeatedPlus_apply,
    shiftedLaplacian_apply, Complex.ofReal_neg] using summable_sq_of_memℓp_two hw

private theorem repeatedLinearizedGenerator_positive (z : SelectedEquilibrium) (w : positiveStrongDomain) :
    repeatedLinearizedGenerator z (repeatedPlusStrong w) = repeatedPlus (positiveGenerator z w) :=
  lp.ext (repeatedLinearizedAction_positive z w)

private theorem realRepeatedPerturbation_eq_pair (w : PositiveFibre) :
    realRepeatedPerturbation w = ((Real.sqrt 1920 / 2 : ℝ) : ℂ) •
      (repeatedPlus w + repeatedConjugation (repeatedPlus w)) := by
  rw [repeatedConjugation_exchange]
  rfl

/-- Pairing the sectors preserves the ordinary divergence constraint on the repeated torus. -/
theorem realRepeatedPerturbation_solenoidal (w : PositiveFibre) :
    Solenoidal repeatedEquilibriumLengths (realRepeatedPerturbation w) := by
  have hp (l : Mode) : Bilinear.dot repeatedEquilibriumLengths l (repeatedPlus w l) = 0 := by
    by_cases hl : l ∈ range repeatedPlusMode
    · obtain ⟨m, rfl⟩ := hl
      rw [repeatedPlus_apply, repeatedDot_plus, shiftedDot_apply]
      exact w.property.2 m
    · simp [repeatedPlus_off w hl, Bilinear.dot]
  have hc (l : Mode) : Bilinear.dot repeatedEquilibriumLengths l (repeatedConjugation (repeatedPlus w) l) = 0 := by
    have hr (j : Fin 3) : repeatedConjugation (repeatedPlus w) l j =
        starRingEnd ℂ (repeatedPlus w (-l) j) := repeatedConjugation_apply _ _ _
    simpa only [neg_neg, hp, map_zero, neg_zero] using
      Bilinear.dot_neg_conj (L := repeatedEquilibriumLengths) (l := -l) hr
  intro l
  change Bilinear.dot repeatedEquilibriumLengths l (realRepeatedPerturbation w l) = 0
  rw [realRepeatedPerturbation_eq_pair]
  simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply]
  rw [Bilinear.dot_eq_inner, inner_smul_right, inner_add_right, ← Bilinear.dot_eq_inner,
    ← Bilinear.dot_eq_inner, hp, hc, add_zero, mul_zero]

/-- The real pair of any positive strong state is in the full repeated `H²` domain. -/
theorem realRepeatedPerturbation_mem_repeatedStrongDomain (w : positiveStrongDomain) :
    realRepeatedPerturbation w ∈ repeatedStrongDomain := by
  rw [realRepeatedPerturbation_eq_pair]
  exact repeatedStrongDomain.smul_mem _ <| repeatedStrongDomain.add_mem
    (repeatedPlusStrong w).property (repeatedStrongConjugation (repeatedPlusStrong w)).property

private theorem repeatedLinearizedGenerator_pair (z : SelectedEquilibrium) (w : positiveStrongDomain) :
    repeatedLinearizedGenerator z ⟨realRepeatedPerturbation w,
      realRepeatedPerturbation_mem_repeatedStrongDomain w⟩ =
      realRepeatedPerturbation (positiveGenerator z w) := by
  have h :
      (⟨realRepeatedPerturbation w, realRepeatedPerturbation_mem_repeatedStrongDomain w⟩ :
        repeatedStrongDomain) =
      ((Real.sqrt 1920 / 2 : ℝ) : ℂ) •
        (repeatedPlusStrong w + repeatedStrongConjugation (repeatedPlusStrong w)) :=
    Subtype.ext (realRepeatedPerturbation_eq_pair w)
  rw [h, map_smul, map_add, repeatedLinearizedGenerator_conj, repeatedLinearizedGenerator_positive,
    realRepeatedPerturbation_eq_pair]

private def repeatedConjugationReal : FourierL2 →L[ℝ] FourierL2 :=
  ({ toFun := repeatedConjugation
     map_add' := repeatedConjugation.map_add
     map_smul' c v := by
       change repeatedConjugation ((c : ℂ) • v) = (c : ℂ) • repeatedConjugation v
       rw [map_smulₛₗ, Complex.conj_ofReal] } : FourierL2 →ₗ[ℝ] FourierL2).mkContinuous 1
    (fun v => by
      change ‖repeatedConjugation v‖ ≤ 1 * ‖v‖
      rw [repeatedConjugation.norm_map, one_mul])

private def realRepeatedPerturbationMap : PositiveFibre →L[ℝ] FourierL2 :=
  let plus := repeatedPlus.toContinuousLinearMap.restrictScalars ℝ
  (Real.sqrt 1920 / 2) • (plus + repeatedConjugationReal.comp plus)

private theorem realRepeatedPerturbationMap_apply (w : PositiveFibre) :
    realRepeatedPerturbationMap w = realRepeatedPerturbation w :=
  (realRepeatedPerturbation_eq_pair w).symm

/-- At every positive time the real conjugate-paired orbit solves the ordinary projected
equation in the full repeated coefficient space. -/
theorem realRepeatedPerturbation_strong_equation {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) (w : positiveStrongDomain) (t : ℝ) (ht : 0 < t) :
    realRepeatedPerturbation (flow.evolve t w) ∈ repeatedStrongDomain ∧
      ∃ v : FourierL2, HasDerivAt (fun s => realRepeatedPerturbation (flow.evolve s w)) v t ∧
        ⇑v = repeatedLinearizedAction z (realRepeatedPerturbation (flow.evolve t w)) := by
  obtain ⟨hw, hderiv⟩ := flow.strong_equation w t ht
  let u : positiveStrongDomain := ⟨flow.evolve t w, hw⟩
  have hdom := realRepeatedPerturbation_mem_repeatedStrongDomain u
  refine ⟨hdom, realRepeatedPerturbation (positiveGenerator z u), ?_, ?_⟩
  · simpa only [Function.comp_def, realRepeatedPerturbationMap_apply] using
      realRepeatedPerturbationMap.hasFDerivAt.comp_hasDerivAt t hderiv
  · rw [← repeatedLinearizedGenerator_pair z u, repeatedLinearizedGenerator_apply]

end

end Navier.Stokes3Analytic.TransientGain
