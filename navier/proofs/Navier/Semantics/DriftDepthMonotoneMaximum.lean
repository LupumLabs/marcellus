import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A smooth scalar maximum argument up to the final time of a closed slab. -/

namespace Navier.Semantics.DriftDepthMonotone

open Set Filter
open scoped Topology

set_option autoImplicit false

private theorem depth_second_nonpos {f f₁ : ℝ → ℝ} {d₂ a b y : ℝ}
    (inside : y ∈ Ioo a b) (maximal : IsMaxOn f (Icc a b) y)
    (first : ∀ z ∈ Ioo a b, HasDerivAt f (f₁ z) z)
    (second : HasDerivAt f₁ d₂ y) : d₂ ≤ 0 := by
  have ymem : Icc a b ∈ 𝓝 y := by rwa [← mem_interior_iff_mem_nhds, interior_Icc]
  have zero := (maximal.isLocalMax ymem).hasDerivAt_eq_zero (first y inside)
  by_contra! pos
  have lim : Tendsto (slope f₁ y) (𝓝[>] y) (𝓝 d₂) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl y)).mp second.hasDerivWithinAt
  have deriv_pos : ∀ᶠ z in 𝓝[>] y, 0 < f₁ z := by
    filter_upwards [lim.eventually_const_lt pos, self_mem_nhdsWithin (s := Ioi y)] with z hs hz
    have right : y < z := hz
    rw [slope_def_field, zero, sub_zero] at hs
    exact (div_pos_iff_of_pos_right (sub_pos.mpr right)).mp hs
  obtain ⟨u, hu, hInt⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp deriv_pos
  obtain ⟨z, hz, hz'⟩ := exists_between (lt_min hu inside.2)
  have yu : y < z := hz
  have within : Icc y z ⊆ Ioo a b := by
    intro x hx
    exact ⟨inside.1.trans_le hx.1, hx.2.trans_lt (hz'.trans_le (min_le_right _ _))⟩
  have fc : ContinuousOn f (Icc y z) := fun x hx =>
    (first x (within hx)).continuousAt.continuousWithinAt
  have fderiv (x : ℝ) (hx : x ∈ Ioo y z) : HasDerivAt f (f₁ x) x :=
    first x (within ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope f f₁ yu fc fderiv
  have hpos : 0 < f₁ x := hInt ⟨hx.1, hx.2.le.trans (hz'.le.trans (min_le_left _ _))⟩
  have fnonpos : f z - f y ≤ 0 := sub_nonpos.mpr (maximal (Ioo_subset_Icc_self (within ⟨hz.le, le_rfl⟩)))
  rw [hs] at hpos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg fnonpos (sub_nonneg.mpr hz.le))) hpos

private theorem time_deriv_nonneg {f : ℝ → ℝ} {d t : ℝ}
    (time : 0 < t) (maximal : IsMaxOn f (Icc 0 t) t)
    (derivative : HasDerivWithinAt f d (Icc 0 t) t) : 0 ≤ d := by
  have direction : 0 - t ∈ posTangentConeAt (Icc 0 t) t :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc time.le])
  have nonpos : d * (0 - t) ≤ 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using
      maximal.localize.hasFDerivWithinAt_nonpos (hasDerivWithinAt_iff_hasFDerivWithinAt.mp derivative) direction
  exact nonneg_of_mul_nonpos_left nonpos (sub_neg.mpr time)

/-- Time derivatives at the end of the stage are taken from inside the stage.
The interior sign test needs no bounds on the drift or reaction at the bed or surface. -/
theorem slab_nonpos {h T : ℝ} {D Dt Dy Dyy : ℝ → ℝ → ℝ}
    (continuous : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    (initial : ∀ y ∈ Icc 0 h, D 0 y ≤ 0)
    (surface : ∀ t ∈ Icc 0 T, D t 0 ≤ 0) (bed : ∀ t ∈ Icc 0 T, D t h ≤ 0)
    (timeDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivWithinAt (fun s => D s y) (Dt t y) (Icc 0 t) t)
    (depthDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (D t) (Dy t y) y)
    (depthSecond : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Dy t) (Dyy t y) y)
    (interior : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 < D t y → Dy t y = 0 →
      Dyy t y ≤ 0 → Dt t y ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, D t y ≤ 0 := by
  intro t ht y hy
  by_contra! pos
  have time : 0 < t := lt_of_le_of_ne ht.1 fun eq => (not_lt_of_ge (initial y hy)) (eq ▸ pos)
  let δ : ℝ := D t y / (2 * t)
  have δpos : 0 < δ := div_pos pos (by positivity)
  let f (p : ℝ × ℝ) := D p.1 p.2 - δ * p.1
  have fp : 0 < f (t, y) := by
    change 0 < D t y - D t y / (2 * t) * t
    have eq : D t y / (2 * t) * t = D t y / 2 := by field_simp
    rw [eq]
    linarith
  have cont : ContinuousOn f (Icc 0 t ×ˢ Icc 0 h) :=
    (continuous.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)).sub
      (continuous_fst.const_mul δ).continuousOn
  obtain ⟨p, hp, maximal⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(t, y), right_mem_Icc.mpr ht.1, hy⟩ cont
  have mp : 0 < f p := fp.trans_le (maximal (show (t, y) ∈ Icc 0 t ×ˢ Icc 0 h from ⟨⟨ht.1, le_rfl⟩, hy⟩))
  have tpos : 0 < p.1 := by
    refine lt_of_le_of_ne hp.1.1 fun eq => ?_
    have bound := initial p.2 hp.2
    dsimp only [f] at mp
    rw [← eq, mul_zero, sub_zero] at mp
    linarith
  have timep : p.1 ∈ Ioc 0 T := ⟨tpos, hp.1.2.trans ht.2⟩
  have closedTime : p.1 ∈ Icc 0 T := ⟨tpos.le, timep.2⟩
  have yp : p.2 ∈ Ioo 0 h := by
    have charge := mul_nonneg δpos.le hp.1.1
    have positive : 0 < D p.1 p.2 := by dsimp only [f] at mp; linarith
    refine ⟨lt_of_le_of_ne hp.2.1 (fun eq => ?_), lt_of_le_of_ne hp.2.2 (fun eq => ?_)⟩
    · rw [← eq] at positive
      exact (not_lt_of_ge (surface _ closedTime)) positive
    · rw [eq] at positive
      exact (not_lt_of_ge (bed _ closedTime)) positive
  have ft : IsMaxOn (fun s => D s p.2 - δ * s) (Icc 0 p.1) p.1 := by
    intro s hs
    exact maximal (show (s, p.2) ∈ Icc 0 t ×ˢ Icc 0 h from ⟨⟨hs.1, hs.2.trans hp.1.2⟩, hp.2⟩)
  have dt := (timeDeriv _ timep _ yp).sub ((hasDerivWithinAt_id p.1 (Icc 0 p.1)).const_mul δ)
  have dtpos : δ ≤ Dt p.1 p.2 := by
    have sign := time_deriv_nonneg tpos ft dt
    simpa only [mul_one, sub_nonneg] using sign
  have fx : IsMaxOn (D p.1) (Icc 0 h) p.2 := by
    intro z hz
    have := maximal (show (p.1, z) ∈ Icc 0 t ×ˢ Icc 0 h from ⟨hp.1, hz⟩)
    exact (sub_le_sub_iff_right (δ * p.1)).mp this
  have ymem : Icc 0 h ∈ 𝓝 p.2 := by rwa [← mem_interior_iff_mem_nhds, interior_Icc]
  have dy := (fx.isLocalMax ymem).hasDerivAt_eq_zero (depthDeriv _ timep _ yp)
  have dyy := depth_second_nonpos yp fx (depthDeriv _ timep) (depthSecond _ timep _ yp)
  have positive : 0 < D p.1 p.2 := by
    dsimp only [f] at mp
    linarith [mul_nonneg δpos.le hp.1.1]
  exact (not_lt_of_ge (interior _ timep _ yp positive dy dyy)) (δpos.trans_le dtpos)

/-- The mixed-boundary maximum principle for the cumulative equation.
The derivative at the bed is the derivative from within the slab. -/
theorem slab_nonpos_mixed {h T : ℝ} {D Dt Dy Dyy a : ℝ → ℝ → ℝ}
    (depth : 0 < h)
    (continuous : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    (initial : ∀ y ∈ Icc 0 h, D 0 y ≤ 0)
    (surface : ∀ t ∈ Icc 0 T, D t 0 ≤ 0)
    (bed : ∀ t ∈ Ioc 0 T, ∃ d ≤ 0, HasDerivWithinAt (D t) d (Icc 0 h) h)
    (timeDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivWithinAt (fun s => D s y) (Dt t y) (Icc 0 t) t)
    (depthDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (D t) (Dy t y) y)
    (depthSecond : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Dy t) (Dyy t y) y)
    (interior : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 ≤ a t y ∧ Dt t y ≤ a t y * Dyy t y) :
    ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, D t y ≤ 0 := by
  intro t ht y hy
  by_contra! pos
  have time : 0 < t := lt_of_le_of_ne ht.1 fun eq => (not_lt_of_ge (initial y hy)) (eq ▸ pos)
  have span : 0 < t + y := add_pos_of_pos_of_nonneg time hy.1
  let ε : ℝ := D t y / (2 * (t + y))
  have εpos : 0 < ε := div_pos pos (by positivity)
  let F (p : ℝ × ℝ) := D p.1 p.2 - ε * (p.1 + p.2)
  have value : 0 < F (t,y) := by
    change 0 < D t y - D t y / (2 * (t + y)) * (t + y)
    have half : D t y / (2 * (t + y)) * (t + y) = D t y / 2 := by field_simp
    rw [half]
    linarith only [pos]
  have penalty : Continuous (fun p : ℝ × ℝ => ε * (p.1 + p.2)) :=
    (continuous_fst.add continuous_snd).const_mul ε
  have cont : ContinuousOn F (Icc 0 t ×ˢ Icc 0 h) :=
    (continuous.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)).sub penalty.continuousOn
  have original : (t,y) ∈ Icc 0 t ×ˢ Icc 0 h := ⟨⟨ht.1,le_rfl⟩,hy⟩
  obtain ⟨p,hp,maximal⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(t,y),original⟩ cont
  have positive : 0 < D p.1 p.2 :=
    (value.trans_le (maximal original)).trans_le (sub_le_self _ (mul_nonneg εpos.le (add_nonneg hp.1.1 hp.2.1)))
  have tpos : 0 < p.1 := lt_of_le_of_ne hp.1.1 fun eq => by
    rw [← eq] at positive
    exact (not_lt_of_ge (initial _ hp.2)) positive
  have timep : p.1 ∈ Ioc 0 T := ⟨tpos,hp.1.2.trans ht.2⟩
  have fx : IsMaxOn (fun z => D p.1 z - ε * (p.1 + z)) (Icc 0 h) p.2 := fun z hz =>
    maximal (show (p.1,z) ∈ Icc 0 t ×ˢ Icc 0 h from ⟨hp.1,hz⟩)
  have inside : p.2 ∈ Ioo 0 h := by
    refine ⟨lt_of_le_of_ne hp.2.1 (fun eq => ?_),lt_of_le_of_ne hp.2.2 (fun eq => ?_)⟩
    · rw [← eq] at positive
      exact (not_lt_of_ge (surface _ ⟨tpos.le,timep.2⟩)) positive
    · rw [eq] at fx
      obtain ⟨d,sign,slope⟩ := bed p.1 timep
      have perturbed := slope.sub (((hasDerivWithinAt_id h (Icc 0 h)).const_add p.1).const_mul ε)
      have atMax := time_deriv_nonneg depth fx perturbed
      simp only [mul_one] at atMax
      linarith only [sign,atMax,εpos]
  have ft : IsMaxOn (fun s => D s p.2 - ε * (s + p.2)) (Icc 0 p.1) p.1 := fun s hs =>
    maximal (show (s,p.2) ∈ Icc 0 t ×ˢ Icc 0 h from ⟨⟨hs.1,hs.2.trans hp.1.2⟩,hp.2⟩)
  have dt := (timeDeriv _ timep _ inside).sub
    (((hasDerivWithinAt_id p.1 (Icc 0 p.1)).add_const p.2).const_mul ε)
  have dtpos : ε ≤ Dt p.1 p.2 := by
    simpa only [mul_one,sub_nonneg] using (time_deriv_nonneg tpos ft dt)
  have dx (z : ℝ) (hz : z ∈ Ioo 0 h) :
      HasDerivAt (fun z => D p.1 z - ε * (p.1 + z)) (Dy p.1 z - ε) z := by
    simpa only [mul_one] using (depthDeriv _ timep z hz).fun_sub (((hasDerivAt_id' z).const_add p.1).const_mul ε)
  have dxx := depth_second_nonpos inside fx dx ((depthSecond _ timep _ inside).sub_const ε)
  obtain ⟨coefficient,subsolution⟩ := interior _ timep _ inside
  exact (not_le_of_gt (εpos.trans_le dtpos)) (subsolution.trans (mul_nonpos_of_nonneg_of_nonpos coefficient dxx))

end Navier.Semantics.DriftDepthMonotone

/-- info: 'Navier.Semantics.DriftDepthMonotone.slab_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.slab_nonpos

/-- info: 'Navier.Semantics.DriftDepthMonotone.slab_nonpos_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.slab_nonpos_mixed
