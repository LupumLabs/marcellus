import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalMoments

/-! Directional certificates for closed endpoint collars and interior witnesses. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalEndpoint

noncomputable section

open DirectionalMoments (bandMass_coordinates)
open DirectionalSpectralMass (bandMass bandMass_transfer)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- The real equation of a directional shift with imaginary part `δ`. -/
def realShift (center δ : ℝ) (x y tx : X) : X := tx - center • x + δ • y

private theorem scalar_collar {s δ : ℝ} (hs : |s| ≤ δ) (x y : ℝ) :
    (s*x + δ*y)^2 ≤ 2*δ^2*(x^2 + y^2) := by
  have hδ : 0 ≤ δ := (abs_nonneg s).trans hs
  have hsq : s^2 ≤ δ^2 := by
    rw [← sq_abs s]
    exact (sq_le_sq₀ (abs_nonneg s) hδ).mpr hs
  calc
    _ ≤ (s^2 + δ^2)*(x^2 + y^2) := by nlinarith only [sq_nonneg (s*y - δ*x)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)

/-- A collar upper needs only the real shift equation and the mass of both vectors. -/
theorem collar_mass_le_pair (T : X →L[ℝ] X) (hT : T.toLinearMap.IsSymmetric)
    (center δ : ℝ) (x y : X) :
    bandMass T (center-δ) (center+δ) (realShift center δ x y (T x)) ≤ 2*δ^2*(‖x‖^2 + ‖y‖^2) := by
  let n := Module.finrank ℝ X
  let e := hT.eigenvectorBasis (n := n) rfl
  let val := hT.eigenvalues (n := n) rfl
  have he (i : Fin n) : T (e i) = val i • e i := hT.apply_eigenvectorBasis rfl i
  have hc (i : Fin n) (u : X) : inner ℝ (e i) (T u) = val i * inner ℝ (e i) u := by
    rw [← hT.apply_clm, he, real_inner_smul_left]
  have mass (u : X) : ∑ i, (inner ℝ (e i) u)^2 = ‖u‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_right u
  rw [← bandMass_coordinates T hT _ _ _ e val he, ← mass x, ← mass y,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : val i ∈ Set.Icc (center-δ) (center+δ)
  · rw [Set.indicator_of_mem h, one_mul]
    have hi : |val i - center| ≤ δ := abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
    have hrow : inner ℝ (e i) (realShift center δ x y (T x)) =
        (val i - center)*inner ℝ (e i) x + δ*inner ℝ (e i) y := by
      simp only [realShift, inner_add_right, inner_sub_right, real_inner_smul_right, hc]
      ring
    rw [hrow]
    exact scalar_collar hi _ _
  · rw [Set.indicator_of_notMem h, zero_mul]
    positivity

/-- The error in the one real equation is paid outside the pair's collar amplification. -/
theorem collar_of_action (T : X →L[ℝ] X) (hT : T.toLinearMap.IsSymmetric)
    (center : ℝ) {δ : ℝ} (hδ : 0 < δ) (b c x y tx : X) {M ε η r : ℝ}
    (hmass : ‖x‖^2 + ‖y‖^2 ≤ M) (hprobe : ‖b-c‖ ≤ ε)
    (haction : ‖T x-tx‖ ≤ η) (hres : ‖c-realShift center δ x y tx‖ ≤ r) :
    bandMass T (center-δ) (center+δ) b ≤ (δ*Real.sqrt (2*M) + (ε+η+r))^2 := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖x‖^2 + ‖y‖^2).trans hmass
  have htriangle := dist_triangle b c (realShift center δ x y tx)
  have htrue := dist_triangle b (realShift center δ x y tx) (realShift center δ x y (T x))
  simp only [dist_eq_norm] at htriangle htrue
  have hshift : realShift center δ x y tx - realShift center δ x y (T x) = tx - T x := by
    unfold realShift
    abel
  rw [hshift, norm_sub_rev tx] at htrue
  have herr : ‖b-realShift center δ x y (T x)‖ ≤ ε+η+r := by
    linarith only [hprobe, haction, hres, htriangle, htrue]
  have hupper := (collar_mass_le_pair T hT center δ x y).trans
    (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2*δ^2))
  have hsq : 2*δ^2*M = (δ*Real.sqrt (2*M))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq] at hupper
  have h := (bandMass_transfer T (center-δ) (center+δ) (sq_nonneg _) herr ⟨sq_nonneg _, hupper⟩).2
  rwa [Real.sqrt_sq (by positivity : 0 ≤ δ*Real.sqrt (2*M))] at h

/-- An interior residual charges every direction outside the closed band. -/
theorem distance_to_band (T : X →L[ℝ] X) (hT : T.toLinearMap.IsSymmetric)
    {a b center ρ η : ℝ} (hρ : 0 < ρ) (ha : a+ρ ≤ center) (hb : center+ρ ≤ b)
    (v : X) (hres : ‖T v-center • v‖ ≤ η) :
    ‖v-(SelectedBand.space T a b).starProjection v‖ ≤ η/ρ := by
  let n := Module.finrank ℝ X
  let e := hT.eigenvectorBasis (n := n) rfl
  let val := hT.eigenvalues (n := n) rfl
  let w (i : Fin n) := (inner ℝ (e i) v)^2
  let inside (i : Fin n) := (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (val i)
  let E := SelectedBand.space T a b
  have he (i : Fin n) : T (e i) = val i • e i := hT.apply_eigenvectorBasis rfl i
  have hm : ∑ i, w i = ‖v‖^2 := by
    simpa only [w, Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_right v
  have hband : ∑ i, inside i*w i = bandMass T a b v :=
    bandMass_coordinates T hT a b v e val he
  have hrest : ∑ i, (1-inside i)*w i = ‖v-E.starProjection v‖^2 := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hm, hband, bandMass]
    change ‖v‖^2 - ‖E.starProjection v‖^2 = _
    rw [← E.starProjection_orthogonal_val v]
    linarith only [E.norm_sq_eq_add_norm_sq_starProjection v]
  have hres_sq : ∑ i, (val i-center)^2*w i = ‖T v-center • v‖^2 := by
    have hrow (i : Fin n) : inner ℝ (e i) (T v-center • v) = (val i-center)*inner ℝ (e i) v := by
      rw [inner_sub_right, real_inner_smul_right, ← hT.apply_clm, he, real_inner_smul_left]
      ring
    simpa only [w, Real.norm_eq_abs, sq_abs, hrow, mul_pow] using
      e.sum_sq_norm_inner_right (T v-center • v)
  have hsq : ρ^2*‖v-E.starProjection v‖^2 ≤ ‖T v-center • v‖^2 := by
    rw [← hrest, ← hres_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : val i ∈ Set.Icc a b
    · simp only [inside, Set.indicator_of_mem h, sub_self, zero_mul, mul_zero]
      dsimp [w]
      positivity
    · simp only [inside, Set.indicator_of_notMem h, sub_zero, one_mul]
      have hside : val i < a ∨ b < val i := by
        by_contra! h'
        exact h ⟨h'.1, h'.2⟩
      have hd : ρ ≤ |val i-center| := by
        rcases hside with hl | hr
        · rw [abs_of_nonpos (by linarith only [hl, ha, hρ])]
          linarith only [hl, ha]
        · rw [abs_of_nonneg (by linarith only [hr, hb, hρ])]
          linarith only [hr, hb]
      have hi := (sq_le_sq₀ hρ.le (abs_nonneg _)).mpr hd
      rw [sq_abs] at hi
      exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  have hval : ρ*‖v-E.starProjection v‖ ≤ ‖T v-center • v‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    rw [mul_pow]
    exact hsq
  exact (le_div_iff₀ hρ).mpr (by simpa only [mul_comm] using hval.trans hres)

/-- One interior witness proves visible mass if its overlap pays for the residual leakage. -/
theorem mass_lower_of_overlap (T : X →L[ℝ] X) (hT : T.toLinearMap.IsSymmetric)
    {a b center ρ η N overlap : ℝ} (hρ : 0 < ρ) (ha : a+ρ ≤ center) (hb : center+ρ ≤ b)
    (x v : X) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ N) (hres : ‖T v-center • v‖ ≤ η)
    (hoverlap : overlap ≤ |inner ℝ x v|) :
    (max 0 (overlap-N*(η/ρ)))^2 ≤ bandMass T a b x := by
  let E := SelectedBand.space T a b
  have hN : 0 ≤ N := (norm_nonneg _).trans hx
  have hmargin := distance_to_band T hT hρ ha hb v hres
  have hsplit : inner ℝ x v = inner ℝ (E.starProjection x) (E.starProjection v) +
      inner ℝ x (v-E.starProjection v) := by
    rw [E.inner_starProjection_left_eq_right,
      E.starProjection_eq_self_iff.mpr (E.starProjection_apply_mem v), ← inner_add_right]
    congr 1
    abel
  have hfirst : |inner ℝ (E.starProjection x) (E.starProjection v)| ≤ ‖E.starProjection x‖ := by
    simpa only [mul_one] using (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((E.norm_starProjection_apply_le v).trans hv) (norm_nonneg _))
  have hsecond : |inner ℝ x (v-E.starProjection v)| ≤ N*(η/ρ) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hx hmargin (norm_nonneg _) hN)
  rw [hsplit] at hoverlap
  have htotal := (hoverlap.trans (abs_add_le _ _)).trans (add_le_add hfirst hsecond)
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le (norm_nonneg _) (by linarith only [htotal])) 2

section FiveCell

open RangeCertificate (nativeQuotient)
open SelectedBand.FiveCell (operator trial)
open RectangularSweep.RT0Weak (weakKernel)
open DirectionalSpectralMass (probe)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) :=
  Submodule.finiteDimensional_inf_left _ _

/-- Either endpoint of the actual five-cell compression uses the same physical mass and row. -/
theorem five_cell_collar (k : ℕ) (center : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (c x y tx : nativeQuotient k) {M ε η r : ℝ}
    (hmass : ‖x‖^2 + ‖y‖^2 ≤ M) (hprobe : ‖probe k-c‖ ≤ ε)
    (haction : ‖operator k x-tx‖ ≤ η) (hres : ‖c-realShift center δ x y tx‖ ≤ r) :
    bandMass (operator k) (center-δ) (center+δ) (probe k) ≤ (δ*Real.sqrt (2*M) + (ε+η+r))^2 :=
  collar_of_action (operator k) (SelectedBand.physical_symmetric (nativeQuotient k) weakKernelᗮ)
    center hδ (probe k) c x y tx hmass hprobe haction hres

/-- An actual order-320 quotient vector can witness positive mass for the registered probe. -/
theorem five_cell_overlap {center ρ η N overlap : ℝ} (hρ : 0 < ρ)
    (ha : 1/20+ρ ≤ center) (hb : center+ρ ≤ 2299/10000)
    (v : nativeQuotient 320) (hv : ‖v‖ ≤ 1) (hx : ‖probe 320‖ ≤ N)
    (hres : ‖operator 320 v-center • v‖ ≤ η) (hoverlap : overlap ≤ |inner ℝ (probe 320) v|) :
    (max 0 (overlap-N*(η/ρ)))^2 ≤ bandMass (operator 320) (1/20) (2299/10000) (probe 320) :=
  mass_lower_of_overlap (operator 320) (SelectedBand.physical_symmetric (nativeQuotient 320) weakKernelᗮ)
    hρ ha hb (probe 320) v hv hx hres hoverlap

end FiveCell

private theorem scalar_band (t a b x : ℝ) :
    bandMass (t • ContinuousLinearMap.id ℝ ℝ) a b x =
      if t ∈ Set.Icc a b then x^2 else 0 := by
  let T := t • ContinuousLinearMap.id ℝ ℝ
  let E := SelectedBand.space T a b
  change ‖E.starProjection x‖^2 = _
  by_cases ht : t ∈ Set.Icc a b
  · rw [if_pos ht, E.starProjection_eq_self_iff.mpr, Real.norm_eq_abs, sq_abs]
    exact SelectedBand.eigenspace_le T ht (Module.End.mem_eigenspace_iff.mpr rfl)
  · rw [if_neg ht]
    have hzero : E = ⊥ := by
      apply le_antisymm (iSup_le fun μ => ?_) bot_le
      intro v hv
      change v = 0
      have he := Module.End.mem_eigenspace_iff.mp hv
      change t*v = μ.val*v at he
      have hne : t-μ.val ≠ 0 := sub_ne_zero.mpr (fun h => ht (h ▸ μ.property))
      exact (mul_eq_zero.mp (show (t-μ.val)*v = 0 by rw [sub_mul, he, sub_self])).resolve_left hne
    rw [hzero, Submodule.starProjection_bot]
    simp

/-- An atom on the right edge of the closed collar attains the two-vector bound. -/
theorem closed_collar_edge_control :
    let T := (1/10 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let x : ℝ := 1
    let y : ℝ := 1
    bandMass T (1/20-1/20) (1/20+1/20) (realShift (1/20) (1/20) x y (T x)) =
      2*(1/20)^2*(‖x‖^2 + ‖y‖^2) := by
  have hmem : (1/10 : ℝ) ∈ Set.Icc (1/20-1/20) (1/20+1/20) := by norm_num [Set.mem_Icc]
  dsimp only
  rw [scalar_band, if_pos hmem]
  norm_num [realShift, smul_eq_mul, Real.norm_eq_abs]

/-- Exterior atoms can approach the cut while evading a faster shrinking schedule. -/
theorem exterior_collar_control {d : ℝ} (hd : 0 < d) (hsmall : d < 1/20) :
    let T := (1/20-d) • ContinuousLinearMap.id ℝ ℝ
    bandMass T (1/20-d^2) (1/20+d^2) 1 = 0 ∧
      bandMass T (1/20-d) (1/20+d) 1 = 1 ∧
      bandMass T (1/20) (2299/10000) 1 = 0 := by
  have hsq : d^2 < d := by nlinarith only [mul_pos hd (show 0 < 1-d by linarith only [hsmall])]
  have hnarrow : (1/20-d) ∉ Set.Icc (1/20-d^2) (1/20+d^2) := fun h => by
    linarith only [hsq, h.1]
  have hwide : (1/20-d) ∈ Set.Icc (1/20-d) (1/20+d) := ⟨le_rfl, by linarith only [hd]⟩
  have hband : (1/20-d) ∉ Set.Icc (1/20) (2299/10000) := fun h => by linarith only [hd, h.1]
  dsimp only
  rw [scalar_band, scalar_band, scalar_band, if_neg hnarrow, if_pos hwide, if_neg hband]
  norm_num

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalEndpoint
