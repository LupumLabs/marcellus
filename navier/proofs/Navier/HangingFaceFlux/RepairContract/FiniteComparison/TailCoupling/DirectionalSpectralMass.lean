import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WeightedPatch

/-! Directional action and probe-error certificates for an exact closed spectral band. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalSpectralMass

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Midpoint of the gradient candidate and the complement of the stream candidate. -/
def midpoint (v s g : X) : X := (1 / 2 : ℝ) • (g + v - s)

/-- The centered weak projection is half the orthogonal reflection. -/
theorem centered_projection_norm (W : Submodule ℝ X) [W.HasOrthogonalProjection] (v : X) :
    ‖W.starProjection v - (1 / 2 : ℝ) • v‖ = ‖v‖ / 2 := by
  have h : W.starProjection v - (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • W.reflection v := by
    rw [Submodule.reflection_apply]
    module
  rw [h, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- Exact ambient error of the conforming gradient and stream midpoint. -/
theorem midpoint_error (W : Submodule ℝ X) [W.HasOrthogonalProjection]
    (v : X) {s g : X} (hs : s ∈ Wᗮ) (hg : g ∈ W) :
    ‖W.starProjection v - midpoint v s g‖ = ‖v - s - g‖ / 2 := by
  have h : W.starProjection v - midpoint v s g =
      W.starProjection (v - s - g) - (1 / 2 : ℝ) • (v - s - g) := by
    simp only [midpoint, map_sub, W.starProjection_apply_eq_zero_iff.mpr hs,
      W.starProjection_eq_self_iff.mpr hg, sub_zero]
    module
  rw [h, centered_projection_norm]

variable (U W : Submodule ℝ X) [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]

private theorem projection_decomposition {x y z : X} (hy : y ∈ U) (hz : z ∈ Uᗮ) :
    ‖U.starProjection x - y‖ ≤ ‖x - y - z‖ := by
  simpa only [map_sub, U.starProjection_eq_self_iff.mpr hy,
    U.starProjection_apply_eq_zero_iff.mpr hz, sub_zero] using
    U.norm_starProjection_apply_le (x - y - z)

/-- A checkable trial residual adds to half the weak gradient–stream discrepancy. -/
theorem midpoint_action_bound (V : Submodule ℝ X) [V.HasOrthogonalProjection] (hUV : U ≤ V)
    (v y : U) {s g z : X} (hs : s ∈ Wᗮ) (hg : g ∈ W) (hz : z ∈ Uᗮ)
    {δ ρ : ℝ} (hδ : ‖(v : X) - s - g‖ ≤ δ)
    (hρ : ‖V.starProjection (midpoint (v : X) s g) - (y : X) - z‖ ≤ ρ) :
    ‖SelectedBand.physical U W v - y‖ ≤ δ / 2 + ρ := by
  let w := midpoint (v : X) s g
  have hfirst : ‖(SelectedBand.physical U W v : X) - U.starProjection w‖ ≤ δ / 2 := by
    change ‖U.starProjection (W.starProjection (v : X)) - U.starProjection w‖ ≤ δ / 2
    rw [← map_sub]
    exact (U.norm_starProjection_apply_le _).trans (by
      rw [midpoint_error W (v : X) hs hg]
      exact div_le_div_of_nonneg_right hδ (by norm_num))
  have hsecond := (projection_decomposition U y.property hz).trans hρ
  have hproj : U.starProjection (V.starProjection w) = U.starProjection w :=
    congrArg (fun L : X →L[ℝ] X => L w)
      (Submodule.starProjection_comp_starProjection_of_le hUV)
  rw [hproj] at hsecond
  have htriangle := dist_triangle (SelectedBand.physical U W v : X) (U.starProjection w) (y : X)
  simp only [dist_eq_norm] at htriangle
  change ‖(SelectedBand.physical U W v : X) - (y : X)‖ ≤ _
  linarith only [hfirst, hsecond, htriangle]

/-- Squared observing norm on every eigenspace in the exact closed band. -/
def bandMass (T : X →L[ℝ] X) (a b : ℝ) [(SelectedBand.space T a b).HasOrthogonalProjection]
    (x : X) : ℝ := ‖(SelectedBand.space T a b).starProjection x‖ ^ 2

theorem bandMass_le_full (T : X →L[ℝ] X) (a b : ℝ)
    [(SelectedBand.space T a b).HasOrthogonalProjection] (x : X) :
    bandMass T a b x ≤ ‖x‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((SelectedBand.space T a b).norm_starProjection_apply_le x) 2

theorem bandMass_smul (T : X →L[ℝ] X) (a b : ℝ)
    [(SelectedBand.space T a b).HasOrthogonalProjection] (r : ℝ) (x : X) :
    bandMass T a b (r • x) = r ^ 2 * bandMass T a b x := by
  simp only [bandMass, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem projected_probe_norm (S : Submodule ℝ X) [S.HasOrthogonalProjection]
    (x c : X) : |‖S.starProjection x‖ - ‖S.starProjection c‖| ≤ ‖x - c‖ := by
  have h := S.norm_starProjection_apply_le (x - c)
  rw [map_sub] at h
  apply abs_le.mpr
  constructor
  · have h' := norm_sub_norm_le (S.starProjection c) (S.starProjection x)
    rw [norm_sub_rev] at h'
    linarith only [h, h']
  · exact (norm_sub_norm_le _ _).trans h

/-- Transfer a mass interval from an enclosed probe by comparing the projected norms. -/
theorem bandMass_transfer (T : X →L[ℝ] X) (a b : ℝ)
    [(SelectedBand.space T a b).HasOrthogonalProjection] {x c : X} {lo hi ε : ℝ}
    (hhi : 0 ≤ hi) (herr : ‖x - c‖ ≤ ε)
    (htrial : bandMass T a b c ∈ Set.Icc lo hi) :
    bandMass T a b x ∈ Set.Icc (max 0 (Real.sqrt lo - ε) ^ 2) ((Real.sqrt hi + ε) ^ 2) := by
  let S := SelectedBand.space T a b
  let nc := ‖S.starProjection c‖
  let nx := ‖S.starProjection x‖
  have hnc : 0 ≤ nc := norm_nonneg _
  have hnx : 0 ≤ nx := norm_nonneg _
  have hdiff : |nx - nc| ≤ ε := (projected_probe_norm S x c).trans herr
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hdiff
  have hcl : Real.sqrt lo ≤ nc := (Real.sqrt_le_left hnc).mpr htrial.1
  have hcu : nc ≤ Real.sqrt hi := (Real.le_sqrt hnc hhi).mpr htrial.2
  have hxl : max 0 (Real.sqrt lo - ε) ≤ nx := max_le hnx (by linarith only [hLower, hcl])
  have hxu : nx ≤ Real.sqrt hi + ε := by linarith only [hUpper, hcu]
  change (max 0 (Real.sqrt lo - ε) ^ 2 ≤ nx^2) ∧ (nx^2 ≤ (Real.sqrt hi + ε)^2)
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) hxl 2, pow_le_pow_left₀ hnx hxu 2⟩

/-- Exact control where the factor one half is attained. -/
theorem midpoint_half_sharp :
    ‖(⊤ : Submodule ℝ ℝ).starProjection 3 - midpoint (3 : ℝ) 0 1‖ = (1 : ℝ) ∧
      ‖(3 : ℝ) - 0 - 1‖ = (2 : ℝ) := by
  norm_num [Submodule.starProjection_top, midpoint, Real.norm_eq_abs]

section FiveCell

open RangeCertificate
open SelectedBand.FiveCell (cutoff cutoff_centered trial)

local instance (k : ℕ) : FiniteDimensional ℝ (SelectedBand.FiveCell.trial k) :=
  LinearMap.finiteDimensional_range _

local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) :=
  Submodule.finiteDimensional_inf_left _ _

/-- Coarse normal component at the top tangential degree, with free axial degree. -/
def coarseTopSlot (k : ℕ) (i : Fin (k+2)) : Slot k := (0, .inl (i, Fin.last k))

private theorem coarseTopSlot_injective (k : ℕ) : Function.Injective (coarseTopSlot k) := by
  intro i j h
  simpa [coarseTopSlot] using h

private def topScale (k : ℕ) (i : Fin (k+2)) : ℝ :=
  (2 * (i.val : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)

/-- Riesz vector for the normalized degree-k coefficient on the coarse east face. -/
def coarseTopRiesz (k : ℕ) : PatchField :=
  ∑ i : Fin (k+2), topScale k i • basisField (coarseTopSlot k i)

private theorem coarseTopSlot_weight (k : ℕ) (i : Fin (k+2)) :
    topScale k i * (slotMass (coarseTopSlot k i) : ℝ) = 1 / Real.sqrt (2 * (k : ℝ) + 1) := by
  let d := 2 * (k : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hi : (2 * (i.val : ℝ) + 1) ≠ 0 := by positivity
  simp only [topScale, slotMass, coarseTopSlot, degrees, Fin.val_last]
  push_cast
  change (2 * (i.val : ℝ) + 1) * Real.sqrt d *
    (1 / ((2 * (i.val : ℝ) + 1) * d)) = 1 / Real.sqrt d
  field_simp [hd.ne', hd', hi]
  nlinarith only [hs]

private theorem evaluate_pair_basis (k : ℕ) (x : Slot k → ℝ) (s : Slot k) :
    inner ℝ (evaluate k x) (basisField s) = (slotMass s : ℝ) * x s := by
  have h : evaluate k (Pi.single s 1) = basisField s := by
    simp [evaluate, Fintype.linearCombination_apply_single]
  rw [← h, evaluate_inner, massPair, dotProduct_single_one]

/-- Along the coarse east face all axial modes evaluate to one. Tangential normalization
divides their top coefficient sum by the square root of `2*k+1`. -/
theorem coarseTopRiesz_pair (k : ℕ) (x : Slot k → ℝ) :
    inner ℝ (coarseTopRiesz k) (evaluate k x) =
      ∑ i : Fin (k+2), x (coarseTopSlot k i) / Real.sqrt (2 * (k : ℝ) + 1) := by
  rw [coarseTopRiesz, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  have hswap : inner ℝ (basisField (coarseTopSlot k i)) (evaluate k x) =
    inner ℝ (evaluate k x) (basisField (coarseTopSlot k i)) := real_inner_comm _ _
  rw [real_inner_smul_left, hswap, evaluate_pair_basis,
    ← mul_assoc, coarseTopSlot_weight]
  ring

private theorem coarseTopRiesz_mode (k : ℕ) (i : Fin (k+2)) :
    inner ℝ (coarseTopRiesz k) (basisField (coarseTopSlot k i)) = 1 / Real.sqrt (2 * (k : ℝ) + 1) := by
  rw [coarseTopRiesz, sum_inner, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, basisField_gram, if_pos rfl, coarseTopSlot_weight]
  · intro j _ hji
    rw [real_inner_smul_left, basisField_gram, if_neg (fun h => hji (coarseTopSlot_injective k h)), mul_zero]
  · simp

theorem coarseTopRiesz_norm_sq (k : ℕ) : ‖coarseTopRiesz k‖ ^ 2 = ((k : ℝ) + 2) ^ 2 := by
  have hs (n : ℕ) : (∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1)) = (n : ℝ) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  rw [← real_inner_self_eq_norm_sq]
  calc
    _ = ∑ i : Fin (k+2), topScale k i * inner ℝ (coarseTopRiesz k) (basisField (coarseTopSlot k i)) := by
      nth_rw 2 [coarseTopRiesz]
      simp only [inner_sum, real_inner_smul_right]
    _ = ∑ i : Fin (k+2), (2 * (i.val : ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [coarseTopRiesz_mode, topScale]
      field_simp (disch := positivity)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 2 * (i : ℝ) + 1) (k+2), hs]
      push_cast
      ring

/-- Physical adjoint of the native trace applied after multiplying a quotient input by `q`. -/
def probe (k : ℕ) : nativeQuotient k :=
  (nativeQuotient k).orthogonalProjectionOnto (cutoff ((nativeSpace k).starProjection (coarseTopRiesz k)))

theorem probe_pair (k : ℕ) (v : nativeQuotient k) :
    inner ℝ (probe k) v = inner ℝ (coarseTopRiesz k) ((nativeSpace k).starProjection (cutoff (v : PatchField))) := by
  change inner ℝ ((nativeQuotient k).starProjection (cutoff ((nativeSpace k).starProjection (coarseTopRiesz k))))
      (v : PatchField) = _
  rw [(nativeQuotient k).inner_starProjection_left_eq_right,
    (nativeQuotient k).starProjection_eq_self_iff.mpr v.property,
    SelectedBand.WeightedPatch.cutoff_symmetric.apply_clm, (nativeSpace k).inner_starProjection_left_eq_right]

/-- Centering leaves the quotient part of a multiplied native field unchanged. -/
def centeredCutoff : PatchField →L[ℝ] PatchField :=
  cutoff - (3 / 4 : ℝ) • ContinuousLinearMap.id ℝ PatchField

private theorem native_orthogonal_to_quotient {k : ℕ} {n : PatchField} (hn : n ∈ nativeSpace k) :
    n ∈ (nativeQuotient k)ᗮ :=
  Submodule.le_orthogonal_iff_le_orthogonal.mp
    (show nativeQuotient k ≤ (nativeSpace k)ᗮ from inf_le_right) hn

private theorem quotient_center {k : ℕ} {n : PatchField} (hn : n ∈ nativeSpace k) :
    (nativeQuotient k).starProjection (cutoff n) =
      (nativeQuotient k).starProjection (centeredCutoff n) := by
  simp [centeredCutoff, (nativeQuotient k).starProjection_apply_eq_zero_iff.mpr
    (native_orthogonal_to_quotient hn)]

private theorem quotient_of_trial_projection (k : ℕ) (x : PatchField) :
    (nativeQuotient k).starProjection ((trial k).starProjection x) =
      (nativeQuotient k).starProjection x :=
  congrArg (fun L : PatchField →L[ℝ] PatchField => L x)
    (Submodule.starProjection_comp_starProjection_of_le
      (show nativeQuotient k ≤ trial k from inf_le_left))

theorem probe_norm_le (k : ℕ) : ‖probe k‖ ≤ ((k : ℝ) + 2) / 4 := by
  let n := (nativeSpace k).starProjection (coarseTopRiesz k)
  have hn : ‖n‖ ≤ (k : ℝ) + 2 := by
    apply ((nativeSpace k).norm_starProjection_apply_le _).trans
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (coarseTopRiesz_norm_sq k).le
  calc
    ‖probe k‖ = ‖(nativeQuotient k).starProjection (cutoff n)‖ := rfl
    _ = ‖(nativeQuotient k).starProjection (centeredCutoff n)‖ :=
      congrArg norm (quotient_center ((nativeSpace k).starProjection_apply_mem _))
    _ ≤ ‖centeredCutoff n‖ := (nativeQuotient k).norm_starProjection_apply_le _
    _ ≤ ‖centeredCutoff‖ * ‖n‖ := centeredCutoff.le_opNorm n
    _ ≤ (1 / 4 : ℝ) * ((k : ℝ) + 2) := mul_le_mul cutoff_centered hn (norm_nonneg _) (by norm_num)
    _ = _ := by ring

private theorem probe_approx_native (k : ℕ) (n : nativeSpace k) (u : nativeQuotient k)
    {ε : ℝ} (h : ‖coarseTopRiesz k - (n : PatchField) - (u : PatchField)‖ ≤ ε) :
    ‖(probe k : PatchField) - (nativeQuotient k).starProjection (centeredCutoff n)‖ ≤ ε / 4 := by
  let e := (nativeSpace k).starProjection (coarseTopRiesz k) - (n : PatchField)
  have he : ‖e‖ ≤ ε := (projection_decomposition (nativeSpace k) n.property u.property.2).trans h
  change ‖(nativeQuotient k).starProjection (cutoff ((nativeSpace k).starProjection (coarseTopRiesz k))) -
    (nativeQuotient k).starProjection (centeredCutoff n)‖ ≤ _
  rw [quotient_center ((nativeSpace k).starProjection_apply_mem _), ← map_sub, ← map_sub]
  calc
    _ ≤ ‖centeredCutoff e‖ := (nativeQuotient k).norm_starProjection_apply_le _
    _ ≤ ‖centeredCutoff‖ * ‖e‖ := centeredCutoff.le_opNorm e
    _ ≤ (1 / 4 : ℝ) * ε := mul_le_mul cutoff_centered he (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- A first native decomposition can bound the full mass before a second solve. -/
theorem probe_norm_of_native (k : ℕ) (n : nativeSpace k) (u : nativeQuotient k)
    {ε : ℝ} (h : ‖coarseTopRiesz k - (n : PatchField) - (u : PatchField)‖ ≤ ε) :
    ‖probe k‖ ≤ ‖(trial k).starProjection (centeredCutoff n)‖ + ε / 4 := by
  let P := (nativeQuotient k).starProjection
  let w := centeredCutoff n
  have hw := (nativeQuotient k).norm_starProjection_apply_le ((trial k).starProjection w)
  rw [quotient_of_trial_projection] at hw
  have hsum : ‖(probe k : PatchField)‖ ≤ ‖(probe k : PatchField) - P w‖ + ‖P w‖ := by
    simpa only [sub_add_cancel] using norm_add_le ((probe k : PatchField) - P w) (P w)
  change ‖(probe k : PatchField)‖ ≤ _
  linarith only [hsum, probe_approx_native k n u h, hw]

/-- The native and quotient decompositions certify one probe in the physical metric. -/
theorem probe_error (k : ℕ) (n z : nativeSpace k) (u c : nativeQuotient k)
    {ε₁ ε₂ : ℝ} (hn : ‖coarseTopRiesz k - (n : PatchField) - (u : PatchField)‖ ≤ ε₁)
    (hc : ‖(trial k).starProjection (centeredCutoff n) - (c : PatchField) - (z : PatchField)‖ ≤ ε₂) :
    ‖probe k - c‖ ≤ ε₁ / 4 + ε₂ := by
  let P := (nativeQuotient k).starProjection
  let w := centeredCutoff n
  have hsecond : ‖(nativeQuotient k).starProjection ((trial k).starProjection w) -
      (c : PatchField)‖ ≤ ε₂ :=
    (projection_decomposition (nativeQuotient k) c.property
      (native_orthogonal_to_quotient z.property)).trans hc
  rw [quotient_of_trial_projection] at hsecond
  have htriangle := dist_triangle (probe k : PatchField) (P w) (c : PatchField)
  simp only [dist_eq_norm] at htriangle
  change ‖(probe k : PatchField) - (c : PatchField)‖ ≤ _
  linarith only [htriangle, probe_approx_native k n u hn, hsecond]

/-- Unconditional mass interval from the geometric norm, for the registered intact quotient. -/
theorem order320_geometric_interval :
    bandMass (SelectedBand.FiveCell.operator 320) (1 / 20) (2299 / 10000) (probe 320) ∈
      Set.Icc 0 (25921 / 4) := by
  refine ⟨sq_nonneg _, (bandMass_le_full _ _ _ _).trans ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (probe_norm_le 320) 2).trans (by norm_num)

end FiveCell

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalSpectralMass
