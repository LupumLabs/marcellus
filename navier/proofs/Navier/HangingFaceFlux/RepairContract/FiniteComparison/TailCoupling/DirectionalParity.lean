import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalSpectralMass

/-! Reflection of the physical native-trace probe and its exact closed-band projection.
The physical mirror identities are explicit hypotheses. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalParity

noncomputable section

open RangeCertificate DirectionalSpectralMass Module.End
open RectangularSweep.RT0Weak (weakKernel)
open SelectedBand.FiveCell (cutoff operator trial)
open RectangularSweep.Reflection (square)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) :=
  Submodule.finiteDimensional_inf_left _ _

/-- The registered real Legendre mode acquires its exact sign under reflection. -/
theorem mode_mirror (n : ℕ) (t : ℝ) : mode n (1-t) = (-1 : ℝ)^n * mode n t := by
  have hf : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ := Subsingleton.elim _ _
  have h := Polynomial.shiftedLegendre_eval_symm n t
  simpa only [mode, PhysicalRTk.legendre, sub_sub_cancel, Polynomial.map_map,
    Polynomial.eval_map, Polynomial.aeval_def, hf] using h

/-- Horizontal reflection in physical sweep order, with the coarse cell fixed. -/
def mirrorCell : RectangularSweep.Cell → RectangularSweep.Cell := ![0, 4, 3, 2, 1]

def mirrorPoint (z : ℂ) : ℂ := ⟨z.re, 1 - z.im⟩

private theorem cell_coordinates (c : RectangularSweep.Cell) (z : ℂ) :
    ((mirrorPoint z).re - (square (mirrorCell c)).left) /
        (square (mirrorCell c)).side =
      (z.re - (square c).left) / (square c).side ∧
    ((mirrorPoint z).im - (square (mirrorCell c)).bottom) /
        (square (mirrorCell c)).side =
      1 - (z.im - (square c).bottom) / (square c).side := by
  have hx : (square (mirrorCell c)).left = (square c).left := by fin_cases c <;> rfl
  have hh : (square (mirrorCell c)).side = (square c).side := by fin_cases c <;> rfl
  have hb : (square (mirrorCell c)).bottom = 1 - (square c).bottom - (square c).side := by
    fin_cases c
    · change (0 : ℝ) = 1-0-1; norm_num
    · change (1/2 : ℝ) = 1-0-1/2; norm_num
    · change (1/2 : ℝ) = 1-0-1/2; norm_num
    · change (0 : ℝ) = 1-1/2-1/2; norm_num
    · change (0 : ℝ) = 1-1/2-1/2; norm_num
  rw [hx, hh, hb]
  refine ⟨rfl, ?_⟩
  change (1-z.im-(1-(square c).bottom-(square c).side)) / (square c).side = _
  field_simp [(square c).side_pos.ne']
  ring

/-- The vertical component changes vector sign in addition to the polynomial parity. -/
def modeCharacter {k : ℕ} : Component k → ℝ
  | .inl (_, j) => (-1 : ℝ)^j.val
  | .inr (_, j) => (-1 : ℝ)^(j.val+1)

/-- Pointwise identity for both vector components, with the measured patch's actual cell
permutation. Complex conjugation implements the horizontal vector reflection. -/
theorem cellMode_mirror {k : ℕ} (c : RectangularSweep.Cell) (d : Component k) (z : ℂ) :
    star (cellMode (mirrorCell c) d (mirrorPoint z)) = modeCharacter d • cellMode c d z := by
  obtain ⟨hx, hy⟩ := cell_coordinates c z
  simp only [cellMode, hx, hy, mode_mirror, star_smul, star_trivial, smul_smul]
  rcases d with ⟨i,j⟩ | ⟨i,j⟩
  · simp [degrees, componentAxis, modeCharacter, mul_left_comm]
  · simp [degrees, componentAxis, modeCharacter, pow_succ, mul_left_comm]

/-- Projection and multiplication identities required of a horizontal field reflection.
The coarse east-face row has character `(-1)^k` in the first vector component. -/
structure Mirror (k : ℕ) where
  reflect : PatchField ≃ₗᵢ[ℝ] PatchField
  involutive : Function.Involutive reflect
  native : ∀ x, reflect ((nativeSpace k).starProjection x) =
    (nativeSpace k).starProjection (reflect x)
  quotient : ∀ x, reflect ((nativeQuotient k).starProjection x) =
    (nativeQuotient k).starProjection (reflect x)
  centered : ∀ x, reflect (centeredCutoff x) = -centeredCutoff (reflect x)
  top : reflect (coarseTopRiesz k) = ((-1 : ℝ)^k) • coarseTopRiesz k

/-- It suffices to verify reflection on the actual coarse modes at vertical degree `k`. -/
theorem coarseTopRiesz_of_modes {k : ℕ} (J : PatchField ≃ₗᵢ[ℝ] PatchField)
    (h : ∀ i : Fin (k+2), J (basisField (coarseTopSlot k i)) =
      ((-1 : ℝ)^k) • basisField (coarseTopSlot k i)) :
    J (coarseTopRiesz k) = ((-1 : ℝ)^k) • coarseTopRiesz k := by
  simp only [coarseTopRiesz, map_sum, map_smul, h, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)

namespace Mirror

variable {k : ℕ} (M : Mirror k)

private theorem probe_centered :
    (probe k : PatchField) = (nativeQuotient k).starProjection
      (centeredCutoff ((nativeSpace k).starProjection (coarseTopRiesz k))) := by
  let n := (nativeSpace k).starProjection (coarseTopRiesz k)
  have hn : n ∈ nativeSpace k := (nativeSpace k).starProjection_apply_mem _
  have horth : n ∈ (nativeQuotient k)ᗮ :=
    Submodule.le_orthogonal_iff_le_orthogonal.mp
      (show nativeQuotient k ≤ (nativeSpace k)ᗮ from inf_le_right) hn
  change (nativeQuotient k).starProjection (cutoff n) =
    (nativeQuotient k).starProjection (centeredCutoff n)
  simp [centeredCutoff, (nativeQuotient k).starProjection_apply_eq_zero_iff.mpr horth]

/-- Centering the multiplier changes the parity from that of the native Riesz vector. -/
theorem probe_character : M.reflect (probe k : PatchField) =
    ((-1 : ℝ)^(k+1)) • (probe k : PatchField) := by
  rw [probe_centered, M.quotient, M.centered, M.native, M.top]
  simp only [map_smul, map_neg, pow_succ, mul_neg, mul_one, neg_smul]

/-- The induced isometry on the actual native quotient uses its physical norm. -/
def onQuotient : nativeQuotient k →ₗᵢ[ℝ] nativeQuotient k where
  toFun u := ⟨M.reflect u, by
    apply (nativeQuotient k).starProjection_eq_self_iff.mp
    rw [← M.quotient, (nativeQuotient k).starProjection_eq_self_iff.mpr u.property]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  norm_map' u := M.reflect.norm_map u

/-- Additional weak-gradient commutation required for the compressed operator. -/
def CommutesWeak : Prop := ∀ x, M.reflect (weakKernelᗮ.starProjection x) =
  weakKernelᗮ.starProjection (M.reflect x)

private theorem orthogonal_invariant (J : PatchField ≃ₗᵢ[ℝ] PatchField)
    (hJ : Function.Involutive J) (S : Submodule ℝ PatchField)
    (hs : ∀ x ∈ S, J x ∈ S) : ∀ x ∈ Sᗮ, J x ∈ Sᗮ := by
  intro x hx z hz
  have hi : inner ℝ z (J x) = inner ℝ (J z) x := by
    rw [← J.inner_map_map z (J x), hJ]
  rw [hi]
  exact hx _ (hs z hz)

private theorem projection_commutes_of_invariant (J : PatchField ≃ₗᵢ[ℝ] PatchField)
    (hJ : Function.Involutive J) (S : Submodule ℝ PatchField) [S.HasOrthogonalProjection]
    (hs : ∀ x ∈ S, J x ∈ S) (x : PatchField) :
    J (S.starProjection x) = S.starProjection (J x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact hs _ (S.starProjection_apply_mem _)
  · rw [← map_sub]
    exact orthogonal_invariant J hJ S hs _ (S.sub_starProjection_mem_orthogonal _)

/-- To obtain all three projection identities, it suffices to lift the modal signs to
the measured fields and preserve the physical weak kernel. -/
theorem of_geometric_action (J : PatchField ≃ₗᵢ[ℝ] PatchField) (hJ : Function.Involutive J)
    (hm : ∀ s : Slot k, J (basisField s) =
      modeCharacter s.2 • basisField (mirrorCell s.1, s.2))
    (hK : ∀ x ∈ weakKernel, J x ∈ weakKernel)
    (hq : ∀ x, J (centeredCutoff x) = -centeredCutoff (J x)) :
    ∃ M : Mirror k, M.reflect = J ∧ M.CommutesWeak := by
  have hb (s : Slot k) : basisField s ∈ trial k := by
    refine ⟨Pi.single s 1, ?_⟩
    rw [evaluate, Fintype.linearCombination_apply_single, one_smul]
  have ht : ∀ x ∈ trial k, J x ∈ trial k := by
    rintro _ ⟨a,rfl⟩
    rw [evaluate, Fintype.linearCombination_apply, map_sum]
    apply (trial k).sum_mem
    intro s _
    rw [map_smul, hm]
    exact (trial k).smul_mem _ ((trial k).smul_mem _ (hb _))
  have hn : ∀ x ∈ nativeSpace k, J x ∈ nativeSpace k :=
    fun x hx => ⟨ht x hx.1, hK x hx.2⟩
  have hu : ∀ x ∈ nativeQuotient k, J x ∈ nativeQuotient k :=
    fun x hx => ⟨ht x hx.1, orthogonal_invariant J hJ _ hn x hx.2⟩
  have htop : J (coarseTopRiesz k) = ((-1 : ℝ)^k) • coarseTopRiesz k := by
    apply coarseTopRiesz_of_modes
    intro i
    simpa [coarseTopSlot, mirrorCell, modeCharacter] using hm (coarseTopSlot k i)
  let M : Mirror k := ⟨J, hJ, projection_commutes_of_invariant J hJ _ hn,
    projection_commutes_of_invariant J hJ _ hu, hq, htop⟩
  exact ⟨M, rfl, projection_commutes_of_invariant J hJ _ (orthogonal_invariant J hJ _ hK)⟩

theorem operator_commutes (hw : M.CommutesWeak) (u : nativeQuotient k) :
    M.onQuotient (operator k u) = operator k (M.onQuotient u) := by
  apply Subtype.ext
  change M.reflect ((nativeQuotient k).starProjection (weakKernelᗮ.starProjection u)) =
    (nativeQuotient k).starProjection (weakKernelᗮ.starProjection (M.reflect u))
  rw [M.quotient, hw]

theorem operator_character (hw : M.CommutesWeak) (u : nativeQuotient k) (χ : ℝ)
    (hu : M.onQuotient u = χ • u) :
    M.onQuotient (operator k u) = χ • operator k u := by
  rw [M.operator_commutes hw, hu, map_smul]

private theorem band_invariant (hw : M.CommutesWeak) (a b : ℝ) {u : nativeQuotient k}
    (hu : u ∈ SelectedBand.space (operator k) a b) :
    M.onQuotient u ∈ SelectedBand.space (operator k) a b := by
  let E := SelectedBand.space (operator k) a b
  have hi : E ≤ E.comap M.onQuotient.toLinearMap := by
    apply iSup_le
    intro μ v hv
    change M.onQuotient v ∈ SelectedBand.space (operator k) a b
    apply SelectedBand.eigenspace_le (operator k) μ.property
    apply mem_eigenspace_iff.mpr
    change operator k (M.onQuotient v) = μ.val • M.onQuotient v
    rw [← M.operator_commutes hw,
      show operator k v = μ.val • v from mem_eigenspace_iff.mp hv, map_smul]
  exact hi hu

private theorem inner_flip (x y : nativeQuotient k) :
    inner ℝ (M.onQuotient x) y = inner ℝ x (M.onQuotient y) := by
  have hi : M.onQuotient (M.onQuotient y) = y := Subtype.ext (M.involutive y)
  calc
    _ = inner ℝ (M.onQuotient x) (M.onQuotient (M.onQuotient y)) := by rw [hi]
    _ = _ := M.onQuotient.inner_map_map _ _

/-- Commutation holds for the whole closed band, including endpoints and multiplicities. -/
theorem band_commutes (hw : M.CommutesWeak) (a b : ℝ) (u : nativeQuotient k) :
    M.onQuotient ((SelectedBand.space (operator k) a b).starProjection u) =
      (SelectedBand.space (operator k) a b).starProjection (M.onQuotient u) := by
  let E := SelectedBand.space (operator k) a b
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact M.band_invariant hw a b (E.starProjection_apply_mem u)
  · rw [← map_sub]
    intro z hz
    rw [← M.inner_flip]
    exact Submodule.inner_right_of_mem_orthogonal (M.band_invariant hw a b hz)
      (E.sub_starProjection_mem_orthogonal u)

/-- The part of the probe observed on any exact closed band has a single character. -/
theorem band_probe_character (hw : M.CommutesWeak) (a b : ℝ) :
    let v := (SelectedBand.space (operator k) a b).starProjection (probe k)
    M.onQuotient v = ((-1 : ℝ)^(k+1)) • v := by
  dsimp only
  have h : M.onQuotient (probe k) = ((-1 : ℝ)^(k+1)) • probe k :=
    Subtype.ext M.probe_character
  rw [M.band_commutes hw, h, map_smul]

/-- The closed-band measurement can use only the eigenspace of the probe's reflection
character. The other character contributes exactly zero, even for repeated eigenvalues. -/
theorem probe_projection_eq_character_band (hw : M.CommutesWeak) (a b : ℝ) :
    let E := SelectedBand.space (operator k) a b
    (E ⊓ eigenspace M.onQuotient.toLinearMap ((-1 : ℝ)^(k+1))).starProjection (probe k) =
      E.starProjection (probe k) := by
  let E := SelectedBand.space (operator k) a b
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨E.starProjection_apply_mem _, mem_eigenspace_iff.mpr (M.band_probe_character hw a b)⟩
  · exact Submodule.orthogonal_le inf_le_left (E.sub_starProjection_mem_orthogonal _)


/-- At degree 320 the measured native trace annihilates every even quotient field. -/
theorem order320_even_pair_zero (J : Mirror 320) (u : nativeQuotient 320)
    (hu : J.onQuotient u = u) : inner ℝ (probe 320) u = 0 := by
  have hodd : J.onQuotient (probe 320) = -(probe 320) := by
    apply Subtype.ext
    change J.reflect (probe 320 : PatchField) = -(probe 320 : PatchField)
    simpa only [show ((-1 : ℝ)^(320+1)) = -1 by norm_num, neg_one_smul] using J.probe_character
  have hi := J.onQuotient.inner_map_map (probe 320) u
  rw [hodd, hu, inner_neg_left] at hi
  linarith

/-- The closed degree-320 observation equals its projection onto the odd part of the
registered band, including any odd components in a mixed-multiplicity eigenspace. -/
theorem order320_odd_band (J : Mirror 320) (hW : J.CommutesWeak) :
    (SelectedBand.FiveCell.selected ⊓ eigenspace J.onQuotient.toLinearMap (-1 : ℝ)).starProjection
        (probe 320) = SelectedBand.FiveCell.selected.starProjection (probe 320) := by
  simpa only [SelectedBand.FiveCell.selected, show ((-1 : ℝ)^(320+1)) = -1 by norm_num] using
    J.probe_projection_eq_character_band hW (1/20) (2299/10000)


end Mirror

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalParity
