import Navier.HangingFaceFlux.RepairContract.RectangularSweep.SquareLift.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Energy estimates for the two whole-edge folds on a unit square with a C¹ comparison.
The classical gradient agrees with the corresponding smooth branch off the null diagonals.
This module treats almost-everywhere classical derivatives. Weak-gradient identification
and extension to general H¹ comparisons require separate results. -/

open MeasureTheory Set
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.SquareLift

open FrozenTrace (gradient)

noncomputable section

private def density (w : ℂ → ℝ) (z : ℂ) : ℝ := ‖gradient w z‖ ^ 2

/-- Almost-everywhere classical differentiability and finite squared gradient integral
on the open unit square. -/
structure HasSquareIntegrableGradient (w : ℂ → ℝ) : Prop where
  differentiable_ae : ∀ᵐ z ∂(volume.restrict unitSquare), DifferentiableAt ℝ w z
  sq_norm_integrable : IntegrableOn (fun z => ‖gradient w z‖ ^ 2) unitSquare

/-- Integral of the squared classical gradient with evidence for its existence almost
everywhere and square integrability. -/
def gradientEnergy (w : ℂ → ℝ) (_h : HasSquareIntegrableGradient w) : ℝ :=
  ∫ z in unitSquare, ‖gradient w z‖ ^ 2

private theorem density_rot (u : Reflection.Stream) (z : ℂ) :
    density u.val z = ‖Reflection.rot u z‖ ^ 2 := by
  simp [density, gradient, Reflection.rot, Complex.sq_norm, Complex.normSq_apply, add_comm]

private theorem density_continuous (u : Reflection.Stream) : Continuous (density u.val) := by
  rw [show density u.val = _ from funext (density_rot u)]
  exact (Reflection.rot_continuous u).norm.pow 2

theorem stream_hasSquareIntegrableGradient (u : Reflection.Stream) :
    HasSquareIntegrableGradient u.val :=
  ⟨ae_of_all _ ((Reflection.stream_smooth u).differentiable one_ne_zero),
    unitSquare_integrable (density_continuous u)⟩

private def diagonalCLM : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (Complex.imCLM.prod Complex.reCLM)

private def pullDiagonal (u : Reflection.Stream) : Reflection.Stream :=
  ⟨u.val ∘ diagonal, (Reflection.stream_smooth u).comp diagonalCLM.contDiff⟩

private def pullHalfTurn (u : Reflection.Stream) : Reflection.Stream :=
  Reflection.reflect u (some 1) (some 1)

private def pullAntiDiagonal (u : Reflection.Stream) : Reflection.Stream :=
  pullDiagonal (pullHalfTurn u)

private def pullTop (u : Reflection.Stream) : Reflection.Stream :=
  pullAntiDiagonal u + pullDiagonal u - pullHalfTurn u

private theorem diagonal_density (u : Reflection.Stream) (z : ℂ) :
    density (pullDiagonal u).val z = density u.val (diagonal z) := by
  have h := ((Reflection.stream_smooth u).differentiable one_ne_zero (diagonal z)).hasFDerivAt.comp z
    (diagonalCLM.hasFDerivAt (x := z))
  change HasFDerivAt (pullDiagonal u).val _ z at h
  simp [density, gradient, h.fderiv, ContinuousLinearMap.comp_apply,
    show diagonalCLM 1 = Complex.I from rfl, show diagonalCLM Complex.I = 1 from rfl,
    Complex.sq_norm, Complex.normSq_apply, add_comm]

private theorem halfTurn_density (u : Reflection.Stream) (z : ℂ) :
    density (pullHalfTurn u).val z = density u.val (halfTurn z) := by
  rw [density_rot, density_rot]
  exact Reflection.reflected_density u (some 1) (some 1) z

private theorem antiDiagonal_density (u : Reflection.Stream) (z : ℂ) :
    density (pullAntiDiagonal u).val z = density u.val (antiDiagonal z) := by
  rw [pullAntiDiagonal, diagonal_density, halfTurn_density, antiDiagonal]

private theorem top_gradient (u : Reflection.Stream) (z : ℂ) :
    gradient (pullTop u).val z =
      gradient (pullAntiDiagonal u).val z + gradient (pullDiagonal u).val z -
        gradient (pullHalfTurn u).val z := by
  have ha := ((Reflection.stream_smooth (pullAntiDiagonal u)).differentiable one_ne_zero z).hasFDerivAt
  have hd := ((Reflection.stream_smooth (pullDiagonal u)).differentiable one_ne_zero z).hasFDerivAt
  have hh := ((Reflection.stream_smooth (pullHalfTurn u)).differentiable one_ne_zero z).hasFDerivAt
  have h := (ha.add hd).sub hh
  change HasFDerivAt (pullTop u).val _ z at h
  apply Complex.ext <;> simp [gradient, h.fderiv]

private theorem norm_add_sub_sq_le_three (a b c : ℂ) :
    ‖a + b - c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + (‖b‖ ^ 2 + ‖c‖ ^ 2)) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  nlinarith only [sq_nonneg (a.re - b.re), sq_nonneg (a.re + c.re), sq_nonneg (b.re + c.re),
    sq_nonneg (a.im - b.im), sq_nonneg (a.im + c.im), sq_nonneg (b.im + c.im)]

private theorem top_density_le (u : Reflection.Stream) (z : ℂ) :
    density (pullTop u).val z ≤ 3 * (density u.val (antiDiagonal z) +
      (density u.val (diagonal z) + density u.val (halfTurn z))) := by
  rw [← antiDiagonal_density, ← diagonal_density, ← halfTurn_density]
  unfold density
  rw [top_gradient]
  exact norm_add_sub_sq_le_three _ _ _

private theorem branch_eventuallyEq {w v : ℂ → ℝ} {s : Set ℂ} {z : ℂ}
    (hs : IsOpen s) (h : EqOn w v s) (hz : z ∈ s) : w =ᶠ[𝓝 z] v := by
  filter_upwards [hs.mem_nhds hz] with q hq
  exact h hq

private theorem branch_differentiable {u : Reflection.Stream} {w : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (h : EqOn w u.val s) {z : ℂ} (hz : z ∈ s) : DifferentiableAt ℝ w z :=
  ((Reflection.stream_smooth u).differentiable one_ne_zero z).congr_of_eventuallyEq
    (branch_eventuallyEq hs h hz)

private theorem density_eq_on {w v : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (h : EqOn w v s) :
    EqOn (density w) (density v) s := by
  intro z hz
  have hne := branch_eventuallyEq hs h hz
  simp only [density, gradient, hne.fderiv_eq]

private theorem branch_energy (u : Reflection.Stream) {s : Set ℂ} (hs : IsOpen s)
    (hsub : s ⊆ unitSquare) {w : ℂ → ℝ} (h : EqOn w u.val s) :
    IntegrableOn (density w) s ∧
      (∫ z in s, density w z) = ∫ z in s, density u.val z := by
  have he := density_eq_on hs h
  exact ⟨((unitSquare_integrable (density_continuous u)).mono_set hsub).congr_fun he.symm
    hs.measurableSet, setIntegral_congr_fun hs.measurableSet he⟩

private theorem foldTwo_branches (u : Reflection.Stream) :
    EqOn (foldTwo u.val) u.val lowerHalf ∧
      EqOn (foldTwo u.val) (pullAntiDiagonal u).val upperHalf :=
  ⟨fun _ hz => if_pos (show _ ≤ _ from hz.2.le),
    fun _ hz => if_neg (not_le.mpr (show _ < _ from hz.2))⟩

private theorem foldThree_branches (u : Reflection.Stream) :
    EqOn (foldThree u.val) (pullTop u).val topTriangle ∧
      EqOn (foldThree u.val) u.val leftTriangle ∧
      EqOn (foldThree u.val) u.val rightTriangle ∧
      EqOn (foldThree u.val) u.val bottomTriangle := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have h₁ : ¬ z.im ≤ z.re := not_le.mpr hz.2
    have h₂ : ¬ z.re + z.im ≤ 1 := not_le.mpr hz.1.2
    simp [foldThree, h₁, h₂]
    rfl
  · intro z hz
    simp [foldThree, (show z.re + z.im < 1 from hz.1.2).le]
  · intro z hz
    simp [foldThree, (show z.im < z.re from hz.2).le]
  · intro z hz
    simp [foldThree, (show z.im < z.re from hz.2).le]

private theorem hasSquareIntegrableGradient_of_pieces {w : ℂ → ℝ} {s : Set ℂ}
    (hcover : unitSquare =ᵐ[volume] s)
    (hdiff : ∀ z ∈ s, DifferentiableAt ℝ w z) (hint : IntegrableOn (density w) s) :
    HasSquareIntegrableGradient w := by
  refine ⟨?_, hint.congr_set_ae hcover⟩
  filter_upwards [ae_restrict_mem unitSquare_open.measurableSet, ae_restrict_of_ae hcover]
    with z hz he
  exact hdiff z (Eq.mp he hz)

/-- The smooth branches of the two-edge fold cover the square up to the null diagonal. -/
theorem foldTwo_hasSquareIntegrableGradient (u : Reflection.Stream) :
    HasSquareIntegrableGradient (foldTwo u.val) := by
  obtain ⟨hl, hu⟩ := foldTwo_branches u
  have hL := (branch_energy u lowerHalf_open inter_subset_left hl).1
  have hU := (branch_energy (pullAntiDiagonal u) upperHalf_open inter_subset_left hu).1
  refine hasSquareIntegrableGradient_of_pieces unitSquare_ae_halves ?_ (hL.union hU)
  rintro z (hz | hz)
  · exact branch_differentiable (u := u) lowerHalf_open hl hz
  · exact branch_differentiable (u := pullAntiDiagonal u) upperHalf_open hu hz

/-- The smooth branches of the three-edge fold cover the square up to the null diagonals. -/
theorem foldThree_hasSquareIntegrableGradient (u : Reflection.Stream) :
    HasSquareIntegrableGradient (foldThree u.val) := by
  obtain ⟨ht, hl, hr, hb⟩ := foldThree_branches u
  have hT := (branch_energy (pullTop u) topTriangle_open (fun _ hz => hz.1.1) ht).1
  have hL := (branch_energy u leftTriangle_open (fun _ hz => hz.1.1) hl).1
  have hR := (branch_energy u rightTriangle_open (fun _ hz => hz.1.1) hr).1
  have hB := (branch_energy u bottomTriangle_open (fun _ hz => hz.1.1) hb).1
  refine hasSquareIntegrableGradient_of_pieces unitSquare_ae_triangles ?_
    (hT.union (hL.union (hR.union hB)))
  rintro z (hz | hz | hz | hz)
  · exact branch_differentiable (u := pullTop u) topTriangle_open ht hz
  · exact branch_differentiable (u := u) leftTriangle_open hl hz
  · exact branch_differentiable (u := u) rightTriangle_open hr hz
  · exact branch_differentiable (u := u) bottomTriangle_open hb hz

/-- The fold doubles the energy on the retained triangle. -/
theorem foldTwo_energy_exact (u : Reflection.Stream) :
    gradientEnergy (foldTwo u.val) (foldTwo_hasSquareIntegrableGradient u) =
      2 * ∫ z in lowerHalf, ‖gradient u.val z‖ ^ 2 := by
  obtain ⟨hl, hu⟩ := foldTwo_branches u
  have hL := branch_energy u lowerHalf_open inter_subset_left hl
  have hU := branch_energy (pullAntiDiagonal u) upperHalf_open inter_subset_left hu
  change (∫ z in unitSquare, density (foldTwo u.val) z) = 2 * ∫ z in lowerHalf, density u.val z
  rw [integral_halves _ hL.1 hU.1, hL.2, hU.2]
  simp_rw [antiDiagonal_density]
  rw [← antiDiagonal_preimage_lowerHalf,
    antiDiagonal_measurePreserving.setIntegral_preimage_emb antiDiagonal_measurableEmbedding]
  ring

/-- The squared energy factor is two for two adjacent prescribed edges. -/
theorem foldTwo_energy_le (u : Reflection.Stream) :
    gradientEnergy (foldTwo u.val) (foldTwo_hasSquareIntegrableGradient u) ≤
      2 * gradientEnergy u.val (stream_hasSquareIntegrableGradient u) := by
  rw [foldTwo_energy_exact]
  change 2 * (∫ z in lowerHalf, density u.val z) ≤ 2 * ∫ z in unitSquare, density u.val z
  have h : IntegrableOn (density u.val) unitSquare :=
    (stream_hasSquareIntegrableGradient u).sq_norm_integrable
  rw [integral_halves _ (h.mono_set inter_subset_left) (h.mono_set inter_subset_left)]
  have hU : 0 ≤ ∫ z in upperHalf, density u.val z :=
    setIntegral_nonneg upperHalf_open.measurableSet (fun _ _ => sq_nonneg _)
  linarith only [hU]

private theorem top_energy_le (u : Reflection.Stream) :
    (∫ z in topTriangle, density (pullTop u).val z) ≤
      3 * ((∫ z in leftTriangle, density u.val z) +
        ((∫ z in rightTriangle, density u.val z) + ∫ z in bottomTriangle, density u.val z)) := by
  have hh : Continuous halfTurn := (Reflection.chart_isometry (some 1) (some 1)).continuous
  have ha := hh.comp diagonal_continuous
  have integrableOn_top {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f topTriangle :=
    (unitSquare_integrable hf).mono_set (fun _ hz => hz.1.1)
  have hA := integrableOn_top ((density_continuous u).comp ha)
  have hD := integrableOn_top ((density_continuous u).comp diagonal_continuous)
  have hH := integrableOn_top ((density_continuous u).comp hh)
  have hAI : (∫ z in topTriangle, density u.val (antiDiagonal z)) =
      ∫ z in leftTriangle, density u.val z := by
    rw [← antiDiagonal_preimage_leftTriangle,
      antiDiagonal_measurePreserving.setIntegral_preimage_emb antiDiagonal_measurableEmbedding]
  have hDI : (∫ z in topTriangle, density u.val (diagonal z)) =
      ∫ z in rightTriangle, density u.val z := by
    rw [← diagonal_preimage_rightTriangle,
      diagonal_measurePreserving.setIntegral_preimage_emb diagonal_measurableEmbedding]
  have hHI : (∫ z in topTriangle, density u.val (halfTurn z)) =
      ∫ z in bottomTriangle, density u.val z := by
    rw [← halfTurn_preimage_bottomTriangle,
      halfTurn_measurePreserving.setIntegral_preimage_emb halfTurn_measurableEmbedding]
  calc
    _ ≤ ∫ z in topTriangle, 3 * (density u.val (antiDiagonal z) +
        (density u.val (diagonal z) + density u.val (halfTurn z))) :=
      setIntegral_mono_on (integrableOn_top (density_continuous (pullTop u)))
        (Integrable.const_mul (hA.add (hD.add hH)) 3)
        topTriangle_open.measurableSet (fun z _ => top_density_le u z)
    _ = _ := by
      rw [integral_const_mul]
      apply congrArg (3 * ·)
      calc
        _ = (∫ z in topTriangle, density u.val (antiDiagonal z)) +
            (∫ z in topTriangle, density u.val (diagonal z) + density u.val (halfTurn z)) :=
          integral_add hA (hD.add hH)
        _ = _ := congrArg₂ (· + ·) hAI ((integral_add hD hH).trans
          (congrArg₂ (· + ·) hDI hHI))

/-- The squared energy factor is four for three prescribed edges. -/
theorem foldThree_energy_le (u : Reflection.Stream) :
    gradientEnergy (foldThree u.val) (foldThree_hasSquareIntegrableGradient u) ≤
      4 * gradientEnergy u.val (stream_hasSquareIntegrableGradient u) := by
  obtain ⟨ht, hl, hr, hb⟩ := foldThree_branches u
  have hT := branch_energy (pullTop u) topTriangle_open (fun _ hz => hz.1.1) ht
  have hL := branch_energy u leftTriangle_open (fun _ hz => hz.1.1) hl
  have hR := branch_energy u rightTriangle_open (fun _ hz => hz.1.1) hr
  have hB := branch_energy u bottomTriangle_open (fun _ hz => hz.1.1) hb
  have h {s : Set ℂ} (hsub : s ⊆ unitSquare) : IntegrableOn (density u.val) s :=
    (stream_hasSquareIntegrableGradient u).sq_norm_integrable.mono_set hsub
  change (∫ z in unitSquare, density (foldThree u.val) z) ≤
    4 * ∫ z in unitSquare, density u.val z
  rw [integral_triangles _ hT.1 hL.1 hR.1 hB.1, hT.2, hL.2, hR.2, hB.2,
    integral_triangles _ (h (fun _ hz => hz.1.1)) (h (fun _ hz => hz.1.1))
      (h (fun _ hz => hz.1.1)) (h (fun _ hz => hz.1.1))]
  have hTop : 0 ≤ ∫ z in topTriangle, density u.val z :=
    setIntegral_nonneg topTriangle_open.measurableSet (fun _ _ => sq_nonneg _)
  linarith only [top_energy_le u, hTop]

/-- The resulting factors in the gradient norm are the square root of two and two. -/
theorem foldTwo_gradientNorm_le (u : Reflection.Stream) :
    Real.sqrt (gradientEnergy (foldTwo u.val) (foldTwo_hasSquareIntegrableGradient u)) ≤
      Real.sqrt 2 * Real.sqrt (gradientEnergy u.val (stream_hasSquareIntegrableGradient u)) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (foldTwo_energy_le u)

theorem foldThree_gradientNorm_le (u : Reflection.Stream) :
    Real.sqrt (gradientEnergy (foldThree u.val) (foldThree_hasSquareIntegrableGradient u)) ≤
      2 * Real.sqrt (gradientEnergy u.val (stream_hasSquareIntegrableGradient u)) := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc
    _ ≤ Real.sqrt (4 * gradientEnergy u.val (stream_hasSquareIntegrableGradient u)) :=
      Real.sqrt_le_sqrt (foldThree_energy_le u)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h]

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.SquareLift
