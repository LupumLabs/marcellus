import Navier.Stokes3Analytic.Observation.HeatMixedBounds
import Navier.Stokes3Analytic.Observation.HeatRowReal

/-! A finite set of mixed reference shifts, with the existing scalar error mass. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedTerminal

open Set MeasureTheory Bilinear Mild Trace Pressure HeatIntegral HeatRowReference
open HeatMixed Reference Reference.Supplier

/-- The selected reference part. The unselected part uses the original norm and first moment. -/
noncomputable def selected (J : Finset Mode) (v : Coeff) : Coeff :=
  (J : Set Mode).indicator v

/-- Uniform, unweighted amplitude of one mode on a closed Hermite cell. -/
noncomputable def cellAmplitude {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (T : ℚ)
    (r : Rows N M) (c : Fin M) (l : Mode) : ℝ :=
  ∑ j, ‖cellCoefficients K phi (cellWidth T M) r c j l‖

private theorem selected_onCarrier (J : Finset Mode) (v : Coeff) : FinitePath.OnCarrier J (selected J v) :=
  fun _ hl => Set.indicator_of_notMem hl _

private theorem selected_solenoidal {L : Lengths} {v : Coeff} (hv : Solenoidal L v) (J : Finset Mode) :
    Solenoidal L (selected J v) := by
  intro l
  classical
  by_cases member : l ∈ J
  · simpa only [selected, Finset.mem_coe, Set.indicator_of_mem member] using hv l
  · simp [selected, member]

/-- Sum both mixed shifts of the selected reference and retain the scalar
whole-substep caps for the rest and the error-error term. -/
def substepCost (s t R Vrest Drest K₀ K₁ C : ℝ) : ℝ :=
  (t - s) * (R * (C + Vrest * K₁ + Drest * K₀) + R ^ 2 * K₁)

/-- An instantaneous bound for the finite selected reference at every lag
from the frozen substep endpoint onward. -/
def SelectedControl (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff)
    (ρ nu lag₀ C : ℝ) (J : Finset Mode) (amp : Mode → ℝ) : Prop :=
  ∀ (lag : ℝ), lag₀ ≤ lag → ∀ (v e : Coeff), Solenoidal L v → Solenoidal L e →
    Lattice.Supported Λ e → MeanZero e → InX ρ L e →
    (∀ m ∈ J, ‖v m‖ ≤ amp m) → FinitePath.OnCarrier J v →
    let z := S nu lag L (B L v e + B L e v)
    Summable (fun l => HeatRow.rowWeight Λ L a l * ‖z l‖) ∧ HeatRow.rowMass Λ L a z ≤ C * normRho ρ L e

private theorem nonlinear_split {L : Lengths} {ρ : ℝ} {u v vs : Coeff} (radius : 0 ≤ ρ)
    (su : Solenoidal L u) (sv : Solenoidal L v) (selected_sol : Solenoidal L vs)
    (fu : InX ρ L u) (fv : InX ρ L v) (selected_fin : InX ρ L vs) :
    let e := u - v
    let vr := v - vs
    Neg.neg (B L e e + B L e v + B L v e) =
      -(B L e e + B L e vr + B L vr e) - (B L vs e + B L e vs) := by
  intro e vr
  funext l
  have left := Local.B_sub_left radius sv selected_sol fv selected_fin (fu.sub fv) l
  have right := Local.B_sub_right radius (Mild.Solenoidal.sub su sv) (fu.sub fv) fv selected_fin l
  change B L v e l - B L vs e l = B L vr e l at left
  change B L e v l - B L e vs l = B L e vr l at right
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, ← left, ← right]
  abel

/-- Integrate a supplied bound on the selected pair with the ordinary
unselected and error-error costs over the same closed substep. -/
theorem nonlinear_control_of_selected {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff} {v : ℝ → Coeff}
    {ρ nu s t T R Vrest Drest K₀ K₁ C G : ℝ} (radius : 0 ≤ ρ) (viscosity : 0 ≤ nu)
    (J : Finset Mode) (amp : Mode → ℝ)
    (amplitude : ∀ τ ∈ Icc s t, ∀ m ∈ J, ‖v τ m‖ ≤ amp m)
    (velocity : ∀ τ ∈ Icc s t, normRho ρ L (v τ - selected J (v τ)) ≤ Vrest)
    (derivative : ∀ τ ∈ Icc s t, H ρ L (v τ - selected J (v τ)) ≤ Drest)
    (lower₀ : 0 ≤ K₀) (lower₁ : 0 ≤ K₁)
    (mult₀ : HeatRow.MultiplierBound Λ L a ρ nu (T - t) 0 K₀)
    (mult₁ : HeatRow.MultiplierBound Λ L a ρ nu (T - t) 1 K₁)
    (nonneg : 0 ≤ C) (control : SelectedControl Λ L a ρ nu (T - t) C J amp)
    (cost : substepCost s t R Vrest Drest K₀ K₁ C ≤ G) :
    NonlinearControl Λ L a ρ nu s t T R G v := by
  intro u ctx
  dsimp only
  let M := R * (C + Vrest * K₁ + Drest * K₀) + R ^ 2 * K₁
  obtain ⟨finite, total⟩ := weighted_integral_le ctx.ordered (HeatRow.rowWeight_nonneg Λ L a)
    ctx.integrable (intervalIntegrable_const (c := M)) (fun τ time => by
      let vs := selected J (v τ)
      let vr := v τ - vs
      let e := u τ - v τ
      have svs : Solenoidal L vs := selected_solenoidal (ctx.solenoidal_v τ time) J
      have fvs : InX ρ L vs := FinitePath.inX (selected_onCarrier J _) ρ L
      have mvr : InH ρ L vr := by
        classical
        refine (ctx.moment_v τ time).of_nonneg_of_le
          (fun l => by positivity [weight_pos ρ L l]) (fun l => ?_)
        by_cases member : l ∈ J
        · simp [vr, vs, selected, member]
          positivity [weight_pos ρ L l]
        · simp [vr, vs, selected, member]
      have lag := sub_le_sub_left time.2 T
      have se := Mild.Solenoidal.sub (ctx.solenoidal_u τ time) (ctx.solenoidal_v τ time)
      have fe := (ctx.finite_u τ time).sub (ctx.finite_v τ time)
      obtain ⟨fs, bs⟩ := control (T - τ) lag vs e svs se
        (ctx.supported_error τ time) (ctx.meanZero_error τ time) fe
        (fun m hm => by simpa only [vs, selected, Set.indicator_of_mem hm] using amplitude τ time m hm)
        (selected_onCarrier J _)
      obtain ⟨fr, br⟩ := HeatRow.nonlinear_rowMass (a := a) radius
        (Mild.Solenoidal.sub (ctx.solenoidal_v τ time) svs) se
        ((ctx.finite_v τ time).sub fvs) fe mvr (velocity τ time) (derivative τ time) (ctx.error_bound τ time)
        lower₀ lower₁ (mult₀.of_le_lag viscosity lag) (mult₁.of_le_lag viscosity lag)
      have smixed (l : Mode) :
          ‖(-S nu (T - τ) L (B L vs e + B L e vs)) l‖ =
          ‖S nu (T - τ) L (B L vs e + B L e vs) l‖ := by
        simp only [Pi.neg_apply, norm_neg]
      have fs' : Summable (fun l => HeatRow.rowWeight Λ L a l *
          ‖(-S nu (T - τ) L (B L vs e + B L e vs)) l‖) := by simpa only [smixed] using fs
      obtain ⟨f, b⟩ := HeatRow.rowMass_add fr fs'
      have same : S nu (T - τ) L (HeatReference.nonlinear L u v τ) =
          S nu (T - τ) L (-(B L e e + B L e vr + B L vr e)) +
            (-S nu (T - τ) L (B L vs e + B L e vs)) := by
        change S nu (T - τ) L (-(B L e e + B L e (v τ) + B L (v τ) e)) = _
        rw [nonlinear_split radius (ctx.solenoidal_u τ time) (ctx.solenoidal_v τ time) svs
          (ctx.finite_u τ time) (ctx.finite_v τ time) fvs]
        funext l
        simp only [S, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_neg, sub_eq_add_neg,
          smul_add, e, vr]
      rw [← same] at f b
      rw [HeatRow.rowMass, HeatRow.rowMass, HeatRow.rowMass] at b
      simp only [smixed] at b
      exact ⟨f, b.trans ((add_le_add br (bs.trans (mul_le_mul_of_nonneg_left (ctx.error_bound τ time) nonneg))).trans_eq
        (by dsimp only [M]; ring))⟩)
  have bounded : HeatRow.rowMass Λ L a (heatIntegral nu L T s t (HeatReference.nonlinear L u v)) ≤
      substepCost s t R Vrest Drest K₀ K₁ C := by
    simpa only [HeatRow.rowMass, intervalIntegral.integral_const, smul_eq_mul, M, substepCost] using total
  exact ⟨finite, bounded.trans cost⟩

/-- The separated coefficient supplies the selected contribution at every
lag on the closed substep. -/
private theorem selected_control_of_separate {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag₀ C : ℝ} {J : Finset Mode} {amp : Mode → ℝ} (viscosity : 0 ≤ nu)
    (amp_nonneg : ∀ m ∈ J, 0 ≤ amp m) (nonneg : 0 ≤ C)
    (coefficient : ∀ j ∈ Λ, j ≠ 0 → shiftMixedCoeff Λ L a ρ nu lag₀ amp J j ≤ C) :
    SelectedControl Λ L a ρ nu lag₀ C J amp := by
  intro lag longer v e sv _ supported meanZero finite amplitude support
  exact selected_mixed_rowMass sv supported meanZero finite amplitude support nonneg
    (fun j hj hz => (HeatMixedBounds.inputCoeff_anti amp_nonneg viscosity longer).trans (coefficient j hj hz))

/-- A selected amplitude and full-input coefficient bound, frozen at the
shortest lag, supply an ordinary nonlinear observation substep. -/
theorem nonlinear_control {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff} {v : ℝ → Coeff}
    {ρ nu s t T R Vrest Drest K₀ K₁ C G : ℝ} (radius : 0 ≤ ρ) (viscosity : 0 ≤ nu)
    (J : Finset Mode) (amp : Mode → ℝ) (amp_nonneg : ∀ m ∈ J, 0 ≤ amp m)
    (amplitude : ∀ τ ∈ Icc s t, ∀ m ∈ J, ‖v τ m‖ ≤ amp m)
    (velocity : ∀ τ ∈ Icc s t, normRho ρ L (v τ - selected J (v τ)) ≤ Vrest)
    (derivative : ∀ τ ∈ Icc s t, H ρ L (v τ - selected J (v τ)) ≤ Drest)
    (lower₀ : 0 ≤ K₀) (lower₁ : 0 ≤ K₁)
    (mult₀ : HeatRow.MultiplierBound Λ L a ρ nu (T - t) 0 K₀)
    (mult₁ : HeatRow.MultiplierBound Λ L a ρ nu (T - t) 1 K₁)
    (nonneg : 0 ≤ C) (coefficient : ∀ j ∈ Λ, j ≠ 0 → shiftMixedCoeff Λ L a ρ nu (T - t) amp J j ≤ C)
    (cost : substepCost s t R Vrest Drest K₀ K₁ C ≤ G) :
    NonlinearControl Λ L a ρ nu s t T R G v :=
  nonlinear_control_of_selected radius viscosity J amp amplitude velocity derivative lower₀ lower₁ mult₀ mult₁
    nonneg (selected_control_of_separate viscosity amp_nonneg nonneg coefficient) cost

/-- Direct finite Hermite sums supply the selected per-mode caps and the
weighted moments of the unselected modes. -/
theorem cell_split_bounds {K : IntMatrix} {N M : ℕ} (phi : Fin 3 → ℚ) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (c : Fin M) (ρ : ℝ) (L : Lengths)
    (J : Finset Mode) {t : ℝ}
    (time : t ∈ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M)) :
    let v := reference K phi T r t
    let rest := carrier K N \ J
    let coeff := cellCoefficients K phi (cellWidth T M) r c
    (∀ l, ‖v l‖ ≤ cellAmplitude K phi T r c l) ∧
    normRho ρ L (v - selected J v) ≤ Residual.majorant rest ρ L 0 coeff ∧
    H ρ L (v - selected J v) ≤ Residual.majorant rest ρ L 1 coeff := by
  intro v rest coeff
  have endpoint : ((c.val + 1 : ℕ) : ℝ) * cellWidth T M = (c : ℕ) * cellWidth T M + cellWidth T M := by
    push_cast
    ring
  have inside := Residual.cellCoordinate_inside (cellWidth_pos horizon cells)
    ⟨time.1, by simpa only [endpoint] using time.2⟩
  have per_mode (l : Mode) : ‖v l‖ ≤ cellAmplitude K phi T r c l := by
    rw [show v = _ from (reference_cubic_on_cell K phi horizon cells r c time).1]
    exact Residual.polynomial_norm_le coeff inside l
  have rest_support : FinitePath.OnCarrier rest (v - selected J v) := by
    intro l hl
    classical
    by_cases mem : l ∈ J
    · simp [selected, mem]
    · have out : l ∉ carrier K N := fun hv => hl (Finset.mem_sdiff.mpr ⟨hv, mem⟩)
      have vanish : v l = 0 := packet_onCarrier K N _ l out
      simp [selected, mem, vanish]
  refine ⟨per_mode, ?_, ?_⟩
  · rw [FinitePath.normRho_eq_sum rest_support]
    simp only [Residual.majorant, pow_zero, mul_one]
    apply Finset.sum_le_sum
    intro l hl
    have not_selected := (Finset.mem_sdiff.mp hl).2
    simp only [Pi.sub_apply, selected, Set.indicator_of_notMem not_selected, sub_zero]
    exact mul_le_mul_of_nonneg_left (per_mode l) (weight_pos ρ L l).le
  · rw [FinitePath.H_eq_sum rest_support]
    simp only [Residual.majorant, pow_one]
    apply Finset.sum_le_sum
    intro l hl
    have not_selected := (Finset.mem_sdiff.mp hl).2
    simp only [Pi.sub_apply, selected, Set.indicator_of_notMem not_selected, sub_zero]
    exact mul_le_mul_of_nonneg_left (per_mode l) (by positivity [weight_pos ρ L l])

/-- Use a supplied selected bound on this original Hermite cell. Both
unselected moments come directly from the cubic coefficients. -/
theorem cell_nonlinear_control_of_selected {K : IntMatrix} {N M : ℕ} (phi : Fin 3 → ℚ) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (c : Fin M)
    {L : Lengths} {a : Coeff} {ρ nu s t R K₀ K₁ C G : ℝ}
    (radius : 0 ≤ ρ) (viscosity : 0 ≤ nu) (J : Finset Mode) (amp : Mode → ℝ)
    (placement : Icc s t ⊆ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M))
    (amplitude : ∀ m ∈ J, cellAmplitude K phi T r c m ≤ amp m)
    (nonneg₀ : 0 ≤ K₀) (nonneg₁ : 0 ≤ K₁)
    (mult₀ : HeatRow.MultiplierBound (Lattice.latticeOf K) L a ρ nu ((T : ℝ) - t) 0 K₀)
    (mult₁ : HeatRow.MultiplierBound (Lattice.latticeOf K) L a ρ nu ((T : ℝ) - t) 1 K₁)
    (nonneg : 0 ≤ C) (control : SelectedControl (Lattice.latticeOf K) L a ρ nu ((T : ℝ) - t) C J amp)
    (cost : let coeff := cellCoefficients K phi (cellWidth T M) r c
      substepCost s t R (Residual.majorant (carrier K N \ J) ρ L 0 coeff)
        (Residual.majorant (carrier K N \ J) ρ L 1 coeff) K₀ K₁ C ≤ G) :
    NonlinearControl (Lattice.latticeOf K) L a ρ nu s t (T : ℝ) R G (reference K phi T r) := by
  have local_bounds (τ : ℝ) (time : τ ∈ Icc s t) :=
    cell_split_bounds (K := K) phi horizon cells r c ρ L J (placement time)
  exact nonlinear_control_of_selected radius viscosity J amp
    (fun τ time m hm => ((local_bounds τ time).1 m).trans (amplitude m hm))
    (fun τ time => (local_bounds τ time).2.1) (fun τ time => (local_bounds τ time).2.2)
    nonneg₀ nonneg₁ mult₀ mult₁ nonneg control cost

/-- Use finite and complete exterior mixed bounds on this original Hermite
cell. The unselected moments are bounded by their own finite cell sums. -/
theorem cell_nonlinear_control {K : IntMatrix} {N M : ℕ} (phi : Fin 3 → ℚ) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (c : Fin M)
    {L : Lengths} {a : Coeff} {ρ nu s t R K₀ K₁ cutoff A G : ℝ}
    (radius : 0 ≤ ρ) (viscosity : 0 ≤ nu) (J inputs : Finset Mode) (amp rest₀ rest₁ : Mode → ℝ)
    (selected_modes : J ⊆ carrier K N)
    (placement : Icc s t ⊆ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M))
    (amplitude : ∀ m ∈ J, cellAmplitude K phi T r c m ≤ amp m)
    (nonneg₀ : 0 ≤ K₀) (nonneg₁ : 0 ≤ K₁)
    (mult₀ : HeatRow.MultiplierBound (Lattice.latticeOf K) L a ρ nu ((T : ℝ) - t) 0 K₀)
    (mult₁ : HeatRow.MultiplierBound (Lattice.latticeOf K) L a ρ nu ((T : ℝ) - t) 1 K₁)
    (rest₀_nonneg : ∀ m ∈ J, 0 ≤ rest₀ m) (rest₁_nonneg : ∀ m ∈ J, 0 ≤ rest₁ m)
    (covers : ∀ j ∈ Lattice.latticeOf K, j ≠ 0 → ‖kappa L j‖ < cutoff → j ∈ inputs)
    (finite : ∀ j ∈ inputs, shiftMixedCoeff (Lattice.latticeOf K) L a ρ nu ((T : ℝ) - t) amp J j ≤ A)
    (check₀ : ∀ m ∈ J, HeatMixedBounds.RestrictedMultiplierBound (Lattice.latticeOf K) L a ρ nu
      ((T : ℝ) - t) (HeatMixedBounds.shiftedCut L cutoff m) 0 (rest₀ m))
    (check₁ : ∀ m ∈ J, HeatMixedBounds.RestrictedMultiplierBound (Lattice.latticeOf K) L a ρ nu
      ((T : ℝ) - t) (HeatMixedBounds.shiftedCut L cutoff m) 1 (rest₁ m))
    (cost : let coeff := cellCoefficients K phi (cellWidth T M) r c
      substepCost s t R (Residual.majorant (carrier K N \ J) ρ L 0 coeff)
        (Residual.majorant (carrier K N \ J) ρ L 1 coeff) K₀ K₁
        (max A (HeatMixedBounds.exteriorBound L ρ amp rest₀ rest₁ J)) ≤ G) :
    NonlinearControl (Lattice.latticeOf K) L a ρ nu s t (T : ℝ) R G (reference K phi T r) := by
  have amp₀ (m : Mode) (hm : m ∈ J) : 0 ≤ amp m :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (amplitude m hm)
  obtain ⟨positive, bound⟩ := HeatMixedBounds.bound_of_input_table inputs radius
    (fun _ hm => carrier_lattice K N (selected_modes hm)) amp₀ rest₀_nonneg rest₁_nonneg
    covers finite check₀ check₁
  exact cell_nonlinear_control_of_selected phi horizon cells r c radius viscosity J amp placement amplitude
    nonneg₀ nonneg₁ mult₀ mult₁ positive (selected_control_of_separate viscosity amp₀ positive bound) cost

/-- The mixed input table supplies the observation on the same supported
real-factor solution, with unchanged Hermite defect and terminal pressure. -/
theorem exists_through_original_rows {K : IntMatrix} {N M m : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (initial : InitialNodes A r)
    (nu ρ δ B G K0 Jd : ℝ) (viscous : 0 < nu) (radius : 0 < ρ) (length : 0 < δ)
    (chain : Continuation.ChainC nu m)
    (start : chain.time 0 = 0) (finish : chain.time m = (T : ℝ)) (cell : ℕ → Fin M)
    (lower : ∀ i < m, (cell i : ℕ) * cellWidth T M ≤ chain.time i)
    (upper : ∀ i < m, chain.time i + (chain.step i).h ≤ ((cell i).val + 1 : ℕ) * cellWidth T M)
    (P : Patch) (J inputs : Finset Mode) {cutoff : ℝ} {f : Scalar}
    {K₀ K₁ finiteHi NL DF : ℕ → ℝ} {lo : Mode → ℝ}
    {amp : Fin M → Mode → ℝ} {ext₀ ext₁ : ℕ → Mode → ℝ}
    {W amplitude decay : Fin M → Mode → ℝ} :
    let L := rationalLengths lengths positive
    let U := initialField K phi A
    let g := Residual.forcing nu L U
    let v := reference K phi T r
    let Λ := Lattice.latticeOf K
    let a := row nu L P (v (T : ℝ)) P.axis
    let catalogue := carrier K (2 * N)
    (∀ i < m, ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → Kernel.kernelReal ρ L p q ≤ chain.C i) →
    (∑ l ∈ carrier K N, weight ρ L l * ‖U l‖) ≤ K0 →
    (∑ l ∈ carrier K N, weight ρ L l * ‖Residual.diagonal nu L U l‖) ≤ G →
    (∀ i < m, Residual.majorant (carrier K N) ρ L 0
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).V) →
    (∀ i < m, Residual.majorant (carrier K N) ρ L 1
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).D) →
    (∀ i < m, Residual.majorant (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N)) ρ L 0
      (Residual.residualCoefficients nu L (cellWidth T M) U
        (cellCoefficients K phi (cellWidth T M) r (cell i))) ≤ (chain.step i).ε) →
    (∀ i < m, (chain.step i).V + (chain.step i).b ≤ K0) →
    Mild.J nu δ ≤ Jd → K0 + δ * G + Jd * B ^ 2 ≤ B → 2 * B * Jd < 1 →
    InS 0 L f →
    J ⊆ carrier K N →
    (∀ c : Fin M, ∀ j ∈ J, cellAmplitude K phi T r c j ≤ amp c j) →
    (∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ < cutoff → j ∈ inputs) →
    (∀ i < m, 0 ≤ K₀ i ∧ HeatRow.MultiplierBound Λ L a ρ nu ((T : ℝ) - chain.time (i + 1)) 0 (K₀ i)) →
    (∀ i < m, 0 ≤ K₁ i ∧ HeatRow.MultiplierBound Λ L a ρ nu ((T : ℝ) - chain.time (i + 1)) 1 (K₁ i)) →
    (∀ i < m, ∀ j ∈ inputs, shiftMixedCoeff Λ L a ρ nu ((T : ℝ) - chain.time (i + 1))
      (amp (cell i)) J j ≤ finiteHi i) →
    (∀ i < m, ∀ j ∈ J, 0 ≤ ext₀ i j ∧ HeatMixedBounds.RestrictedMultiplierBound Λ L a ρ nu
      ((T : ℝ) - chain.time (i + 1)) (HeatMixedBounds.shiftedCut L cutoff j) 0 (ext₀ i j)) →
    (∀ i < m, ∀ j ∈ J, 0 ≤ ext₁ i j ∧ HeatMixedBounds.RestrictedMultiplierBound Λ L a ρ nu
      ((T : ℝ) - chain.time (i + 1)) (HeatMixedBounds.shiftedCut L cutoff j) 1 (ext₁ i j)) →
    (∀ i < m, let coeff := cellCoefficients K phi (cellWidth T M) r (cell i)
      substepCost (chain.time i) (chain.time (i + 1)) (min (chain.step i).b (chain.step (i + 1)).r)
        (Residual.majorant (carrier K N \ J) ρ L 0 coeff)
        (Residual.majorant (carrier K N \ J) ρ L 1 coeff) (K₀ i) (K₁ i)
        (max (finiteHi i) (HeatMixedBounds.exteriorBound L ρ (amp (cell i)) (ext₀ i) (ext₁ i) J)) ≤ NL i) →
    (∀ l ∈ catalogue, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) →
    (∀ c : Fin M, ∀ l ∈ catalogue, ‖leray L l (a l)‖ ≤ W c l) →
    (∀ c : Fin M, ∀ l ∈ catalogue, HeatReference.defectCoefficientMass K phi A nu L T r c l ≤ amplitude c l) →
    (∀ c : Fin M, ∀ l ∈ catalogue,
      Real.exp (-(nu * lo l ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ decay c l) →
    (∀ c : Fin M, HeatRowReference.cellCost K N nu (cellWidth T M) lo (W c) (amplitude c) (decay c) ≤ DF c.val) →
    ∃ u, Gluing.Solves nu ρ L B U g (T : ℝ) u ∧
      (∀ t ∈ Icc 0 (T : ℝ), Lattice.Supported Λ (u t)) ∧
      normRho ρ L (u (T : ℝ) - v (T : ℝ)) ≤ (chain.step m).r ∧
      ‖(traction nu L P (u (T : ℝ)) (pressure L (u (T : ℝ)) (u (T : ℝ)) + f) -
        traction nu L P (v (T : ℝ)) (pressure L (v (T : ℝ)) (v (T : ℝ)) + f)) P.axis‖ ≤
        ((∑ i ∈ Finset.range m, NL i) + ∑ j ∈ Finset.range M, DF j) +
          P.area * (1 / 2 * (chain.step m).r ^ 2) ∧
      ∀ w, Mild.PathIn ρ L (T : ℝ) w →
        (∀ t ∈ Icc 0 (T : ℝ), Solenoidal L (w t)) →
        (∀ t ∈ Icc 0 (T : ℝ), w t = Local.mild nu L U g w t) →
        ∀ t ∈ Icc 0 (T : ℝ), w t = u t := by
  intro L U g v Λ a catalogue kernel_bound initial_bound source velocity damping residual ceiling kernel selfMap contraction
    forcing_pressure selected_modes amplitudes covers mult₀ mult₁ finite restricted₀ restricted₁ cost
    qlower row_bound amplitude_le decay_le defect_cost
  refine HeatRowReal.exists_through_original_rows_of_nonlinear_control order determinant phi A lengths positive
    horizon cells r nodal initial nu ρ δ B G K0 Jd viscous radius length chain start finish cell lower upper P
    kernel_bound initial_bound source velocity damping residual ceiling kernel selfMap contraction forcing_pressure
    ?_ qlower row_bound amplitude_le decay_le defect_cost
  intro i hi
  have placement : Icc (chain.time i) (chain.time (i + 1)) ⊆
      Icc ((cell i : ℕ) * cellWidth T M) (((cell i).val + 1 : ℕ) * cellWidth T M) :=
    Icc_subset_Icc (lower i hi) ((chain.consecutive i hi).trans_le (upper i hi))
  exact cell_nonlinear_control phi horizon cells r (cell i) radius.le viscous.le J inputs
    (amp (cell i)) (ext₀ i) (ext₁ i) selected_modes placement (amplitudes (cell i))
    (mult₀ i hi).1 (mult₁ i hi).1 (mult₀ i hi).2 (mult₁ i hi).2
    (fun j hj => (restricted₀ i hi j hj).1) (fun j hj => (restricted₁ i hi j hj).1) covers (finite i hi)
    (fun j hj => (restricted₀ i hi j hj).2) (fun j hj => (restricted₁ i hi j hj).2) (cost i hi)

end Navier.Stokes3Analytic.Observation.HeatMixedTerminal

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedTerminal.nonlinear_control_of_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedTerminal.nonlinear_control_of_selected

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedTerminal.nonlinear_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedTerminal.nonlinear_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedTerminal.cell_split_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedTerminal.cell_split_bounds

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedTerminal.cell_nonlinear_control_of_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedTerminal.cell_nonlinear_control_of_selected

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedTerminal.cell_nonlinear_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedTerminal.cell_nonlinear_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedTerminal.exists_through_original_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedTerminal.exists_through_original_rows
