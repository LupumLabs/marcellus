import Navier.Stokes3Analytic.TransientGain.Evolution
import Navier.Stokes3Analytic.TransientGain.SparseForm
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The seven-row witness and its strong realization in the positive Bloch fibre. -/

namespace Navier.Stokes3Analytic.TransientGain

noncomputable section

abbrev FourierL2 := lp (fun _ : Mode => EuclideanSpace ℂ (Fin 3)) 2

def complexRow (x : RealRow) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j => (x j : ℂ)

theorem complexRow_zero : complexRow 0 = 0 := by
  ext j
  simp [complexRow]

theorem complexRow_inner_re (x y : RealRow) :
    (inner ℂ (complexRow x) (complexRow y)).re = rowDot x y := by
  simp [complexRow, rowDot, PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum, mul_comm]

/-- The primitive reciprocal lattice condition and the shifted divergence constraint. -/
def InPositiveFibre (p : FourierL2) : Prop :=
  (∀ l : Mode, (-l 0 + 5 * l 1 + 3 * l 2) % 7 ≠ 0 → p l = 0) ∧
  (∀ l : Mode, ∑ j, (shiftedFrequency l j : ℂ) * p l j = 0)

private theorem witness_row_zero {l : Mode} (hl : l ∉ witnessSupport) :
    complexRow (rowReal (witness l)) = 0 := by
  rw [witness_eq_zero hl]
  have hz : rowReal 0 = 0 := by funext j; simp [rowReal]
  rw [hz, complexRow_zero]

/-- The witness as an element of the full coefficient Hilbert space. -/
def witnessFourier : FourierL2 :=
  ⟨fun l => complexRow (rowReal (witness l)),
    memℓp_gen (summable_of_ne_finset_zero (s := witnessSupport) fun _ hl => by
      rw [witness_row_zero hl, norm_zero]
      norm_num)⟩

theorem witnessFourier_apply (l : Mode) :
    witnessFourier l = complexRow (rowReal (witness l)) := rfl

theorem witnessFourier_fibre : InPositiveFibre witnessFourier := by
  refine ⟨?_, ?_⟩
  · intro l hl
    apply witness_row_zero
    intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hl (witnessModes_primitive i)
  · intro l
    have h := congrArg (fun r : ℝ => (r : ℂ)) (witness_shifted_solenoidal l)
    simpa only [rowDot, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero,
      witnessFourier_apply, complexRow, WithLp.ofLp_toLp] using h

/-- Parseval reduces the pairing to the seven tested rows. -/
theorem witnessFourier_inner (p : FourierL2) :
    (inner ℂ witnessFourier p).re =
      ∑ i : Fin 7, (inner ℂ (complexRow (rowReal (witnessRows i))) (p (witnessModes i))).re := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := witnessSupport)]
  · rw [Complex.re_sum, witnessSupport, Finset.sum_image witnessModes_injective.injOn]
    simp only [witnessFourier_apply, witness_at_mode]
  · intro l hl
    simp [witnessFourier_apply, witness_row_zero hl]

theorem witnessFourier_norm_sq : ‖witnessFourier‖ ^ 2 = witnessNormSq := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (inner ℂ witnessFourier witnessFourier).re = witnessNormSq
  rw [witnessFourier_inner]
  simp only [witnessFourier_apply, witness_at_mode, complexRow_inner_re, witnessNormSq]

/-- The squared physical shifted gradient of a coefficient field of finite gradient energy. -/
def shiftedGradientSq (p : FourierL2) : ℝ :=
  ∑' l, rowDot (shiftedFrequency l) (shiftedFrequency l) * ‖p l‖ ^ 2

theorem witnessFourier_gradient_sq : shiftedGradientSq witnessFourier = witnessGradientSq := by
  rw [shiftedGradientSq, tsum_eq_sum (s := witnessSupport)]
  · rw [witnessSupport, Finset.sum_image witnessModes_injective.injOn, witnessGradientSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [witnessFourier_apply, witness_at_mode]
    congr 1
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact complexRow_inner_re _ _
  · intro l hl
    simp [witnessFourier_apply, witness_row_zero hl]

/-- The output Leray projection on real Cartesian rows. -/
def shiftedProject (l : Mode) (x : RealRow) : RealRow := fun j =>
  let k := shiftedFrequency l
  x j - k j * (rowDot k x / rowDot k k)

theorem rowDot_shiftedProject (l : Mode) (x w : RealRow)
    (hw : rowDot (shiftedFrequency l) w = 0) :
    rowDot w (shiftedProject l x) = rowDot w x := by
  let k := shiftedFrequency l
  let c := rowDot k x / rowDot k k
  have hc : (∑ j, w j * (k j * c)) = rowDot k w * c := by
    rw [rowDot, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  change (∑ j, w j * (x j - k j * c)) = ∑ j, w j * x j
  have hkw : rowDot k w = 0 := hw
  simp only [mul_sub, Finset.sum_sub_distrib, hc, hkw, zero_mul, sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The realization assumptions are Parseval for physical coefficients, strong-domain
admission of finite shifted-solenoidal polynomials, and the projected Fourier action on
the chosen witness. The real base amplitudes denote coefficients `-i a_l`. -/
structure PositiveFibreRealization (flow : StrongEvolution E) (base : Mode → RealRow) where
  coefficients : E →ₗᵢ[ℂ] FourierL2
  inFibre : ∀ w : E, InPositiveFibre (coefficients w)
  finiteStrong : ∀ p : FourierL2, InPositiveFibre p →
    (∃ s : Finset Mode, ∀ l ∉ s, p l = 0) → ∃ w : flow.domain, coefficients w = p
  generator_on_witness : ∀ w : flow.domain, coefficients w = witnessFourier → ∀ l : Mode,
    coefficients (flow.generator w) l = complexRow (shiftedProject l (unprojectedAction base l))

theorem PositiveFibreRealization.witness_exists {flow : StrongEvolution E} {base : Mode → RealRow}
    (R : PositiveFibreRealization flow base) : ∃ w : flow.domain, R.coefficients w = witnessFourier :=
  R.finiteStrong witnessFourier witnessFourier_fibre ⟨witnessSupport, fun _ hl => witness_row_zero hl⟩

theorem PositiveFibreRealization.witness_norm_sq {flow : StrongEvolution E} {base : Mode → RealRow}
    (R : PositiveFibreRealization flow base) (w : flow.domain)
    (hw : R.coefficients w = witnessFourier) :
    ‖(w : E)‖ ^ 2 = witnessNormSq := by
  rw [← R.coefficients.norm_map (w : E), hw, witnessFourier_norm_sq]

theorem PositiveFibreRealization.witness_form {flow : StrongEvolution E} {base : Mode → RealRow}
    (R : PositiveFibreRealization flow base) (w : flow.domain)
    (hw : R.coefficients w = witnessFourier) :
    (inner ℂ (w : E) (flow.generator w)).re = sparseForm base := by
  rw [← R.coefficients.inner_map_map (w : E) (flow.generator w), hw, witnessFourier_inner, sparseForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.generator_on_witness w hw, complexRow_inner_re, rowDot_shiftedProject]
  simpa only [witness_at_mode] using witness_shifted_solenoidal (witnessModes i)

end

end Navier.Stokes3Analytic.TransientGain
