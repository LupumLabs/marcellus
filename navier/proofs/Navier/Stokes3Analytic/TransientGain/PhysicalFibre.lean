import Navier.Stokes3Analytic.Lattice
import Navier.Stokes3Analytic.TransientGain.FourierWitness

/-! The positive Bloch fibre and its shifted second-order domain in the
Cartesian Fourier representation of physical `L²`. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

open Set

noncomputable section

abbrev VelocityRow := EuclideanSpace ℂ (Fin 3)

/-- The output normal for the shifted differential operators in the positive fibre. -/
def shiftedNormalC (l : Mode) : VelocityRow := complexRow (shiftedFrequency l)

/-- Cartesian product with the shifted frequency, with no conjugation of the velocity. -/
def shiftedDot (l : Mode) (x : VelocityRow) : ℂ :=
  inner ℂ (shiftedNormalC l) x

theorem shiftedDot_apply (l : Mode) (x : VelocityRow) :
    shiftedDot l x = ∑ j, (shiftedFrequency l j : ℂ) * x j := by
  simp [shiftedDot, shiftedNormalC, complexRow, PiLp.inner_apply, mul_comm]

theorem shiftedDot_complexRow (l : Mode) (x : RealRow) :
    shiftedDot l (complexRow x) = ((rowDot (shiftedFrequency l) x : ℝ) : ℂ) := by
  simp only [shiftedDot_apply, rowDot, complexRow, Complex.ofReal_sum,
    Complex.ofReal_mul]

theorem shiftedDot_add (l : Mode) (x y : VelocityRow) :
    shiftedDot l (x + y) = shiftedDot l x + shiftedDot l y := inner_add_right ..

theorem shiftedDot_smul (l : Mode) (c : ℂ) (x : VelocityRow) :
    shiftedDot l (c • x) = c * shiftedDot l x := inner_smul_right ..

/-- The squared frequency in the positive sector. -/
def shiftedNormSq (l : Mode) : ℝ := rowDot (shiftedFrequency l) (shiftedFrequency l)

theorem shiftedNormSq_eq_norm (l : Mode) : shiftedNormSq l = ‖shiftedNormalC l‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact (complexRow_inner_re _ _).symm

/-- The first normal coordinate is never zero, including at the periodic-factor mean. -/
theorem shiftedNormalC_ne_zero (l : Mode) : shiftedNormalC l ≠ 0 := by
  intro h
  have hc := congrArg (fun v : VelocityRow => v 0) h
  change ((Real.pi / 960 * (shiftedNormal l 0 : ℝ) : ℝ) : ℂ) = 0 at hc
  have hp : Real.pi / 960 ≠ 0 := ne_of_gt (by positivity)
  have hz : shiftedNormal l 0 = 0 := by
    exact_mod_cast (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hc)).resolve_left hp
  simp [shiftedNormal] at hz
  omega

/-- Leray projection onto the complex plane orthogonal to the actual shifted wave vector. -/
def positiveProject (l : Mode) : VelocityRow →L[ℂ] VelocityRow :=
  (ℂ ∙ shiftedNormalC l)ᗮ.starProjection

theorem positiveProject_apply (l : Mode) (v : VelocityRow) :
    positiveProject l v = v - (shiftedDot l v / (shiftedNormSq l : ℂ)) • shiftedNormalC l := by
  rw [positiveProject, Submodule.starProjection_orthogonal]
  change v - (ℂ ∙ shiftedNormalC l).starProjection v = _
  rw [Submodule.starProjection_singleton, shiftedNormSq_eq_norm]
  rfl

theorem positiveProject_norm_le (l : Mode) (v : VelocityRow) :
    ‖positiveProject l v‖ ≤ ‖v‖ := Submodule.norm_starProjection_apply_le _ _

theorem shiftedDot_positiveProject (l : Mode) (v : VelocityRow) :
    shiftedDot l (positiveProject l v) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.starProjection_apply_mem _ v)

theorem positiveProject_eq_self (l : Mode) {v : VelocityRow} (h : shiftedDot l v = 0) :
    positiveProject l v = v := by
  simp [positiveProject_apply, h]

theorem positiveProject_complexRow (l : Mode) (v : RealRow) :
    positiveProject l (complexRow v) = complexRow (shiftedProject l v) := by
  rw [positiveProject_apply, shiftedDot_complexRow]
  ext j
  simp only [shiftedNormalC, shiftedNormSq, shiftedProject, complexRow, PiLp.toLp_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, mul_comm]

/-- The geometric `L²` fibre, with the scalar product of the full Cartesian rows. -/
def positiveFibre : Submodule ℂ FourierL2 where
  carrier := {p | InPositiveFibre p}
  zero_mem' := by simp [InPositiveFibre]
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    constructor
    · intro l hl
      change p l + q l = 0
      rw [hp l hl, hq l hl, add_zero]
    · intro l
      rw [← shiftedDot_apply]
      change shiftedDot l (p l + q l) = 0
      rw [shiftedDot_add, shiftedDot_apply, shiftedDot_apply, hp' l, hq' l, add_zero]
  smul_mem' := by
    rintro c p ⟨hp, hp'⟩
    constructor
    · intro l hl
      change c • p l = 0
      rw [hp l hl, smul_zero]
    · intro l
      rw [← shiftedDot_apply]
      change shiftedDot l (c • p l) = 0
      rw [shiftedDot_smul, shiftedDot_apply, hp' l, mul_zero]

abbrev PositiveFibre := ↥positiveFibre

theorem positiveFibre_closed : IsClosed (positiveFibre : Set FourierL2) := by
  have heval (l : Mode) : Continuous fun p : FourierL2 => p l :=
    (lp.evalCLM ℂ (fun _ : Mode => VelocityRow) 2 l).continuous
  change IsClosed {p | InPositiveFibre p}
  simp only [InPositiveFibre, setOf_and, setOf_forall]
  refine (isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_eq (heval l) continuous_const).inter ?_
  refine isClosed_iInter fun l => isClosed_eq ?_ continuous_const
  exact continuous_finsetSum _ fun j _ => continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp (heval l))

instance : CompleteSpace PositiveFibre := positiveFibre_closed.completeSpace_coe

/-- Isometric inclusion of the concrete fibre into full Cartesian Fourier space. -/
def positiveFourier : PositiveFibre →ₗᵢ[ℂ] FourierL2 where
  toLinearMap := positiveFibre.subtype
  norm_map' _ := rfl

/-- The Laplace symbol on the positive Bloch fibre, before viscosity. -/
def shiftedLaplacian : FourierL2 →ₗ[ℂ] Coeff where
  toFun p l := (-(shiftedNormSq l : ℂ)) • p l
  map_add' p q := by
    funext l
    exact smul_add _ (p l) (q l)
  map_smul' c p := by
    funext l
    exact smul_comm _ c (p l)

theorem shiftedLaplacian_apply (p : FourierL2) (l : Mode) :
    shiftedLaplacian p l = (-(shiftedNormSq l : ℂ)) • p l := rfl

/-- The shifted-solenoidal `H²` domain of the physical generator. -/
def positiveStrongDomain : Submodule ℂ PositiveFibre :=
  (lpSubmodule ℂ (fun _ : Mode => VelocityRow) 2).comap (shiftedLaplacian.comp positiveFibre.subtype)

theorem finite_mem_positiveStrongDomain (p : PositiveFibre) {s : Finset Mode}
    (h : ∀ l ∉ s, (p : FourierL2) l = 0) : p ∈ positiveStrongDomain := by
  change Memℓp (shiftedLaplacian (p : FourierL2)) 2
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := s)
  intro l hl
  simp [shiftedLaplacian, h l hl]

/-- The seven-row perturbation in the concrete physical Hilbert space. -/
def physicalWitness : PositiveFibre := ⟨witnessFourier, witnessFourier_fibre⟩

theorem physicalWitness_coefficients : positiveFourier physicalWitness = witnessFourier := rfl

/-- The witness is an element of the full shifted `H²` domain. -/
def physicalStrongWitness : positiveStrongDomain :=
  ⟨physicalWitness, finite_mem_positiveStrongDomain physicalWitness (s := witnessSupport) fun l hl => by
    have hrow : rowReal (witness l) = 0 := by
      rw [witness_eq_zero hl]
      funext j
      simp [rowReal]
    simp [physicalWitness, witnessFourier_apply, hrow, complexRow_zero]⟩

theorem physicalWitness_nonzero : physicalWitness ≠ 0 := by
  intro h
  have hh : ‖physicalWitness‖ ^ 2 = witnessNormSq := witnessFourier_norm_sq
  rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
  exact witnessNormSq_pos.ne' hh.symm

end

end Navier.Stokes3Analytic.TransientGain
