import Mhd.NativeCt.CompatibleInductionBand

/-! Pressure recovery and the two transverse coordinates of one native Fourier mode. -/

namespace Mhd.NativeCtModePressure

open Mhd.CompatibleInductionBand (pressureProject pressureProject_transverse)
open scoped BigOperators

abbrev Amplitude := Fin 3 → ℂ

/-- The pressure amplitude that removes the longitudinal acceleration.
The native adjoint pressure load contributes `-i d p / ρ` after the mass inverse. -/
noncomputable def recoverPressure (density : ℝ) (d y : Amplitude)
    (_normal : dotProduct d d ≠ 0) : ℂ :=
  -Complex.I * (density : ℂ) * (dotProduct d y / dotProduct d d)

noncomputable def pressureAccelerated (density : ℝ) (d y : Amplitude) (p : ℂ) : Amplitude :=
  y + (-Complex.I * p / (density : ℂ)) • d

theorem recovered_pressure_projects (density : ℝ) (hρ : density ≠ 0) (d y : Amplitude)
    (hD : dotProduct d d ≠ 0) :
    pressureAccelerated density d y (recoverPressure density d y hD) = pressureProject d hD y := by
  have hρ' : (density : ℂ) ≠ 0 := by exact_mod_cast hρ
  have coeff : -Complex.I * recoverPressure density d y hD / (density : ℂ) =
      -(dotProduct d y / dotProduct d d) := by
    unfold recoverPressure
    calc
      _ = (Complex.I * Complex.I) * ((density : ℂ) / (density : ℂ)) *
          (dotProduct d y / dotProduct d d) := by ring
      _ = _ := by rw [Complex.I_mul_I, div_self hρ', mul_one, neg_one_mul]
  rw [pressureAccelerated, coeff, pressureProject, neg_smul, sub_eq_add_neg]

/-- Recovery is unique among pressure amplitudes at a nondegenerate mode. -/
theorem pressure_unique (density : ℝ) (hρ : density ≠ 0) (d y : Amplitude)
    (hD : dotProduct d d ≠ 0) (p : ℂ) :
    dotProduct d (pressureAccelerated density d y p) = 0 ↔ p = recoverPressure density d y hD := by
  have hp : dotProduct d (pressureAccelerated density d y (recoverPressure density d y hD)) = 0 := by
    rw [recovered_pressure_projects density hρ]
    exact pressureProject_transverse d y hD
  constructor
  · intro zero
    have equal := zero.trans hp.symm
    simp only [pressureAccelerated, dotProduct_add, dotProduct_smul, smul_eq_mul] at equal
    have factor := mul_right_cancel₀ hD (add_left_cancel equal)
    have hρ' : (density : ℂ) ≠ 0 := by exact_mod_cast hρ
    have numerator := congrArg (fun a : ℂ ↦ a * (density : ℂ)) factor
    simp only [div_mul_cancel₀ _ hρ'] at numerator
    exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) numerator
  · rintro rfl
    exact hp

theorem exists_pivot (d : Amplitude) (hD : dotProduct d d ≠ 0) :
    ∃ axis, d axis ≠ 0 := by
  by_contra! zero
  exact hD (by simp [dotProduct, zero])

/-- A nonzero component of `d` determines the remaining coordinate from the
other two. The same frame can be used for velocity and normalized magnetic field. -/
noncomputable def transverseExpansion (d : Amplitude) (axis : Fin 3) (a : Fin 2 → ℂ) :
    Amplitude :=
  axis.insertNth (-(∑ j, d (axis.succAbove j) * a j) / d axis) a

theorem transverseExpansion_transverse (d : Amplitude) (axis : Fin 3)
    (pivot : d axis ≠ 0) (a : Fin 2 → ℂ) :
    dotProduct d (transverseExpansion d axis a) = 0 := by
  rw [dotProduct, Fin.sum_univ_succAbove _ axis]
  simp only [transverseExpansion, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  field_simp [pivot]
  ring

/-- Both transverse coordinates are free and together determine the complete amplitude. -/
noncomputable def transverseCoordinates (d : Amplitude) (axis : Fin 3)
    (pivot : d axis ≠ 0) : (Fin 2 → ℂ) ≃ {u : Amplitude // dotProduct d u = 0} where
  toFun a := ⟨transverseExpansion d axis a, transverseExpansion_transverse d axis pivot a⟩
  invFun u j := u.val (axis.succAbove j)
  left_inv a := by
    funext j
    change transverseExpansion d axis a (axis.succAbove j) = a j
    exact axis.insertNth_apply_succAbove ..
  right_inv u := by
    apply Subtype.ext
    apply funext
    change ∀ i, transverseExpansion d axis (fun j ↦ u.val (axis.succAbove j)) i = u.val i
    rw [Fin.forall_iff_succAbove (P := fun i ↦
      transverseExpansion d axis (fun j ↦ u.val (axis.succAbove j)) i = u.val i) axis]
    constructor
    · rw [transverseExpansion, Fin.insertNth_apply_same, div_eq_iff pivot]
      have balance := u.property
      rw [dotProduct, Fin.sum_univ_succAbove _ axis] at balance
      rw [mul_comm (u.val axis)]
      exact (eq_neg_of_add_eq_zero_left balance).symm
    · intro j
      exact axis.insertNth_apply_succAbove ..

end Mhd.NativeCtModePressure
