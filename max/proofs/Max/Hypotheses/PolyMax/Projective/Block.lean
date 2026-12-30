import Max.Hypotheses.PolyMax.Projective.Interaction
import Mathlib.Topology.Algebra.Module.Determinant

/-! # Positive determinant of the interaction blocks -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {b : ℕ} {r : Fin b → ℝ} {y : Fin b → ℂ} {t : ℝ}

def block (r : Fin b → ℝ) (y : Fin b → ℂ) : (Fin b → ℂ) →L[ℝ] (Fin b → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := interaction r y
      map_add' := by
        intro v w
        funext i
        rw [Pi.add_apply,interaction,interaction,interaction,← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply,map_add]
        split_ifs <;> ring
      map_smul' := by
        intro a v
        funext i
        change interaction r y (a • v) i = a • interaction r y v i
        rw [interaction,interaction,smul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
        split_ifs <;> ring }

def along (r : Fin b → ℝ) (y : Fin b → ℂ) (t : ℝ) :=
  ContinuousLinearMap.id ℝ (Fin b → ℂ) + t • block r y

theorem along_apply (r : Fin b → ℝ) (y v : Fin b → ℂ) (t : ℝ) (i : Fin b) :
    along r y t v i = v i + interaction (t • r) y v i := by
  change v i + t • interaction r y v i = _
  rw [interaction,smul_sum,interaction]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]
  ring

theorem along_bijective (pos : ∀ i, 0 ≤ r i) (ht : 0 ≤ t) :
    Function.Bijective (along r y t) := by
  have inj : Function.Injective (along r y t).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    refine trivial_kernel (r := t • r) (y := y)
      (fun i => mul_nonneg ht (pos i)) (fun i => ?_)
    rw [← along_apply]
    exact congrFun zero i
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem along_positive (pos : ∀ i, 0 ≤ r i) (y : Fin b → ℂ) :
    0 < (along r y 1).det := by
  let f (t : ℝ) := (along r y t).det
  have cont : Continuous f := ContinuousLinearMap.continuous_det.comp
    (show Continuous (along r y) by unfold along; fun_prop)
  have start : f 0 = 1 := by simp [f,along,ContinuousLinearMap.det]
  by_contra! neg
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn
    (show 0 ∈ Set.Icc (f 1) (f 0) from ⟨neg,by rw [start]; norm_num⟩)
  exact (LinearEquiv.ofBijective (along r y t).toLinearMap
    (along_bijective pos ht.1)).isUnit_det'.ne_zero zero

end
end Max.Hypotheses.PolyMax.Projective
