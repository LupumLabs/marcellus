import Max.Arithmetic.InterpolationBinomial

/-! # The common substitution for one additive coordinate

Over a characteristic-zero field each scaled row is a scalar series times
a fixed formal series evaluated at one common argument X S x. The series S
does not depend on the row or the column. Expanding that argument gives a
single coefficient column per degree. There is no division when the base
direction is zero.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneTaylor

open scoped PowerSeries
open PowerSeries Max.Arithmetic.InterpolationBinomial

set_option autoImplicit false
noncomputable section

variable {F : Type*} [Field F]

theorem truncation (f : F⟦X⟧) (N : ℕ) :
    (X : F⟦X⟧) ^ N ∣ f - ∑ n ∈ Finset.range N, C (coeff n f) * X ^ n := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, map_sum, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · rw [coeff_C_mul_X_pow, if_pos rfl, sub_self]
  intro i _ h
  rw [coeff_C_mul_X_pow, if_neg h.symm]

theorem scaled (f a S : F⟦X⟧) (x : F) (N : ℕ) :
    ∃ r : F⟦X⟧, a * f.subst (X * (S * C x)) =
      (∑ k : Fin N, X ^ k.val * C x ^ k.val * (a * S ^ k.val * C (coeff k.val f))) +
      X ^ N * r := by
  have h : HasSubst (X * (S * C x)) := HasSubst.of_constantCoeff_zero' (by simp)
  have e := map_dvd (substAlgHom h) (truncation f N)
  rw [map_pow, map_sub, map_sum, coe_substAlgHom, subst_X h] at e
  obtain ⟨z, hz⟩ := e
  refine ⟨a * (S * C x) ^ N * z, ?_⟩
  rw [sub_eq_iff_eq_add] at hz
  rw [hz, mul_add, add_comm, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [subst_mul h, subst_pow h, subst_X h, subst_C, mul_pow, mul_pow]
    change a * (C _ * _) = _
    ring
  rw [mul_pow]
  ring

variable [CharZero F]

theorem direction {b : F} (hb : b ≠ 0) :
    ∃ S : F⟦X⟧, expArgument b = X * S ∧ IsUnit S := by
  obtain ⟨S, hs⟩ := X_dvd_iff.mpr (constantCoeff_expArgument b)
  refine ⟨S, hs, isUnit_iff_constantCoeff.mpr ?_⟩
  have e := coeff_one_expArgument b
  rw [hs, coeff_one_mul] at e
  simp at e
  rw [e]
  exact hb.isUnit

/-- One row identity for every pair of exponents and every column coordinate. -/
theorem shape (b : F) : ∃ S : F⟦X⟧, ∀ k l : ℕ, ∃ a f : F⟦X⟧, ∀ x : F,
    (X * C x) ^ k * deformation b (l * x) = a * f.subst (X * (S * C x)) := by
  by_cases hb : b = 0
  · subst b
    refine ⟨1, fun k _ => ⟨1, X ^ k, fun x => ?_⟩⟩
    have h : HasSubst (X * C x) := HasSubst.of_constantCoeff_zero' (by simp)
    simp [one_mul, subst_pow h, subst_X h, deformation, rescale_zero]
  obtain ⟨S, eq, hu⟩ := direction hb
  let A : F⟦X⟧ := ↑hu.unit⁻¹
  have ha : A * S = 1 := hu.val_inv_mul
  refine ⟨S, fun k l => ⟨A ^ k, X ^ k * rescale (l : F) (exp F), fun x => ?_⟩⟩
  have hs : (X * (S * C x)).constantCoeff = 0 := by simp
  have h := HasSubst.of_constantCoeff_zero' hs
  rw [subst_mul h, subst_pow h, subst_X h, deformation_eq_exp_subst,
    rescale_exp_subst _ _ (constantCoeff_expArgument b), rescale_exp_subst _ _ hs]
  rw [eq, map_mul, show C (l : F) * C x * (X * S) = C (l : F) * (X * (S * C x)) by ring]
  rw [← mul_assoc (A ^ k), ← mul_pow, show A * (X * (S * C x)) = X * C x by
    calc
      _ = (A * S) * (X * C x) := by ring
      _ = _ := by rw [ha, one_mul]]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneTaylor
