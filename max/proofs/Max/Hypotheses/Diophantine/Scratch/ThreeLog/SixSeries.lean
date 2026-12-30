import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixGrade

/-! # Rectangular truncation of a product of formal binomial powers

The common substitution is applied separately in every coordinate.
Products of the resulting short expansions have separated coefficient
and evaluation vectors. Coefficient vanishing over a field descends to
the integral ring before the polynomial row weights are removed.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSeries

open scoped PowerSeries
open PowerSeries Max.Arithmetic.InterpolationBinomial
open Max.Arithmetic.PerturbedInterpolationDeterminant

set_option autoImplicit false
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {R : Type*} [CommRing R]
variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}

def target (N d V : ℕ) : ℕ := (N - V ^ d) * V

def weight (k : I → Fin d → ℕ) (i : I) : ℕ := ∑ h, k i h

def gain (V : ℕ) (k : I → Fin d → ℕ) : ℕ :=
  target (Fintype.card I) d V - ∑ i, weight k i

theorem over_field (b : Fin d → F) (k : I → Fin d → ℕ) (l : I → ℕ) (x : I → Fin d → F)
    (V : ℕ) (err : I → I → F⟦X⟧) :
    X ^ target (Fintype.card I) d V ∣ (Matrix.of fun i j =>
      (∏ h, (X * C (x j h)) ^ k i h * deformation (b h) (l i * x j h)) +
        X ^ V * err i j).det := by
  choose S hs using fun h => OneTaylor.shape (b h)
  choose a f ha using fun h i => hs h (k i h) (l i)
  let coeffs (i : I) (h : Fin d) (m : Fin V) :=
    X ^ m.val * (a h i * S h ^ m.val * C (coeff m.val (f h i)))
  let scales (j : I) (h : Fin d) (m : Fin V) := C (x j h) ^ m.val
  let v (m : Fin d → Fin V) (i : I) := ∏ h, coeffs i h (m h)
  let w (j : I) (m : Fin d → Fin V) := ∏ h, scales j h (m h)
  have size : Fintype.card (Fin d → Fin V) = V ^ d := by simp
  rw [target, ← size]
  apply SixGrade.low_rank X V _ v w
  intro i j
  rw [Matrix.of_apply, add_sub_right_comm]
  apply dvd_add _ (dvd_mul_right _ _)
  simp only [v, w, ← Finset.prod_mul_distrib]
  refine SixGrade.product _ _ (fun h m => scales j h m * coeffs i h m) ?_
  intro h
  obtain ⟨r, hr⟩ := OneTaylor.scaled (f h i) (a h i) (S h) (x j h) V
  rw [ha, hr]
  refine ⟨r, ?_⟩
  rw [add_sub_right_comm, sub_eq_zero.mpr ?_, zero_add]
  exact Finset.sum_congr rfl fun m _ => by unfold scales coeffs; ring

variable [BinomialRing R]

theorem scaled (φ : R →+* F) (inj : Function.Injective φ)
    (b : Fin d → R) (k : I → Fin d → ℕ) (l : I → ℕ) (x : I → Fin d → R)
    (V : ℕ) (err : I → I → R⟦X⟧) :
    X ^ target (Fintype.card I) d V ∣ (Matrix.of fun i j =>
      (∏ h, (X * C (x j h)) ^ k i h * deformation (b h) (l i * x j h)) +
        X ^ V * err i j).det := by
  apply OneSeries.descend φ inj
  rw [RingHom.map_det]
  convert over_field (φ ∘ b) k l (fun j => φ ∘ x j) V
    (fun i j => map φ (err i j)) using 2
  ext1 i j
  change map φ ((∏ h, (X * C (x j h)) ^ k i h * deformation (b h) (l i * x j h)) +
    X ^ V * err i j) = _
  simp [map_deformation]

theorem integral [IsDomain R] (φ : R →+* F) (inj : Function.Injective φ)
    (b : Fin d → R) (k : I → Fin d → ℕ) (l : I → ℕ) (x : I → Fin d → R)
    (V : ℕ) (err : I → I → R⟦X⟧) :
    X ^ gain V k ∣ (Matrix.of fun i j =>
      (∏ h, C (x j h ^ k i h) * deformation (b h) (l i * x j h)) +
        X ^ V * err i j).det := by
  apply pow_dvd_det_of_scaled_rows X X_ne_zero (weight k)
  convert scaled φ inj b k l x V (fun i j => X ^ weight k i * err i j) using 2
  ext1 i j
  simp only [Matrix.of_apply, mul_add]
  congr 1
  · simp only [weight, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ => by rw [map_pow, mul_pow, mul_assoc]
  ring

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSeries
