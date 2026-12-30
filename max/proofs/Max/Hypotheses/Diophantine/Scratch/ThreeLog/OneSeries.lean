import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneGrade
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneTaylor

/-! # One-variable formal determinant

Characteristic-zero formal exponentials are used only to certify coefficient
vanishing. Injectivity brings that vanishing back to the integral binomial
ring before any specialization. The final expression subtracts exactly the
selected polynomial row weights.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSeries

open scoped PowerSeries
open PowerSeries OneGrade OneTaylor Max.Arithmetic.InterpolationBinomial
open Max.Arithmetic.PerturbedInterpolationDeterminant

set_option autoImplicit false
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {R : Type*} [CommRing R]
variable {I : Type*} [Fintype I] [DecidableEq I] {V : ℕ}

/-- Independent of the actual multiplicative exponents and of any distinctness
condition on the column coordinates. -/
theorem over_field (b : F) (k l : I → ℕ) (x : I → F) (err : I → I → F⟦X⟧)
    (hV : Fintype.card I - 1 ≤ V) :
    X ^ triangle (Fintype.card I) ∣ (Matrix.of fun i j =>
      (X * C (x j)) ^ k i * deformation b (l i * x j) + X ^ V * err i j).det := by
  obtain ⟨S, hs⟩ := shape b
  choose a f h using fun i => hs (k i) (l i)
  choose tail ht using fun j i => scaled (f i) (a i) S (x j) V
  let column (d : Fin V) (i : I) := a i * S ^ d.val * C (coeff d.val (f i))
  let scale (j : I) (d : Fin V) := C (x j) ^ d.val
  let error (j i : I) := tail j i + err i j
  have eq : (fun i j => (X * C (x j)) ^ k i * deformation b (l i * x j) + X ^ V * err i j) =
      fun i j => (∑ d : Fin V, X ^ d.val * scale j d * column d i) + X ^ V * error j i := by
    funext i j
    rw [h, ht, add_assoc, ← mul_add]
  rw [eq]
  exact graded X column scale error hV

omit [CharZero F] in
theorem descend (φ : R →+* F) (inj : Function.Injective φ) {P : R⟦X⟧} {m : ℕ}
    (h : X ^ m ∣ map φ P) : X ^ m ∣ P := by
  rw [X_pow_dvd_iff] at h ⊢
  intro d hd
  apply inj
  simpa only [coeff_map, map_zero] using h d hd

variable [BinomialRing R]

theorem scaled (φ : R →+* F) (inj : Function.Injective φ) (b : R)
    (k l : I → ℕ) (x : I → R) (err : I → I → R⟦X⟧) (hV : Fintype.card I - 1 ≤ V) :
    X ^ triangle (Fintype.card I) ∣ (Matrix.of fun i j =>
      (X * C (x j)) ^ k i * deformation b (l i * x j) + X ^ V * err i j).det := by
  apply descend φ inj
  rw [RingHom.map_det]
  convert over_field (φ b) k l (fun j => φ (x j)) (fun i j => map φ (err i j)) hV using 2
  ext1 i j
  change map φ ((X * C (x j)) ^ k i * deformation b (l i * x j) + X ^ V * err i j) = _
  simp [map_deformation]

theorem integral [IsDomain R] (φ : R →+* F) (inj : Function.Injective φ) (b : R)
    (k l : I → ℕ) (x : I → R) (err : I → I → R⟦X⟧) (hV : Fintype.card I - 1 ≤ V) :
    X ^ (triangle (Fintype.card I) - ∑ i, k i) ∣ (Matrix.of fun i j =>
      C (x j ^ k i) * deformation b (l i * x j) + X ^ V * err i j).det := by
  apply pow_dvd_det_of_scaled_rows X X_ne_zero k
  have eq : (fun i j => X ^ k i *
      (C (x j ^ k i) * deformation b (l i * x j) + X ^ V * err i j)) =
      fun i j => (X * C (x j)) ^ k i * deformation b (l i * x j) +
        X ^ V * (X ^ k i * err i j) := by
    funext i j
    rw [map_pow, mul_pow]
    ring
  simp only [Matrix.of_apply, eq]
  exact scaled φ inj b k l x (fun i j => X ^ k i * err i j) hV

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSeries
