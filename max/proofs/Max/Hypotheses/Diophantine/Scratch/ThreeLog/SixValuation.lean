import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCharacter
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPadic

/-! # Integer interpolation determinant for principal rational bases

A sufficiently high valuation of the signed product supplies all the
required perturbation divisibilities. The pivot and the compensated
denominators give row factors in the p-adic integers. No division by
a determinant or an interpolation coefficient is involved.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixValuation

open scoped Padic
open SixMatrix SixCharacter OneUnit

set_option autoImplicit false
noncomputable section

variable {p s d R V : ℕ} [Fact p.Prime] {γ : Roots d} {c : Keys d}
variable {b : Fin (d + 1) → ℤ_[p]} {u : ℤ_[p]} {I : Type} [Fintype I] [DecidableEq I]

def main (hs : 0 < s) (b : Fin (d + 1) → ℤ_[p]) (u : ℤ_[p]) (c : Keys d)
    (k : Fin d → ℕ) (l : ℕ) (m : Input d) :=
  (∏ i, x u c m i ^ k i) * ordinate hs b m l

theorem identity (hs : 0 < s) (hb : ∀ i, Lift s (γ i) (b i))
    (hu : (c (Fin.last d) : ℤ_[p]) * u = 1) (k : Fin d → ℕ) (l : ℕ)
    {m : Input d} (size : ∀ i, m i ≤ R) :
    (entry γ c R k l m : ℤ_[p]) =
      ((c (Fin.last d) : ℤ_[p]) ^ (∑ i, k i) * (den γ R : ℤ_[p]) ^ l) *
        main hs b u c k l m := by
  simp only [entry, Int.cast_mul, Int.cast_pow, Int.cast_prod, paid_eq hs hb size,
    coord_eq hu, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, main]
  ring

theorem minor (hs : 0 < s) (hb : ∀ i, Lift s (γ i) (b i)) (nz : form γ c ≠ 1)
    (hu : (c (Fin.last d) : ℤ_[p]) * u = 1)
    (high : ((s * V : ℕ) : ℤ) ≤ padicValRat p (form γ c - 1))
    (k : I → Fin d → ℕ) (l : I → ℕ) (m : I → Input d) :
    (p : ℤ_[p]) ^ (s * SixSeries.gain V k) ∣
      (Matrix.of fun i j => main hs b u c (k i) (l i) (m j)).det := by
  let E := Matrix.of fun i j => (∏ h, x u c (m j) h ^ k i h) *
    (ordinate hs b (m j) (l i) - base hs b u c (m j) (l i))
  have hE (i j) : (p : ℤ_[p]) ^ (s * V) ∣ E i j :=
    dvd_mul_of_dvd_right (error hs hb nz hu high _ _) _
  have h := SixPadic.minor hs (fun i => b i.castSucc) k l (fun j => x u c (m j)) E hE
  convert h using 2
  ext1 i j
  simp only [Matrix.of_apply, SixPadic.entry, main, E, base, mul_sub, add_sub_cancel]

theorem integer (hs : 0 < s) (hg : ∀ i, Principal p s (γ i)) (nz : form γ c ≠ 1)
    (pivot : ¬(p : ℤ) ∣ c (Fin.last d))
    (high : ((s * V : ℕ) : ℤ) ≤ padicValRat p (form γ c - 1))
    (k : I → Fin d → ℕ) (l : I → ℕ) {m : I → Input d} (size : ∀ i j, m i j ≤ R) :
    (p : ℤ) ^ (s * SixSeries.gain V k) ∣ (matrix γ c R k l m).det := by
  choose b hb using hg
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (Power.pivot pivot)
  let A := Matrix.of fun i j => main hs b u c (k i) (l i) (m j)
  let v (i) := (c (Fin.last d) : ℤ_[p]) ^ (∑ j, k i j) * (den γ R : ℤ_[p]) ^ l i
  have e : (Int.castRingHom ℤ_[p]).mapMatrix (matrix γ c R k l m) =
      Matrix.of fun i j => v i * A i j := by
    ext i j
    exact identity hs hb hu _ _ (size j)
  rw [← PadicInt.pow_p_dvd_int_iff]
  change _ ∣ (Int.castRingHom ℤ_[p]) (matrix γ c R k l m).det
  rw [RingHom.map_det, e, Matrix.det_mul_column]
  exact dvd_mul_of_dvd_right (minor hs hb nz hu high k l m) _

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixValuation
