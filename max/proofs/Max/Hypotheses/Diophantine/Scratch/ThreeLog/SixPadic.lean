import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSeries
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OnePadic

/-! # Rectangular truncation for p-adic interpolation matrices

Specialization at p^s works for arbitrary additive dimension. The gain
may be zero if the prescribed precision is too large for the matrix.
No distinctness or independence is needed for this divisibility theorem.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPadic

open scoped PowerSeries Padic
open PowerSeries SixSeries Max.Arithmetic.PadicInterpolationDeterminant
open Max.Arithmetic.InterpolationBinomial

set_option autoImplicit false
noncomputable section

variable {p s d V : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]

def entry (hs : 0 < s) (b : Fin d → ℤ_[p]) (k : Fin d → ℕ) (l : ℕ) (x : Fin d → ℤ_[p]) :=
  (∏ h, x h ^ k h) * ∏ h, principalPower hs (b h) (l * x h)

theorem minor (hs : 0 < s) (b : Fin d → ℤ_[p]) (k : I → Fin d → ℕ) (l : I → ℕ)
    (x : I → Fin d → ℤ_[p]) (E : Matrix I I ℤ_[p])
    (hE : ∀ i j, (p : ℤ_[p]) ^ (s * V) ∣ E i j) :
    (p : ℤ_[p]) ^ (s * gain V k) ∣ (Matrix.of fun i j =>
      entry hs b (k i) (l i) (x j) + E i j).det := by
  choose e he using hE
  have h := SixSeries.integral (PadicInt.Coe.ringHom (p := p)) Subtype.coe_injective
    b k l x V (fun i j => C (e i j))
  have g := map_dvd (OnePadic.ev p hs) h
  rw [map_pow, OnePadic.ev_X, ← pow_mul, RingHom.map_det] at g
  convert g using 2
  ext1 i j
  change _ = OnePadic.ev p hs ((∏ h, C (x j h ^ k i h) *
    deformation (b h) (l i * x j h)) + X ^ V * C (e i j))
  simp only [Matrix.of_apply, he, map_add, map_prod, map_mul, OnePadic.ev_C,
    OnePadic.ev_binomial, map_pow, OnePadic.ev_X, pow_mul, entry, Finset.prod_mul_distrib]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPadic
