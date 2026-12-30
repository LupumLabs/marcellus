import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldScale

/-! # Absolute prices for the physical event coefficients

After factoring a power of the distance to the moving site, the
mixed coefficient is bounded by the sum of the two mass terms.
The sum of these prices is the original physical mass exactly.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWeights

open Finset FoldScale EventModel FoldJet

set_option autoImplicit false
noncomputable section


variable {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i j : Fin n)

def major := q j * dist x (p i)^2 / dist x (p j)^3

def mixed := q j * dist x (p i) / dist x (p j)^2

def minor := q j / dist x (p j)

def cost := |major p q x i j| + |minor p q x j|

variable {p x}

theorem total (off : ∀ j, x ≠ p j) :
    ∑ j, cost p q x i j = mass p q i x (exactInput p x) := by
  apply sum_congr rfl
  intro j _
  have d := dist_pos.mpr (off j)
  unfold cost major minor massTerm exactInput r2
  simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg dist_nonneg]
  field_simp

theorem dominate (off : ∀ j, x ≠ p j) : |mixed p q x i j| ≤ cost p q x i j := by
  have d := dist_pos.mpr (off j)
  have e := dist_pos.mpr (off i)
  unfold cost major mixed minor
  simp only [abs_div,abs_mul,abs_pow,abs_of_pos e,abs_of_pos d]
  field_simp
  nlinarith [mul_nonneg (abs_nonneg (q j)) (sq_nonneg (dist x (p i)-dist x (p j))),
    mul_nonneg (mul_nonneg (abs_nonneg (q j)) e.le) d.le]

variable {q i}

theorem weighted (off : ∀ j, x ≠ p j) {a : Fin n → Space → ℝ} {C : ℝ}
    (test : ∀ j, Bound (a j) (cost p q x i j*C)) :
    Bound (fun v => ∑ j, a j v) (mass p q i x (exactInput p x)*C) := by
  have h := Bound.sum (s := univ) (fun j _ => test j)
  rwa [← sum_mul,total _ _ off] at h

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWeights
