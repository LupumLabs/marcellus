import Navier.Analysis.HallStencilMode
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The real Fourier expansion on a periodic Hall cycle

Take both real quadratures at each frequency. The sign on the velocity
wave makes the symbol nonnegative. The real part of character orthogonality
gives Parseval with factor n for either family.
-/

namespace Navier.Analysis.Hall.Stencil

open Matrix Real

set_option autoImplicit false
noncomputable section

abbrev Frequency (n : ℕ) := ZMod n × Bool

variable {n : ℕ} [NeZero n]

def angle (q : ZMod n) : ℝ := q.val * (2 * π) / n

def speed (k : Frequency n) : ℝ := |sin (angle k.1)|

def magnetic (k : Frequency n) : ZMod n → ℝ :=
  if k.2 then cosine n (angle k.1) 0 else sine n (angle k.1) 0

private def orient (s : ℝ) := if 0 ≤ s then (1 : ℝ) else -1

def velocity (k : Frequency n) : ZMod n → ℝ :=
  orient (sin (angle k.1)) •
    (if k.2 then sine n (angle k.1) 0 else -cosine n (angle k.1) 0)

theorem waves (k : Frequency n) : Waves (speed k) (magnetic k) (velocity k) := by
  have hq : (n : ℝ) * angle k.1 = ((k.1.val : ℤ) : ℝ) * (2 * π) := by
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [angle, Int.cast_natCast, mul_div_cancel₀ _ hn]
  have h := fourier_waves hq 0
  unfold speed magnetic velocity orient Waves
  split_ifs with hs ht <;>
    simp [h.1, h.2, mulVec_neg, abs_of_nonneg, *] <;>
    first | rfl | simp [abs_of_neg (lt_of_not_ge (by assumption))]

private theorem cos_sum (i j : ZMod n) :
    (∑ q : ZMod n, cos (i.val * angle q - j.val * angle q)) =
      if i = j then (n : ℝ) else 0 := by
  have term (q : ZMod n) :
      (ZMod.stdAddChar (q * (i - j))).re = cos (i.val * angle q - j.val * angle q) := by
    let z : ℤ := q.val * ((i.val : ℤ) - j.val)
    have hz : (z : ZMod n) = q * (i - j) := by simp [z]
    rw [← hz, ZMod.stdAddChar_coe]
    have e : 2 * (π : ℂ) * Complex.I * z / n =
        ((i.val * angle q - j.val * angle q : ℝ) : ℂ) * Complex.I := by
      unfold angle z
      push_cast
      ring
    rw [e, Complex.exp_ofReal_mul_I_re]
  simp_rw [← term, ← Complex.re_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n),
    sub_eq_zero, ZMod.card]
  split <;> simp

private theorem basis_sum (i j : ZMod n) :
    (∑ k : Frequency n, magnetic k i * magnetic k j) = (if i = j then (n : ℝ) else 0) ∧
    (∑ k : Frequency n, velocity k i * velocity k j) = (if i = j then (n : ℝ) else 0) := by
  rw [← cos_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  constructor <;> refine Finset.sum_congr rfl fun q _ => ?_
  · simp [magnetic, sine, cosine, cos_sub]
  · unfold velocity orient
    simp only [Fintype.sum_bool, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true,
      if_false, if_true, Pi.neg_apply, sine, cosine, add_zero, cos_sub]
    split <;> ring

private theorem parseval_of_sum (A : Frequency n → ZMod n → ℝ)
    (h : ∀ i j, ∑ k, A k i * A k j = if i = j then (n : ℝ) else 0)
    (x y : ZMod n → ℝ) :
    (∑ k, (A k ⬝ᵥ x) * (A k ⬝ᵥ y)) = (n : ℝ) * (x ⬝ᵥ y) := by
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have term (j : ZMod n) :
      ∑ k, A k j * x j * (A k i * y i) = (if j = i then (n : ℝ) else 0) * (x j * y i) := by
    rw [← h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp [term, ite_mul]

theorem parseval (x y : ZMod n → ℝ) :
    (∑ k, (magnetic k ⬝ᵥ x) * (magnetic k ⬝ᵥ y)) = (n : ℝ) * (x ⬝ᵥ y) ∧
    (∑ k, (velocity k ⬝ᵥ x) * (velocity k ⬝ᵥ y)) = (n : ℝ) * (x ⬝ᵥ y) :=
  ⟨parseval_of_sum magnetic (fun i j => (basis_sum i j).1) x y,
    parseval_of_sum velocity (fun i j => (basis_sum i j).2) x y⟩

end
end Navier.Analysis.Hall.Stencil

/-- info: 'Navier.Analysis.Hall.Stencil.waves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.waves

/-- info: 'Navier.Analysis.Hall.Stencil.parseval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.parseval
