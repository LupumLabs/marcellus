import Max.Hypotheses.PolyMax.Height.Quadratic.Initial
import Max.Hypotheses.PolyMax.Height.Quadratic.Rows

/-! # A square elimination matrix with identity specialization

Interpolate each polynomial output with its assigned target. In row
`a = b + target i` put the coefficients of the monomial `b` times the
equation for output `i`. At `T=1, Y=0` the matrix is the identity.
The vector of monomials is in the kernel on the interpolated graph.
-/

namespace Max.Hypotheses.PolyMax.Height.Quadratic

open MvPolynomial Finset Dependence.Simplex

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d B : ℕ}

def output (P : Option ι → Poly ι) (d : ℕ) (x : ι → ℝ) (t : ℝ) (i : Option ι) :=
  (1-t) * value (P i) x + t * value (mon (target d i)) x

def entry (P : Option ι → Poly ι) (a : Row ι d) (i : Option ι) (b : ι →₀ ℕ)
    (c : Row ι d) : Poly (Option (Option ι)) :=
  (1-X none) * C ((mon b * P i).coeff c.val) +
    X none * C ((mon a.val).coeff c.val) - X (some i) * C ((mon b).coeff c.val)

theorem identity (P : Option ι → Poly ι) (a : Row ι d) (i : Option ι)
    (b : ι →₀ ℕ) (c : Row ι d) :
    value (entry P a i b c) (point 1 0) = if a = c then 1 else 0 := by
  simp only [entry,value_sub,value_add,value_mul,value_C,value_X,value_one]
  simp [point,mon,coeff_monomial]

theorem small {P : Option ι → Poly ι} (size : ∀ i, weight (P i) ≤ 2^B) (a : Row ι d)
    (i : Option ι) (b : ι →₀ ℕ) (c : Row ι d) : weight (entry P a i b c) ≤ 2^(B+2) := by
  have one : weight (1-X (none : Option (Option ι)) : Poly _) ≤ 2 :=
    (weight_sub_le ..).trans (by simp)
  have h : weight (mon b * P i) ≤ 2^B :=
    (weight_mul_le ..).trans (by simpa [mon_weight] using size i)
  refine (weight_sub_le ..).trans ((Nat.add_le_add
    ((weight_add_le ..).trans (Nat.add_le_add
      ((weight_mul_le ..).trans (Nat.mul_le_mul one ?_))
      ((weight_mul_le ..).trans (Nat.mul_le_mul (weight_X _).le ?_))))
    ((weight_mul_le ..).trans (Nat.mul_le_mul (weight_X _).le ?_))).trans
      (show 2*2^B + 1*1 + 1*1 ≤ 2^(B+2) by rw [pow_add]; have := Nat.two_pow_pos B; omega))
  · rw [weight_C]
    exact (coeff_le_weight ..).trans h
  · rw [weight_C]
    exact (coeff_le_weight ..).trans_eq (mon_weight _)
  rw [weight_C]
  exact (coeff_le_weight ..).trans_eq (mon_weight _)

theorem vanish {P : Option ι → Poly ι} (deg : ∀ i, (P i).totalDegree ≤ d)
    {a : Row ι d} {i : Option ι} {b : ι →₀ ℕ} (eq : a.val = b + target d i)
    (le : (∑ j, b j) + d ≤ cap ι d) (x : ι → ℝ) (t : ℝ) :
    ∑ c : Row ι d, value (entry P a i b c) (point t (output P d x t)) *
      value (mon c.val) x = 0 := by
  have prod : (mon b * P i).totalDegree ≤ cap ι d := (totalDegree_mul ..).trans
    ((Nat.add_le_add_left (deg i) _).trans (mon_degree le))
  have mid : (mon a.val).totalDegree ≤ cap ι d := by
    have H := mon_degree (d := 0) (L := cap ι d) (a := a.val) (by simpa using mem_rows.mp a.2)
    simpa using H
  have low : (mon b).totalDegree ≤ cap ι d := (Nat.le_add_right ..).trans (mon_degree le)
  have mul : mon a.val = mon b * mon (target d i) := by
    rw [eq,mon,mon,mon,monomial_mul,one_mul]
  simp only [entry,value_sub,value_add,value_mul,value_C,value_X,value_one,point,
    Option.elim_none,Option.elim_some,sub_mul,add_mul,mul_assoc,
    sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  rw [expand prod,expand mid,expand low,mul,value_mul,value_mul,output]
  ring

end
end Max.Hypotheses.PolyMax.Height.Quadratic
