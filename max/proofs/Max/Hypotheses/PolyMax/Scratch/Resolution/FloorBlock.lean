import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightRows

/-! # Interpolating a simultaneous eigenvalue graph

For each spatial polynomial matrix Pᵢ, an auxiliary vector w satisfies
Pᵢ(x) w = Rᵢ(x) yᵢ w. The scalar denominators Rᵢ(x) are nonzero.
Interpolate with the identity on the vector factor and the monomial
targets of Height.Quadratic on the spatial factor. This keeps a single
copy of the vector space, even for a long list of radical generators.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.FloorBlock

open Height Quadratic MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq ξ] {d B : ℕ}

abbrev Inputs (ι ξ : Type) := Option ι → Matrix ξ ξ (Poly ι)

def entry (P : Inputs ι ξ) (R : Option ι → Poly ι) (a : Row ι d)
    (i : Option ι) (b : ι →₀ ℕ) (s u : ξ) (c : Row ι d) : Poly (Option (Option ι)) :=
  (1 - X none) * C ((mon b * P i s u).coeff c.val) +
    if s = u then X none * C ((mon a.val).coeff c.val) -
      X (some i) * C ((mon b * R i).coeff c.val) else 0

theorem identity (P : Inputs ι ξ) (R : Option ι → Poly ι)
    (a : Row ι d) (i : Option ι) (b : ι →₀ ℕ) (s u : ξ) (c : Row ι d) :
    value (entry P R a i b s u c) (point 1 0) =
      if (s, a) = (u, c) then 1 else 0 := by
  by_cases h : s = u
  · subst u
    simp [entry, value_add, value_mul, value_sub, point, mon, coeff_monomial]
    split <;> simp [point]
  simp [entry, h, value_mul, value_sub, point]

variable {P : Inputs ι ξ} {R : Option ι → Poly ι}

theorem small (hp : ∀ i s u, weight (P i s u) ≤ 2^B)
    (hr : ∀ i, weight (R i) ≤ 2^B) (a : Row ι d) (i : Option ι)
    (b : ι →₀ ℕ) (s u : ξ) (c : Row ι d) :
    weight (entry P R a i b s u c) ≤ 2^(B+2) := by
  have one : weight (1-X (none : Option (Option ι)) : Poly _) ≤ 2 :=
    (weight_sub_le ..).trans (by simp)
  have size : weight (mon b * P i s u) ≤ 2^B :=
    (weight_mul_le ..).trans (by simpa [mon_weight] using hp i s u)
  have denom : weight (mon b * R i) ≤ 2^B :=
    (weight_mul_le ..).trans (by simpa [mon_weight] using hr i)
  refine (weight_add_le ..).trans ((Nat.add_le_add
    ((weight_mul_le ..).trans (Nat.mul_le_mul one ?_)) ?_).trans
      (show 2*2^B + (1 + 2^B) ≤ 2^(B+2) by
        rw [pow_add]; have := Nat.two_pow_pos B; omega))
  · rw [weight_C]
    exact (coeff_le_weight ..).trans size
  split
  · refine (weight_sub_le ..).trans (Nat.add_le_add ?_ ?_)
    · refine (weight_mul_le ..).trans ?_
      rw [weight_X, one_mul, weight_C]
      exact (coeff_le_weight ..).trans_eq (mon_weight _)
    refine (weight_mul_le ..).trans ?_
    rw [weight_X, one_mul, weight_C]
    exact (coeff_le_weight ..).trans denom
  simp

def output (R : Option ι → Poly ι) (d : ℕ) (x : ι → ℝ)
    (y : Option ι → ℝ) (t : ℝ) (i : Option ι) :=
  (1-t) * y i + t * value (mon (target d i)) x / value (R i) x

variable {a : Row ι d} {i : Option ι} {b : ι →₀ ℕ}

theorem expand_row (dp : ∀ i s u, (P i s u).totalDegree ≤ d)
    (dr : ∀ i, (R i).totalDegree ≤ d) (le : (∑ j, b j) + d ≤ cap ι d)
    (a : Row ι d) (i : Option ι) (s u : ξ) (x : ι → ℝ) (z : Option ι → ℝ) (t : ℝ) :
    ∑ c : Row ι d, value (entry P R a i b s u c) (point t z) * value (mon c.val) x =
      (1-t) * (value (mon b) x * value (P i s u) x) +
        if s = u then t * value (mon a.val) x -
          z i * (value (mon b) x * value (R i) x) else 0 := by
  have deg (f : Poly ι) (h : f.totalDegree ≤ d) : (mon b * f).totalDegree ≤ cap ι d :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_left h _).trans (mon_degree le))
  have mid : (mon a.val).totalDegree ≤ cap ι d := by
    have h := mon_degree (d := 0) (L := cap ι d) (a := a.val)
      (by simpa using Dependence.Simplex.mem_rows.mp a.2)
    simpa using h
  by_cases h : s = u <;>
    simp only [entry, h, if_true, if_false, value_sub, value_add, value_mul, value_C,
      value_X, value_one, point, Option.elim_none, Option.elim_some, sub_mul, add_mul,
      mul_assoc, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, value_zero,
      zero_mul, sum_const_zero] <;>
    rw [expand (deg _ (dp _ _ _)), value_mul]
  rw [expand mid, expand (deg _ (dr _)), value_mul]

variable [Fintype ξ]

theorem vanish (dp : ∀ i s u, (P i s u).totalDegree ≤ d)
    (dr : ∀ i, (R i).totalDegree ≤ d) (eq : a.val = b + target d i)
    (le : (∑ j, b j) + d ≤ cap ι d) {x : ι → ℝ} {y : Option ι → ℝ} {w : ξ → ℝ}
    (live : value (R i) x ≠ 0)
    (s : ξ) (eigen : ∑ u, value (P i s u) x * w u = value (R i) x * y i * w s) (t : ℝ) :
    ∑ v : ξ × Row ι d, value (entry P R a i b s v.1 v.2) (point t (output R d x y t)) *
      (value (mon v.2.val) x * w v.1) = 0 := by
  have mul : mon a.val = mon b * mon (target d i) := by
    rw [eq, mon, mon, mon, monomial_mul, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [← mul_assoc, ← sum_mul, expand_row dp dr le, add_mul, ite_mul,
    zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  simp only [mul_assoc, ← mul_sum]
  rw [eigen, mul, value_mul, output]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.FloorBlock
