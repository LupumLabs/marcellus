import Max.Hypotheses.PolyMax.Sheet.Reference.Denominator

/-! # Clearing one distance comparison

The reference variable is the signed product of two distances.
Multiplication by the test ratio gives both comparisons with polynomial
denominators. The degree in test variables is exactly bounded by twelve.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Reference

open Finset Packing Monic
open Bidegree (constant)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E : Finset (Fin n)} {p : Fin n → Space} {j : Fin n}
    {a : Fin n → ℝ} {h : Fin n → Fin n} {t : ℝ} {x : Space} {s : Signs n}

def mixed (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n))
    (h : Fin n → Fin n) (t : ℝ) (i : Fin n) (z : Point j E) :=
  w p j E t z (h i) * v j E z i

def pair (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n))
    (h : Fin n → Fin n) (t : ℝ) (i l : Fin n) (z : Point j E) :=
  (mixed p j E h t i z - D p j E t z j)^6 *
    (dist (p i) (p l) * dist (p (h i)) (p l) * mixed p j E h t i z -
      D p j E t z (h i) * D p j E t z j)^6

theorem pair_mem (i l : Fin n) : pair p j E h t i l ∈ block j E (18,12) := by
  have hm : mixed p j E h t i ∈ block j E (1,1) :=
    mul_mem (w_mem (h i)) (v_mem i) (by decide)
  have hn : (fun z => mixed p j E h t i z - D p j E t z j) ∈ block j E (1,1) :=
    (block j E (1,1)).sub_mem hm (Bidegree.mono (a := (1,0)) (by decide) (square_row j))
  have hf : (fun z => dist (p i) (p l) * dist (p (h i)) (p l) * mixed p j E h t i z -
      D p j E t z (h i) * D p j E t z j) ∈ block j E (2,1) :=
    (block j E (2,1)).sub_mem
      ((block j E (2,1)).smul_mem (dist (p i) (p l) * dist (p (h i)) (p l))
        (Bidegree.mono (a := (1,1)) (by decide) hm))
      (mul_mem (square_row (h i)) (square_row j) (by decide))
  exact mul_mem (Bidegree.pow hn 6) (Bidegree.pow hf 6) (by decide)

theorem w_formula (ht : 0 < t) (hs : s j = true) {l : Fin n} (hl : l ∉ E) :
    w p j E t (lift p j E t s x) l = polarity (s l) * d p t x j * d p t x l := by
  have sq : d p t x l ^ 2 = Soft.square p t x l :=
    Real.sq_sqrt (Soft.square_pos p ht.ne' x l).le
  rw [w_lift hl,Relative.v_lift ht hs]
  change Soft.square p t x l * (polarity (s l) * d p t x j / d p t x l) = _
  rw [← sq]
  have := d_pos (p := p) (x := x) ht l
  field_simp

private theorem clear_pair {u v δ : ℝ} (hu : 0 < u) (hv : 0 < v) (ε η R : ℝ) :
    let m := ε * δ * v * (η * δ / u)
    (m - δ^2)^6 * (R * m - v^2 * δ^2)^6 =
      (δ^2)^12 * (v^2)^6 *
        ((ε * η * v / u - 1)^6 * (R * (ε * η) / (u * v) - 1)^6) := by
  intro m
  have hn : m - δ^2 = δ^2 * (ε * η * v / u - 1) := by
    unfold m
    field_simp
  have hf : R * m - v^2 * δ^2 = v^2 * δ^2 * (R * (ε * η) / (u * v) - 1) := by
    unfold m
    field_simp
  rw [hn,hf,mul_pow,mul_pow,mul_pow]
  rw [show (δ^2)^12 = (δ^2)^6 * (δ^2)^6 from pow_add _ 6 6]
  ac_rfl

theorem pair_lift (ht : 0 < t) (hs : s j = true) (hj : j ∉ E)
    {i : Fin n} (hi : i ∈ E) (hh : h i ∉ E) (l : Fin n) :
    let z := lift p j E t s x
    pair p j E h t i l z =
      D p j E t z j ^ 12 * D p j E t z (h i) ^ 6 * factor p h t x s i l := by
  have sq (u) : D p j E t (lift p j E t s x) u = d p t x u ^ 2 := by
    rw [D_lift]
    exact (Real.sq_sqrt (Soft.square_pos p ht.ne' x u).le).symm
  simp only [pair,mixed,w_formula ht hs hh,v_lift hj hi,Relative.v_lift ht hs,sq]
  have hp (u) : 0 < d p t x u := d_pos ht u
  exact clear_pair (δ := d p t x j) (hp i) (hp (h i)) (polarity (s (h i))) (polarity (s i))
    (dist (p i) (p l) * dist (p (h i)) (p l))

end
end Max.Hypotheses.PolyMax.Sheet.Reference
