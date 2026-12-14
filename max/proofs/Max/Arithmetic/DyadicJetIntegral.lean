import Max.Arithmetic.DyadicJetBinomial
import Max.Arithmetic.DyadicJetLDL
import Max.Arithmetic.DyadicJetPerturb

/-!. Realize the weighted change of basis over the rationals
integral at two. Only the scalar pivots require denominator clearing. -/

namespace Max.Arithmetic.DyadicJetIntegral

open Matrix DyadicJetCornerValuation DyadicJetWeighted

set_option autoImplicit false

noncomputable section

/-- Rationals with odd denominator. The valuation of zero defaults to zero. -/
def localRing : Subring ℚ where
  carrier := {q | 0 ≤ padicValRat 2 q}
  one_mem' := le_of_eq padicValRat.one.symm
  zero_mem' := le_of_eq padicValRat.zero.symm
  neg_mem' {q} h := by
    change 0 ≤ padicValRat 2 (-q)
    rw [padicValRat.neg]
    exact h
  add_mem' {a b} ha hb := by
    change 0 ≤ padicValRat 2 (a+b)
    by_cases eq : a+b = 0
    · rw [eq, padicValRat.zero]
    exact (le_min ha hb).trans (padicValRat.min_le_padicValRat_add eq)
  mul_mem' {a b} ha hb := by
    change 0 ≤ padicValRat 2 (a*b)
    by_cases eq : a*b = 0
    · rw [eq, padicValRat.zero]
    rw [padicValRat.mul (left_ne_zero_of_mul eq) (right_ne_zero_of_mul eq)]
    exact add_nonneg ha hb

abbrev R := ↥localRing

theorem unit_iff (x : R) : IsUnit x ↔ (x : ℚ) ≠ 0 ∧ padicValRat 2 (x : ℚ) = 0 := by
  constructor
  · intro h
    obtain ⟨y, e⟩ := h.exists_right_inv
    have eq : (x : ℚ) * (y : ℚ) = 1 := congrArg Subtype.val e
    have ne := left_ne_zero_of_mul (ne_zero_of_eq_one eq)
    have ny := right_ne_zero_of_mul (ne_zero_of_eq_one eq)
    have v := padicValRat.mul (p := 2) ne ny
    rw [eq, padicValRat.one] at v
    have hx : 0 ≤ padicValRat 2 (x : ℚ) := x.property
    have hy : 0 ≤ padicValRat 2 (y : ℚ) := y.property
    exact ⟨ne, by omega⟩
  rintro ⟨ne, v⟩
  have mem : (x : ℚ)⁻¹ ∈ localRing := by
    change 0 ≤ padicValRat 2 (x : ℚ)⁻¹
    rw [padicValRat.inv, v, neg_zero]
  exact IsUnit.of_mul_eq_one (⟨_, mem⟩ : R) (Subtype.ext (mul_inv_cancel₀ ne))

theorem two : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by decide)

theorem units (x : R) : IsUnit (1 + 2*x) := by
  rw [unit_iff]
  change 1 + 2 * (x : ℚ) ≠ 0 ∧ padicValRat 2 (1 + 2 * (x : ℚ)) = 0
  by_cases hx : (x : ℚ) = 0
  · simp [hx]
  have pos : 0 < padicValRat 2 (2 * (x : ℚ)) := by
    rw [padicValRat.mul (by norm_num) hx, two]
    exact add_pos_of_pos_of_nonneg one_pos x.property
  have ne : 1 + 2 * (x : ℚ) ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_right h, padicValRat.neg, padicValRat.one] at pos
    exact lt_irrefl _ pos
  exact ⟨ne, (padicValRat.add_eq_of_lt ne one_ne_zero (mul_ne_zero (by norm_num) hx)
    (by rwa [padicValRat.one])).trans padicValRat.one⟩

theorem lift_dvd {q : ℚ} {m : ℕ} (h : (m : ℤ) ≤ padicValRat 2 q) :
    ∃ x : R, (x : ℚ) = q ∧ (2 : R)^m ∣ x := by
  by_cases ne : q = 0
  · exact ⟨0, ne.symm, dvd_zero _⟩
  have mem : q / 2^m ∈ localRing := by
    change 0 ≤ padicValRat 2 (q / 2^m)
    rw [padicValRat.div ne (by positivity), padicValRat.pow, two, mul_one]
    omega
  refine ⟨⟨q, (Int.natCast_nonneg m).trans h⟩, rfl, ⟨⟨_, mem⟩, Subtype.ext ?_⟩⟩
  change q = 2^m * (q / 2^m)
  field_simp

variable {n : ℕ}

def inc : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) ℚ :=
  localRing.subtype.mapMatrix

@[simp] theorem inc_apply (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    inc A i j = (A i j : ℚ) := rfl

theorem injective : Function.Injective (inc (n := n)) := by
  intro A B h
  ext i j
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) h

@[simp] theorem inc_transpose (A : Matrix (Fin n) (Fin n) R) : inc Aᵀ = (inc A)ᵀ := rfl

@[simp] theorem inc_diag (d : Fin n → R) : inc (diagonal d) = diagonal fun i => (d i : ℚ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem basis (n : ℕ) :
    ∃ (L : Matrix (Fin n) (Fin n) R) (d : Fin n → ℚ),
      Lower 128 L ∧ (∀ i, d i ≠ 0 ∧ padicValRat 2 (d i) = -DyadicJetSpectrum.scalar n i.val) ∧
      hankel n (base (n/2)) = inc L * diagonal d * (inc L)ᵀ := by
  let H := hankel n (base (n/2))
  have sym : H.IsSymm := by
    ext i j
    simp only [transpose_apply, H, hankel, of_apply, add_comm j.val i.val]
  obtain ⟨M, above, diag, entry, eq⟩ := DyadicJetLDL.factor H sym (fun hr => leading_ne hr)
  have lift (i j : Fin n) : ∃ a : R, (a : ℚ) = M i j ∧ (128 : R)^(i.val-j.val) ∣ a := by
    rcases lt_or_ge i j with h | h
    · exact ⟨0, (above i j h).symm, dvd_zero _⟩
    rw [entry j i h, show (128 : R) = 2^7 by norm_num, ← pow_mul]
    apply lift_dvd
    rw [Nat.cast_mul, Nat.cast_sub h]
    exact shift_bound i h
  choose L coeff div using lift
  have same : inc L = M := Matrix.ext (fun i j => coeff i j)
  refine ⟨L, _, ⟨?_, ?_, div⟩, fun i =>
    ⟨div_ne_zero (leading_ne i.isLt) (leading_ne i.isLt.le), pivot_depth i.isLt⟩, ?_⟩
  · exact fun i j h => Subtype.ext ((coeff i j).trans (above i j h))
  · exact fun i => Subtype.ext ((coeff i i).trans (diag i))
  rw [same]
  exact eq

end
end Max.Arithmetic.DyadicJetIntegral
