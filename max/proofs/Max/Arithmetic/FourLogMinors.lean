import Max.Arithmetic.FourLogDescent

/-!. Six-minor certificates for an integral basis of a plane. -/

namespace Max.Arithmetic.FourLogMinors

open FourLogProjection FourLogDescent

set_option autoImplicit false

def minor (u v : Vector4) (i j : Fin 4) : ℤ := u i * v j - u j * v i

def content (u v : Vector4) : ℕ :=
  Nat.gcd
    (Nat.gcd (Nat.gcd (minor u v 0 1).natAbs (minor u v 0 2).natAbs) (minor u v 0 3).natAbs)
    (Nat.gcd (Nat.gcd (minor u v 1 2).natAbs (minor u v 1 3).natAbs) (minor u v 2 3).natAbs)

variable {u v : Vector4}

/-- The two rows recover the coordinates multiplied by the same integer. -/
private def HasRows (u v : Vector4) (d : ℤ) : Prop :=
  ∃ a b, dot a u = d ∧ dot a v = 0 ∧ dot b u = 0 ∧ dot b v = d

private lemma dot_combine (a b u : Vector4) (x y : ℤ) :
    dot (combine a b x y) u = x * dot a u + y * dot b u := by
  unfold dot combine
  ring

private def basis (i : Fin 4) : Vector4 := fun j => if i = j then 1 else 0

private lemma dot_basis (i : Fin 4) (u : Vector4) : dot (basis i) u = u i := by
  fin_cases i <;> simp [dot, basis]

private lemma minor_rows (u v : Vector4) (i j : Fin 4) : HasRows u v (minor u v i j) := by
  refine ⟨combine (basis i) (basis j) (v j) (-v i),
    combine (basis i) (basis j) (-u j) (u i), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dot_combine, dot_basis, minor] <;> ring

/-- Each gcd join combines the rows with the same Bézout coefficients. -/
private lemma HasRows.gcd {x y : ℤ} (hx : HasRows u v x) (hy : HasRows u v y) :
    HasRows u v (Int.gcd x y) := by
  obtain ⟨a, b, ha, ha', hb, hb'⟩ := hx
  obtain ⟨c, d, hc, hc', hd, hd'⟩ := hy
  refine ⟨combine a c (Int.gcdA x y) (Int.gcdB x y), combine b d (Int.gcdA x y) (Int.gcdB x y),
    ?_, ?_, ?_, ?_⟩ <;>
    simp only [dot_combine, ha, ha', hb, hb', hc, hc', hd, hd', Int.gcd_eq_gcd_ab] <;> ring

private lemma content_rows (u v : Vector4) : HasRows u v (content u v) := by
  have row := minor_rows u v
  exact (((row 0 1).gcd (row 0 2)).gcd (row 0 3)).gcd
    (((row 1 2).gcd (row 1 3)).gcd (row 2 3))

/-- The two-column Cauchy–Binet identity. -/
private lemma det_dot (a b u v : Vector4) :
    dot a u * dot b v - dot a v * dot b u =
      (minor a b 0 1 * minor u v 0 1 + minor a b 0 2 * minor u v 0 2 + minor a b 0 3 * minor u v 0 3) +
      (minor a b 1 2 * minor u v 1 2 + minor a b 1 3 * minor u v 1 3 + minor a b 2 3 * minor u v 2 3) := by
  unfold dot minor
  ring

private lemma dvd_det_dot {d : ℕ} (hd : d ∣ content u v) (a b : Vector4) :
    (d : ℤ) ∣ dot a u * dot b v - dot a v * dot b u := by
  simp only [content, Nat.dvd_gcd_iff] at hd
  obtain ⟨⟨⟨h₀₁, h₀₂⟩, h₀₃⟩, ⟨⟨h₁₂, h₁₃⟩, h₂₃⟩⟩ := hd
  have term {i j} (h : d ∣ (minor u v i j).natAbs) :
      (d : ℤ) ∣ minor a b i j * minor u v i j :=
    dvd_mul_of_dvd_right (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)) _
  rw [det_dot]
  exact dvd_add (dvd_add (dvd_add (term h₀₁) (term h₀₂)) (term h₀₃))
    (dvd_add (dvd_add (term h₁₂) (term h₁₃)) (term h₂₃))

/-- The six-minor gcd and an integral left inverse certify exactly the same planes. -/
theorem content_eq_one_iff : content u v = 1 ↔ ∃ a b, LeftInverse u v a b := by
  constructor
  · intro h
    have rows := content_rows u v
    rw [h, Int.natCast_one] at rows
    obtain ⟨a, b, ha, ha', hb, hb'⟩ := rows
    exact ⟨a, b, ha, ha', hb, hb'⟩
  · rintro ⟨a, b, h⟩
    have hd := dvd_det_dot (dvd_refl (content u v)) a b
    rw [h.au, h.av, h.bu, h.bv, one_mul, zero_mul, sub_zero] at hd
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd)

def Primitive (z : Vector4) : Prop := ∀ d : ℕ, (∀ i, (d : ℤ) ∣ z i) → d = 1

/-- The primitive relation (3,4,0,0) uses primitive columns and coprime coefficients.
Their span contains twice the second coordinate vector but omits that vector. -/
theorem primitive_unsaturated :
    let u : Vector4 := ![1, 0, 0, 0]
    let v : Vector4 := ![1, 2, 0, 0]
    let c : Vector4 := ![3, 4, 0, 0]
    let z : Vector4 := ![0, 1, 0, 0]
    c = combine u v 1 2 ∧ Nat.Coprime 1 2 ∧ Primitive u ∧ Primitive v ∧ Primitive c ∧
      minor u v 0 1 = 2 ∧ content u v = 2 ∧ (¬ ∃ a b, LeftInverse u v a b) ∧
      (∀ i, 2 * z i = combine u v (-1) 1 i) ∧ ¬ ∃ x y, z = combine u v x y := by
  intro u v c z
  have primitive (w : Vector4) (i j : Fin 4) (hw : w i - w j = 1) : Primitive w := by
    intro d hd
    have h := dvd_sub (hd i) (hd j)
    rw [hw] at h
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp h)
  have hc : content u v = 2 := by decide
  refine ⟨?_, by decide, primitive u 0 2 (by decide), primitive v 0 2 (by decide),
    primitive c 1 0 (by decide), by decide, hc, ?_, by decide, ?_⟩
  · funext i
    fin_cases i <;> decide
  · rw [← content_eq_one_iff, hc]
    decide
  · rintro ⟨x, y, he⟩
    have h := congrFun he 1
    simp [z, u, v, combine] at h
    omega

end Max.Arithmetic.FourLogMinors
