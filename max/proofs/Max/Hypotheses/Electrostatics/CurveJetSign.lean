import Max.Hypotheses.Electrostatics.CurveJet

/-! # A sign obstruction for exceptional Coulomb arcs

Assume every charge is nonzero, at most three are negative, and the
potential is nonpositive. Then the signed fourth moment of the logarithmic
distance rates is nonnegative. Equality places all rate and bend pairs
on a common, possibly degenerate conic.
-/

namespace Max.Hypotheses.Electrostatics.CurveJet

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {u b g : ι → ℝ}

/-- Every nonpositive signed square vanishing at the negative sites
vanishes at all active sites. -/
theorem zero_of_signed_square (active : ∀ i, u i ≠ 0) (f : ι → ℝ)
    (hz : ∀ i, u i < 0 → f i = 0) (hn : ∑ i, u i * f i ^ 2 ≤ 0) :
    ∀ i, f i = 0 := by
  have pos (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ u i * f i ^ 2 := by
    rcases le_or_gt 0 (u i) with h | h
    · exact mul_nonneg h (sq_nonneg _)
    · simp [hz i h]
  have zero := (Finset.sum_eq_zero_iff_of_nonneg pos).mp (hn.antisymm (Finset.sum_nonneg pos))
  intro i
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (zero i (Finset.mem_univ i))).resolve_left (active i))

/-- Four columns restricted to at most three sites must have a relation. -/
theorem relation_on_negative (few : Fintype.card {i // u i < 0} ≤ 3) (f h k : ι → ℝ) :
    ∃ A B C D : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0) ∧
      ∀ i, u i < 0 → A + B * f i + C * h i + D * k i = 0 := by
  let v : Fin 4 → {i // u i < 0} → ℝ :=
    ![fun _ => 1, fun i => f i, fun i => h i, fun i => k i]
  have dep : ¬LinearIndependent ℝ v := by
    intro hv
    have hc := hv.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi] at hc
    omega
  obtain ⟨a, ha, j, hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨a 0, a 1, a 2, a 3, ?_, ?_⟩
  · by_contra! hz
    apply hj
    fin_cases j
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2.1
    · exact hz.2.2.2
  · intro i hi
    have e := congrFun ha ⟨i, hi⟩
    simpa [v, Fin.sum_univ_four] using e

/-- Gram identity for the columns 1, b, g and b². The final coefficient
is positive definite in C and D. -/
theorem Moments.gram (h : Moments u b g) (A B C D : ℝ) :
    ∑ i, u i * (A + B * b i + C * g i + D * b i ^ 2) ^ 2 =
      A ^ 2 * (∑ i, u i) + (56 * C ^ 2 + (7 * C + 3 * D) ^ 2) / 9 * fourth u b := by
  calc
    _ = A ^ 2 * (∑ i, u i) + (2*A*B) * (∑ i, u i * b i) +
          (B^2 + 2*A*D) * (∑ i, u i * b i ^ 2) + (2*B*D) * (∑ i, u i * b i ^ 3) +
          (2*A*C) * (∑ i, u i * g i) + (2*B*C) * (∑ i, u i * b i * g i) +
          (2*C*D) * (∑ i, u i * b i ^ 2 * g i) + C^2 * (∑ i, u i * g i ^ 2) +
          D^2 * fourth u b := by
      simp only [fourth, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [h.first, h.second, h.third, h.mean, h.mixed, h.quadratic, h.square]
      ring

private theorem fourth_eq_zero_of_affine {A B : ℝ} (h : Moments u b g)
    (nz : A ≠ 0 ∨ B ≠ 0) (eq : ∀ i, A + B * b i = 0) :
    fourth u b = 0 := by
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · simp [fourth]
  obtain ⟨j⟩ := hnonempty
  have hb : B ≠ 0 := by
    intro he
    have ha : A = 0 := by simpa [he] using eq j
    simp [ha, he] at nz
  have same (i : ι) : b i = b j :=
    mul_left_cancel₀ hb (add_left_cancel ((eq i).trans (eq j).symm))
  calc
    fourth u b = b j ^ 2 * ∑ i, u i * b i ^ 2 := by
      rw [fourth, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [same i]
      ring
    _ = 0 := by rw [h.second, mul_zero]

/-- For nonzero masses with nonpositive sum and at most three negative
entries, a nonpositive fourth moment forces a relation at every site. -/
theorem Moments.rigidity (h : Moments u b g) (active : ∀ i, u i ≠ 0)
    (few : Fintype.card {i // u i < 0} ≤ 3) (level : ∑ i, u i ≤ 0)
    (hn : fourth u b ≤ 0) :
    fourth u b = 0 ∧ ∃ A B C D : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0) ∧
      ∀ i, A + B * b i + C * g i + D * b i ^ 2 = 0 := by
  obtain ⟨A, B, C, D, nz, hneg⟩ := relation_on_negative few b g (fun i => b i ^ 2)
  have e := h.gram A B C D
  have hA := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) level
  have hC : 0 ≤ (56 * C ^ 2 + (7 * C + 3 * D) ^ 2) / 9 := by positivity
  have le := e.le.trans (add_nonpos hA (mul_nonpos_of_nonneg_of_nonpos hC hn))
  have he := zero_of_signed_square active _ hneg le
  refine ⟨?_, A, B, C, D, nz, he⟩
  rcases hC.eq_or_lt with hz | hp
  · have hc : C = 0 := by nlinarith [sq_nonneg (7 * C + 3 * D)]
    have hd : D = 0 := by rw [hc] at hz; nlinarith
    apply fourth_eq_zero_of_affine (A := A) (B := B) h
    · simpa [hc, hd] using nz
    · simpa [hc, hd] using he
  · have zero : ∑ i, u i * (A + B * b i + C * g i + D * b i ^ 2) ^ 2 = 0 := by simp [he]
    exact hn.antisymm (nonneg_of_mul_nonneg_right (by linarith) hp)

/-- A necessary fourth-order inequality, even without cosphericity. -/
theorem Moments.fourth_nonneg (h : Moments u b g) (active : ∀ i, u i ≠ 0)
    (few : Fintype.card {i // u i < 0} ≤ 3) (level : ∑ i, u i ≤ 0) :
    0 ≤ fourth u b :=
  le_of_not_gt fun hn => hn.ne (h.rigidity active few level hn.le).1

/-- At zero potential, any such dependence also forces equality, regardless
of the number of sites of either sign. -/
theorem Moments.fourth_eq_zero_of_relation (h : Moments u b g) (level : ∑ i, u i = 0)
    {A B C D : ℝ} (nz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0)
    (eq : ∀ i, A + B * b i + C * g i + D * b i ^ 2 = 0) :
    fourth u b = 0 := by
  have e := h.gram A B C D
  simp only [eq, level, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Finset.sum_const_zero,
    zero_add] at e
  rcases mul_eq_zero.mp e.symm with hz | hz
  · have hc : C = 0 := by nlinarith [sq_nonneg (7 * C + 3 * D)]
    have hd : D = 0 := by rw [hc] at hz; nlinarith
    apply fourth_eq_zero_of_affine (A := A) (B := B) h
    · simpa [hc, hd] using nz
    · simpa [hc, hd] using eq
  · exact hz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {γ : ℝ → V} {t : ℝ} {x : V}

theorem mass_ne_zero (he : Exceptional p q x) (active : ∀ i, q i ≠ 0) (i : ι) :
    mass p q x i ≠ 0 :=
  div_ne_zero (active i) (dist_ne_zero.mpr (he.1.1 i))

theorem negative_count (he : Exceptional p q x) :
    Fintype.card {i // mass p q x i < 0} = Fintype.card {i // q i < 0} := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun i => by
    rw [mass, div_lt_iff₀ (dist_pos.mpr (he.1.1 i)), zero_mul]

/-- A tangent-only obstruction. The fourth signed sum
`∑ qᵢ ⟨x − pᵢ, v⟩⁴ / dᵢ⁹` cannot be negative under these sign conditions. -/
theorem Arc.fourth_nonneg (h : Arc p q γ t) (active : ∀ i, q i ≠ 0)
    (few : Fintype.card {i // q i < 0} ≤ 3) (level : Kelvin.potential p q (γ t) ≤ 0) :
    0 ≤ fourth (mass p q (γ t)) (rate p (γ t) (deriv γ t)) := by
  have he := (Filter.Eventually.self_of_nhds h).1
  exact h.moments.fourth_nonneg (mass_ne_zero he active) ((negative_count he).le.trans few) level

/-- At zero potential with all charges nonzero and at most three negative,
the four jet columns are dependent exactly when the fourth moment vanishes. -/
theorem Arc.fourth_eq_zero_iff (h : Arc p q γ t) (active : ∀ i, q i ≠ 0)
    (few : Fintype.card {i // q i < 0} ≤ 3) (level : Kelvin.potential p q (γ t) = 0) :
    fourth (mass p q (γ t)) (rate p (γ t) (deriv γ t)) = 0 ↔
      ∃ A B C D : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0) ∧
        ∀ i, A + B * rate p (γ t) (deriv γ t) i +
          C * bend p (γ t) (deriv γ t) (deriv (deriv γ) t) i +
          D * rate p (γ t) (deriv γ t) i ^ 2 = 0 := by
  have he := (Filter.Eventually.self_of_nhds h).1
  constructor
  · exact fun hz => (h.moments.rigidity (mass_ne_zero he active)
      ((negative_count he).le.trans few) level.le hz.le).2
  · rintro ⟨_, _, _, _, nz, eq⟩
    exact h.moments.fourth_eq_zero_of_relation level nz eq

end
end Max.Hypotheses.Electrostatics.CurveJet
