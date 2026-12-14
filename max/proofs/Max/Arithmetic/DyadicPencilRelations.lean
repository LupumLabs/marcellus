import Max.Arithmetic.DyadicDeletionJets

/-! Polynomial relations of the two marked columns under a change of order. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial

set_option autoImplicit false

noncomputable section

variable (n : ℕ) (h : ℤ)

/-- The two filters act in translation minus one. -/
def pair (F G : ℤ[X]) : Q n h :=
  reduce n h (act n h F (generator n h 1 0) + act n h G (generator n h 2 0))

theorem pair_add (F G A B : ℤ[X]) :
    pair n h (F + A) (G + B) = pair n h F G + pair n h A B := by
  rw [pair, act_add, act_add, add_add_add_comm, map_add]
  rfl

theorem pair_even (F G A B : ℤ[X]) :
    pair n h (F + 2 * A) (G + 2 * B) = pair n h F G := by
  rw [pair_add, two_mul, two_mul, pair_add, double_zero, add_zero]

theorem pair_shift (F G : ℤ[X]) (k : ℕ) :
    pair n h (X ^ k * F) (X ^ k * G) = (delta n h ^ k) (pair n h F G) := by
  rw [pair, act_mul, act_mul, act_pow, act_pow, ← map_add, step_pow_reduce]
  rfl

theorem pair_constants (a b : ℤ) :
    pair n h (C a) (C b) = a • alpha n h + b • beta n h := by
  simp [pair, act, alpha, beta, residue]

/-- The three branch cofactors are R, D and E, with the first sign reversed. -/
def ExactPair (F G : ℤ[X]) : Prop :=
  ∃ R D E : ℤ[X],
    C h * F = (X - 8) ^ n * D + X ^ n * R ∧
    C h ^ 2 * G = (X - 80) ^ n * E - 2 * ((X - 8) ^ n * D) - X ^ n * R

theorem pair_zero_iff (F G : ℤ[X]) :
    pair n h F G = 0 ↔ ∃ A B, ExactPair n h (F - 2 * A) (G - 2 * B) := by
  constructor
  · intro hz
    obtain ⟨P, A, B, hr⟩ := relation_rep n h _ hz
    have he := (((act_generator n h 1 F).add (act_generator n h 2 G)).eq_iff hr).mp rfl
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    simp (config := { decide := true }) [node, marked, weight] at h₀ h₁ h₂
    obtain ⟨R, rfl⟩ : X ^ n ∣ P := by simpa using h₀
    obtain ⟨D, hd⟩ := h₁
    obtain ⟨E, ht⟩ := h₂
    refine ⟨A, B, R, D, E, ?_, ?_⟩
    · simp
      linear_combination hd
    · simp
      linear_combination ht - 2 * hd
  · rintro ⟨A, B, R, D, E, hd, he⟩
    have ht : act n h (F - 2 * A) (generator n h 1 0) +
        act n h (G - 2 * B) (generator n h 2 0) =
        act n h (X ^ n * R) (generator n h 0 0) := by
      apply Subtype.ext
      apply (((act_generator n h 1 _).add (act_generator n h 2 _)).eq_iff
        (value_rep n h _)).mpr
      intro j
      fin_cases j <;> simp (config := { decide := true }) [node, weight]
      · refine ⟨D, ?_⟩
        simp at hd
        linear_combination hd
      · refine ⟨E, ?_⟩
        simp at hd he
        linear_combination he + 2 * hd
    have hp := pair_even n h (F - 2 * A) (G - 2 * B) A B
    rw [sub_add_cancel, sub_add_cancel] at hp
    rw [hp, pair, ht, act_value_zero]

variable {h} {n t : ℕ}

private theorem strip_constant {a : ℤ} {F : ℤ[X]} (hd : C a ∣ X ^ t * F) :
    C a ∣ F := by
  rw [C_dvd_iff_dvd_coeff] at hd ⊢
  intro i
  simpa only [coeff_X_pow_mul] using hd (i + t)

/-- The first and second differences have the two required even factors. -/
def Returns (h : ℤ) (t : ℕ) : Prop :=
  ∃ u v : ℤ[X], (X - 8) ^ t = X ^ t + 2 * C h * u ∧
    (X - 80) ^ t = X ^ t + 4 * C h * u + 2 * C h ^ 2 * v

private theorem strip_pair (hh : h ≠ 0) (u v r d e F G : ℤ[X])
    (hf : C h * F = (X ^ t + 2 * C h * u) * d + X ^ t * r)
    (hg : C h ^ 2 * G = (X ^ t + 4 * C h * u + 2 * C h ^ 2 * v) * e -
      2 * ((X ^ t + 2 * C h * u) * d) - X ^ t * r) :
    ∃ A B F₀ G₀ : ℤ[X], F = X ^ t * F₀ + 2 * A ∧ G = X ^ t * G₀ + 2 * B ∧
      C h * F₀ = d + r ∧ C h ^ 2 * G₀ = e - 2 * d - r := by
  have hc := C_ne_zero.mpr hh
  obtain ⟨F₀, hf₀⟩ : C h ∣ d + r := by
    apply strip_constant (t := t)
    refine ⟨F - 2 * u * d, ?_⟩
    linear_combination -hf
  obtain ⟨w, hw⟩ : C h ∣ e - d := by
    apply strip_constant (t := t)
    refine ⟨C h * G + F - 4 * u * e - 2 * C h * v * e + 2 * u * d, ?_⟩
    linear_combination -hg - hf
  obtain ⟨G₀, hg₀⟩ : C h ^ 2 ∣ e - 2 * d - r := by
    rw [← map_pow]
    apply strip_constant (t := t)
    rw [map_pow]
    refine ⟨G - 4 * u * w - 2 * v * e, ?_⟩
    linear_combination -hg - 4 * C h * u * hw
  refine ⟨u * d, 2 * u * w + v * e, F₀, G₀, ?_, ?_, hf₀.symm, hg₀.symm⟩
  · apply mul_left_cancel₀ hc
    linear_combination hf + X ^ t * hf₀
  · apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    linear_combination hg + X ^ t * hg₀ + 4 * C h * u * hw

private theorem ExactPair.strip (hh : h ≠ 0) (ht : Returns h t) {F G : ℤ[X]}
    (hz : ExactPair (t + n) h F G) :
    ∃ A B F₀ G₀ : ℤ[X], F = X ^ t * F₀ + 2 * A ∧ G = X ^ t * G₀ + 2 * B ∧
      ExactPair n h F₀ G₀ := by
  obtain ⟨u, v, hu, hv⟩ := ht
  obtain ⟨R, D, E, hf, hg⟩ := hz
  simp only [pow_add, hu, hv, mul_assoc] at hf hg
  obtain ⟨A, B, F₀, G₀, h₁, h₂, h₃, h₄⟩ := strip_pair (t := t) hh u v
    (X ^ n * R) ((X - 8) ^ n * D) ((X - 80) ^ n * E) F G
    (by simpa only [mul_assoc] using hf) (by simpa only [mul_assoc] using hg)
  exact ⟨A, B, F₀, G₀, h₁, h₂, R, D, E, h₃, h₄⟩

private theorem ExactPair.lift (ht : Returns h t) {F G : ℤ[X]}
    (hz : ExactPair n h F G) :
    ∃ A B : ℤ[X], ExactPair (t + n) h (X ^ t * F + 2 * A) (X ^ t * G + 2 * B) := by
  obtain ⟨u, v, hu, hv⟩ := ht
  obtain ⟨R, D, E, hf, hg⟩ := hz
  refine ⟨u * ((X - 8) ^ n * D), 2 * u * (C h * G + F) + v * ((X - 80) ^ n * E),
    R, D, E, ?_, ?_⟩
  · rw [pow_add, pow_add, hu]
    linear_combination X ^ t * hf
  · simp only [pow_add, hu, hv]
    linear_combination X ^ t * hg + 4 * C h * u * (hg + hf)

theorem ExactPair.zero {F G : ℤ[X]} (hz : ExactPair n h F G) : pair n h F G = 0 := by
  rw [pair_zero_iff]
  exact ⟨0, 0, by simpa using hz⟩

/-- All binary relations shift by exactly t, including relations mixing
different powers of the two marked generators. -/
theorem pair_return (hh : h ≠ 0) (ht : Returns h t) (F G : ℤ[X]) :
    pair (t + n) h F G = 0 ↔
      ∃ A B F₀ G₀ : ℤ[X], F = X ^ t * F₀ + 2 * A ∧ G = X ^ t * G₀ + 2 * B ∧
        pair n h F₀ G₀ = 0 := by
  constructor
  · intro hz
    obtain ⟨A, B, he⟩ := (pair_zero_iff _ _ _ _).mp hz
    obtain ⟨U, W, F₀, G₀, hf, hg, hl⟩ := he.strip hh ht
    refine ⟨U + A, W + B, F₀, G₀, ?_, ?_, hl.zero⟩
    · linear_combination hf
    · linear_combination hg
  · rintro ⟨A, B, F₀, G₀, rfl, rfl, hz⟩
    obtain ⟨U, W, he⟩ := (pair_zero_iff _ _ _ _).mp hz
    obtain ⟨D, E, hl⟩ := he.lift ht
    rw [pair_even, pair_zero_iff]
    refine ⟨X ^ t * U - D, X ^ t * W - E, ?_⟩
    convert hl using 1 <;> ring

private theorem cancel_even {F A : ℤ[X]} (hf : X ^ t * F = 2 * A) : ∃ B : ℤ[X], F = 2 * B := by
  have hd : C (2 : ℤ) ∣ F := strip_constant (t := t) ⟨A, by simpa using hf⟩
  rw [C_ofNat] at hd
  exact hd

theorem pair_return_shift (hh : h ≠ 0) (ht : Returns h t) (F G : ℤ[X]) :
    (delta (t + n) h ^ t) (pair (t + n) h F G) = 0 ↔ pair n h F G = 0 := by
  rw [← pair_shift, pair_return hh ht]
  constructor
  · rintro ⟨A, B, F₀, G₀, hf, hg, hz⟩
    obtain ⟨U, hu⟩ := cancel_even (F := F - F₀) (t := t) (A := A) (by linear_combination hf)
    obtain ⟨W, hw⟩ := cancel_even (F := G - G₀) (t := t) (A := B) (by linear_combination hg)
    rw [show F = F₀ + 2 * U by linear_combination hu,
      show G = G₀ + 2 * W by linear_combination hw, pair_even, hz]
  · intro hz
    exact ⟨0, 0, F, G, by simp, by simp, hz⟩

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
