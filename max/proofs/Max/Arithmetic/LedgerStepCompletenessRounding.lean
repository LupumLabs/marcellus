import Max.Arithmetic.LedgerStepCompleteness

/-!
# Rounding an exact factor of a shifted form

`dominant_of_rounding` is a statement about rational matrices, separate from the word bounds of
`check`. Let `W - τ I = L diag(d) Lᵀ` with `0 ≤ d k ≤ δ` and `|L i k| ≤ Λ`. Let `L'` be within `η`
of `L` entrywise, with a last column that vanishes off the diagonal, and let `d' ≤ d` with
`d k - d' k ≤ θ` except in the last coordinate, where `d'` is unrestricted below `d`, for instance
zero. If `n ^ 2 * (δ * (2 Λ η + η ^ 2) + (Λ + η) ^ 2 * θ) ≤ τ` and `0 ≤ θ`, every row of
`E = W - L' diag(d') L'ᵀ` is diagonally dominant, so its diagonal is nonnegative. With `L'` rounded
to the nearest multiple of `1 / q` and `d'` rounded down to a multiple of `1 / p`, take
`η = 1 / (2 q)` and `θ = 1 / p`. Whether the cleared replay fits in `2 ^ 512` is not addressed.

A margin of `1 / (256 q)` is not enough, for the dominance test alone. `boundary_rows` is uniform in
the cap:
for `q ≥ 2`, `b = (2q + 1) / (4q)` and `γ ≤ b ^ 2 + 1 / (32 q)`, no slope `k / m` with `0 < m ≤ q`
and no `u ≥ 0` meet both row conditions of dominance. `boundary_family`: for every cap `q ≥ 2`,
`W = [[1, b], [b, b ^ 2 + 1 / (32 q)]]` has `W - τ I = L diag(d) Lᵀ` with `τ = 1 / (256 q)`, `L`
unit lower with entries at most 1 and `0 ≤ d ≤ 1`, so `W` is positive definite and every hypothesis
of `dominant_of_rounding` with `n = 2` and `δ = Λ = 1` holds except the margin; yet no unit lower
`L'` whose subdiagonal entry has a denominator at most `q`, with any `d' ≥ 0`, leaves a diagonally
dominant residual. Hence, for `n = 2` and `δ = Λ = 1`, the margin `τ = 1 / (256 q)` does not
guarantee a dominant residual with lower denominators at most `q`, while `dominant_of_rounding`
with `η = 1 / (2 q)` and `θ = 1 / q` guarantees one from the margin
`4 * ((1 / q + 1 / (4 q ^ 2)) + (1 + 1 / (2 q)) ^ 2 / q)`, about `8 / q`.

At the fixed cap `N = 2 ^ 64 - 1` the model replays an instance. `boundary` decodes to
`W = [[1, b], [b, γ]]` with `b = (2N + 1) / (4N)` and `γ` the least multiple of `1 / (64 N)` above
`b ^ 2`, plus `1 / (64 N)`. By `boundary_definite`, `1 / (64 N) < γ - b ^ 2 ≤ 2 / (64 N)`, so `W`
is positive definite, and its second row is not diagonally dominant. `boundary_shifted`:
`W - τ I = L diag(d) Lᵀ` with `τ = 1 / (256 N)`, `L` unit lower with entries at most 1 and
`0 ≤ d ≤ 1`. `boundary_refused`: for every lower table whose denominator is at most `N`, and every
pivot table, `check` does not accept the tables of `boundary`; the proof applies `boundary_rows`.
`boundary_raised_accepted`: `boundaryRaised`, with `γ - b ^ 2` raised to about `32 / (64 N)`, is
accepted with `L = [[1, 0], [1/2, 1]]`, `d = ((N-1)/N, 0)`, a factor that leaves a nonzero
residual.
-/

namespace Max.LedgerStepReplay

open Matrix

set_option autoImplicit false

section Rounding

variable {n : ℕ}

/-- The entries of `L diag(d) Lᵀ`. -/
theorem factor_apply (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (i j : Fin n) :
    (L * diagonal d * Lᵀ) i j = ∑ k, L i k * d k * L j k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Let `W - τ I = L diag(d) Lᵀ` over `ℚ` with `0 ≤ d k ≤ δ` and `|L i k| ≤ Λ` for all `i`, `k`. Let
`|L' i k - L i k| ≤ η` for all `i`, `k`, with `L' i k = 0` for `k` the last coordinate and `i ≠ k`.
Let `d' k ≤ d k` for all `k`, and `d k - d' k ≤ θ` for every `k` but the last, with `0 ≤ θ`. If
`n ^ 2 * (δ * (2 * Λ * η + η ^ 2) + (Λ + η) ^ 2 * θ) ≤ τ`, then row `i` of
`W - L' diag(d') L'ᵀ` is diagonally dominant. -/
theorem dominant_of_rounding (W L L' : Matrix (Fin n) (Fin n) ℚ) (d d' : Fin n → ℚ)
    {τ η θ Λ δ : ℚ}
    (exact : W - τ • (1 : Matrix (Fin n) (Fin n) ℚ) = L * diagonal d * Lᵀ)
    (pivots : ∀ k, 0 ≤ d k ∧ d k ≤ δ) (entries : ∀ i k, |L i k| ≤ Λ)
    (near : ∀ i k, |L' i k - L i k| ≤ η) (below : ∀ k, d' k ≤ d k)
    (close : ∀ k : Fin n, k.val + 1 < n → d k - d' k ≤ θ) (spread : 0 ≤ θ)
    (last : ∀ i k : Fin n, k.val + 1 = n → i ≠ k → L' i k = 0)
    (margin : (n : ℚ) ^ 2 * (δ * (2 * Λ * η + η ^ 2) + (Λ + η) ^ 2 * θ) ≤ τ) (i : Fin n) :
    ∑ j, (if i = j then 0 else |(W - L' * diagonal d' * L'ᵀ) i j|) ≤
      (W - L' * diagonal d' * L'ᵀ) i i := by
  set E := W - L' * diagonal d' * L'ᵀ
  set X := 2 * Λ * η + η ^ 2
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (entries i i)
  have hη : 0 ≤ η := (abs_nonneg _).trans (near i i)
  have hδ : 0 ≤ δ := (pivots i).1.trans (pivots i).2
  have hX : 0 ≤ X := by positivity
  have primed (a k : Fin n) : |L' a k| ≤ Λ + η := by
    have := abs_add_le (L' a k - L a k) (L a k)
    rw [sub_add_cancel] at this
    linarith [near a k, entries a k]
  have entry (a b : Fin n) : E a b = (if a = b then τ else 0) +
      ∑ k, d k * (L a k * L b k - L' a k * L' b k) +
      ∑ k, L' a k * (d k - d' k) * L' b k := by
    have w : W a b = τ * (1 : Matrix (Fin n) (Fin n) ℚ) a b + ∑ k, L a k * d k * L b k := by
      rw [← factor_apply, ← exact]
      simp
    simp only [E, Matrix.sub_apply, factor_apply, w, Matrix.one_apply]
    have : ∑ k, L a k * d k * L b k - ∑ k, L' a k * d' k * L' b k =
        ∑ k, d k * (L a k * L b k - L' a k * L' b k) + ∑ k, L' a k * (d k - d' k) * L' b k := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    split_ifs <;> linarith
  have first (a b k : Fin n) : |d k * (L a k * L b k - L' a k * L' b k)| ≤ δ * X := by
    have split : L a k * L b k - L' a k * L' b k = -((L' a k - L a k) * L b k +
        L a k * (L' b k - L b k) + (L' a k - L a k) * (L' b k - L b k)) := by ring
    rw [abs_mul, split, abs_neg]
    have h₁ := abs_add_le ((L' a k - L a k) * L b k + L a k * (L' b k - L b k))
      ((L' a k - L a k) * (L' b k - L b k))
    have h₂ := abs_add_le ((L' a k - L a k) * L b k) (L a k * (L' b k - L b k))
    have p₁ : |(L' a k - L a k) * L b k| ≤ η * Λ := by
      rw [abs_mul]; exact mul_le_mul (near a k) (entries b k) (abs_nonneg _) hη
    have p₂ : |L a k * (L' b k - L b k)| ≤ Λ * η := by
      rw [abs_mul]; exact mul_le_mul (entries a k) (near b k) (abs_nonneg _) hΛ
    have p₃ : |(L' a k - L a k) * (L' b k - L b k)| ≤ η * η := by
      rw [abs_mul]; exact mul_le_mul (near a k) (near b k) (abs_nonneg _) hη
    have inner : |(L' a k - L a k) * L b k + L a k * (L' b k - L b k) +
        (L' a k - L a k) * (L' b k - L b k)| ≤ X := by
      simp only [X]; nlinarith
    rw [abs_of_nonneg (pivots k).1]
    exact mul_le_mul (pivots k).2 inner (abs_nonneg _) hδ
  have second (a b k : Fin n) (ne : a ≠ b) :
      |L' a k * (d k - d' k) * L' b k| ≤ (Λ + η) ^ 2 * θ := by
    by_cases final : k.val + 1 = n
    · have zero : L' a k * L' b k = 0 := by
        by_cases ha : a = k
        · subst ha
          rw [last b a final (Ne.symm ne), mul_zero]
        · rw [last a k final ha, zero_mul]
      have : L' a k * (d k - d' k) * L' b k = (d k - d' k) * (L' a k * L' b k) := by ring
      rw [this, zero, mul_zero, abs_zero]
      positivity
    · have small : d k - d' k ≤ θ := close k (by omega)
      have nonneg : 0 ≤ d k - d' k := sub_nonneg.mpr (below k)
      rw [abs_mul, abs_mul, abs_of_nonneg nonneg]
      have hb := primed b k
      have ha := primed a k
      calc |L' a k| * (d k - d' k) * |L' b k| ≤ (Λ + η) * θ * (Λ + η) := by
            gcongr
        _ = (Λ + η) ^ 2 * θ := by ring
  have card : (Finset.univ : Finset (Fin n)).card = n := by simp
  have sum_first (a b : Fin n) :
      |∑ k, d k * (L a k * L b k - L' a k * L' b k)| ≤ n * (δ * X) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ _ (δ * X) (fun k _ => first a b k)
    rw [card, nsmul_eq_mul] at this
    exact this
  have sum_second (a b : Fin n) (ne : a ≠ b) :
      |∑ k, L' a k * (d k - d' k) * L' b k| ≤ n * ((Λ + η) ^ 2 * θ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ _ ((Λ + η) ^ 2 * θ)
      (fun k _ => second a b k ne)
    rw [card, nsmul_eq_mul] at this
    exact this
  set B := (n : ℚ) * (δ * X) + n * ((Λ + η) ^ 2 * θ)
  have off (j : Fin n) (ne : i ≠ j) : |E i j| ≤ B := by
    rw [entry, if_neg ne, zero_add]
    exact (abs_add_le _ _).trans (add_le_add (sum_first i j) (sum_second i j ne))
  have diag : τ - n * (δ * X) ≤ E i i := by
    rw [entry, if_pos rfl]
    have lower := neg_abs_le (∑ k, d k * (L i k * L i k - L' i k * L' i k))
    have square : 0 ≤ ∑ k, L' i k * (d k - d' k) * L' i k :=
      Finset.sum_nonneg fun k _ => by
        have : L' i k * (d k - d' k) * L' i k = (d k - d' k) * (L' i k) ^ 2 := by ring
        rw [this]
        exact mul_nonneg (sub_nonneg.mpr (below k)) (sq_nonneg _)
    linarith [sum_first i i]
  have count : ∑ j, (if i = j then (0 : ℚ) else B) = (n - 1) * B := by
    have : ∑ j, (if i = j then (0 : ℚ) else B) = ∑ j : Fin n, B - ∑ j, (if i = j then B else 0) :=
      by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [this, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_const, card, nsmul_eq_mul]
    ring
  have bounded : ∑ j, (if i = j then 0 else |E i j|) ≤ ∑ j, (if i = j then (0 : ℚ) else B) :=
    Finset.sum_le_sum fun j _ => by
      split_ifs with h
      · exact le_rfl
      · exact off j h
  have positive_n : (1 : ℚ) ≤ n := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this
  have total : (n - 1) * B ≤ τ - n * (δ * X) := by
    have h₁ : 0 ≤ (Λ + η) ^ 2 * θ := by positivity
    have h₂ : (n - 1) * B + n * (δ * X) =
        (n : ℚ) ^ 2 * (δ * X) + (n - 1) * n * ((Λ + η) ^ 2 * θ) := by
      simp only [B]; ring
    have h₃ : (n - 1) * n * ((Λ + η) ^ 2 * θ) ≤ (n : ℚ) ^ 2 * ((Λ + η) ^ 2 * θ) := by
      have : (n - 1) * (n : ℚ) ≤ n ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this h₁
    have h₄ : (n : ℚ) ^ 2 * (δ * X + (Λ + η) ^ 2 * θ) ≤ τ := margin
    nlinarith
  calc ∑ j, (if i = j then 0 else |E i j|) ≤ (n - 1) * B := count ▸ bounded
    _ ≤ τ - n * (δ * X) := total
    _ ≤ E i i := diag

end Rounding

section Slope

/-- Let `q ≥ 2`, `b = (2q + 1) / (4q)` and `γ ≤ b ^ 2 + 1 / (32 q)`. For every slope `l = k / m`
with an integer `k` and `0 < m ≤ q`, and every `u ≥ 0`, the two row conditions
`|b - u l| ≤ 1 - u` and `|b - u l| ≤ γ - l u l` fail together. These are the dominance conditions
of `[[1, b], [b, γ]] - L diag(u, d₁) Lᵀ` with `L = [[1, 0], [l, 1]]`, after dropping `d₁ ≥ 0` from
the second. -/
theorem boundary_rows (q : ℕ) (hq : 2 ≤ q) (k : ℤ) (m : ℕ) (hm : 0 < m) (hmq : m ≤ q)
    {b γ l u : ℚ} (hb : b = (2 * q + 1) / (4 * q)) (hγ : γ ≤ b ^ 2 + 1 / (32 * q))
    (hl : l = k / m) (hu : 0 ≤ u) (row0 : |b - u * l| ≤ 1 - u)
    (row1 : |b - u * l| ≤ γ - l * u * l) : False := by
  have Q : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have m_pos : (0 : ℚ) < m := by exact_mod_cast hm
  have m_le : (m : ℚ) ≤ q := by exact_mod_cast hmq
  set e : ℚ := 1 / (4 * q)
  have e_pos : 0 < e := by positivity
  have e_le : e ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb' : b = 1 / 2 + e := by rw [hb]; simp only [e]; field_simp; ring
  have hγ' : γ ≤ (1 / 2 + e) ^ 2 + e / 8 := by
    have : 1 / (32 * (q : ℚ)) = e / 8 := by simp only [e]; field_simp; ring
    rw [← hb', ← this]; exact hγ
  have below_b : γ < b := by rw [hb']; nlinarith
  have below_mid : γ < (3 * b - 1) / 2 := by rw [hb']; nlinarith
  have below_next : γ < (1 / 2 + 2 * e) * b := by rw [hb']; nlinarith
  have b_le : b ≤ 1 := by rw [hb']; linarith
  rcases le_or_gt k 0 with nonpos | pos
  · have l_nonpos : l ≤ 0 := by
      rw [hl]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast nonpos) m_pos.le
    have : b ≤ |b - u * l| := by
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    nlinarith [mul_self_nonneg l, mul_nonneg hu (mul_self_nonneg l)]
  · rcases le_or_gt (2 * k) (m : ℤ) with half | above
    · have l_pos : 0 < l := by rw [hl]; exact div_pos (by exact_mod_cast pos) m_pos
      have l_half : l ≤ 1 / 2 := by
        rw [hl, div_le_iff₀ m_pos]
        have : (2 * k : ℚ) ≤ m := by exact_mod_cast half
        linarith
      have r0 : u * (1 - l) ≤ 1 - b := by
        have := le_abs_self (b - u * l); linarith
      have r1 : b - u * l * (1 - l) ≤ γ := by
        have := le_abs_self (b - u * l); nlinarith
      have h2 : l * (u * (1 - l)) ≤ l * (1 - b) := mul_le_mul_of_nonneg_left r0 l_pos.le
      have h3 : l * (1 - b) ≤ 1 / 2 * (1 - b) := mul_le_mul_of_nonneg_right l_half (by linarith)
      have : u * l * (1 - l) = l * (u * (1 - l)) := by ring
      linarith
    · have step : (m : ℚ) + 1 ≤ 2 * k := by
        have : (m : ℤ) + 1 ≤ 2 * k := above
        exact_mod_cast this
      have l_ge : 1 / 2 + 2 * e ≤ l := by
        have bound : 2 * e ≤ 1 / (2 * m) := by
          rw [show 2 * e = 1 / (2 * q) by simp only [e]; field_simp; ring]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have : 1 / 2 + 1 / (2 * (m : ℚ)) ≤ l := by
          rw [hl, le_div_iff₀ m_pos]
          have expand : (1 / 2 + 1 / (2 * (m : ℚ))) * m = m / 2 + 1 / 2 := by
            field_simp
          linarith
        linarith
      have tl : 0 ≤ u * l := mul_nonneg hu (by linarith)
      have key : (1 / 2 + 2 * e) * b ≤ l * (u * l) + |b - u * l| := by
        rcases le_or_gt (u * l) b with small | large
        · rw [abs_of_nonneg (by linarith)]
          nlinarith
        · rw [abs_of_neg (by linarith)]
          nlinarith
      have : l * u * l = l * (u * l) := by ring
      linarith

/-- For every cap `q ≥ 2`, let `b = (2q + 1) / (4q)` and `W = [[1, b], [b, b ^ 2 + 1 / (32 q)]]`.
With `τ = 1 / (256 q)`, `W - τ I = L diag(d) Lᵀ` for a unit lower `L` with entries at most `1`
and `0 ≤ d ≤ 1`, so `W` is positive definite. Yet for every unit lower
`L' = [[1, 0], [k / m, 1]]` with an integer `k` and `0 < m ≤ q`, and every `u, d₁ ≥ 0`, some row
of `W - L' diag(u, d₁) L'ᵀ` is not diagonally dominant. -/
theorem boundary_family (q : ℕ) (hq : 2 ≤ q) :
    let b : ℚ := (2 * q + 1) / (4 * q)
    let W : Matrix (Fin 2) (Fin 2) ℚ := !![1, b; b, b ^ 2 + 1 / (32 * q)]
    (∃ (L : Matrix (Fin 2) (Fin 2) ℚ) (d : Fin 2 → ℚ),
      W - (1 / (256 * q) : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) = L * diagonal d * Lᵀ ∧
        L 0 0 = 1 ∧ L 0 1 = 0 ∧ L 1 1 = 1 ∧ (∀ i k, |L i k| ≤ 1) ∧ ∀ k, 0 ≤ d k ∧ d k ≤ 1) ∧
      ∀ (k : ℤ) (m : ℕ), 0 < m → m ≤ q → ∀ u d₁ : ℚ, 0 ≤ u → 0 ≤ d₁ →
        ¬ ∀ i, ∑ j, (if i = j then 0 else
            |(W - !![1, 0; (k : ℚ) / m, 1] * diagonal ![u, d₁] * (!![1, 0; (k : ℚ) / m, 1])ᵀ) i j|)
          ≤ (W - !![1, 0; (k : ℚ) / m, 1] * diagonal ![u, d₁] *
            (!![1, 0; (k : ℚ) / m, 1])ᵀ) i i := by
  intro b W
  have Q : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have b_val : b = 1 / 2 + 1 / (4 * q) := by simp only [b]; field_simp; ring
  have b_pos : 0 < b := by rw [b_val]; positivity
  have b_le : b ≤ 5 / 8 := by
    rw [b_val]
    have : 1 / (4 * (q : ℚ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set τ : ℚ := 1 / (256 * q)
  have τ_pos : 0 < τ := by positivity
  have τ_le : τ ≤ 1 / 512 := by
    simp only [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have gap : 1 / (32 * (q : ℚ)) = 8 * τ := by simp only [τ]; field_simp; ring
  have ne : (1 : ℚ) - τ ≠ 0 := by linarith
  have b2 : b ^ 2 ≤ 25 / 64 := by nlinarith
  refine ⟨⟨!![1, 0; b / (1 - τ), 1], ![1 - τ, b ^ 2 + 1 / (32 * q) - τ - b ^ 2 / (1 - τ)],
    ?_, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · ext i j
    rw [Matrix.sub_apply, factor_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [W] <;> field_simp
    all_goals ring
  · have ratio : b / (1 - τ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have ratio_pos : 0 ≤ b / (1 - τ) := div_nonneg b_pos.le (by linarith)
    intro i k
    fin_cases i <;> fin_cases k <;> simp [abs_of_nonneg ratio_pos, ratio]
  · intro k
    have split : b ^ 2 / (1 - τ) - b ^ 2 = b ^ 2 * τ / (1 - τ) := by field_simp; ring
    have extra : b ^ 2 / (1 - τ) - b ^ 2 ≤ τ := by
      rw [split, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left b2 τ_pos.le]
    have extra' : 0 ≤ b ^ 2 / (1 - τ) - b ^ 2 := by
      rw [split]; exact div_nonneg (by positivity) (by linarith)
    fin_cases k
    · simp; constructor <;> linarith
    · change 0 ≤ b ^ 2 + 1 / (32 * q) - τ - b ^ 2 / (1 - τ) ∧
        b ^ 2 + 1 / (32 * q) - τ - b ^ 2 / (1 - τ) ≤ 1
      rw [gap]
      constructor <;> linarith
  · intro k m hm hmq u d₁ hu hd dominant
    have r0 := dominant 0
    have r1 := dominant 1
    simp only [Fin.sum_univ_two, Matrix.sub_apply, factor_apply, W] at r0 r1
    simp at r0 r1
    have swap : b - (k : ℚ) / m * u = b - u * ((k : ℚ) / m) := by ring
    have cap : ((q : ℚ))⁻¹ * 32⁻¹ = 1 / (32 * q) := by field_simp
    rw [swap, cap] at r1
    exact boundary_rows q hq k m hm hmq rfl le_rfl rfl hu r0 (by linarith)

end Slope

section Boundary

/-- The tables of a step with `W = [[1, b], [b, γ]]`, `b = (2N + 1) / (4N)`,
`γ = 49191317529892137643 / 196765270119568550560` and `N = 2 ^ 64 - 1`: `a = 1`, `h = (1, 1)`,
`c = 7 ^ 22 / 128` and `D` over `N`, with the factor `L = I`, `d = 0`. -/
def boundary : Step where
  dimension := 2
  gram := ⟨[11729463145748964145, 441798380651815670, 441798380651815670,
    11493394877372946517], 1⟩
  residual := ⟨[3541774862152233910080, 133403411502193712944, 133403411502193712944,
    3470492771207687217762], 18446744073709551615⟩
  read := ⟨[1, 1], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 3909821048582988049
  coefficientDenominator := 128
  lower := ⟨[1, 0, 0, 1], 1⟩
  pivots := ⟨[0, 0], 1⟩

/-- For this fixture: the decoded `W`. -/
theorem boundary_form : boundary.form (K := ℚ) =
    !![1, 36893488147419103231 / 73786976294838206460;
      36893488147419103231 / 73786976294838206460,
      49191317529892137643 / 196765270119568550560] := by
  decide +kernel

/-- For this fixture: `0 < D 0 0`, `0 < det D`, `0 ≤ (G - D) 0 0`, `0 ≤ (G - D) 1 1` and
`0 ≤ det (G - D)`, so `0 ≺ D ⪯ G`. -/
theorem boundary_tables :
    let G := boundary.gram.square (K := ℚ) 2
    let D := boundary.residual.square (K := ℚ) 2
    0 < D 0 0 ∧ 0 < D 0 0 * D 1 1 - D 0 1 * D 1 0 ∧ 0 ≤ G 0 0 - D 0 0 ∧ 0 ≤ G 1 1 - D 1 1 ∧
      0 ≤ (G 0 0 - D 0 0) * (G 1 1 - D 1 1) - (G 0 1 - D 0 1) * (G 1 0 - D 1 0) := by
  decide +kernel

/-- For this fixture: `1 / (64 N) < W 1 1 - W 0 1 ^ 2 ≤ 2 / (64 N)` with `64 N =
1180591620717411303360`, and `W 1 1 < W 0 1`, so `W` is positive definite and its second row is
not diagonally dominant. -/
theorem boundary_definite :
    let W : Matrix (Fin 2) (Fin 2) ℚ := boundary.form (K := ℚ)
    1 / 1180591620717411303360 < W 1 1 - W 0 1 ^ 2 ∧
      W 1 1 - W 0 1 ^ 2 ≤ 2 / 1180591620717411303360 ∧ W 0 0 = 1 ∧ W 1 1 < W 0 1 := by
  decide +kernel

/-- For this fixture: `W - τ I = L diag(d) Lᵀ` with `τ = 1 / (256 N)`, `L` unit lower with
entries at most `1` and `0 ≤ d ≤ 1`. -/
theorem boundary_shifted :
    let L : Matrix (Fin 2) (Fin 2) ℚ :=
      !![1, 0; 2361183241434822606784 / 4722366482869645213439, 1]
    let d : Fin 2 → ℚ := ![4722366482869645213439 / 4722366482869645213440,
      10625324586456701728851 / 7433581732843541046371048088978744503806720]
    @id (Matrix (Fin 2) (Fin 2) ℚ) (boundary.form (K := ℚ)) -
          (1 / 4722366482869645213440 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) =
        L * diagonal d * Lᵀ ∧
      (∀ i k, |L i k| ≤ 1) ∧ ∀ k, 0 ≤ d k ∧ d k ≤ 1 := by
  decide +kernel

/-- For every lower table whose denominator is at most `2 ^ 64 - 1`, in particular for every
factor of the public type, and every pivot table, `check` does not accept the tables of
`boundary` with that factor. -/
theorem boundary_refused (lower pivots : Table)
    (grid : (lower.denominator : ℕ) ≤ 18446744073709551615) :
    check { boundary with lower := lower, pivots := pivots } ≠ .ok () := by
  intro accepted
  set t : Step := { boundary with lower := lower, pivots := pivots }
  have form : t.form (K := ℚ) =
      !![1, 36893488147419103231 / 73786976294838206460;
        36893488147419103231 / 73786976294838206460,
        49191317529892137643 / 196765270119568550560] := boundary_form
  let i : Fin t.dimension := ⟨0, by show 0 < 2; omega⟩
  let j : Fin t.dimension := ⟨1, by show 1 < 2; omega⟩
  have ne : i ≠ j := by simp [i, j, Fin.ext_iff]
  have L00 : t.lower.square (K := ℚ) t.dimension i i = 1 := by
    rw [lower_square_of_check accepted i i le_rfl, if_pos rfl]
  have F00 : (t.lower.square (K := ℚ) t.dimension * diagonal (t.pivots.vector t.dimension) *
      (t.lower.square t.dimension)ᵀ : Matrix (Fin t.dimension) (Fin t.dimension) ℚ) i i =
      t.pivots.vector t.dimension i := by
    rw [factor_first_row accepted i i rfl, L00, mul_one]
  have F01 : (t.lower.square (K := ℚ) t.dimension * diagonal (t.pivots.vector t.dimension) *
      (t.lower.square t.dimension)ᵀ : Matrix (Fin t.dimension) (Fin t.dimension) ℚ) i j =
      t.pivots.vector t.dimension i * t.lower.square t.dimension j i :=
    factor_first_row accepted i j rfl
  have F10 : (t.lower.square (K := ℚ) t.dimension * diagonal (t.pivots.vector t.dimension) *
      (t.lower.square t.dimension)ᵀ : Matrix (Fin t.dimension) (Fin t.dimension) ℚ) j i =
      t.pivots.vector t.dimension i * t.lower.square t.dimension j i := by
    rw [factor_apply, ← F01, factor_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  have F11 : t.lower.square (K := ℚ) t.dimension j i * t.pivots.vector t.dimension i *
      t.lower.square t.dimension j i ≤
      (t.lower.square (K := ℚ) t.dimension * diagonal (t.pivots.vector t.dimension) *
        (t.lower.square t.dimension)ᵀ : Matrix (Fin t.dimension) (Fin t.dimension) ℚ) j j := by
    rw [factor_apply]
    exact Finset.single_le_sum
      (f := fun k => t.lower.square (K := ℚ) t.dimension j k * t.pivots.vector t.dimension k *
        t.lower.square t.dimension j k)
      (fun k _ => by
        have : t.lower.square (K := ℚ) t.dimension j k * t.pivots.vector t.dimension k *
            t.lower.square t.dimension j k =
            t.pivots.vector t.dimension k * (t.lower.square t.dimension j k) ^ 2 := by ring
        rw [this]
        exact mul_nonneg (pivots_nonneg_of_check accepted k) (sq_nonneg _))
      (Finset.mem_univ i)
  have excess (a c : Fin t.dimension) : t.excess (K := ℚ) a c = t.form a c -
      (t.lower.square (K := ℚ) t.dimension * diagonal (t.pivots.vector t.dimension) *
        (t.lower.square t.dimension)ᵀ : Matrix (Fin t.dimension) (Fin t.dimension) ℚ) a c := rfl
  have single (a c : Fin t.dimension) (h : a ≠ c) : |t.excess (K := ℚ) a c| ≤ t.excess a a := by
    have row := excess_dominant_of_check accepted a
    have pick := Finset.single_le_sum
      (f := fun k => if a = k then 0 else |t.excess (K := ℚ) a k|)
      (fun k _ => by split_ifs <;> simp) (Finset.mem_univ c)
    simp only [if_neg h] at pick
    exact pick.trans row
  have row0 := single i j ne
  have row1 := single j i (Ne.symm ne)
  rw [excess, excess, F01, F00] at row0
  rw [excess, excess, F10] at row1
  have W00 : t.form (K := ℚ) i i = 1 := by rw [form]; rfl
  have W01 : t.form (K := ℚ) i j = 36893488147419103231 / 73786976294838206460 := by
    rw [form]; rfl
  have W10 : t.form (K := ℚ) j i = 36893488147419103231 / 73786976294838206460 := by
    rw [form]; rfl
  have W11 : t.form (K := ℚ) j j = 49191317529892137643 / 196765270119568550560 := by
    rw [form]; rfl
  rw [W00, W01] at row0
  rw [W10, W11] at row1
  set b : ℚ := 36893488147419103231 / 73786976294838206460
  set γ : ℚ := 49191317529892137643 / 196765270119568550560
  set u := t.pivots.vector (K := ℚ) t.dimension i
  set l := t.lower.square (K := ℚ) t.dimension j i
  have u_nonneg : 0 ≤ u := pivots_nonneg_of_check accepted i
  have row1' : |b - u * l| ≤ γ - l * u * l := by linarith
  have value : l = (lower.at (1 * 2 + 0) : ℚ) / ((lower.denominator : ℕ) : ℚ) := rfl
  exact boundary_rows 18446744073709551615 (by norm_num) (lower.at (1 * 2 + 0))
    (lower.denominator : ℕ) lower.denominator.pos grid (by norm_num [b]) (by norm_num [b, γ])
    value u_nonneg row0 row1'

/-- `boundary` with `γ` raised to `295147905179352825889 / 1180591620717411303360`, about
`b ^ 2 + 32 / (64 N)`, and the factor `L = [[1, 0], [1/2, 1]]`, `d = ((N - 1) / N, 0)`. -/
def boundaryRaised : Step where
  dimension := 2
  gram := ⟨[11729463145748964145, 441798380651815670, 441798380651815670,
    8317376283534632955], 1⟩
  residual := ⟨[3541774862152233910080, 133403411502193712944, 133403411502193712944,
    2511476772128357130001], 18446744073709551615⟩
  read := ⟨[1, 1], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 3909821048582988049
  coefficientDenominator := 128
  lower := ⟨[2, 0, 1, 2], 2⟩
  pivots := ⟨[18446744073709551614, 0], 18446744073709551615⟩

/-- For this fixture: the decoded `W` of `boundaryRaised` differs from that of `boundary` only in
`W 1 1`, and `check` accepts it. -/
theorem boundary_raised_accepted :
    boundaryRaised.form (K := ℚ) =
        !![1, 36893488147419103231 / 73786976294838206460;
          36893488147419103231 / 73786976294838206460,
          295147905179352825889 / 1180591620717411303360] ∧
      check boundaryRaised = .ok () := by
  decide +kernel

end Boundary

end Max.LedgerStepReplay

/-- info: 'Max.LedgerStepReplay.dominant_of_rounding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.dominant_of_rounding

/-- info: 'Max.LedgerStepReplay.boundary_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.boundary_refused

/-- info: 'Max.LedgerStepReplay.boundary_shifted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.boundary_shifted

/-- info: 'Max.LedgerStepReplay.boundary_raised_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.boundary_raised_accepted

/-- info: 'Max.LedgerStepReplay.boundary_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.boundary_rows

/-- info: 'Max.LedgerStepReplay.boundary_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.boundary_family
