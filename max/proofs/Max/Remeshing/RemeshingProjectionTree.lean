import Max.Remeshing.RemeshingProjectionLedger

/-! # Tree collapse for closed projection words

A chord applies a later target to the range of an earlier one. Composing two
consecutive chords differs from the direct chord by at most the product of
the two residual gap bounds. Balanced bracketing of a word of length `m`
charges each of its `Nat.clog 2 m` levels once with half the summed step
costs. In the position form the step costs are free and the gap bounds are
assumed between word positions. In the family form the costs are parameter
distances. Relative to a space fixed by every target, the gap bounds need
only hold on fields orthogonal to it, and the displacement bounds hold with
the distance to that space in place of the norm. A lower first-order loss on
the steps bounds the doubled loss below. Together with the tree bound it
gives a read bound whose constant depends on the word length only through
`Nat.clog 2 m`.
-/

namespace Max.RemeshingProjectionTree

open RemeshingProjectionCycle RemeshingProjectionLedger
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section ThreePoint

omit [InnerProductSpace ℝ H] in
private theorem norm_le_of_sq_le {x : H} {a r : ℝ} (h : ‖x‖ ^ 2 ≤ a * r ^ 2) (hr : 0 ≤ r) :
    ‖x‖ ≤ Real.sqrt a * r := calc
  ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
  _ ≤ Real.sqrt (a * r ^ 2) := Real.sqrt_le_sqrt h
  _ = Real.sqrt a * r := by rw [Real.sqrt_mul' a (sq_nonneg r), Real.sqrt_sq hr]

private theorem projection_norm_le (p : Projection H) (x : H) : ‖p x‖ ≤ ‖x‖ := by
  simpa using wordMap_contraction [p] x

private theorem sqrt_mul_sqrt_le {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    Real.sqrt p * Real.sqrt r ≤ (p + r) / 2 := by
  nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt r), Real.sq_sqrt hp, Real.sq_sqrt hr]

/-- Three-point estimate. If every field `y` fixed by `s` has `‖y - u y‖ ^ 2 ≤ a * ‖y‖ ^ 2` and
every field `z` fixed by `t` has `‖z - u z‖ ^ 2 ≤ b * ‖z‖ ^ 2`, then every field `y` fixed by
`s` has `‖t (u y) - t y‖ ≤ √a * √b * ‖y‖`. -/
theorem three_point_le (s u t : Projection H) (a b : ℝ)
    (source : ∀ y, s y = y → ‖y - u y‖ ^ 2 ≤ a * ‖y‖ ^ 2)
    (target : ∀ z, t z = z → ‖z - u z‖ ^ 2 ≤ b * ‖z‖ ^ 2) (y : H) (fixed : s y = y) :
    ‖t (u y) - t y‖ ≤ Real.sqrt a * Real.sqrt b * ‖y‖ := by
  set r := y - u y with hr
  set z := t r with hz
  have flip : t (u y) - t y = -z := by
    rw [hz, hr, map_sub]
    abel
  rw [flip, norm_neg]
  have square : ‖z‖ ^ 2 = ⟪z - u z, r⟫_ℝ := by
    have self : ⟪z, r⟫_ℝ = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hz, t.symmetric r (t r), t.idempotent, real_inner_comm]
    have cross : ⟪u z, r⟫_ℝ = 0 := by
      rw [u.symmetric z r, hr, map_sub, u.idempotent, sub_self, inner_zero_right]
    rw [inner_sub_left, self, cross, sub_zero]
  have moved : ‖z - u z‖ ≤ Real.sqrt b * ‖z‖ :=
    norm_le_of_sq_le (target z (t.idempotent r)) (norm_nonneg z)
  have residual : ‖r‖ ≤ Real.sqrt a * ‖y‖ := norm_le_of_sq_le (source y fixed) (norm_nonneg y)
  have key : ‖z‖ ^ 2 ≤ Real.sqrt b * ‖z‖ * (Real.sqrt a * ‖y‖) := by
    rw [square]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul moved residual (norm_nonneg _) (by positivity))
  rcases (norm_nonneg z).eq_or_lt with zero | positive
  · rw [← zero]
    positivity
  · have scaled : ‖z‖ * ‖z‖ ≤ ‖z‖ * (Real.sqrt a * Real.sqrt b * ‖y‖) := by nlinarith [key]
    exact le_of_mul_le_mul_left scaled positive

/-- Three-point estimate for a family. Let `0 ≤ c` and suppose every field `y` fixed by `P s`
has `‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2`. Then every field `y` fixed by `P s` has
`‖P t (P u y) - P t y‖ ≤ c * √(dist t u * dist u s) * ‖y‖`. -/
theorem three_point_family {ι : Type*} [PseudoMetricSpace ι] (P : ι → Projection H) (c : ℝ)
    (nonneg : 0 ≤ c)
    (upper : ∀ s t y, P s y = y → ‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2)
    (s u t : ι) (y : H) (fixed : P s y = y) :
    ‖P t (P u y) - P t y‖ ≤ c * Real.sqrt (dist t u * dist u s) * ‖y‖ := by
  have bound := three_point_le (P s) (P u) (P t) (c * dist s u) (c * dist t u)
    (upper s u) (upper t u) y fixed
  refine bound.trans_eq ?_
  rw [Real.sqrt_mul nonneg, Real.sqrt_mul nonneg, dist_comm s u,
    Real.sqrt_mul dist_nonneg (dist u s)]
  linear_combination (Real.sqrt (dist t u) * Real.sqrt (dist u s) * ‖y‖) *
    Real.mul_self_sqrt nonneg

end ThreePoint

section Common

/-- Suppose `p` and `r` fix the range of `common` and every field `y` fixed by `p` with
`common y = 0` has `‖y - r y‖ ^ 2 ≤ g * ‖y‖ ^ 2`. Then every field `y` fixed by `p` has
`‖y - r y‖ ^ 2 ≤ g * ‖y - common y‖ ^ 2`. -/
theorem gap_of_common (common p r : Projection H) (g : ℝ)
    (source_contained : ∀ y, p (common y) = common y)
    (target_contained : ∀ y, r (common y) = common y)
    (gap : ∀ y, p y = y → common y = 0 → ‖y - r y‖ ^ 2 ≤ g * ‖y‖ ^ 2)
    (y : H) (fixed : p y = y) : ‖y - r y‖ ^ 2 ≤ g * ‖y - common y‖ ^ 2 := by
  have shifted : p (y - common y) = y - common y := by
    rw [map_sub, fixed, source_contained]
  have orthogonal : common (y - common y) = 0 := by
    rw [map_sub, common.idempotent, sub_self]
  have residual : (y - common y) - r (y - common y) = y - r y := by
    rw [map_sub, target_contained]
    abel
  have bound := gap (y - common y) shifted orthogonal
  rwa [residual] at bound

/-- Suppose `0 ≤ g`, `p` and `r` fix the range of `common`, and every field `y` fixed by `p` with
`common y = 0` has `‖y - r y‖ ^ 2 ≤ g * ‖y‖ ^ 2`. Then every field `y` fixed by `p` has
`‖y - r y‖ ^ 2 ≤ g * ‖y‖ ^ 2`. -/
theorem gap_of_common_le (common p r : Projection H) (g : ℝ) (nonneg : 0 ≤ g)
    (source_contained : ∀ y, p (common y) = common y)
    (target_contained : ∀ y, r (common y) = common y)
    (gap : ∀ y, p y = y → common y = 0 → ‖y - r y‖ ^ 2 ≤ g * ‖y‖ ^ 2)
    (y : H) (fixed : p y = y) : ‖y - r y‖ ^ 2 ≤ g * ‖y‖ ^ 2 :=
  (gap_of_common common p r g source_contained target_contained gap y fixed).trans
    (mul_le_mul_of_nonneg_left (common.residual_sq_le y) nonneg)

/-- Three-point estimate relative to a common space. Let `0 ≤ c`, let every `P s` fix the range
of `common`, and suppose every field `y` fixed by `P s` with `common y = 0` has
`‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2`. Then every field `y` fixed by `P s` has
`‖P t (P u y) - P t y‖ ≤ c * √(dist t u * dist u s) * ‖y - common y‖`. -/
theorem three_point_of_common {ι : Type*} [PseudoMetricSpace ι] (P : ι → Projection H)
    (common : Projection H) (c : ℝ) (nonneg : 0 ≤ c)
    (contained : ∀ s y, P s (common y) = common y)
    (upper : ∀ s t y, P s y = y → common y = 0 → ‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2)
    (s u t : ι) (y : H) (fixed : P s y = y) :
    ‖P t (P u y) - P t y‖ ≤ c * Real.sqrt (dist t u * dist u s) * ‖y - common y‖ := by
  have shifted : P s (y - common y) = y - common y := by
    rw [map_sub, fixed, contained]
  have bound := three_point_family P c nonneg
    (fun s' u' z hz => gap_of_common_le common (P s') (P u') (c * dist s' u')
      (mul_nonneg nonneg dist_nonneg) (contained s') (contained u') (upper s' u') z hz)
    s u t (y - common y) shifted
  have same : P t (P u (y - common y)) - P t (y - common y) = P t (P u y) - P t y := by
    simp only [map_sub, contained]
    abel
  rwa [same] at bound

end Common

section Visits

/-- The chronological word visiting `q (i + 1)`, ..., `q (i + n)`. -/
def visits (q : ℕ → Projection H) : ℕ → ℕ → List (Projection H)
  | _, 0 => []
  | i, n + 1 => q (i + 1) :: visits q (i + 1) n

theorem visits_add (q : ℕ → Projection H) (i a b : ℕ) :
    visits q i (a + b) = visits q i a ++ visits q (i + a) b := by
  induction a generalizing i with
  | zero => simp [visits]
  | succ a ih =>
    rw [Nat.add_right_comm, visits, visits, ih, List.cons_append,
      show i + 1 + a = i + (a + 1) by omega]

theorem visits_length (q : ℕ → Projection H) (i n : ℕ) : (visits q i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [visits, ih]

theorem mem_visits {q : ℕ → Projection H} {i n : ℕ} {p : Projection H}
    (member : p ∈ visits q i n) : ∃ k, i < k ∧ k ≤ i + n ∧ p = q k := by
  induction n generalizing i with
  | zero => simp [visits] at member
  | succ n ih =>
    rcases List.mem_cons.mp member with first | rest
    · exact ⟨i + 1, by omega, by omega, first⟩
    · obtain ⟨k, hk, hk', rfl⟩ := ih rest
      exact ⟨k, by omega, by omega, rfl⟩

/-- A nonempty word `visits q i n` ends in the range of its last target. -/
theorem visits_last (q : ℕ → Projection H) (i n : ℕ) (positive : 0 < n) (y : H) :
    q (i + n) (wordMap (visits q i n) y) = wordMap (visits q i n) y := by
  induction n generalizing i y with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [visits, (q (i + 1)).idempotent]
    · rw [visits, wordMap_cons, show i + (n + 1) = i + 1 + n by omega]
      exact ih (i + 1) hn _

end Visits

section Tree

private theorem chord_core (q : ℕ → Projection H) (l : ℕ → ℝ) (c : ℝ) (nonneg : 0 ≤ c)
    (cost : ∀ k, 0 ≤ l k) (n : ℕ) :
    ∀ (i : ℕ) (y : H),
      (∀ a b, i ≤ a → a ≤ b → b ≤ i + n → ∀ y, q a y = y →
        ‖y - q b y‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖y‖ ^ 2) →
      (∀ a b, i ≤ a → a ≤ b → b ≤ i + n → ∀ z, q b z = z →
        ‖z - q a z‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖z‖ ^ 2) →
      q i y = y →
      ‖wordMap (visits q i n) y - q (i + n) y‖ ≤
        c * Nat.clog 2 n * (∑ k ∈ Finset.Ico i (i + n), l k) / 2 * ‖y‖ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i y forward backward start
  rcases Nat.lt_or_ge n 2 with small | large
  · interval_cases n
    · simp [visits, start]
    · simp [visits]
  set a := (n + 1) / 2 with ha
  set b := n / 2 with hb
  set k := i + a with hk
  set j := i + n with hj
  have depth : Nat.clog 2 n = Nat.clog 2 a + 1 := by
    rw [Nat.clog_of_two_le (by norm_num) large, show (n + 2 - 1) / 2 = a by omega]
  have depth_b : (Nat.clog 2 b : ℝ) ≤ Nat.clog 2 a := by
    exact_mod_cast Nat.clog_mono_right 2 (by omega)
  set V₁ := ∑ x ∈ Finset.Ico i k, l x with hV₁
  set V₂ := ∑ x ∈ Finset.Ico k j, l x with hV₂
  have total : ∑ x ∈ Finset.Ico i j, l x = V₁ + V₂ :=
    (Finset.sum_Ico_consecutive l (by omega) (by omega)).symm
  have V₁_nonneg : 0 ≤ V₁ := Finset.sum_nonneg fun x _ => cost x
  have V₂_nonneg : 0 ≤ V₂ := Finset.sum_nonneg fun x _ => cost x
  set x := wordMap (visits q i a) y with hx
  have word : wordMap (visits q i n) y = wordMap (visits q k b) x := by
    have whole : visits q i n = visits q i a ++ visits q k b := by
      rw [hk, ← visits_add]
      congr 1
      omega
    rw [whole, wordMap_append]
  have x_fixed : q k x = x := visits_last q i a (by omega) y
  have first := ih a (by omega) i y
    (fun a' b' h₁ h₂ h₃ => forward a' b' h₁ h₂ (by omega))
    (fun a' b' h₁ h₂ h₃ => backward a' b' h₁ h₂ (by omega)) start
  have second := ih b (by omega) k x
    (fun a' b' h₁ h₂ h₃ => forward a' b' (by omega) h₂ (by omega))
    (fun a' b' h₁ h₂ h₃ => backward a' b' (by omega) h₂ (by omega)) x_fixed
  rw [show k + b = j by omega] at second
  rw [show i + a = k by omega] at first
  change ‖x - q k y‖ ≤ c * Nat.clog 2 a * V₁ / 2 * ‖y‖ at first
  change ‖wordMap (visits q k b) x - q j x‖ ≤ c * Nat.clog 2 b * V₂ / 2 * ‖x‖ at second
  have third := three_point_le (q i) (q k) (q j) (c * V₁) (c * V₂)
    (forward i k le_rfl (by omega) (by omega))
    (fun z hz => backward k j (by omega) (by omega) le_rfl z hz) y start
  have mean := sqrt_mul_sqrt_le (mul_nonneg nonneg V₁_nonneg) (mul_nonneg nonneg V₂_nonneg)
  have middle : ‖q j (x - q k y)‖ ≤ ‖x - q k y‖ := projection_norm_le (q j) _
  have contract : ‖x‖ ≤ ‖y‖ := wordMap_contraction _ y
  have split : wordMap (visits q i n) y - q j y =
      (wordMap (visits q k b) x - q j x) + q j (x - q k y) + (q j (q k y) - q j y) := by
    rw [word, map_sub]
    abel
  have later : c * Nat.clog 2 b * V₂ / 2 * ‖x‖ ≤ c * Nat.clog 2 a * V₂ / 2 * ‖y‖ := by
    apply mul_le_mul _ contract (norm_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left depth_b nonneg
    have := mul_le_mul_of_nonneg_right this V₂_nonneg
    linarith
  rw [split, depth, total]
  push_cast
  calc
    _ ≤ ‖wordMap (visits q k b) x - q j x‖ + ‖q j (x - q k y)‖ + ‖q j (q k y) - q j y‖ :=
      norm_add₃_le
    _ ≤ c * Nat.clog 2 a * V₂ / 2 * ‖y‖ + c * Nat.clog 2 a * V₁ / 2 * ‖y‖ +
        (c * V₁ + c * V₂) / 2 * ‖y‖ := by
      gcongr
      · exact second.trans later
      · exact middle.trans first
      · exact third.trans (mul_le_mul_of_nonneg_right mean (norm_nonneg y))
    _ = _ := by ring

/-- Open-word chord bound. Let `0 ≤ c` and `0 ≤ l k` for all `k`. Suppose that for positions
`i ≤ a ≤ b ≤ i + n`, every field `y` fixed by `q a` has
`‖y - q b y‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖y‖ ^ 2` and every field `z` fixed by `q b`
has `‖z - q a z‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖z‖ ^ 2`. Then every field `y` fixed by
`q i` has `‖wordMap (visits q i n) y - q (i + n) y‖` at most
`c * Nat.clog 2 n * (∑ k ∈ Finset.Ico i (i + n), l k) / 2 * ‖y‖`. -/
theorem chord_le (q : ℕ → Projection H) (l : ℕ → ℝ) (c : ℝ) (nonneg : 0 ≤ c)
    (cost : ∀ k, 0 ≤ l k) (i n : ℕ)
    (forward : ∀ a b, i ≤ a → a ≤ b → b ≤ i + n → ∀ y, q a y = y →
      ‖y - q b y‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖y‖ ^ 2)
    (backward : ∀ a b, i ≤ a → a ≤ b → b ≤ i + n → ∀ z, q b z = z →
      ‖z - q a z‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖z‖ ^ 2)
    (y : H) (start : q i y = y) :
    ‖wordMap (visits q i n) y - q (i + n) y‖ ≤
      c * Nat.clog 2 n * (∑ k ∈ Finset.Ico i (i + n), l k) / 2 * ‖y‖ :=
  chord_core q l c nonneg cost n i y forward backward start

omit [InnerProductSpace ℝ H] in
private theorem path_le {ι : Type*} [PseudoMetricSpace ι] (t : ℕ → ι) (c : ℝ) (nonneg : 0 ≤ c)
    {a b : ℕ} (hab : a ≤ b) (z : H) :
    c * dist (t a) (t b) * ‖z‖ ^ 2 ≤
      c * (∑ k ∈ Finset.Ico a b, dist (t k) (t (k + 1))) * ‖z‖ ^ 2 :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dist_le_Ico_sum_dist t hab) nonneg)
    (sq_nonneg _)

private theorem displacement_le_two (w : List (Projection H)) (y : H) :
    ‖wordMap w y - y‖ ≤ 2 * ‖y‖ := by
  have := wordMap_contraction w y
  calc
    _ ≤ ‖wordMap w y‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- Closed-word tree collapse in position form. Let `0 ≤ c`, `0 ≤ l k` for all `k`, and
`q m = q 0`. Suppose that for positions `a ≤ b ≤ m`, every field `y` fixed by `q a` has
`‖y - q b y‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖y‖ ^ 2` and every field `z` fixed by `q b`
has `‖z - q a z‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖z‖ ^ 2`. Then every field `y` fixed by
`q 0` has `‖wordMap (visits q 0 m) y - y‖` at most the minimum of `2` and
`c * Nat.clog 2 m * (∑ k ∈ Finset.range m, l k) / 2`, times `‖y‖`. -/
theorem closed_visits_le (q : ℕ → Projection H) (l : ℕ → ℝ) (c : ℝ) (nonneg : 0 ≤ c)
    (cost : ∀ k, 0 ≤ l k) (m : ℕ)
    (forward : ∀ a b, a ≤ b → b ≤ m → ∀ y, q a y = y →
      ‖y - q b y‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖y‖ ^ 2)
    (backward : ∀ a b, a ≤ b → b ≤ m → ∀ z, q b z = z →
      ‖z - q a z‖ ^ 2 ≤ c * (∑ k ∈ Finset.Ico a b, l k) * ‖z‖ ^ 2)
    (closed : q m = q 0) (y : H) (start : q 0 y = y) :
    ‖wordMap (visits q 0 m) y - y‖ ≤
      min 2 (c * Nat.clog 2 m * (∑ k ∈ Finset.range m, l k) / 2) * ‖y‖ := by
  have chord := chord_le q l c nonneg cost 0 m
    (fun a b _ h₂ h₃ => forward a b h₂ (by omega))
    (fun a b _ h₂ h₃ => backward a b h₂ (by omega)) y start
  rw [zero_add, closed, start, ← Finset.range_eq_Ico] at chord
  rw [min_mul_of_nonneg _ _ (norm_nonneg y)]
  exact le_min (displacement_le_two _ y) chord

/-- Tree collapse for a family. Let `0 ≤ c` and suppose every field `y` fixed by `P s` has
`‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2`. Let `t m = t 0`. Every field `y` fixed by `P (t 0)`
is moved by the word visiting `P (t 1)`, ..., `P (t m)` by at most the minimum of `2` and
`c * Nat.clog 2 m * 𝒱 / 2`, times `‖y‖`, where `𝒱` is the sum of `dist (t k) (t (k + 1))` over
`k < m`. -/
theorem closed_word_le {ι : Type*} [PseudoMetricSpace ι] (P : ι → Projection H) (c : ℝ)
    (nonneg : 0 ≤ c)
    (upper : ∀ s t y, P s y = y → ‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2)
    (t : ℕ → ι) (m : ℕ) (closed : t m = t 0) (y : H) (start : P (t 0) y = y) :
    ‖wordMap (visits (fun k => P (t k)) 0 m) y - y‖ ≤
      min 2 (c * Nat.clog 2 m * (∑ k ∈ Finset.range m, dist (t k) (t (k + 1))) / 2) * ‖y‖ := by
  refine closed_visits_le (fun k => P (t k)) (fun k => dist (t k) (t (k + 1))) c nonneg
    (fun _ => dist_nonneg) m ?_ ?_ (by simp only [closed]) y start
  · intro a b hab _ z hz
    exact (upper _ _ z hz).trans (path_le t c nonneg hab z)
  · intro a b hab _ z hz
    exact (upper _ _ z hz).trans (by rw [dist_comm]; exact path_le t c nonneg hab z)

/-- Tree collapse relative to a common space. Let `0 ≤ c`, let every `P s` fix the range of
`common`, and suppose every field `y` fixed by `P s` with `common y = 0` has
`‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2`. Let `t m = t 0`. Every field `y` fixed by `P (t 0)`
is moved by the word visiting `P (t 1)`, ..., `P (t m)` by at most the minimum of `2` and
`c * Nat.clog 2 m * 𝒱 / 2`, times `‖y - common y‖`, where `𝒱` is the sum of
`dist (t k) (t (k + 1))` over `k < m`. -/
theorem closed_word_le_of_common {ι : Type*} [PseudoMetricSpace ι] (P : ι → Projection H)
    (common : Projection H) (c : ℝ) (nonneg : 0 ≤ c)
    (contained : ∀ s y, P s (common y) = common y)
    (upper : ∀ s t y, P s y = y → common y = 0 → ‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2)
    (t : ℕ → ι) (m : ℕ) (closed : t m = t 0) (y : H) (start : P (t 0) y = y) :
    ‖wordMap (visits (fun k => P (t k)) 0 m) y - y‖ ≤
      min 2 (c * Nat.clog 2 m * (∑ k ∈ Finset.range m, dist (t k) (t (k + 1))) / 2) *
        ‖y - common y‖ := by
  set w := visits (fun k => P (t k)) 0 m
  have fixes : wordMap w (common y) = common y := by
    apply wordMap_fixes
    intro p hp
    obtain ⟨k, -, -, rfl⟩ := mem_visits hp
    exact contained _ _
  have shift : wordMap w y - y = wordMap w (y - common y) - (y - common y) := by
    rw [map_sub, fixes]
    abel
  have shifted : P (t 0) (y - common y) = y - common y := by
    rw [map_sub, start, contained]
  rw [shift]
  exact closed_word_le P c nonneg
    (fun s u z hz => gap_of_common_le common (P s) (P u) (c * dist s u)
      (mul_nonneg nonneg dist_nonneg) (contained s) (contained u) (upper s u) z hz)
    t m closed (y - common y) shifted

end Tree

section Floor

private theorem floor_core (common : Projection H) (q : ℕ → Projection H) (l : ℕ → ℝ) (c₁ : ℝ)
    (m : ℕ) (contained : ∀ k ≤ m, ∀ y, q k (common y) = common y)
    (lower : ∀ k < m, ∀ y, q k y = y → common y = 0 →
      c₁ * l k * ‖y‖ ^ 2 ≤ ‖y - q (k + 1) y‖ ^ 2) (n : ℕ) :
    ∀ (i : ℕ) (y : H), i + n ≤ m → q i y = y → common y = 0 →
      ‖wordMap (visits q i n) y‖ ^ 2 ≤
        Real.exp (-(c₁ * ∑ k ∈ Finset.Ico i (i + n), l k)) * ‖y‖ ^ 2 := by
  induction n with
  | zero =>
    intro i y _ _ _
    simp [visits]
  | succ n ih =>
    intro i y range fixed orthogonal
    set z := q (i + 1) y with hz
    have z_fixed : q (i + 1) z = z := (q (i + 1)).idempotent y
    have z_orthogonal : common z = 0 := by
      rw [hz, common_step common (q (i + 1)) (contained (i + 1) (by omega)), orthogonal]
    have step : ‖z‖ ^ 2 ≤ Real.exp (-(c₁ * l i)) * ‖y‖ ^ 2 := by
      have pythagoras := (q (i + 1)).pythagoras y
      have low := lower i (by omega) y fixed orthogonal
      have tangent := Real.add_one_le_exp (-(c₁ * l i))
      have weighted := mul_le_mul_of_nonneg_right tangent (sq_nonneg ‖y‖)
      rw [← hz] at pythagoras low
      nlinarith
    have tail := ih (i + 1) z (by omega) z_fixed z_orthogonal
    have sum : ∑ k ∈ Finset.Ico i (i + (n + 1)), l k =
        l i + ∑ k ∈ Finset.Ico (i + 1) (i + 1 + n), l k := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show i + 1 + n = i + (n + 1) by omega]
    rw [visits, wordMap_cons, ← hz, sum, mul_add, neg_add, Real.exp_add]
    calc
      _ ≤ Real.exp (-(c₁ * ∑ k ∈ Finset.Ico (i + 1) (i + 1 + n), l k)) * ‖z‖ ^ 2 := tail
      _ ≤ Real.exp (-(c₁ * ∑ k ∈ Finset.Ico (i + 1) (i + 1 + n), l k)) *
          (Real.exp (-(c₁ * l i)) * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left step (Real.exp_pos _).le
      _ = _ := by ring

/-- Loss floor. Let `q k` fix the range of `common` for `k ≤ m`, and for `k < m` let every field
`y` fixed by `q k` with `common y = 0` have `c₁ * l k * ‖y‖ ^ 2 ≤ ‖y - q (k + 1) y‖ ^ 2`. Then
every field `y` fixed by `q 0` has
`(1 - exp (-(c₁ * ∑ k ∈ Finset.range m, l k))) * ‖y - common y‖ ^ 2 ≤ 2 * loss w y` for the
word `w = visits q 0 m`. -/
theorem loss_floor (common : Projection H) (q : ℕ → Projection H) (l : ℕ → ℝ) (c₁ : ℝ) (m : ℕ)
    (contained : ∀ k ≤ m, ∀ y, q k (common y) = common y)
    (lower : ∀ k < m, ∀ y, q k y = y → common y = 0 →
      c₁ * l k * ‖y‖ ^ 2 ≤ ‖y - q (k + 1) y‖ ^ 2)
    (y : H) (start : q 0 y = y) :
    (1 - Real.exp (-(c₁ * ∑ k ∈ Finset.range m, l k))) * ‖y - common y‖ ^ 2 ≤
      2 * loss (visits q 0 m) y := by
  set w := visits q 0 m
  have member : ∀ p ∈ w, ∀ z, p (common z) = common z := by
    intro p hp z
    obtain ⟨k, -, hk, rfl⟩ := mem_visits hp
    exact contained k (by omega) z
  have drop := distance_word common w member y
  have image : wordMap w y - common (wordMap w y) = wordMap w (y - common y) := by
    rw [common_word common w member y, map_sub,
      wordMap_fixes w (common y) (fun p hp => member p hp y)]
  rw [image] at drop
  have shifted : q 0 (y - common y) = y - common y := by
    rw [map_sub, start, contained 0 (by omega)]
  have orthogonal : common (y - common y) = 0 := by
    rw [map_sub, common.idempotent, sub_self]
  have bound := floor_core common q l c₁ m contained lower m 0 (y - common y) (by omega)
    shifted orthogonal
  rw [zero_add, ← Finset.range_eq_Ico] at bound
  linarith

/-- Loss floor for a family. Let every `P s` fix the range of `common`, and suppose every field
`y` fixed by `P s` with `common y = 0` has `c₁ * dist s t * ‖y‖ ^ 2 ≤ ‖y - P t y‖ ^ 2`. Every
field `y` fixed by `P (t 0)` has `(1 - exp (-(c₁ * 𝒱))) * ‖y - common y‖ ^ 2 ≤ 2 * loss w y` for
the word `w` visiting `P (t 1)`, ..., `P (t m)`, where `𝒱` is the sum of `dist (t k) (t (k + 1))`
over `k < m`. -/
theorem loss_floor_family {ι : Type*} [PseudoMetricSpace ι] (P : ι → Projection H)
    (common : Projection H) (c₁ : ℝ) (contained : ∀ s y, P s (common y) = common y)
    (lower : ∀ s t y, P s y = y → common y = 0 → c₁ * dist s t * ‖y‖ ^ 2 ≤ ‖y - P t y‖ ^ 2)
    (t : ℕ → ι) (m : ℕ) (y : H) (start : P (t 0) y = y) :
    (1 - Real.exp (-(c₁ * ∑ k ∈ Finset.range m, dist (t k) (t (k + 1))))) *
        ‖y - common y‖ ^ 2 ≤ 2 * loss (visits (fun k => P (t k)) 0 m) y :=
  loss_floor common (fun k => P (t k)) (fun k => dist (t k) (t (k + 1))) c₁ m
    (fun k _ => contained (t k)) (fun k _ => lower (t k) (t (k + 1))) y start

end Floor

section Read

private theorem exp_interpolate {θ a : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    Real.exp (-(θ * a)) ≤ 1 - θ + θ * Real.exp (-a) := by
  have positive := Real.exp_pos (-(θ * a))
  have first : Real.exp (-(θ * a)) * (1 - (1 - θ) * a) ≤ Real.exp (-a) := by
    have split : Real.exp (-a) = Real.exp (-(θ * a)) * Real.exp (-((1 - θ) * a)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [split]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-((1 - θ) * a))])
      positive.le
  have second : Real.exp (-(θ * a)) * (1 + θ * a) ≤ 1 := by
    have inverse : Real.exp (-(θ * a)) * Real.exp (θ * a) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (θ * a)) positive.le]
  nlinarith [mul_le_mul_of_nonneg_left first h₀,
    mul_le_mul_of_nonneg_left second (sub_nonneg.mpr h₁)]

private theorem combine_bounds {c₁ c₂ L V N D δ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hL : 0 < L)
    (hV : 0 ≤ V) (hD : 0 ≤ D) (trivial : D ≤ 2 * N)
    (tree : D ≤ c₂ * L * V / 2 * N) (floor : (1 - Real.exp (-(c₁ * V))) * N ^ 2 ≤ δ) :
    D ≤ 2 / Real.sqrt (1 - Real.exp (-(4 * c₁ / (c₂ * L)))) * Real.sqrt δ := by
  set a := 4 * c₁ / (c₂ * L) with ha
  have a_pos : 0 < a := by positivity
  set φ := 1 - Real.exp (-a) with hφ
  have φ_pos : 0 < φ := by
    have below : Real.exp (-a) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_zero] at below
    linarith
  have floor_nonneg : 0 ≤ 1 - Real.exp (-(c₁ * V)) := by
    have below : Real.exp (-(c₁ * V)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  have δ_nonneg : 0 ≤ δ := (mul_nonneg floor_nonneg (sq_nonneg N)).trans floor
  have key : D ^ 2 * φ ≤ 4 * δ := by
    by_cases large : 4 / (c₂ * L) ≤ V
    · have reach : a ≤ c₁ * V := by
        rw [show a = c₁ * (4 / (c₂ * L)) by rw [ha]; ring]
        exact mul_le_mul_of_nonneg_left large h₁.le
      have expo : Real.exp (-(c₁ * V)) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
      have mass : φ * N ^ 2 ≤ δ :=
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg N)).trans floor
      have square : D ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hD trivial 2
      nlinarith
    · replace large := not_le.mp large
      set θ := V * (c₂ * L) / 4 with hθ
      have θ_nonneg : 0 ≤ θ := by positivity
      have θ_le : θ ≤ 1 := by
        rw [lt_div_iff₀ (by positivity)] at large
        rw [hθ]
        linarith
      have tree' : D ≤ 2 * θ * N := by
        refine tree.trans_eq ?_
        rw [hθ]
        ring
      have interpolate := exp_interpolate (a := a) θ_nonneg θ_le
      have product : θ * a = c₁ * V := by
        rw [hθ, ha]
        field_simp
      rw [product] at interpolate
      have mass : θ * φ * N ^ 2 ≤ δ :=
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg N)).trans floor
      have square : D ^ 2 ≤ (2 * θ * N) ^ 2 := pow_le_pow_left₀ hD tree' 2
      have step₁ : D ^ 2 * φ ≤ (2 * θ * N) ^ 2 * φ := mul_le_mul_of_nonneg_right square φ_pos.le
      have step₂ : 4 * θ * (θ * φ * N ^ 2) ≤ 4 * θ * δ :=
        mul_le_mul_of_nonneg_left mass (by positivity)
      have step₃ : 4 * θ * δ ≤ 4 * δ := by nlinarith
      nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 φ_pos)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
  rw [mul_pow, mul_pow, Real.sq_sqrt φ_pos.le, Real.sq_sqrt δ_nonneg]
  linarith

/-- For `0 < c₁`, `0 < c₂`, and `0 < L`, the read constant
`2 / √(1 - exp (-(4 * c₁ / (c₂ * L))))` is positive and at most `√(4 + c₂ / c₁ * L)`. -/
theorem read_constant_le {c₁ c₂ L : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hL : 0 < L) :
    0 < 2 / Real.sqrt (1 - Real.exp (-(4 * c₁ / (c₂ * L)))) ∧
      2 / Real.sqrt (1 - Real.exp (-(4 * c₁ / (c₂ * L)))) ≤ Real.sqrt (4 + c₂ / c₁ * L) := by
  set a := 4 * c₁ / (c₂ * L) with ha
  have a_pos : 0 < a := by positivity
  set φ := 1 - Real.exp (-a) with hφ
  have lower : a ≤ φ * (1 + a) := by
    have inverse : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (Real.exp_pos (-a)).le]
  have φ_pos : 0 < φ := by
    by_contra! nonpos
    nlinarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (Real.sqrt_pos.2 φ_pos), ← Real.sqrt_mul (by positivity),
    show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  have ratio : c₂ / c₁ * L = 4 / a := by
    rw [ha]
    field_simp
  rw [ratio, show (4 + 4 / a) * φ = 4 * (φ * (1 + a)) / a by field_simp; ring,
    le_div_iff₀ a_pos]
  linarith

/-- Closed-word read bound in position form. Let `0 < c₁`, `0 < c₂`, `2 ≤ m`, `0 ≤ l k` for all
`k`, and `q m = q 0`. Let `q k` fix the range of `common` for `k ≤ m`. For positions `a ≤ b ≤ m`,
suppose every field `y` with `common y = 0` fixed by `q a` has
`‖y - q b y‖ ^ 2 ≤ c₂ * (∑ k ∈ Finset.Ico a b, l k) * ‖y‖ ^ 2`, and every such field fixed by
`q b` has `‖y - q a y‖ ^ 2 ≤ c₂ * (∑ k ∈ Finset.Ico a b, l k) * ‖y‖ ^ 2`. For `k < m`, suppose
every field `y` fixed by `q k` with `common y = 0` has
`c₁ * l k * ‖y‖ ^ 2 ≤ ‖y - q (k + 1) y‖ ^ 2`. Then for the word `w = visits q 0 m`, every field
`y` fixed by `q 0` has `‖wordMap w y - y‖ ≤ K * √(2 * loss w y)` with
`K = 2 / √(1 - exp (-(4 * c₁ / (c₂ * Nat.clog 2 m))))`. -/
theorem closed_visits_displacement_le (common : Projection H) (q : ℕ → Projection H)
    (l : ℕ → ℝ) (c₁ c₂ : ℝ) (m : ℕ) (positive₁ : 0 < c₁) (positive₂ : 0 < c₂) (long : 2 ≤ m)
    (cost : ∀ k, 0 ≤ l k) (contained : ∀ k ≤ m, ∀ y, q k (common y) = common y)
    (forward : ∀ a b, a ≤ b → b ≤ m → ∀ y, q a y = y → common y = 0 →
      ‖y - q b y‖ ^ 2 ≤ c₂ * (∑ k ∈ Finset.Ico a b, l k) * ‖y‖ ^ 2)
    (backward : ∀ a b, a ≤ b → b ≤ m → ∀ z, q b z = z → common z = 0 →
      ‖z - q a z‖ ^ 2 ≤ c₂ * (∑ k ∈ Finset.Ico a b, l k) * ‖z‖ ^ 2)
    (lower : ∀ k < m, ∀ y, q k y = y → common y = 0 →
      c₁ * l k * ‖y‖ ^ 2 ≤ ‖y - q (k + 1) y‖ ^ 2)
    (closed : q m = q 0) (y : H) (start : q 0 y = y) :
    ‖wordMap (visits q 0 m) y - y‖ ≤
      2 / Real.sqrt (1 - Real.exp (-(4 * c₁ / (c₂ * Nat.clog 2 m)))) *
        Real.sqrt (2 * loss (visits q 0 m) y) := by
  set w := visits q 0 m
  have Ico_nonneg (a b : ℕ) : 0 ≤ c₂ * ∑ k ∈ Finset.Ico a b, l k :=
    mul_nonneg positive₂.le (Finset.sum_nonneg fun k _ => cost k)
  have fixes : wordMap w (common y) = common y := by
    apply wordMap_fixes
    intro p hp
    obtain ⟨k, -, hk, rfl⟩ := mem_visits hp
    exact contained k (by omega) y
  have shift : wordMap w y - y = wordMap w (y - common y) - (y - common y) := by
    rw [map_sub, fixes]
    abel
  have shifted : q 0 (y - common y) = y - common y := by
    rw [map_sub, start, contained 0 (by omega)]
  have tree := closed_visits_le q l c₂ positive₂.le cost m
    (fun a b hab hb z hz => gap_of_common_le common (q a) (q b) _ (Ico_nonneg a b)
      (contained a (by omega)) (contained b hb) (forward a b hab hb) z hz)
    (fun a b hab hb z hz => gap_of_common_le common (q b) (q a) _ (Ico_nonneg a b)
      (contained b hb) (contained a (by omega)) (backward a b hab hb) z hz)
    closed (y - common y) shifted
  rw [← shift, min_mul_of_nonneg _ _ (norm_nonneg _)] at tree
  have floor := loss_floor common q l c₁ m contained lower y start
  have depth : (0 : ℝ) < Nat.clog 2 m := by exact_mod_cast Nat.clog_pos (by norm_num) (by omega)
  exact combine_bounds positive₁ positive₂ depth (Finset.sum_nonneg fun k _ => cost k)
    (norm_nonneg _) ((le_min_iff.mp tree).1)
    (by linarith [(le_min_iff.mp tree).2]) floor

/-- Closed-word read bound for a family. Let `0 < c₁`, `0 < c₂`, `2 ≤ m`, `t m = t 0`, and let
every `P s` fix the range of `common`. Suppose every field `y` fixed by `P s` with
`common y = 0` has `c₁ * dist s t * ‖y‖ ^ 2 ≤ ‖y - P t y‖ ^ 2` and
`‖y - P t y‖ ^ 2 ≤ c₂ * dist s t * ‖y‖ ^ 2`. Let `w` be the word visiting `P (t 1)`, ...,
`P (t m)` and `K = 2 / √(1 - exp (-(4 * c₁ / (c₂ * Nat.clog 2 m))))`. Every field `y` fixed by
`P (t 0)` and every read `e` have `|⟪e, wordMap w y - y⟫_ℝ| ≤ K * ‖e‖ * √(2 * loss w y)`, and
`K ≤ √(4 + c₂ / c₁ * Nat.clog 2 m)`. -/
theorem closed_word_read_le {ι : Type*} [PseudoMetricSpace ι] (P : ι → Projection H)
    (common : Projection H) (c₁ c₂ : ℝ) (positive₁ : 0 < c₁) (positive₂ : 0 < c₂)
    (contained : ∀ s y, P s (common y) = common y)
    (lower : ∀ s t y, P s y = y → common y = 0 → c₁ * dist s t * ‖y‖ ^ 2 ≤ ‖y - P t y‖ ^ 2)
    (upper : ∀ s t y, P s y = y → common y = 0 → ‖y - P t y‖ ^ 2 ≤ c₂ * dist s t * ‖y‖ ^ 2)
    (t : ℕ → ι) (m : ℕ) (long : 2 ≤ m) (closed : t m = t 0) (y : H) (start : P (t 0) y = y)
    (e : H) :
    |⟪e, wordMap (visits (fun k => P (t k)) 0 m) y - y⟫_ℝ| ≤
        2 / Real.sqrt (1 - Real.exp (-(4 * c₁ / (c₂ * Nat.clog 2 m)))) * ‖e‖ *
          Real.sqrt (2 * loss (visits (fun k => P (t k)) 0 m) y) ∧
      2 / Real.sqrt (1 - Real.exp (-(4 * c₁ / (c₂ * Nat.clog 2 m)))) ≤
        Real.sqrt (4 + c₂ / c₁ * Nat.clog 2 m) := by
  have depth : (0 : ℝ) < Nat.clog 2 m := by exact_mod_cast Nat.clog_pos (by norm_num) (by omega)
  have displacement := closed_visits_displacement_le common (fun k => P (t k))
    (fun k => dist (t k) (t (k + 1))) c₁ c₂ m positive₁ positive₂ long (fun _ => dist_nonneg)
    (fun k _ => contained (t k))
    (fun a b hab _ z hz hc => (upper _ _ z hz hc).trans (path_le t c₂ positive₂.le hab z))
    (fun a b hab _ z hz hc => (upper _ _ z hz hc).trans
      (by rw [dist_comm]; exact path_le t c₂ positive₂.le hab z))
    (fun k _ => lower (t k) (t (k + 1))) (by simp only [closed]) y start
  refine ⟨?_, (read_constant_le positive₁ positive₂ depth).2⟩
  calc
    _ ≤ ‖e‖ * ‖wordMap (visits (fun k => P (t k)) 0 m) y - y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖e‖ * (2 / Real.sqrt (1 - Real.exp (-(4 * c₁ / (c₂ * Nat.clog 2 m)))) *
          Real.sqrt (2 * loss (visits (fun k => P (t k)) 0 m) y)) :=
      mul_le_mul_of_nonneg_left displacement (norm_nonneg e)
    _ = _ := by ring

end Read

end Max.RemeshingProjectionTree

/-- info: 'Max.RemeshingProjectionTree.three_point_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTree.three_point_le

/-- info: 'Max.RemeshingProjectionTree.three_point_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTree.three_point_family

/-- info: 'Max.RemeshingProjectionTree.three_point_of_common' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTree.three_point_of_common

/-- info: 'Max.RemeshingProjectionTree.chord_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTree.chord_le

/-- info: 'Max.RemeshingProjectionTree.closed_word_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTree.closed_word_le

/-- info: 'Max.RemeshingProjectionTree.closed_word_le_of_common' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTree.closed_word_le_of_common

/-- info: 'Max.RemeshingProjectionTree.loss_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTree.loss_floor

/-- info: 'Max.RemeshingProjectionTree.closed_visits_displacement_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTree.closed_visits_displacement_le

/-- info: 'Max.RemeshingProjectionTree.closed_word_read_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTree.closed_word_read_le
