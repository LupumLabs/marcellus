import Navier.Semantics.UnitSign.LowerFamilies.Corrections

/-! Wells cost independently only below a common depth.

The bound of `wells_leaves` counts, for each anchor, its rejected ancestors from the common depth
`C` on. Counting from depth `0` overcounts: in `((3 · 2^m X - 1)(3 · 2^m X - 2))^2 + 1` the two
wells `1 / (3 · 2^m)` and `2 / (3 · 2^m)` sit in the cell `[0, 2^(-m)]`, on which the polynomial is
`((3X - 1)(3X - 2))^2 + 1` on `[0, 1]`: that cell fails at degree `4` and both its halves pass.
Every leaf holding a well has depth `≥ m + 1`, so the naive sum `1 + D₁ + D₂` is at least
`2m + 3`, while the branch toward `0` is an accepted tiling of `m + 2` leaves
(`shared_ancestors`). Cells right of the wells pass because both factors are positive there
(`LowerFamilies.pair_far_passes`). Native degree `4`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure Curvature DepthLower

set_option autoImplicit false

noncomputable section

namespace LowerFamilies

/-- The scaled pair `((3 · 2^m X - 1)(3 · 2^m X - 2))^2 + 1`: two wells at `1 / (3 · 2^m)` and
`2 / (3 · 2^m)`, inside the cell `[0, 2^(-m)]`. -/
abbrev pairPoly (m : ℕ) : ℝ[X] :=
  ((C (3 * 2 ^ m : ℝ) * X - 1) * (C (3 * 2 ^ m : ℝ) * X - 2)) ^ 2 + 1

theorem pairPoly_natDegree (m : ℕ) : (pairPoly m).natDegree ≤ 4 := by
  unfold pairPoly
  compute_degree

/-- Membership in the single branch toward `0`. -/
theorem toward_zero_mem {s dep : ℕ} {l : Leaf} (h : l ∈ toward 0 s dep 0) :
    l = ⟨dep + s, 0⟩ ∨ ∃ j, 1 ≤ j ∧ j ≤ s ∧ l = ⟨dep + j, 1⟩ := by
  induction s generalizing dep with
  | zero =>
    simp only [toward, List.mem_singleton] at h
    exact Or.inl (by simpa using h)
  | succ s ih =>
    rw [toward, if_pos (by norm_num)] at h
    rcases List.mem_append.mp h with h | h
    · rcases ih h with h | ⟨j, hj1, hjs, rfl⟩
      · exact Or.inl (by rw [h]; congr 1; ring)
      · exact Or.inr ⟨j + 1, by omega, by omega, by congr 1; ring⟩
    · exact Or.inr ⟨1, le_rfl, by omega, List.mem_singleton.mp h⟩

/-- The cell `[0, 2^(-m)]` fails at degree `4`: there the polynomial is the unscaled
`((3X - 1)(3X - 2))^2 + 1`, middle coefficients `-4, 13/2, -4`. -/
theorem pair_root_fails (m : ℕ) : ¬ Passes 4 (pairPoly m) 0 (1 / 2 ^ m) := by
  intro h
  have e : restricted 4 (pairPoly m) 0 (1 / 2 ^ m) = ![5, -4, 13 / 2, -4, 5] := by
    refine restricted_eq_of_expansion (pairPoly_natDegree m) ?_
    apply Polynomial.funext
    intro x
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    simp [Fin.sum_univ_five, bernsteinPolynomial, Nat.choose]
    field_simp
    ring
  have := h.1 1
  have e1 : (![5, -4, 13 / 2, -4, 5] : Fin 5 → ℝ) 1 = -4 := rfl
  rw [e, e1] at this
  norm_num at this

theorem pair_left_passes (m : ℕ) : Passes 4 (pairPoly m) 0 (1 / 2 ^ (m + 1)) := by
  have e : restricted 4 (pairPoly m) 0 (1 / 2 ^ (m + 1)) =
      ![5, 1 / 2, 7 / 8, 17 / 16, 17 / 16] := by
    refine restricted_eq_of_expansion (pairPoly_natDegree m) ?_
    apply Polynomial.funext
    intro x
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    simp [Fin.sum_univ_five, bernsteinPolynomial, Nat.choose, pow_succ]
    field_simp
    ring
  exact passes_of_restricted e (by intro k; fin_cases k <;> norm_num)

theorem pair_right_passes (m : ℕ) :
    Passes 4 (pairPoly m) (1 / 2 ^ (m + 1)) (1 / 2 ^ (m + 1)) := by
  have e : restricted 4 (pairPoly m) (1 / 2 ^ (m + 1)) (1 / 2 ^ (m + 1)) =
      ![17 / 16, 17 / 16, 7 / 8, 1 / 2, 5] := by
    refine restricted_eq_of_expansion (pairPoly_natDegree m) ?_
    apply Polynomial.funext
    intro x
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    simp [Fin.sum_univ_five, bernsteinPolynomial, Nat.choose, pow_succ]
    field_simp
    ring
  exact passes_of_restricted e (by intro k; fin_cases k <;> norm_num)

/-- An affine factor `a X - c` restricted to a cell where it is `≥ 0` at both ends. -/
theorem affine_cone {a c l w : ℝ} (h0 : 0 ≤ a * l - c) (h1 : 0 ≤ a * (l + w) - c) :
    Heredity.Cone 1 ((C a * X - C c).comp (C l + C w * X)) := by
  have e : (C a * X - C c).comp (C l + C w * X) =
      C (a * l - c) * (1 - X) + C (a * (l + w) - c) * X := by
    simp only [sub_comp, mul_comp, C_comp, X_comp]
    simp only [map_sub, map_mul, map_add]
    ring
  rw [e]
  exact Heredity.cone_affine h0 h1

/-- Cells `[2^(-j), 2^(1-j)]`, `j ≤ m`, lie right of both wells, where both factors are
positive: the substituted polynomial has nonnegative Bernstein coefficients (for `j = 0` the
cell is `[1, 2]`, outside `[0, 1]`). -/
theorem pair_far_passes {m j : ℕ} (hjm : j ≤ m) :
    LeafPositive 4 (pairPoly m) ⟨j, 1⟩ := by
  have hdeg := pairPoly_natDegree m
  set l : ℝ := 1 / 2 ^ j
  set w : ℝ := 1 / 2 ^ j
  have hlw : (⟨j, 1⟩ : Leaf).low = l ∧ (⟨j, 1⟩ : Leaf).width = w := by
    simp [Leaf.low, Leaf.width, l, w]
  have hk : (1 : ℝ) ≤ 2 ^ m / 2 ^ j := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hjm
  have hal : (3 * 2 ^ m : ℝ) * l = 3 * (2 ^ m / 2 ^ j) := by simp only [l]; ring
  have halw : (3 * 2 ^ m : ℝ) * (l + w) = 6 * (2 ^ m / 2 ^ j) := by simp only [l, w]; ring
  have c1 := affine_cone (a := 3 * 2 ^ m) (c := 1) (l := l) (w := w) (by rw [hal]; linarith)
    (by rw [halw]; linarith)
  have c2 := affine_cone (a := 3 * 2 ^ m) (c := 2) (l := l) (w := w) (by rw [hal]; linarith)
    (by rw [halw]; linarith)
  have hone : Heredity.Cone 4 (1 : ℝ[X]) := by
    have := Heredity.cone_pow (Heredity.cone_affine (zero_le_one' ℝ) (zero_le_one' ℝ)) 4
    rwa [show (C (1 : ℝ) * (1 - X) + C 1 * X : ℝ[X]) = 1 by simp, one_pow] at this
  have hprod := Heredity.cone_mul c1 c2
  have hsq := Heredity.cone_mul hprod hprod
  have hcone : Heredity.Cone 4 ((pairPoly m).comp (C l + C w * X)) := by
    have := Heredity.cone_add hsq hone
    convert this using 1
    simp only [pairPoly, add_comp, pow_comp, mul_comp, sub_comp, C_comp, X_comp, one_comp,
      ofNat_comp, map_one, map_ofNat]
    ring
  rw [LeafPositive, hlw.1, hlw.2]
  refine ⟨restricted_nonneg_of_cone hdeg hcone, ?_, ?_⟩
  · rw [restricted_first hdeg]
    simp only [pairPoly, eval_add, eval_pow, eval_mul, eval_sub, eval_C, eval_X, eval_one]
    positivity
  · rw [restricted_last hdeg]
    simp only [pairPoly, eval_add, eval_pow, eval_mul, eval_sub, eval_C, eval_X, eval_one]
    positivity

end LowerFamilies

open LowerFamilies

/-- H3: wells cost independently only below a common depth. For every `m`, the wells
`1 / (3 · 2^m)` and `2 / (3 · 2^m)` of `((3 · 2^m X - 1)(3 · 2^m X - 2))^2 + 1` share their
ancestors down to depth `m`. In every dyadic tiling accepted at degree `4`, each leaf holding
either well has depth at least `m + 1`, so the naive sum `1 + D₁ + D₂` is at least `2m + 3`;
yet the branch toward `0` is an accepted tiling with `m + 2` leaves. The overcount, at least
`m + 1`, matches the `m + 1` shared ancestors `[0, 2^(-j)]`, `j ≤ m`. -/
theorem shared_ancestors (m : ℕ) :
    (∀ leaves : List Leaf, DyadicTiling leaves →
      (∀ l ∈ leaves, LeafPositive 4
        (((C (3 * 2 ^ m : ℝ) * X - 1) * (C (3 * 2 ^ m : ℝ) * X - 2)) ^ 2 + 1) l) →
      ∀ l ∈ leaves, ((1 : ℝ) / (3 * 2 ^ m) ∈ Set.Icc l.low l.high ∨
        (2 : ℝ) / (3 * 2 ^ m) ∈ Set.Icc l.low l.high) → m + 1 ≤ l.depth) ∧
      DyadicTiling (toward 0 (m + 1) 0 0) ∧
      (∀ l ∈ toward 0 (m + 1) 0 0, LeafPositive 4
        (((C (3 * 2 ^ m : ℝ) * X - 1) * (C (3 * 2 ^ m : ℝ) * X - 2)) ^ 2 + 1) l) ∧
      (toward 0 (m + 1) 0 0).length = m + 2 := by
  have hdeg := pairPoly_natDegree m
  refine ⟨fun leaves ht hacc l hl ha => ?_, ?_, fun l hl => ?_, toward_length _ _ _ _⟩
  · by_contra hlt
    push Not at hlt
    have hD : l.depth ≤ m := by omega
    have hidx := Greedy.tiling_valid ht l hl
    have hp : (0 : ℝ) < 2 ^ l.depth := by positivity
    have hpm : (0 : ℝ) < 2 ^ m := by positivity
    have hmD : (1 : ℝ) / 2 ^ m ≤ 1 / 2 ^ l.depth :=
      one_div_le_one_div_of_le hp (pow_le_pow_right₀ (by norm_num) hD)
    obtain ⟨a, haI, ha0, ha1⟩ : ∃ a : ℝ, a ∈ Set.Icc l.low l.high ∧ 0 < a ∧ a < 1 / 2 ^ m := by
      rcases ha with ha | ha
      · exact ⟨_, ha, by positivity, by
          rw [div_lt_div_iff₀ (by positivity) hpm]; nlinarith⟩
      · exact ⟨_, ha, by positivity, by
          rw [div_lt_div_iff₀ (by positivity) hpm]; nlinarith⟩
    have hi0 : l.index = 0 := by
      have h1 : (l.index : ℝ) / 2 ^ l.depth < 1 / 2 ^ l.depth := by
        have := haI.1
        simp only [Leaf.low] at this
        linarith
      rw [div_lt_div_iff_of_pos_right hp] at h1
      have : l.index < 1 := by exact_mod_cast h1
      omega
    have hpass : LeafPositive 4 (pairPoly m) l := hacc l hl
    have hsub : LeafPositive 4 (pairPoly m) ⟨m, 0⟩ := leafPositive_sub hdeg hpass
      (by simp [Leaf.low, hi0]) (by
        rw [Leaf.high_eq, Leaf.high_eq, hi0]
        simpa using hmD)
    exact pair_root_fails m (by simpa [LeafPositive, Leaf.low, Leaf.width] using hsub)
  · have h := toward_contiguous (0 : ℝ) (m + 1) 0 0
    simpa [DyadicTiling] using h
  · change LeafPositive 4 (pairPoly m) l
    rcases toward_zero_mem hl with rfl | ⟨j, hj1, hjm, rfl⟩
    · have := pair_left_passes m
      simpa [LeafPositive, Leaf.low, Leaf.width] using this
    · rcases Nat.lt_or_ge j (m + 1) with hj | hj
      · rw [zero_add]
        exact pair_far_passes (m := m) (j := j) (by omega)
      · have hjeq : j = m + 1 := by omega
        subst hjeq
        have := pair_right_passes m
        simpa [LeafPositive, Leaf.low, Leaf.width] using this

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.shared_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.shared_ancestors
