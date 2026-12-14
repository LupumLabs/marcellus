import Navier.Semantics.UnitSign.Weighted
import Navier.Semantics.UnitSign.Depth
import Mathlib.Tactic.LinearCombination

/-! Relation of weighted-square certificates to the landed Bernstein language, and separations.

`Weighted.Cone n f`: `f` is an offset-free core at formal degree `n` with nonnegative weights and
natural caps. It is closed under sums, nonnegative scaling, raising the formal degree and
multiplication by a square.

* Bernstein leaf: a passing leaf `[0, 1]` at the native degree is a weighted certificate with
  monomial squares and Bernstein weights (`bernstein_leaf_weighted_nonneg`). The strict form takes
  its offset from the end coefficients alone (`bernstein_leaf_weighted_pos`, via
  `Weighted.Cone.endPair`).
* Forced factor: `WeightedCertificate.Valid.forced`.
* Separations: `weighted_third_separation` (weighted shorter), `weighted_endpoint_separation`
  (Bernstein shorter than flat weighted certificates).
* W1, one weighted square per block, among certificates with `α = 0`, `β = 0` and `square = 1`:
  refuted for `Nonnegative` (`weighted_w1_refuted`); true for positive quadratics
  (`weighted_w1_quadratic`). -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial

set_option autoImplicit false

noncomputable section

namespace Weighted

section Ring

variable {R : Type*} [CommRing R]

theorem caps_append {n : ℕ} {a₁ a₂ b₁ b₂ : List (R × R[X])} (h₁ : Caps n a₁ a₂)
    (h₂ : Caps n b₁ b₂) : Caps n (a₁ ++ b₁) (a₂ ++ b₂) := by
  unfold Caps at *
  split_ifs at * <;>
  exact ⟨fun e he => (List.mem_append.mp he).elim (h₁.1 e) (h₂.1 e),
    fun e he => (List.mem_append.mp he).elim (h₁.2 e) (h₂.2 e)⟩

theorem core_append (n : ℕ) (a₁ a₂ b₁ b₂ : List (R × R[X])) :
    core n 0 (a₁ ++ b₁) (a₂ ++ b₂) = core n 0 a₁ a₂ + core n 0 b₁ b₂ := by
  unfold core
  split_ifs <;> simp only [sumSq_append, C_0] <;> ring

/-- Weights scaled by `c`. -/
def scaleList (c : R) (l : List (R × R[X])) : List (R × R[X]) := l.map fun e => (c * e.1, e.2)

theorem sumSq_scaleList (c : R) (l : List (R × R[X])) :
    sumSq (scaleList c l) = C c * sumSq l := by
  induction l with
  | nil => simp [scaleList]
  | cons e l ih =>
    simp only [scaleList, List.map_cons, sumSq_cons, map_mul] at ih ⊢
    rw [ih]
    ring

/-- Square polynomials multiplied by `h`. -/
def mulList (h : R[X]) (l : List (R × R[X])) : List (R × R[X]) := l.map fun e => (e.1, h * e.2)

theorem sumSq_mulList (h : R[X]) (l : List (R × R[X])) :
    sumSq (mulList h l) = h ^ 2 * sumSq l := by
  induction l with
  | nil => simp [mulList]
  | cons e l ih =>
    simp only [mulList, List.map_cons, sumSq_cons] at ih ⊢
    rw [ih]
    ring

theorem natDegree_mulList {h : R[X]} {l : List (R × R[X])} {a b : ℕ}
    (hh : h.natDegree ≤ a) (hl : ∀ e ∈ l, e.2.natDegree ≤ b) :
    ∀ e ∈ mulList h l, e.2.natDegree ≤ a + b := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact natDegree_mul_le.trans (add_le_add hh (hl e' he'))

theorem natDegree_one_sub_X_le [Nontrivial R] : (1 - X : R[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)

theorem natDegree_monomialSq [Nontrivial R] (a b : ℕ) :
    (X ^ a * (1 - X) ^ b : R[X]).natDegree ≤ a + b :=
  natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le a)
    (natDegree_pow_le.trans (by nlinarith [natDegree_one_sub_X_le (R := R)])))

/-- The square index `k` at formal degree `N`: `X ^ (k / 2) * (1 - X) ^ ((N - k) / 2)`. -/
def bernsteinSquare (N k : ℕ) : R[X] := X ^ (k / 2) * (1 - X) ^ ((N - k) / 2)

/-- The Bernstein monomial `X ^ k (1 - X) ^ (N - k)` is its multiplier times its square. -/
theorem bernstein_split (N k : ℕ) :
    (X ^ k * (1 - X) ^ (N - k) : R[X]) =
      X ^ (k % 2) * (1 - X) ^ ((N - k) % 2) * bernsteinSquare N k ^ 2 := by
  have h1 : (X : R[X]) ^ k = X ^ (k % 2) * (X ^ (k / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm (k / 2) 2, Nat.mod_add_div]
  have h2 : (1 - X : R[X]) ^ (N - k) =
      (1 - X) ^ ((N - k) % 2) * ((1 - X) ^ ((N - k) / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm ((N - k) / 2) 2, Nat.mod_add_div]
  rw [h1, h2, bernsteinSquare]
  ring

theorem natDegree_bernsteinSquare [Nontrivial R] (N k : ℕ) :
    (bernsteinSquare N k : R[X]).natDegree ≤ k / 2 + (N - k) / 2 :=
  natDegree_monomialSq _ _

end Ring

section Order

variable {R : Type*} [CommRing R] [PartialOrder R]

theorem weights_nil : Weights ([] : List (R × R[X])) := fun _ h => absurd h List.not_mem_nil

theorem weights_append {l₁ l₂ : List (R × R[X])} (h₁ : Weights l₁) (h₂ : Weights l₂) :
    Weights (l₁ ++ l₂) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  exacts [h₁ e h, h₂ e h]

theorem weights_mulList {h : R[X]} {l : List (R × R[X])} (hl : Weights l) :
    Weights (mulList h l) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact hl e' he'

end Order

section Cone

variable {K : Type*} [Field K] [LinearOrder K]

/-- `f` is an offset-free core at formal degree `n`: nonnegative weights, natural caps. -/
def Cone (n : ℕ) (f : K[X]) : Prop :=
  ∃ first second : List (K × K[X]), Weights first ∧ Weights second ∧ Caps n first second ∧
    f = core n 0 first second

theorem Cone.zero (n : ℕ) : Cone n (0 : K[X]) := by
  refine ⟨[], [], weights_nil, weights_nil, ?_, ?_⟩
  · unfold Caps
    split_ifs <;> simp
  · unfold core
    split_ifs <;> simp

theorem Cone.add {n : ℕ} {f g : K[X]} (hf : Cone n f) (hg : Cone n g) : Cone n (f + g) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hca, rfl⟩ := hf
  obtain ⟨b₁, b₂, hb₁, hb₂, hcb, rfl⟩ := hg
  exact ⟨a₁ ++ b₁, a₂ ++ b₂, weights_append ha₁ hb₁, weights_append ha₂ hb₂,
    caps_append hca hcb, (core_append n a₁ a₂ b₁ b₂).symm⟩

theorem Cone.sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → K[X])
    (h : ∀ i ∈ s, Cone n (f i)) : Cone n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Cone n) (fun _ _ => Cone.add) (Cone.zero n) h

theorem Cone.smul [IsStrictOrderedRing K] {n : ℕ} {c : K} (hc : 0 ≤ c) {f : K[X]} (hf : Cone n f) :
    Cone n (C c * f) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hca, rfl⟩ := hf
  have hw {l : List (K × K[X])} (hl : Weights l) : Weights (scaleList c l) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact mul_nonneg hc (hl e' he')
  have hcap : Caps n (scaleList c a₁) (scaleList c a₂) := by
    unfold Caps at hca ⊢
    have hm {l : List (K × K[X])} {b : ℕ} (hb : ∀ e ∈ l, e.2.natDegree + b ≤ n / 2) :
        ∀ e ∈ scaleList c l, e.2.natDegree + b ≤ n / 2 := by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact hb e' he'
    split_ifs at hca ⊢
    · exact ⟨hm (b := 0) hca.1, hm hca.2⟩
    · exact ⟨hm (b := 0) hca.1, hm (b := 0) hca.2⟩
  refine ⟨scaleList c a₁, scaleList c a₂, hw ha₁, hw ha₂, hcap, ?_⟩
  unfold core
  split_ifs <;> simp only [sumSq_scaleList, C_0] <;> ring

/-- Raising the formal degree by one: `1 = X + (1 - X)` in the multipliers. -/
theorem Cone.lift {n : ℕ} {f : K[X]} (hf : Cone n f) : Cone (n + 1) f := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hca, rfl⟩ := hf
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [caps_even] at hca
    refine ⟨a₁ ++ mulList (1 - X) a₂, a₁ ++ mulList X a₂,
      weights_append ha₁ (weights_mulList ha₂), weights_append ha₁ (weights_mulList ha₂),
      ?_, ?_⟩
    · rw [caps_odd]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · rcases List.mem_append.mp he with h | h
        · exact hca.1 e h
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
          have := hca.2 e' he'
          exact natDegree_mul_le.trans (by linarith [natDegree_one_sub_X_le (R := K)])
      · rcases List.mem_append.mp he with h | h
        · exact hca.1 e h
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
          have := hca.2 e' he'
          exact natDegree_mul_le.trans (by linarith [natDegree_X_le (R := K)])
    · rw [core_even, core_odd, sumSq_append, sumSq_append, sumSq_mulList, sumSq_mulList]
      ring
  · rw [caps_odd] at hca
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    refine ⟨mulList X a₁ ++ mulList (1 - X) a₂, a₁ ++ a₂,
      weights_append (weights_mulList ha₁) (weights_mulList ha₂), weights_append ha₁ ha₂,
      ?_, ?_⟩
    · rw [caps_even]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · rcases List.mem_append.mp he with h | h
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
          have := hca.1 e' he'
          exact natDegree_mul_le.trans (by linarith [natDegree_X_le (R := K)])
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
          have := hca.2 e' he'
          exact natDegree_mul_le.trans (by linarith [natDegree_one_sub_X_le (R := K)])
      · rcases List.mem_append.mp he with h | h
        · linarith [hca.1 e h]
        · linarith [hca.2 e h]
    · rw [core_even, core_odd, sumSq_append, sumSq_append, sumSq_mulList, sumSq_mulList]
      ring

theorem Cone.mono {n n' : ℕ} (h : n ≤ n') {f : K[X]} (hf : Cone n f) : Cone n' f := by
  induction n', h using Nat.le_induction with
  | base => exact hf
  | succ n' _ ih => exact ih.lift

/-- Multiplying by the square of a polynomial of degree `≤ k` raises the formal degree by
`2 k`. -/
theorem Cone.mul_sq {n k : ℕ} {f F : K[X]} (hf : Cone n f) (hF : F.natDegree ≤ k) :
    Cone (n + 2 * k) (F ^ 2 * f) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hca, rfl⟩ := hf
  refine ⟨mulList F a₁, mulList F a₂, weights_mulList ha₁, weights_mulList ha₂, ?_, ?_⟩
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [caps_even] at hca
      rw [show 2 * m + 2 * k = 2 * (m + k) by ring, caps_even]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        have := hca.1 e' he'
        exact natDegree_mul_le.trans (by linarith)
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        have := hca.2 e' he'
        have := natDegree_mul_le (p := F) (q := e'.2)
        linarith
    · rw [caps_odd] at hca
      rw [show 2 * m + 1 + 2 * k = 2 * (m + k) + 1 by ring, caps_odd]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        have := hca.1 e' he'
        exact natDegree_mul_le.trans (by linarith)
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        have := hca.2 e' he'
        exact natDegree_mul_le.trans (by linarith)
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * m + 2 * k = 2 * (m + k) by ring, core_even, core_even, sumSq_mulList,
        sumSq_mulList]
      simp only [C_0]
      ring
    · rw [show 2 * m + 1 + 2 * k = 2 * (m + k) + 1 by ring, core_odd, core_odd, sumSq_mulList,
        sumSq_mulList]
      simp only [C_0]
      ring

theorem Cone.first_even {m : ℕ} {c : K} (hc : 0 ≤ c) {F : K[X]} (hF : F.natDegree ≤ m) :
    Cone (2 * m) (C c * F ^ 2) := by
  refine ⟨[(c, F)], [], ?_, weights_nil, ?_, ?_⟩
  · simpa [Weights] using hc
  · rw [caps_even]
    simpa using hF
  · rw [core_even]
    simp

theorem Cone.second_even {m : ℕ} {c : K} (hc : 0 ≤ c) {G : K[X]}
    (hG : G.natDegree + 1 ≤ m) : Cone (2 * m) (X * (1 - X) * (C c * G ^ 2)) := by
  refine ⟨[], [(c, G)], weights_nil, ?_, ?_, ?_⟩
  · simpa [Weights] using hc
  · rw [caps_even]
    simpa using hG
  · rw [core_even]
    simp

theorem Cone.first_odd {m : ℕ} {c : K} (hc : 0 ≤ c) {F : K[X]} (hF : F.natDegree ≤ m) :
    Cone (2 * m + 1) (X * (C c * F ^ 2)) := by
  refine ⟨[(c, F)], [], ?_, weights_nil, ?_, ?_⟩
  · simpa [Weights] using hc
  · rw [caps_odd]
    simpa using hF
  · rw [core_odd]
    simp

theorem Cone.second_odd {m : ℕ} {c : K} (hc : 0 ≤ c) {G : K[X]} (hG : G.natDegree ≤ m) :
    Cone (2 * m + 1) ((1 - X) * (C c * G ^ 2)) := by
  refine ⟨[], [(c, G)], weights_nil, ?_, ?_, ?_⟩
  · simpa [Weights] using hc
  · rw [caps_odd]
    simpa using hG
  · rw [core_odd]
    simp

/-- `X ^ (2 i)` at every formal degree `n ≥ 2 i`. -/
theorem Cone.even_monomial {n i : ℕ} (hi : i ≤ n / 2) {c : K} (hc : 0 ≤ c) :
    Cone n (C c * X ^ (2 * i)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hi' : i ≤ m := by omega
    have h := Cone.first_even hc (natDegree_X_pow_le (R := K) i |>.trans hi')
    rwa [← pow_mul, mul_comm i 2] at h
  · have hi' : i ≤ m := by omega
    have h := (Cone.first_odd hc (natDegree_X_pow_le (R := K) i |>.trans hi')).add
      (Cone.second_odd hc (natDegree_X_pow_le (R := K) i |>.trans hi'))
    convert h using 1
    rw [← pow_mul, mul_comm i 2]
    ring

theorem Cone.const (n : ℕ) {c : K} (hc : 0 ≤ c) : Cone n (C c) := by
  simpa using Cone.even_monomial (n := n) (i := 0) (Nat.zero_le _) hc

theorem Cone.bernstein {N k : ℕ} (hk : k ≤ N) {c : K} (hc : 0 ≤ c) :
    Cone N (C c * (X ^ k * (1 - X) ^ (N - k))) := by
  rw [bernstein_split]
  have hd := natDegree_bernsteinSquare (R := K) N k
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (2 * m - k) % 2 = 0 := by omega
      rw [h, h', pow_zero, pow_zero, one_mul, one_mul]
      exact Cone.first_even (m := m) hc (hd.trans (by omega))
    · have h' : (2 * m - k) % 2 = 1 := by omega
      rw [h, h', pow_one, pow_one]
      convert Cone.second_even (m := m) hc (G := bernsteinSquare (2 * m) k) (by omega) using 1
      ring
  · rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (2 * m + 1 - k) % 2 = 1 := by omega
      rw [h, h', pow_zero, pow_one, one_mul]
      convert Cone.second_odd (m := m) hc (G := bernsteinSquare (2 * m + 1) k) (hd.trans (by omega))
        using 1
      ring
    · have h' : (2 * m + 1 - k) % 2 = 0 := by omega
      rw [h, h', pow_zero, pow_one, mul_one]
      convert Cone.first_odd (m := m) hc (F := bernsteinSquare (2 * m + 1) k) (hd.trans (by omega))
        using 1
      ring

/-- `(1 - X) ^ N + X ^ N - (1/2) ^ (2 N - 1)` (natural subtraction) is an offset-free core: the
strict margin a Bernstein leaf with positive end coefficients carries. With
`P_N = (1 - X)^N + X^N`, halving: `P_{2m} = ((1 - X)^m - X^m)² / 2 + P_m² / 2`; odd step:
`2 P_{2m+1} = (1 - 2X)² ∑ (1 - X)^i X^(2m - 1 - i) + P_{2m}`. -/
theorem Cone.endPair [IsStrictOrderedRing K] (N : ℕ) :
    Cone N ((1 - X) ^ N + X ^ N - C ((1 / 2 : K) ^ (2 * N - 1))) := by
  have hc : (C (1 / 2 : K)) * 2 = 1 := by
    rw [show (2 : K[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  have hhalf : (0 : K) ≤ 1 / 2 := by norm_num
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · cases m with
    | zero =>
      convert Cone.const (K := K) 0 zero_le_one using 1
      simp only [mul_zero, Nat.zero_sub, pow_zero, map_one]
      ring
    | succ m =>
      have h := ih (m + 1) (by omega)
      have hF : ((1 - X) ^ (m + 1) - X ^ (m + 1) : K[X]).natDegree ≤ m + 1 :=
        (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le.trans
          (by nlinarith [natDegree_one_sub_X_le (R := K)])) (natDegree_X_pow_le _))
      have hP : ((1 - X) ^ (m + 1) + X ^ (m + 1) - C ((1 / 2 : K) ^ (2 * (m + 1) - 1)) :
          K[X]).natDegree ≤ m + 1 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (natDegree_pow_le.trans (by nlinarith [natDegree_one_sub_X_le (R := K)]))
            (natDegree_X_pow_le _))) (by simp))
      have h1 := Cone.first_even (m := m + 1) hhalf hF
      have h2 := Cone.first_even (m := m + 1) hhalf hP
      have h3 := Cone.smul (pow_nonneg hhalf (2 * (m + 1) - 1))
        (Cone.mono (n' := 2 * (m + 1)) (by omega) h)
      convert (h1.add h2).add h3 using 1
      have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have e2 : 2 * (2 * (m + 1)) - 1 = 4 * m + 3 := by omega
      rw [e1, e2]
      simp only [map_pow]
      linear_combination (-((1 - X) ^ (2 * (m + 1)) + X ^ (2 * (m + 1)) -
        C (1 / 2 : K) ^ (2 * m + 1) * ((1 - X) ^ (m + 1) + X ^ (m + 1)) +
        C (1 / 2 : K) ^ (4 * m + 2))) * hc
  · cases m with
    | zero =>
      convert Cone.const (K := K) 1 hhalf using 1
      simp only [mul_zero, zero_add, pow_one, Nat.reduceMul, Nat.add_one_sub_one]
      rw [show (1 - X : K[X]) + X - C (1 / 2) = C 1 - C (1 / 2) by simp, ← C_sub]
      norm_num
    | succ m =>
      have h := ih (2 * (m + 1)) (by omega)
      set M : K[X] := ∑ i ∈ range (2 * m + 2), (1 - X) ^ i * X ^ (2 * m + 2 - 1 - i) with hMdef
      have hM : M * ((1 - X) - X) = (1 - X) ^ (2 * m + 2) - X ^ (2 * m + 2) :=
        geom_sum₂_mul _ _ _
      have hMc : Cone (2 * m + 1) M := by
        refine Cone.sum _ _ fun i hi => ?_
        have hi' : i ≤ 2 * m + 1 := by simpa [Nat.lt_succ_iff] using mem_range.mp hi
        convert Cone.bernstein (K := K) (N := 2 * m + 1) (k := 2 * m + 2 - 1 - i) (by omega)
          zero_le_one using 1
        rw [C_1, one_mul, show 2 * m + 1 - (2 * m + 2 - 1 - i) = i by omega]
        ring
      have hF : ((1 - X) - X : K[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le natDegree_one_sub_X_le natDegree_X_le)
      have h1 := Cone.smul hhalf (Cone.mul_sq hMc hF)
      rw [show 2 * m + 1 + 2 * 1 = 2 * (m + 1) + 1 by ring] at h1
      have h2 := Cone.smul hhalf h.lift
      have h3 := Cone.const (2 * (m + 1) + 1)
        (sub_nonneg.mpr (pow_le_pow_of_le_one hhalf (by norm_num : (1 / 2 : K) ≤ 1)
          (by omega : 4 * m + 4 ≤ 4 * m + 5)))
      convert (h1.add h2).add h3 using 1
      have e1 : 2 * (2 * (m + 1) + 1) - 1 = 4 * m + 5 := by omega
      have e2 : 2 * (2 * (m + 1)) - 1 = 4 * m + 3 := by omega
      rw [e1, e2]
      simp only [map_pow, map_sub]
      linear_combination (-(C (1 / 2 : K) * ((1 - X) - X))) * hM -
        ((1 - X) ^ (2 * (m + 1) + 1) + X ^ (2 * (m + 1) + 1)) * hc

end Cone

theorem list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

section Bernstein

variable {K : Type*} [Field K]

/-- First-block entries read off coefficients `b` at formal degree `N`: the indices `k` with the
parity of `N`, weight `b k * C(N, k)`, square `X ^ (k / 2) (1 - X) ^ ((N - k) / 2)`. -/
def bernsteinFirst (N : ℕ) (b : ℕ → K) : List (K × K[X]) :=
  ((List.range (N + 1)).filter fun k => decide (k % 2 = N % 2)).map
    fun k => (b k * N.choose k, bernsteinSquare N k)

/-- Second-block entries: the indices of the other parity. -/
def bernsteinSecond (N : ℕ) (b : ℕ → K) : List (K × K[X]) :=
  ((List.range (N + 1)).filter fun k => decide ¬(k % 2 = N % 2)).map
    fun k => (b k * N.choose k, bernsteinSquare N k)

theorem sumSq_listMap {α : Type*} (l : List α) (g : α → K × K[X]) :
    sumSq (l.map g) = (l.map fun a => C (g a).1 * (g a).2 ^ 2).sum := by
  simp [sumSq, Function.comp_def]

/-- The two lists sum to the Bernstein form `∑ b k C(N, k) X ^ k (1 - X) ^ (N - k)`. -/
theorem core_bernstein (N : ℕ) (b : ℕ → K) :
    core N 0 (bernsteinFirst N b) (bernsteinSecond N b) =
      ∑ k ∈ range (N + 1), C (b k * N.choose k) * (X ^ k * (1 - X) ^ (N - k)) := by
  set T : ℕ → K[X] := fun k => C (b k * N.choose k) * (X ^ k * (1 - X) ^ (N - k))
  set mult₁ : K[X] := X ^ (N % 2)
  set mult₂ : K[X] := X ^ (1 - N % 2) * (1 - X)
  have hcore : core N 0 (bernsteinFirst N b) (bernsteinSecond N b) =
      mult₁ * sumSq (bernsteinFirst N b) + mult₂ * sumSq (bernsteinSecond N b) := by
    unfold core
    split_ifs with h
    · simp [mult₁, mult₂, h]
    · have h' : N % 2 = 1 := by omega
      simp [mult₁, mult₂, h']
  have hf : mult₁ * sumSq (bernsteinFirst N b) =
      (((List.range (N + 1)).filter fun k => decide (k % 2 = N % 2)).map T).sum := by
    rw [bernsteinFirst, sumSq_listMap, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
    obtain ⟨hk₁, hk₂⟩ := List.mem_filter.mp hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (List.mem_range.mp hk₁)
    have hp : k % 2 = N % 2 := of_decide_eq_true hk₂
    simp only [T, bernstein_split N k]
    rw [show (N - k) % 2 = 0 by omega, hp]
    ring
  have hs : mult₂ * sumSq (bernsteinSecond N b) =
      (((List.range (N + 1)).filter fun k => decide ¬(k % 2 = N % 2)).map T).sum := by
    rw [bernsteinSecond, sumSq_listMap, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
    obtain ⟨hk₁, hk₂⟩ := List.mem_filter.mp hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (List.mem_range.mp hk₁)
    have hp : ¬(k % 2 = N % 2) := of_decide_eq_true hk₂
    simp only [T, bernstein_split N k]
    rw [show (N - k) % 2 = 1 by omega, show k % 2 = 1 - N % 2 by omega]
    ring
  rw [hcore, hf, hs, List.sum_map_filter_add_sum_map_filter_not, list_sum_range]

theorem caps_bernstein (N : ℕ) (b : ℕ → K) :
    Caps N (bernsteinFirst N b) (bernsteinSecond N b) := by
  have hd (k : ℕ) := natDegree_bernsteinSquare (R := K) N k
  have mem {k : ℕ} {q : ℕ → Bool} (hk : k ∈ (List.range (N + 1)).filter q) :
      k ≤ N ∧ q k = true :=
    ⟨Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hk).1),
      (List.mem_filter.mp hk).2⟩
  unfold Caps
  split_ifs with hN
  · refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨hkN, hp⟩ := mem hk
      have := hd k
      have := of_decide_eq_true hp
      simp only
      omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨hkN, hp⟩ := mem hk
      have := hd k
      have := of_decide_eq_true hp
      simp only
      omega
  · refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨hkN, hp⟩ := mem hk
      have := hd k
      simp only
      omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨hkN, hp⟩ := mem hk
      have := hd k
      simp only
      omega

theorem weights_bernstein [LinearOrder K] [IsStrictOrderedRing K] {N : ℕ} {b : ℕ → K}
    (hb : ∀ k ≤ N, 0 ≤ b k) :
    Weights (bernsteinFirst N b) ∧ Weights (bernsteinSecond N b) := by
  have h {q : ℕ → Bool} : Weights (((List.range (N + 1)).filter q).map
      fun k => (b k * N.choose k, (bernsteinSquare N k : K[X]))) := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact mul_nonneg (hb k (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hk).1)))
      (Nat.cast_nonneg _)
  exact ⟨h, h⟩

end Bernstein

end Weighted

open Weighted

/-- A flat certificate: scale `1`, no endpoint powers, `S = 1`. -/
def WeightedCertificate.flat (E : ℚ) (first second : List (ℚ × ℚ[X])) : WeightedCertificate :=
  ⟨1, 0, 0, 1, E, first, second⟩

theorem WeightedCertificate.flat_valid {p : ℚ[X]} {E : ℚ} {first second : List (ℚ × ℚ[X])}
    (hE : 0 ≤ E) (h₁ : Weights first) (h₂ : Weights second)
    (hcaps : Caps p.natDegree first second) (hp : p = Weighted.core p.natDegree E first second) :
    (WeightedCertificate.flat E first second).Valid p := by
  have hn : (WeightedCertificate.flat E first second).coreDegree p = p.natDegree := by
    simp [WeightedCertificate.coreDegree, WeightedCertificate.flat]
  refine ⟨by simp [WeightedCertificate.flat], by simp [WeightedCertificate.flat], hE, h₁, h₂,
    by simp [WeightedCertificate.flat], by rw [hn]; exact hcaps, ?_⟩
  rw [WeightedCertificate.core, hn]
  simpa [WeightedCertificate.flat] using hp

/-- A flat certificate from an offset and an offset-free core at the natural degree. -/
theorem WeightedCertificate.exists_flat {p : ℚ[X]} {E : ℚ} (hE : 0 ≤ E)
    (h : Cone p.natDegree (p - C E)) :
    ∃ first second, (WeightedCertificate.flat E first second).Valid p := by
  obtain ⟨first, second, h₁, h₂, hcaps, hp⟩ := h
  refine ⟨first, second, WeightedCertificate.flat_valid hE h₁ h₂ hcaps ?_⟩
  rw [core_offset, ← hp]
  ring

theorem WeightedCertificate.flat_positiveShape {E : ℚ} (hE : 0 < E)
    (first second : List (ℚ × ℚ[X])) : (WeightedCertificate.flat E first second).PositiveShape :=
  ⟨hE, rfl, rfl, natDegree_one⟩

/-- Bernstein coefficients of a rational polynomial on `[0, 1]` at formal degree `N`, over `ℚ`. -/
def Weighted.ratBernstein (N : ℕ) (h : ℚ[X]) (k : ℕ) : ℚ :=
  ∑ i : Fin (N + 1), h.coeff i * ((k.choose i : ℚ) / N.choose i)

theorem Weighted.ratBernstein_cast (N : ℕ) (h : ℚ[X]) (k : Fin (N + 1)) :
    (ratBernstein N h k : ℝ) = restricted N (h.map (algebraMap ℚ ℝ)) 0 1 k := by
  rw [restricted_unit, bernstein, BernsteinEnclosure.controls, ratBernstein]
  push_cast
  simp [powers, coeff_map]

/-- The Bernstein expansion over `ℚ`. -/
theorem Weighted.bernstein_expansion {N : ℕ} {h : ℚ[X]} (hN : h.natDegree ≤ N) :
    h = ∑ k ∈ range (N + 1), C (ratBernstein N h k * N.choose k) * (X ^ k * (1 - X) ^ (N - k)) := by
  apply map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply Polynomial.funext
  intro x
  have hN' : (h.map (algebraMap ℚ ℝ)).natDegree ≤ N := by rwa [natDegree_map]
  have hv := restricted_value hN' 0 1 x
  rw [zero_add, one_mul] at hv
  rw [hv, Polynomial.map_sum, eval_finsetSum, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [BernsteinEnclosure.weight_formula, ← ratBernstein_cast]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, map_X, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, map_mul,
    map_natCast, eq_ratCast, Polynomial.map_natCast, eval_natCast]
  ring

/-- The weighted certificate of one Bernstein leaf `[0, 1]` at the native degree `N = deg h`:
monomial squares `X ^ a (1 - X) ^ b`, weights `b_k C(N, k)`, offset `0`. -/
def Weighted.bernsteinCertificate (h : ℚ[X]) : WeightedCertificate :=
  WeightedCertificate.flat 0 (bernsteinFirst h.natDegree (ratBernstein h.natDegree h))
    (bernsteinSecond h.natDegree (ratBernstein h.natDegree h))

/-- Nonnegative Bernstein coefficients on `[0, 1]` at the native degree give a valid weighted
certificate with the same data: the claim `Nonnegative`. -/
theorem Weighted.bernsteinCertificate_valid (h : ℚ[X])
    (hnn : ∀ k, 0 ≤ restricted h.natDegree (h.map (algebraMap ℚ ℝ)) 0 1 k) :
    (bernsteinCertificate h).Valid h := by
  have hb : ∀ k ≤ h.natDegree, 0 ≤ ratBernstein h.natDegree h k := by
    intro k hk
    have := hnn ⟨k, Nat.lt_succ_iff.mpr hk⟩
    rw [← ratBernstein_cast] at this
    exact_mod_cast this
  obtain ⟨h₁, h₂⟩ := weights_bernstein hb
  refine WeightedCertificate.flat_valid le_rfl h₁ h₂ (caps_bernstein _ _) ?_
  rw [core_bernstein]
  exact bernstein_expansion le_rfl

/-- One passing Bernstein leaf `[0, 1]` at the native degree `N = deg h` is a weighted
certificate (`Nonnegative`) with the same data: scale `1`, no endpoint powers, `S = 1`, offset `0`,
and for each index `k` the monomial square `X ^ (k / 2) (1 - X) ^ ((N - k) / 2)` with weight the
`k`-th Bernstein coefficient times `C(N, k)`, in the first block when `N - k` is even and in the
second when it is odd. -/
theorem bernstein_leaf_weighted_nonneg (h : ℚ[X])
    (hpass : Passes h.natDegree (h.map (algebraMap ℚ ℝ)) 0 1) :
    ∃ c : WeightedCertificate, c.Valid h ∧ c.scale = 1 ∧ c.alpha = 0 ∧ c.beta = 0 ∧
      c.square = 1 ∧ c.offset = 0 ∧
      (∀ e ∈ c.first, ∃ k : Fin (h.natDegree + 1), (h.natDegree - k) % 2 = 0 ∧
        (e.1 : ℝ) = restricted h.natDegree (h.map (algebraMap ℚ ℝ)) 0 1 k *
          h.natDegree.choose k ∧
        e.2 = X ^ ((k : ℕ) / 2) * (1 - X) ^ ((h.natDegree - k) / 2)) ∧
      ∀ e ∈ c.second, ∃ k : Fin (h.natDegree + 1), (h.natDegree - k) % 2 = 1 ∧
        (e.1 : ℝ) = restricted h.natDegree (h.map (algebraMap ℚ ℝ)) 0 1 k *
          h.natDegree.choose k ∧
        e.2 = X ^ ((k : ℕ) / 2) * (1 - X) ^ ((h.natDegree - k) / 2) := by
  have hk {q : ℕ → Bool} {b : ℕ}
      (hq : ∀ k, k < h.natDegree + 1 → q k = true → (h.natDegree - k) % 2 = b)
      {e : ℚ × ℚ[X]} (he : e ∈ ((List.range (h.natDegree + 1)).filter q).map
        fun k => (ratBernstein h.natDegree h k * h.natDegree.choose k,
          (bernsteinSquare h.natDegree k : ℚ[X]))) : ∃ k : Fin (h.natDegree + 1),
        (h.natDegree - k) % 2 = b ∧
        (e.1 : ℝ) = restricted h.natDegree (h.map (algebraMap ℚ ℝ)) 0 1 k *
          h.natDegree.choose k ∧
        e.2 = X ^ ((k : ℕ) / 2) * (1 - X) ^ ((h.natDegree - k) / 2) := by
    obtain ⟨k, hkmem, rfl⟩ := List.mem_map.mp he
    have hkN := List.mem_range.mp (List.mem_filter.mp hkmem).1
    refine ⟨⟨k, hkN⟩, hq k hkN (List.mem_filter.mp hkmem).2, ?_, rfl⟩
    rw [← ratBernstein_cast]
    push_cast
    rfl
  refine ⟨bernsteinCertificate h, bernsteinCertificate_valid h hpass.1, rfl, rfl, rfl, rfl, rfl,
    fun e he => hk (fun k hkN hq => ?_) he, fun e he => hk (fun k hkN hq => ?_) he⟩
  · have := of_decide_eq_true hq
    omega
  · have := of_decide_eq_true hq
    omega

theorem Weighted.eval_map_ratCast (h : ℚ[X]) (q : ℚ) :
    (h.map (algebraMap ℚ ℝ)).eval (q : ℝ) = ((h.eval q : ℚ) : ℝ) := by
  rw [eval_map, ← eq_ratCast (algebraMap ℚ ℝ), eval₂_hom, eq_ratCast]

theorem Weighted.ratBernstein_zero (h : ℚ[X]) : ratBernstein h.natDegree h 0 = h.eval 0 := by
  have hc := ratBernstein_cast h.natDegree h 0
  rw [restricted_first (by rw [natDegree_map])] at hc
  have := eval_map_ratCast h 0
  push_cast at this hc
  exact_mod_cast hc.trans this

theorem Weighted.ratBernstein_top (h : ℚ[X]) :
    ratBernstein h.natDegree h h.natDegree = h.eval 1 := by
  have hc := ratBernstein_cast h.natDegree h (Fin.last _)
  rw [restricted_last (by rw [natDegree_map])] at hc
  have := eval_map_ratCast h 1
  push_cast at this hc
  rw [zero_add] at hc
  exact_mod_cast hc.trans this

/-- One passing Bernstein leaf `[0, 1]` at the native degree certifies `Positive`. The offset is
extracted from the end coefficients `h 0`, `h 1` alone: `μ = min (h 0) (h 1)` times the margin
`(1/2) ^ (2 N - 1)` of `(1 - X) ^ N + X ^ N` (`Cone.endPair`); interior coefficients may
vanish. -/
theorem bernstein_leaf_weighted_pos (h : ℚ[X])
    (hpass : Passes h.natDegree (h.map (algebraMap ℚ ℝ)) 0 1) :
    ∃ c : WeightedCertificate, c.Valid h ∧ c.PositiveShape ∧ c.scale = 1 ∧ c.square = 1 ∧
      c.offset = min (h.eval 0) (h.eval 1) * (1 / 2) ^ (2 * h.natDegree - 1) := by
  set N := h.natDegree with hNdef
  have hdeg : (h.map (algebraMap ℚ ℝ)).natDegree ≤ N := by rw [natDegree_map]
  have hb : ∀ k ≤ N, 0 ≤ ratBernstein N h k := by
    intro k hk
    have := hpass.1 ⟨k, Nat.lt_succ_iff.mpr hk⟩
    rw [← ratBernstein_cast] at this
    exact_mod_cast this
  have h0 : 0 < h.eval 0 := by
    have := hpass.2.1
    rw [restricted_first hdeg] at this
    have e := eval_map_ratCast h 0
    push_cast at e
    rw [e] at this
    exact_mod_cast this
  have h1 : 0 < h.eval 1 := by
    have := hpass.2.2
    rw [restricted_last hdeg, zero_add] at this
    have e := eval_map_ratCast h 1
    push_cast at e
    rw [e] at this
    exact_mod_cast this
  set μ := min (h.eval 0) (h.eval 1) with hμdef
  have hμ : 0 < μ := lt_min h0 h1
  set ε : ℚ := (1 / 2) ^ (2 * N - 1) with hεdef
  have hE : 0 < μ * ε := by positivity
  suffices hcone : Cone N (h - C (μ * ε)) by
    obtain ⟨f, s, hv⟩ := WeightedCertificate.exists_flat hE.le hcone
    exact ⟨_, hv, WeightedCertificate.flat_positiveShape hE _ _, rfl, rfl, rfl⟩
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hc : h = C (h.eval 0) := by
      rw [← coeff_zero_eq_eval_zero]
      exact eq_C_of_natDegree_eq_zero hN0
    have h10 : h.eval 1 = h.eval 0 := by
      rw [hc]
      simp
    have : h - C (μ * ε) = 0 := by
      rw [hμdef, h10, min_self, hεdef, hN0]
      simp only [mul_zero, Nat.zero_sub, pow_zero, mul_one]
      exact sub_eq_zero.mpr hc
    rw [this]
    exact Cone.zero N
  · set b := ratBernstein N h with hbdef
    have hb0 : b 0 = h.eval 0 := ratBernstein_zero h
    have hbN : b N = h.eval 1 := ratBernstein_top h
    set B : ℕ → ℚ[X] := fun k => X ^ k * (1 - X) ^ (N - k) with hBdef
    set g : ℕ → ℚ[X] := fun k => C (b k * N.choose k) * B k -
      (if k = 0 then C μ * B 0 else 0) - (if k = N then C μ * B N else 0) with hgdef
    have hg : ∀ k ∈ range (N + 1), Cone N (g k) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
      by_cases hk0 : k = 0
      · subst hk0
        have hne : (0 : ℕ) ≠ N := by omega
        have : g 0 = C (b 0 - μ) * B 0 := by
          simp only [hgdef, ↓reduceIte, if_neg hne, Nat.choose_zero_right, Nat.cast_one, mul_one,
            sub_zero, map_sub]
          ring
        rw [this]
        exact Cone.bernstein hkN (by rw [hb0]; exact sub_nonneg.mpr (min_le_left _ _))
      by_cases hkN' : k = N
      · subst hkN'
        have : g N = C (b N - μ) * B N := by
          simp only [hgdef, if_neg hk0, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one,
            sub_zero, map_sub]
          ring
        rw [this]
        exact Cone.bernstein le_rfl (by rw [hbN]; exact sub_nonneg.mpr (min_le_right _ _))
      · have : g k = C (b k * N.choose k) * B k := by
          simp only [hgdef, if_neg hk0, if_neg hkN', sub_zero]
        rw [this]
        exact Cone.bernstein hkN (mul_nonneg (hb k hkN) (Nat.cast_nonneg _))
    have hsum : ∑ k ∈ range (N + 1), g k = h - C μ * (1 - X) ^ N - C μ * X ^ N := by
      simp only [hgdef, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_range,
        if_pos (Nat.succ_pos N), if_pos (Nat.lt_succ_self N)]
      rw [← bernstein_expansion le_rfl]
      simp [hBdef]
    have hcone := (Cone.sum _ _ hg).add (Cone.smul hμ.le (Cone.endPair (K := ℚ) N))
    convert hcone using 1
    rw [hsum, hεdef, map_mul]
    ring


namespace Weighted

section Eval

variable {K : Type*} [Field K] [LinearOrder K]

theorem eval_sumSq_nonneg [IsStrictOrderedRing K] {l : List (K × K[X])} (hl : Weights l) (u : K) :
    0 ≤ (sumSq l).eval u := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := hl e (List.mem_cons_self ..)
    have := ih fun e' h => hl e' (List.mem_cons_of_mem _ h)
    simp only [sumSq_cons, eval_add, eval_mul, eval_C, eval_pow]
    positivity

/-- A vanishing weighted sum of squares vanishes in every square of positive weight. -/
theorem eval_sumSq_eq_zero [IsStrictOrderedRing K] {l : List (K × K[X])} (hl : Weights l) {u : K}
    (h : (sumSq l).eval u = 0) : ∀ e ∈ l, 0 < e.1 → e.2.eval u = 0 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := hl e (List.mem_cons_self ..)
    have hl' : Weights l := fun e' h => hl e' (List.mem_cons_of_mem _ h)
    have hr := eval_sumSq_nonneg hl' u
    simp only [sumSq_cons, eval_add, eval_mul, eval_C, eval_pow] at h
    have h1 : 0 ≤ e.1 * e.2.eval u ^ 2 := by positivity
    have h1' : e.1 * e.2.eval u ^ 2 = 0 := by linarith
    have h2 : (sumSq l).eval u = 0 := by linarith
    intro e' he' hpos
    rcases List.mem_cons.mp he' with rfl | he'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp h1').resolve_left hpos.ne')
    · exact ih hl' h2 e' he' hpos

/-- Entries of weight `0` do not contribute. -/
theorem sumSq_active (l : List (K × K[X])) (hl : Weights l) :
    sumSq l = sumSq (l.filter fun e => decide (0 < e.1)) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := hl e (List.mem_cons_self ..)
    have ih' := ih fun e' h => hl e' (List.mem_cons_of_mem _ h)
    by_cases hp : 0 < e.1
    · simp [hp, ih']
    · have : e.1 = 0 := le_antisymm (not_lt.mp hp) he
      simp [this, ih']

theorem sumSq_eq_zero_of_inactive {l : List (K × K[X])} (hl : Weights l)
    (h : ∀ e ∈ l, 0 < e.1 → e.2 = 0) : sumSq l = 0 := by
  rw [sumSq_active l hl]
  have : ∀ e ∈ l.filter (fun e => decide (0 < e.1)), C e.1 * e.2 ^ 2 = 0 := by
    intro e he
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    rw [h e he (of_decide_eq_true hp)]
    simp
  unfold sumSq
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact this e he

end Eval

end Weighted

theorem Weighted.aeval_sumSq_eq_zero {l : List (ℚ × ℚ[X])} (hl : Weights l) {u : ℝ}
    (h : aeval u (sumSq l) = 0) : ∀ e ∈ l, 0 < e.1 → aeval u e.2 = 0 := by
  have hl' : Weights (mapList (algebraMap ℚ ℝ) l) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    simpa using hl e' he'
  rw [aeval_def, ← eval_map, sumSq_map] at h
  intro e he hpos
  have := eval_sumSq_eq_zero hl' h (algebraMap ℚ ℝ e.1, e.2.map (algebraMap ℚ ℝ))
    (List.mem_map.mpr ⟨e, he, rfl⟩) (by simpa using hpos)
  rwa [aeval_def, ← eval_map]

/-- Forced factor: at a zero `u ∈ (0, 1)` of `p` where `S u ≠ 0`, a valid certificate has offset
`0`, and every square polynomial of positive weight vanishes at `u`. -/
theorem WeightedCertificate.Valid.forced {c : WeightedCertificate} {p : ℚ[X]} (hc : c.Valid p)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hp : aeval u p = 0) (hS : aeval u c.square ≠ 0) :
    c.offset = 0 ∧ ∀ e ∈ c.first ++ c.second, 0 < e.1 → aeval u e.2 = 0 := by
  have hu0 := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hR : aeval u (c.core p) = 0 := by
    have h := congrArg (aeval u) hc.identity
    simp only [map_mul, aeval_C, map_pow, aeval_X, map_sub, map_one, hp, mul_zero] at h
    have hne : u ^ c.alpha * (1 - u) ^ c.beta * aeval u c.square ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  have ha := aeval_sumSq_nonneg hc.first_nonneg u
  have hb := aeval_sumSq_nonneg hc.second_nonneg u
  have hE' : (0 : ℝ) ≤ c.offset := by exact_mod_cast hc.offset_nonneg
  obtain ⟨h₀, h₁, h₂⟩ : (c.offset : ℝ) = 0 ∧ aeval u (sumSq c.first) = 0 ∧
      aeval u (sumSq c.second) = 0 := by
    unfold WeightedCertificate.core Weighted.core at hR
    split_ifs at hR
    · simp only [map_add, map_mul, aeval_C, aeval_X, map_sub, map_one, eq_ratCast] at hR
      have : 0 ≤ u * (1 - u) * aeval u (sumSq c.second) := by positivity
      refine ⟨by linarith, by linarith, ?_⟩
      have h3 : u * (1 - u) * aeval u (sumSq c.second) = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left (by positivity)
    · simp only [map_add, map_mul, aeval_C, aeval_X, map_sub, map_one, eq_ratCast] at hR
      have t1 : 0 ≤ u * aeval u (sumSq c.first) := by positivity
      have t2 : 0 ≤ (1 - u) * aeval u (sumSq c.second) := by positivity
      refine ⟨by linarith, ?_, ?_⟩
      · exact (mul_eq_zero.mp (by linarith : u * aeval u (sumSq c.first) = 0)).resolve_left
          hu0.ne'
      · exact (mul_eq_zero.mp (by linarith : (1 - u) * aeval u (sumSq c.second) = 0)).resolve_left
          hu1.ne'
  refine ⟨by exact_mod_cast h₀, fun e he hpos => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact aeval_sumSq_eq_zero hc.first_nonneg h₁ e he hpos
  · exact aeval_sumSq_eq_zero hc.second_nonneg h₂ e he hpos

/-- For flat certificates (`α = β = 0`, `S = 1`), every active
square polynomial vanishes at every zero of `p` in `(0, 1)`. -/
theorem WeightedCertificate.Valid.forced_flat {c : WeightedCertificate} {p : ℚ[X]}
    (hc : c.Valid p) (hS : c.square = 1) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hp : aeval u p = 0) : ∀ e ∈ c.first ++ c.second, 0 < e.1 → aeval u e.2 = 0 :=
  (hc.forced hu hp (by simp [hS])).2

/-- The third family `4^k (3X - 1)^2 + 1` over `ℚ`. -/
def Weighted.thirdQ (k : ℕ) : ℚ[X] := C ((4 : ℚ) ^ k) * (3 * X - 1) ^ 2 + 1

theorem Weighted.thirdQ_map (k : ℕ) :
    (thirdQ k).map (algebraMap ℚ ℝ) = C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1 := by
  simp [thirdQ]

theorem Weighted.thirdQ_eval (k : ℕ) (u : ℚ) : (thirdQ k).eval u = 4 ^ k * (3 * u - 1) ^ 2 + 1 := by
  simp [thirdQ]

theorem Weighted.thirdQ_natDegree (k : ℕ) : (thirdQ k).natDegree = 2 := by
  unfold thirdQ
  have h4 : ((4 : ℚ) ^ k) ≠ 0 := by positivity
  compute_degree!

/-- The one-square weighted certificate of the third family: offset `1`, square `3X - 1`,
weight `4^k`. -/
def Weighted.thirdWeighted (k : ℕ) : WeightedCertificate :=
  WeightedCertificate.flat 1 [((4 : ℚ) ^ k, 3 * X - 1)] []

theorem Weighted.thirdWeighted_valid (k : ℕ) :
    (thirdWeighted k).Valid (thirdQ k) ∧ (thirdWeighted k).PositiveShape := by
  refine ⟨WeightedCertificate.flat_valid zero_le_one ?_ weights_nil ?_ ?_,
    WeightedCertificate.flat_positiveShape one_pos _ _⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    positivity
  · rw [thirdQ_natDegree, show (2 : ℕ) = 2 * 1 from rfl, caps_even]
    refine ⟨fun e he => ?_, fun e he => absurd he List.not_mem_nil⟩
    simp only [List.mem_singleton] at he
    subst he
    simp only
    compute_degree!
  · rw [thirdQ_natDegree, show (2 : ℕ) = 2 * 1 from rfl, core_even]
    simp [thirdQ]
    ring

theorem Weighted.restricted_C_mul (N : ℕ) (a : ℝ) (p : ℝ[X]) (low width : ℝ) (k : Fin (N + 1)) :
    restricted N (C a * p) low width k = a * restricted N p low width k := by
  simp only [restricted, BernsteinEnclosure.controls, BernsteinEnclosure.restrictAxis, powers,
    coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Weighted.passes_C_mul {N : ℕ} {a : ℝ} (ha : 0 < a) {p : ℝ[X]} {low width : ℝ} :
    Passes N (C a * p) low width ↔ Passes N p low width := by
  simp only [Passes, restricted_C_mul]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun k => nonneg_of_mul_nonneg_right (h1 k) ha, pos_of_mul_pos_right h2 ha.le,
      pos_of_mul_pos_right h3 ha.le⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun k => mul_nonneg ha.le (h1 k), mul_pos ha h2, mul_pos ha h3⟩

/-- Every valid Bernstein certificate for the third family has `α = β = 0`, a constant square and
cofactor a positive multiple of the family. -/
theorem Weighted.thirdQ_cofactor (k : ℕ) {c : Certificate} (hc : c.Valid (thirdQ k)) :
    ∃ t : ℚ, 0 < t ∧ c.cofactor = C t * thirdQ k := by
  have hK := hc.scale_pos
  have hfac := hc.factor
  have hpos (u : ℚ) : 0 < (thirdQ k).eval u := by
    rw [thirdQ_eval]
    positivity
  have hα : c.alpha = 0 := by
    by_contra h
    have := congrArg (eval 0) hfac
    simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow h, zero_mul] at this
    exact (mul_pos hK (hpos 0)).ne' this
  have hβ : c.beta = 0 := by
    by_contra h
    have := congrArg (eval 1) hfac
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, sub_self, zero_pow h,
      mul_zero, zero_mul] at this
    exact (mul_pos hK (hpos 1)).ne' this
  rw [hα, hβ, pow_zero, pow_zero, one_mul, one_mul] at hfac
  have hL : C c.scale * thirdQ k ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp only [eval_mul, eval_C, eval_zero] at this
    exact (mul_pos hK (hpos 0)).ne' this
  have hs : c.square ≠ 0 := by
    rintro h
    apply hL
    rw [hfac, h]
    ring
  have hh : c.cofactor ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hfac
    exact hL hfac
  have hdegs : 2 * c.square.natDegree + c.cofactor.natDegree = 2 := by
    have := congrArg natDegree hfac
    rw [natDegree_C_mul hK.ne', thirdQ_natDegree, natDegree_mul (pow_ne_zero 2 hs) hh,
      natDegree_pow] at this
    omega
  have hs0 : c.square.natDegree = 0 := by
    by_contra h
    have h1 : c.square.natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq hs).mpr h1)
    have := congrArg (eval r) hfac
    simp only [eval_mul, eval_C, eval_pow, hr.eq_zero] at this
    rw [zero_pow two_ne_zero, zero_mul] at this
    exact (mul_pos hK (hpos r)).ne' this
  set s₀ := c.square.coeff 0
  have hsC : c.square = C s₀ := eq_C_of_natDegree_eq_zero hs0
  have hs₀ : s₀ ≠ 0 := by
    intro h
    rw [hsC, h, C_0] at hs
    exact hs rfl
  refine ⟨c.scale / s₀ ^ 2, by positivity, ?_⟩
  rw [hsC, ← C_pow] at hfac
  have : C (1 / s₀ ^ 2) * (C (s₀ ^ 2) * c.cofactor) = c.cofactor := by
    rw [← mul_assoc, ← C_mul, one_div, inv_mul_cancel₀ (pow_ne_zero 2 hs₀), C_1, one_mul]
  rw [← this, ← hfac, ← mul_assoc, ← C_mul]
  congr 2
  ring

/-- Separation, weighted is shorter: `4^k (3X - 1)^2 + 1` has a weighted `Positive` certificate
with offset `1`, one square `3X - 1` and weight `4^k`, while every valid Bernstein certificate at
the native degree `2` has a leaf of depth at least `k + 1` (landed `thirdFamily_depth`). -/
theorem weighted_third_separation (k : ℕ) :
    (({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 1,
        first := [((4 : ℚ) ^ k, 3 * X - 1)], second := [] } : WeightedCertificate).Valid
        (C ((4 : ℚ) ^ k) * (3 * X - 1) ^ 2 + 1) ∧
      ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 1,
          first := [((4 : ℚ) ^ k, 3 * X - 1)], second := [] } :
        WeightedCertificate).PositiveShape) ∧
    ∀ c : Certificate, c.Valid (C ((4 : ℚ) ^ k) * (3 * X - 1) ^ 2 + 1) → c.degree = 2 →
      ∃ l ∈ c.leaves, k + 1 ≤ l.depth := by
  refine ⟨thirdWeighted_valid k, fun c hc hdeg => ?_⟩
  obtain ⟨t, ht, hcof⟩ := thirdQ_cofactor k hc
  refine thirdFamily_depth k hc.tiling.covers fun l hl => ?_
  have h := hc.leaves_pass l hl
  rw [hdeg, hcof, Polynomial.map_mul, map_C, thirdQ_map] at h
  exact (passes_C_mul (by simpa using ht : (0 : ℝ) < algebraMap ℚ ℝ t)).mp h

theorem Weighted.natDegree_one_sub_X {K : Type*} [Field K] : (1 - X : K[X]).natDegree = 1 := by
  rw [show (1 - X : K[X]) = -(X - C 1) by simp, natDegree_neg, natDegree_X_sub_C]

/-- A nonzero polynomial with a root of multiplicity `m` at `1` has at least `m + 1` nonzero
coefficients. Divide out the lowest monomial, differentiate, induct. -/
theorem Weighted.card_support_of_dvd {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    ∀ f : K[X], f ≠ 0 → (1 - X) ^ m ∣ f → m + 1 ≤ f.support.card := by
  induction m with
  | zero =>
    intro f hf _
    exact Finset.card_pos.mpr (nonempty_support_iff.mpr hf)
  | succ m ih =>
    intro f hf hdvd
    obtain ⟨g, hfg, hg0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
    simp only [map_zero, sub_zero] at hfg hg0
    set j := rootMultiplicity 0 f
    have hg : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hfg
      exact hf hfg
    have hcop : IsCoprime ((1 - X : K[X]) ^ (m + 1)) (X ^ j) :=
      IsCoprime.pow ⟨1, 1, by ring⟩
    have hdg : (1 - X) ^ (m + 1) ∣ g := by
      rw [hfg] at hdvd
      exact hcop.dvd_of_dvd_mul_left hdvd
    have hg0' : g.coeff 0 ≠ 0 := fun h => hg0 (X_dvd_iff.mpr h)
    have hdd : (1 - X) ^ m ∣ derivative g := by
      obtain ⟨q, hq⟩ := hdg
      refine ⟨-(C ((m : K) + 1)) * q + (1 - X) * derivative q, ?_⟩
      rw [hq, derivative_mul, derivative_pow]
      simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, derivative_sub,
        derivative_one, derivative_X, zero_sub, map_add, map_natCast, map_one]
      ring
    have hgdeg : m + 1 ≤ g.natDegree := by
      have := natDegree_le_of_dvd hdg hg
      rwa [natDegree_pow, natDegree_one_sub_X, mul_one] at this
    have hd0 : derivative g ≠ 0 := by
      intro h
      have := derivative_eq_zero.mp h
      omega
    have h1 := ih _ hd0 hdd
    have h0 : 0 ∈ g.support := mem_support_iff.mpr hg0'
    have h2 : (derivative g).support.card ≤ (g.support.erase 0).card := by
      apply Finset.card_le_card_of_injOn (fun i => i + 1)
      · intro i hi
        simp only [Finset.mem_coe, mem_support_iff, coeff_derivative] at hi
        simp only [Finset.mem_coe, Finset.mem_erase, mem_support_iff]
        refine ⟨by omega, fun h => hi (by rw [h, zero_mul])⟩
      · intro a _ b _ h
        simpa using h
    rw [Finset.card_erase_of_mem h0] at h2
    have h3 : g.support.card ≤ f.support.card := by
      apply Finset.card_le_card_of_injOn (fun i => i + j)
      · intro i hi
        simp only [Finset.mem_coe, mem_support_iff] at hi ⊢
        rw [hfg, coeff_X_pow_mul]
        exact hi
      · intro a _ b _ h
        simpa using h
    have := Finset.card_pos.mpr ⟨0, h0⟩
    omega

namespace Weighted

/-- A weighted sum of squares vanishing at `1` is `(1 - X)^2` times another one; each active
square polynomial loses one factor `1 - X`. -/
theorem peel {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {l : List (K × K[X])} (hl : Weights l) (h1 : (sumSq l).eval 1 = 0) :
    ∃ l' : List (K × K[X]), Weights l' ∧ sumSq l = (1 - X) ^ 2 * sumSq l' ∧
      ∀ e ∈ l, 0 < e.1 → ∃ e' ∈ l', 0 < e'.1 ∧ e.2 = (1 - X) * e'.2 := by
  obtain ⟨act, hact⟩ : ∃ act, act = l.filter fun e => decide (0 < e.1) := ⟨_, rfl⟩
  have hmem (e : K × K[X]) (he : e ∈ act) : e ∈ l ∧ 0 < e.1 := by
    rw [hact] at he
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp he
    exact ⟨h₁, of_decide_eq_true h₂⟩
  let q : K × K[X] → K × K[X] := fun e => (e.1, -(e.2 /ₘ (X - C 1)))
  have hroot (e : K × K[X]) (he : e ∈ act) : e.2 = (1 - X) * (q e).2 := by
    obtain ⟨he, hp⟩ := hmem e he
    have hr : e.2.IsRoot 1 := eval_sumSq_eq_zero hl h1 e he hp
    have := mul_divByMonic_eq_iff_isRoot.mpr hr
    have hC : (C 1 : K[X]) = 1 := C_1
    simp only [q]
    linear_combination -this - (e.2 /ₘ (X - C 1)) * hC
  have hmap : act.map ((fun e : K × K[X] => (e.1, (1 - X) * e.2)) ∘ q) = act := by
    conv_rhs => rw [← List.map_id act]
    exact List.map_congr_left fun e he => Prod.ext rfl (hroot e he).symm
  refine ⟨act.map q, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact (hmem e' he').2.le
  · rw [sumSq_active l hl, ← hact, ← sumSq_mulList, mulList, List.map_map, hmap]
  · intro e he hp
    have he' : e ∈ act := by
      rw [hact]
      exact List.mem_filter.mpr ⟨he, decide_eq_true hp⟩
    exact ⟨q e, List.mem_map.mpr ⟨e, he', rfl⟩, hp, hroot e he'⟩

/-- In the odd form, `k X (1 - X)^(2m) = X ∑ C F² + (1 - X) ∑ D G²` forces `(1 - X)^m` into every
active square polynomial. -/
theorem endpoint_divides (m : ℕ) :
    ∀ (k : ℚ) (A B : List (ℚ × ℚ[X])), Weights A → Weights B →
      C k * (X * (1 - X) ^ (2 * m)) = X * sumSq A + (1 - X) * sumSq B →
      ∀ e ∈ A ++ B, 0 < e.1 → (1 - X) ^ m ∣ e.2 := by
  have hne : (1 - X : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_one_sub_X, natDegree_zero] at this
    exact one_ne_zero this
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ _
    simp
  | succ m ih =>
    intro k A B hA hB hid
    have hA1 : (sumSq A).eval 1 = 0 := by
      have := congrArg (eval 1) hid
      simp only [eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one, sub_self, eval_add,
        zero_pow (by omega : 2 * (m + 1) ≠ 0), mul_zero, zero_mul, add_zero, one_mul] at this
      exact this.symm
    obtain ⟨A', hA', hAeq, hAmem⟩ := peel hA hA1
    have hid₁ : C k * (X * (1 - X) ^ (2 * m + 1)) = X * (1 - X) * sumSq A' + sumSq B := by
      apply mul_left_cancel₀ hne
      rw [hAeq] at hid
      linear_combination hid
    have hB1 : (sumSq B).eval 1 = 0 := by
      have := congrArg (eval 1) hid₁
      simp only [eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one, sub_self, eval_add,
        zero_pow (by omega : 2 * m + 1 ≠ 0), mul_zero, zero_mul, zero_add] at this
      exact this.symm
    obtain ⟨B', hB', hBeq, hBmem⟩ := peel hB hB1
    have hid₂ : C k * (X * (1 - X) ^ (2 * m)) = X * sumSq A' + (1 - X) * sumSq B' := by
      apply mul_left_cancel₀ hne
      rw [hBeq] at hid₁
      linear_combination hid₁
    have hih := ih k A' B' hA' hB' hid₂
    intro e he hpos
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e', he', hpos', heq⟩ := hAmem e he hpos
      rw [heq, pow_succ']
      exact mul_dvd_mul_left _ (hih e' (List.mem_append_left _ he') hpos')
    · obtain ⟨e', he', hpos', heq⟩ := hBmem e he hpos
      rw [heq, pow_succ']
      exact mul_dvd_mul_left _ (hih e' (List.mem_append_right _ he') hpos')

end Weighted

/-- The endpoint family `X (1 - X)^(2m)`. -/
def Weighted.endpointQ (m : ℕ) : ℚ[X] := X * (1 - X) ^ (2 * m)

theorem Weighted.endpointQ_natDegree (m : ℕ) : (endpointQ m).natDegree = 2 * m + 1 := by
  have hne : (1 - X : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_one_sub_X, natDegree_zero] at this
    exact one_ne_zero this
  rw [endpointQ, natDegree_mul X_ne_zero (pow_ne_zero _ hne), natDegree_pow, natDegree_one_sub_X,
    natDegree_X]
  ring

/-- Flat weighted certificates (`α = β = 0`, `S = 1`) for `X (1 - X)^(2m)` are long: some square
polynomial of positive weight is a nonzero multiple of `(1 - X)^m`, hence has at least `m + 1`
nonzero coefficients. Degree caps are not used. -/
theorem Weighted.endpoint_flat_lower (m : ℕ) {c : WeightedCertificate} (hc : c.Valid (endpointQ m))
    (hα : c.alpha = 0) (hβ : c.beta = 0) (hS : c.square = 1) :
    ∃ e ∈ c.first ++ c.second, 0 < e.1 ∧ e.2 ≠ 0 ∧ (1 - X) ^ m ∣ e.2 ∧
      m + 1 ≤ e.2.support.card := by
  have hn : c.coreDegree (endpointQ m) = 2 * m + 1 := by
    simp [WeightedCertificate.coreDegree, hα, hβ, hS, endpointQ_natDegree]
  have hid := hc.identity
  rw [WeightedCertificate.core, hn, core_odd, hα, hβ, hS] at hid
  simp only [pow_zero, one_pow, one_mul] at hid
  have hE : c.offset = 0 := by
    have := congrArg (eval 0) hid
    simp only [endpointQ, eval_mul, eval_C, eval_X, eval_pow, zero_mul, mul_zero, eval_add,
      eval_sub, eval_one, sub_zero, one_mul] at this
    have h1 := eval_sumSq_nonneg hc.second_nonneg 0
    linarith [hc.offset_nonneg]
  rw [hE, C_0, zero_add] at hid
  have hdiv := endpoint_divides m c.scale c.first c.second hc.first_nonneg hc.second_nonneg hid
  have hact : ∃ e ∈ c.first ++ c.second, 0 < e.1 ∧ e.2 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : sumSq c.first = 0 := sumSq_eq_zero_of_inactive hc.first_nonneg
      fun e he hp => h e (List.mem_append_left _ he) hp
    have h2 : sumSq c.second = 0 := sumSq_eq_zero_of_inactive hc.second_nonneg
      fun e he hp => h e (List.mem_append_right _ he) hp
    rw [h1, h2, mul_zero, mul_zero, add_zero] at hid
    have := congrArg (eval (1 / 2)) hid
    simp only [endpointQ, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one,
      eval_zero] at this
    have hk := hc.scale_pos
    have : (0 : ℚ) < c.scale * (1 / 2 * (1 - 1 / 2) ^ (2 * m)) := by positivity
    linarith
  obtain ⟨e, he, hp, hne⟩ := hact
  exact ⟨e, he, hp, hne, hdiv e he hp, card_support_of_dvd m e.2 hne (hdiv e he hp)⟩

/-- The Bernstein certificate of `X (1 - X)^(2m)`: `α = 1`, `β = 2m`, `s = h = 1`, one leaf. -/
def Weighted.endpointCertificate (m : ℕ) : Certificate := ⟨1, 1, 2 * m, 1, 1, 0, [⟨0, 0⟩]⟩

theorem Weighted.endpointCertificate_valid (m : ℕ) :
    (endpointCertificate m).Valid (endpointQ m) := by
  refine ⟨one_pos, by simp [endpointCertificate, endpointQ], by simp [endpointCertificate], ?_, ?_⟩
  · refine ⟨by simp [Leaf.low], ?_⟩
    show Leaf.high ⟨0, 0⟩ = 1
    simp [Leaf.high, Leaf.low, Leaf.width]
  · intro l hl
    simp only [endpointCertificate, List.mem_singleton] at hl
    subst hl
    have hd : ((1 : ℚ[X]).map (algebraMap ℚ ℝ)).natDegree ≤ 0 := by simp
    show Passes 0 ((1 : ℚ[X]).map (algebraMap ℚ ℝ)) (Leaf.low ⟨0, 0⟩) (Leaf.width ⟨0, 0⟩)
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rw [Fin.fin_one_eq_zero k, restricted_first hd]
      simp
    · rw [restricted_first hd]
      simp
    · rw [show Fin.last 0 = (0 : Fin 1) from rfl, restricted_first hd]
      simp

/-- Separation, Bernstein is shorter than flat weighted certificates: `X (1 - X)^(2m)` has a
one-leaf Bernstein certificate with `α = 1`, `β = 2m` and `s = h = 1`, while every flat weighted
certificate (`α = β = 0`, `S = 1`) carries a square polynomial of positive weight that is a
nonzero multiple of `(1 - X)^m`, hence has at least `m + 1` nonzero coefficients. The full
weighted language is not bound by this: its endpoint wrapper gives `K = S = E = 1`, `α = 1`,
`β = 2m`, empty lists. -/
theorem weighted_endpoint_separation (m : ℕ) :
    ({ scale := 1, alpha := 1, beta := 2 * m, square := 1, cofactor := 1, degree := 0,
        leaves := [⟨0, 0⟩] } : Certificate).Valid (X * (1 - X) ^ (2 * m)) ∧
    (∀ c : WeightedCertificate, c.Valid (X * (1 - X) ^ (2 * m)) → c.alpha = 0 → c.beta = 0 →
      c.square = 1 → ∃ e ∈ c.first ++ c.second, 0 < e.1 ∧ e.2 ≠ 0 ∧ (1 - X) ^ m ∣ e.2 ∧
        m + 1 ≤ e.2.support.card) ∧
    ({ scale := 1, alpha := 1, beta := 2 * m, square := 1, offset := 1, first := [],
        second := [] } : WeightedCertificate).Valid (X * (1 - X) ^ (2 * m)) := by
  refine ⟨endpointCertificate_valid m, fun _ hc hα hβ hS => endpoint_flat_lower m hc hα hβ hS,
    ?_⟩
  have hd := endpointQ_natDegree m
  unfold endpointQ at hd
  have hn : WeightedCertificate.coreDegree ⟨1, 1, 2 * m, 1, 1, [], []⟩
      (X * (1 - X) ^ (2 * m)) = 0 := by
    simp only [WeightedCertificate.coreDegree, hd, natDegree_one]
    omega
  refine ⟨one_pos, one_ne_zero, zero_le_one, weights_nil, weights_nil, ?_, ?_, ?_⟩
  · simp only [hd, natDegree_one]
    omega
  · rw [hn, show (0 : ℕ) = 2 * 0 from rfl, caps_even]
    simp
  · rw [WeightedCertificate.core, hn, show (0 : ℕ) = 2 * 0 from rfl, core_even]
    simp

namespace Weighted

/-- At most one square of positive weight in the list. -/
def OneActive {K : Type*} [Field K] [LinearOrder K] (l : List (K × K[X])) : Prop :=
  (l.filter fun e => decide (0 < e.1)).length ≤ 1

theorem single_of_oneActive {K : Type*} [Field K] [LinearOrder K] {l : List (K × K[X])}
    (hl : Weights l) (h1 : OneActive l) :
    ∃ a : K, ∃ f : K[X], 0 ≤ a ∧ sumSq l = C a * f ^ 2 ∧ (f = 0 ∨ (0 < a ∧ (a, f) ∈ l)) := by
  rw [sumSq_active l hl]
  unfold OneActive at h1
  obtain ⟨act, hact⟩ : ∃ act, act = l.filter fun e => decide (0 < e.1) := ⟨_, rfl⟩
  rw [← hact] at h1 ⊢
  match act, hact, h1 with
  | [], _, _ => exact ⟨0, 0, le_rfl, by simp, Or.inl rfl⟩
  | [e], hact, _ =>
    have hmem : e ∈ l.filter fun e => decide (0 < e.1) := by
      rw [← hact]
      exact List.mem_singleton_self e
    obtain ⟨hel, hp⟩ := List.mem_filter.mp hmem
    exact ⟨e.1, e.2, (of_decide_eq_true hp).le, by simp,
      Or.inr ⟨of_decide_eq_true hp, by simpa using hel⟩⟩
  | _ :: _ :: _, _, h1 => simp at h1

end Weighted

theorem Weighted.rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast hq

/-- The W1 witness `(3X - 1)^2 (1 + X^2)`. -/
def Weighted.w1Q : ℚ[X] := (3 * X - 1) ^ 2 * (1 + X ^ 2)

theorem Weighted.w1Q_natDegree : w1Q.natDegree = 4 := by
  unfold w1Q
  compute_degree!

theorem Weighted.w1Q_eq : w1Q = C 9 * (X - C (1 / 3)) ^ 2 * (1 + X ^ 2) := by
  have h : (3 * X - 1 : ℚ[X]) = C 3 * (X - C (1 / 3)) := by
    rw [mul_sub, ← C_mul, show (3 : ℚ) * (1 / 3) = 1 by norm_num, C_1,
      show (C 3 : ℚ[X]) = 3 from map_ofNat C 3]
  rw [w1Q, h, mul_pow, ← C_pow]
  norm_num

/-- W1 ("one weighted square per block suffices over `ℚ`") refuted for `Nonnegative` among
certificates with `α = 0`, `β = 0` and `square = 1` (flat): `(3X - 1)^2 (1 + X^2)` has a flat
certificate with two squares in the first block, and no flat certificate with at most one active
square in each block. The interior zero `1/3` forces `E = 0` and `X - 1/3` into both squares;
what remains is `9K (1 + X^2) = a F² + D X (1 - X)` with `deg F ≤ 1`, whose coefficients give
`((D - 18K) / (18K))^2 = 2`. -/
theorem weighted_w1_refuted :
    ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 0,
        first := [(1, 3 * X - 1), (1, (3 * X - 1) * X)], second := [] } :
        WeightedCertificate).Valid ((3 * X - 1) ^ 2 * (1 + X ^ 2)) ∧
    ∀ c : WeightedCertificate, c.Valid ((3 * X - 1) ^ 2 * (1 + X ^ 2)) → c.alpha = 0 →
      c.beta = 0 → c.square = 1 → (c.first.filter fun e => decide (0 < e.1)).length ≤ 1 →
      (c.second.filter fun e => decide (0 < e.1)).length ≤ 1 → False := by
  change (WeightedCertificate.flat 0 [(1, 3 * X - 1), (1, (3 * X - 1) * X)] []).Valid w1Q ∧
    ∀ c : WeightedCertificate, c.Valid w1Q → c.alpha = 0 → c.beta = 0 → c.square = 1 →
      OneActive c.first → OneActive c.second → False
  constructor
  · refine WeightedCertificate.flat_valid le_rfl ?_ weights_nil ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num
    · rw [w1Q_natDegree, show (4 : ℕ) = 2 * 2 from rfl, caps_even]
      refine ⟨fun e he => ?_, fun e he => absurd he List.not_mem_nil⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp only <;> compute_degree!
    · rw [w1Q_natDegree, show (4 : ℕ) = 2 * 2 from rfl, core_even]
      simp [w1Q]
      ring
  · intro c hc hα hβ hS h₁ h₂
    have hn : c.coreDegree w1Q = 2 * 2 := by
      simp [WeightedCertificate.coreDegree, hα, hβ, hS, w1Q_natDegree]
    have hcaps := hc.caps
    rw [hn, caps_even] at hcaps
    have hid := hc.identity
    rw [WeightedCertificate.core, hn, core_even, hα, hβ, hS] at hid
    simp only [pow_zero, one_pow, one_mul] at hid
    obtain ⟨a, f, ha, hfa, hf⟩ := single_of_oneActive hc.first_nonneg h₁
    obtain ⟨b, g, hb, hgb, hg⟩ := single_of_oneActive hc.second_nonneg h₂
    rw [hfa, hgb] at hid
    have hfd : f.natDegree ≤ 2 := by
      rcases hf with rfl | ⟨_, hmem⟩
      · simp
      · exact hcaps.1 _ hmem
    have hgd : g.natDegree ≤ 1 := by
      rcases hg with rfl | ⟨_, hmem⟩
      · simp
      · have := hcaps.2 _ hmem
        simp only at this
        omega
    -- the interior zero `1/3`
    have h3 := congrArg (eval (1 / 3)) hid
    simp only [w1Q, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_add, eval_one,
      eval_ofNat] at h3
    norm_num at h3
    have hE := hc.offset_nonneg
    have t1 : 0 ≤ a * f.eval (1 / 3) ^ 2 := by positivity
    have t2 : 0 ≤ b * g.eval (1 / 3) ^ 2 := by positivity
    have hE0 : c.offset = 0 := by nlinarith
    have hf3 : f.eval (1 / 3) = 0 := by
      rcases hf with rfl | ⟨hpos, _⟩
      · simp
      · have : a * f.eval (1 / 3) ^ 2 = 0 := by nlinarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
          ((mul_eq_zero.mp this).resolve_left hpos.ne')
    have hg3 : g.eval (1 / 3) = 0 := by
      rcases hg with rfl | ⟨hpos, _⟩
      · simp
      · have : b * g.eval (1 / 3) ^ 2 = 0 := by nlinarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
          ((mul_eq_zero.mp this).resolve_left hpos.ne')
    -- divide out `X - 1/3`
    set f₁ := f /ₘ (X - C (1 / 3)) with hf₁def
    set g₁ := g /ₘ (X - C (1 / 3)) with hg₁def
    have hff : (X - C (1 / 3)) * f₁ = f := mul_divByMonic_eq_iff_isRoot.mpr hf3
    have hgg : (X - C (1 / 3)) * g₁ = g := mul_divByMonic_eq_iff_isRoot.mpr hg3
    have hf₁ : f₁.natDegree ≤ 1 := by
      rw [hf₁def, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
      omega
    have hg₁ : g₁.natDegree = 0 := by
      rw [hg₁def, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
      omega
    set α := f₁.coeff 1
    set β := f₁.coeff 0
    set g₀ := g₁.coeff 0
    have hf₁e : f₁ = C α * X + C β := eq_X_add_C_of_natDegree_le_one hf₁
    have hg₁e : g₁ = C g₀ := eq_C_of_natDegree_eq_zero hg₁
    have hK := hc.scale_pos
    have hpoly : C 9 * C c.scale * (1 + X ^ 2) =
        C a * (C α * X + C β) ^ 2 + X * (1 - X) * (C b * C g₀ ^ 2) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero (1 / 3 : ℚ)))
      rw [w1Q_eq, hE0, C_0, zero_add, ← hff, ← hgg, hf₁e, hg₁e] at hid
      linear_combination hid
    have e0 := congrArg (eval 0) hpoly
    have e1 := congrArg (eval 1) hpoly
    have e2 := congrArg (eval (-1)) hpoly
    simp only [eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X, eval_sub] at e0 e1 e2
    norm_num at e0 e1 e2
    set D := b * g₀ ^ 2
    have k0 : 9 * c.scale = a * β ^ 2 := by linear_combination e0
    have k1 : 9 * c.scale = a * α ^ 2 - D := by linear_combination (e1 + e2) / 2 - e0
    have k2 : 0 = 2 * a * α * β + D := by linear_combination (e1 - e2) / 2
    have hsq : (D - 18 * c.scale) ^ 2 = 2 * (18 * c.scale) ^ 2 := by
      linear_combination (-(D - 2 * a * α * β)) * k2 - 36 * c.scale * k1 - 4 * a * α ^ 2 * k0
    apply rat_sq_ne_two ((D - 18 * c.scale) / (18 * c.scale))
    rw [div_pow, hsq]
    field_simp

/-- A rational quadratic positive on `[0, 1]` has a `Positive` certificate
with one square in each block when the offset is available.
For example, `1 + X^2` uses offset `1` and a single square. -/
theorem weighted_w1_quadratic (p : ℚ[X]) (hd : p.natDegree = 2)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ (E a b : ℚ) (F : ℚ[X]), 0 < E ∧
      ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := E, first := [(a, F)],
          second := [(b, 1)] } : WeightedCertificate).Valid p := by
  set α := p.coeff 2
  set β := p.coeff 1
  set γ := p.coeff 0
  have hp : p = C α * X ^ 2 + C β * X + C γ := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [γ]
    · simp [β]
    · simp [α]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have heval (u : ℚ) : 0 < u → u < 1 → 0 < α * u ^ 2 + β * u + γ := by
    intro h0 h1
    have := hpos u ⟨by exact_mod_cast h0.le, by exact_mod_cast h1.le⟩
    rw [aeval_eq_eval_map, eval_map_ratCast] at this
    have h' : (0 : ℚ) < p.eval u := by exact_mod_cast this
    rw [hp] at h'
    simpa using h'
  have hγ : 0 < γ := by
    have := hpos 0 ⟨le_rfl, zero_le_one⟩
    rw [aeval_eq_eval_map] at this
    have h' := eval_map_ratCast p 0
    push_cast at h'
    rw [h'] at this
    have h'' : (0 : ℚ) < p.eval 0 := by exact_mod_cast this
    rw [hp] at h''
    simpa using h''
  have h1 : 0 < α + β + γ := by
    have := hpos 1 ⟨zero_le_one, le_rfl⟩
    rw [aeval_eq_eval_map] at this
    have h' := eval_map_ratCast p 1
    push_cast at h'
    rw [h'] at this
    have h'' : (0 : ℚ) < p.eval 1 := by exact_mod_cast this
    rw [hp] at h''
    simpa using h''
  have hval {E a b : ℚ} {F : ℚ[X]} (hE : 0 < E) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hF : F.natDegree ≤ 1) (hid : p = C E + C a * F ^ 2 + X * (1 - X) * C b) :
      (WeightedCertificate.flat E [(a, F)] [(b, 1)]).Valid p := by
    refine WeightedCertificate.flat_valid hE.le ?_ ?_ ?_ ?_
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact ha
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact hb
    · rw [hd, show (2 : ℕ) = 2 * 1 from rfl, caps_even]
      refine ⟨fun e he => ?_, fun e he => ?_⟩ <;> simp only [List.mem_singleton] at he <;>
        subst he
      · exact hF
      · simp
    · rw [hd, show (2 : ℕ) = 2 * 1 from rfl, core_even]
      simpa using hid
  by_cases hcase : 0 ≤ β + 2 * γ
  · have hs : 0 < α + β + 2 * γ := by linarith
    have hs' : α + β + 2 * γ ≠ 0 := hs.ne'
    refine ⟨γ * (α + β + γ) / (α + β + 2 * γ), α + β + 2 * γ, β + 2 * γ,
      X - C (γ / (α + β + 2 * γ)), by positivity, hval (by positivity) hs.le hcase
      (by compute_degree!) ?_⟩
    rw [hp]
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    have hs'' : α + β + γ * 2 ≠ 0 := (by linarith : 0 < α + β + γ * 2).ne'
    field_simp
    ring
  · push Not at hcase
    have hα : 0 < α := by linarith
    have hα' : α ≠ 0 := hα.ne'
    have hv0 : 0 < -β / (2 * α) := div_pos (by linarith) (by positivity)
    have hv1 : -β / (2 * α) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hE : 0 < γ - β ^ 2 / (4 * α) := by
      have := heval _ hv0 hv1
      convert this using 1
      field_simp
      ring
    refine ⟨γ - β ^ 2 / (4 * α), α, 0, X + C (β / (2 * α)), hE,
      hval hE hα.le le_rfl (by compute_degree!) ?_⟩
    rw [hp]
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, C_0, eval_zero]
    field_simp
    ring

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Weighted.bernsteinCertificate_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.bernsteinCertificate_valid

/-- info: 'Navier.Semantics.UnitSign.bernstein_leaf_weighted_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.bernstein_leaf_weighted_nonneg

/-- info: 'Navier.Semantics.UnitSign.bernstein_leaf_weighted_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.bernstein_leaf_weighted_pos

/-- info: 'Navier.Semantics.UnitSign.Weighted.Cone.endPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.Cone.endPair

/-- info: 'Navier.Semantics.UnitSign.WeightedCertificate.Valid.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedCertificate.Valid.forced

/-- info: 'Navier.Semantics.UnitSign.WeightedCertificate.Valid.forced_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedCertificate.Valid.forced_flat

/-- info: 'Navier.Semantics.UnitSign.weighted_third_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_third_separation

/-- info: 'Navier.Semantics.UnitSign.Weighted.card_support_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.card_support_of_dvd

/-- info: 'Navier.Semantics.UnitSign.weighted_endpoint_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_endpoint_separation

/-- info: 'Navier.Semantics.UnitSign.weighted_w1_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_w1_refuted

/-- info: 'Navier.Semantics.UnitSign.weighted_w1_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_w1_quadratic
