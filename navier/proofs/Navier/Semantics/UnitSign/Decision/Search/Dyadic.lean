import Navier.Semantics.UnitSign.Decision.Integer
import Navier.Semantics.UnitSign.Decision.Search.Radical

/-! Restricted refutations at denominator `2^N`: a dyadic point `n / 2^N`, or two dyadic ends
`a / 2^N < b / 2^N` where the radical of `p` changes sign. The language is a subset of D4
(`Decision.Refutation`), so soundness is inherited; completeness replaces the rational points of
D4 by dyadic ones (density) and the minimal-polynomial bracket by the radical, which for `p ≠ 0`
has multiplicity one, hence odd, at every real root of `p` (`radical_rootMultiplicity`). At a root
of odd multiplicity a real polynomial has opposite signs on the two sides of a small punctured
neighbourhood (`odd_sign_local`). Evidence lifts from `N` to `N + k` by scaling indices by
`2^k`. The integer form reads every value through `Decision.homogeneous` with denominator `2^N`,
for any integer sign factor associated to the radical. -/

namespace Navier.Semantics.UnitSign.Decision.Search

open Polynomial UniqueFactorizationMonoid

set_option autoImplicit false

noncomputable section

/-! ### Dyadic points -/

theorem two_pow_pos' (N : ℕ) : (0 : ℝ) < 2 ^ N := by positivity

/-- Dyadic points are dense in `[0, ∞)`. -/
theorem exists_dyadic_btwn {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ N n : ℕ, x < (n : ℝ) / 2 ^ N ∧ (n : ℝ) / 2 ^ N < y := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / (y - x)) (by norm_num : (1 : ℝ) < 2)
  have h2 := two_pow_pos' N
  have hw : 1 < 2 ^ N * (y - x) := by rwa [div_lt_iff₀ (sub_pos.mpr hxy)] at hN
  refine ⟨N, ⌊x * 2 ^ N⌋₊ + 1, ?_, ?_⟩
  · rw [lt_div_iff₀ h2]
    push_cast
    exact Nat.lt_floor_add_one _
  · rw [div_lt_iff₀ h2]
    push_cast
    have := Nat.floor_le (mul_nonneg hx h2.le)
    nlinarith

theorem dyadic_lift (N k n : ℕ) :
    ((n * 2 ^ k : ℕ) : ℝ) / 2 ^ (N + k) = (n : ℝ) / 2 ^ N := by
  push_cast
  rw [pow_add]
  field_simp

theorem dyadic_lift_rat (N k n : ℕ) :
    ((n * 2 ^ k : ℕ) : ℚ) / 2 ^ (N + k) = (n : ℚ) / 2 ^ N := by
  push_cast
  rw [pow_add]
  field_simp

theorem dyadic_cast (N n : ℕ) : (((n : ℚ) / 2 ^ N : ℚ) : ℝ) = (n : ℝ) / 2 ^ N := by
  push_cast
  rfl

theorem dyadic_nonneg (N n : ℕ) : (0 : ℚ) ≤ (n : ℚ) / 2 ^ N := by positivity

theorem dyadic_le_one {N n : ℕ} : (n : ℚ) / 2 ^ N ≤ 1 ↔ n ≤ 2 ^ N := by
  rw [div_le_one (by positivity)]
  exact_mod_cast Iff.rfl

theorem dyadic_lt_one {N n : ℕ} : (n : ℚ) / 2 ^ N < 1 ↔ n < 2 ^ N := by
  rw [div_lt_one (by positivity)]
  exact_mod_cast Iff.rfl

theorem dyadic_eq_one {N n : ℕ} : (n : ℚ) / 2 ^ N = 1 ↔ n = 2 ^ N := by
  rw [div_eq_one_iff_eq (by positivity)]
  exact_mod_cast Iff.rfl

theorem dyadic_lt {N a b : ℕ} : (a : ℚ) / 2 ^ N < (b : ℚ) / 2 ^ N ↔ a < b := by
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

theorem real_dyadic_lt {N a b : ℕ} : (a : ℝ) / 2 ^ N < (b : ℝ) / 2 ^ N ↔ a < b := by
  rw [div_lt_div_iff_of_pos_right (two_pow_pos' N)]
  exact_mod_cast Iff.rfl

theorem real_dyadic_lt_one {N n : ℕ} : (n : ℝ) / 2 ^ N < 1 ↔ n < 2 ^ N := by
  rw [div_lt_one (two_pow_pos' N)]
  exact_mod_cast Iff.rfl

/-- Values at dyadic points: the rational value cast to `ℝ`. -/
theorem eval_dyadic (f : ℚ[X]) (N n : ℕ) :
    ((f.eval ((n : ℚ) / 2 ^ N) : ℚ) : ℝ) =
      (f.map (algebraMap ℚ ℝ)).eval ((n : ℝ) / 2 ^ N) := by
  rw [← aeval_ratCast, dyadic_cast, aeval_eq_map]

theorem eval_dyadic_neg (f : ℚ[X]) (N n : ℕ) :
    f.eval ((n : ℚ) / 2 ^ N) < 0 ↔
      (f.map (algebraMap ℚ ℝ)).eval ((n : ℝ) / 2 ^ N) < 0 := by
  rw [← eval_dyadic]
  exact_mod_cast Iff.rfl

theorem eval_dyadic_mul_neg (f : ℚ[X]) (N a b : ℕ) :
    f.eval ((a : ℚ) / 2 ^ N) * f.eval ((b : ℚ) / 2 ^ N) < 0 ↔
      (f.map (algebraMap ℚ ℝ)).eval ((a : ℝ) / 2 ^ N) *
        (f.map (algebraMap ℚ ℝ)).eval ((b : ℝ) / 2 ^ N) < 0 := by
  rw [← eval_dyadic, ← eval_dyadic]
  exact_mod_cast Iff.rfl

theorem aeval_zero_cast (p : ℚ[X]) : aeval (0 : ℝ) p = ((p.eval 0 : ℚ) : ℝ) := by
  rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num, aeval_ratCast]

theorem aeval_one_cast (p : ℚ[X]) : aeval (1 : ℝ) p = ((p.eval 1 : ℚ) : ℝ) := by
  rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, aeval_ratCast]

theorem eval_zero_dyadic (p : ℚ[X]) : p.eval (((0 : ℕ) : ℚ) / 2 ^ 0) = p.eval 0 := by simp

theorem eval_one_dyadic (p : ℚ[X]) : p.eval (((1 : ℕ) : ℚ) / 2 ^ 0) = p.eval 1 := by simp

/-- A negative value at an interior point is seen at an interior dyadic point. -/
theorem neg_dyadic {p : ℚ[X]} {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hneg : aeval u p < 0) :
    ∃ N n : ℕ, n < 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) < 0 := by
  have hopen : IsOpen ({v : ℝ | aeval v p < 0} ∩ Set.Ioo 0 1) :=
    (isOpen_lt p.continuous_aeval continuous_const).inter isOpen_Ioo
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds ⟨hneg, hu⟩)
  obtain ⟨N, n, h1, h2⟩ := exists_dyadic_btwn (le_max_right l 0) (max_lt hl hu.1)
  obtain ⟨hv, -, hv1⟩ := hsub ⟨(le_max_left l 0).trans_lt h1, h2.trans hr⟩
  refine ⟨N, n, real_dyadic_lt_one.mp hv1, ?_⟩
  have : aeval ((n : ℝ) / 2 ^ N) p < 0 := hv
  rwa [eval_dyadic_neg, ← aeval_eq_map]

/-! ### Sign changes at roots of odd multiplicity -/

/-- At a root of odd multiplicity a real polynomial takes opposite signs at every pair of
points on the two sides of a small punctured neighbourhood. -/
theorem odd_sign_local {G : ℝ[X]} (hG : G ≠ 0) {z : ℝ} (hodd : Odd (G.rootMultiplicity z)) :
    ∃ δ > 0, ∀ a ∈ Set.Ioo (z - δ) z, ∀ b ∈ Set.Ioo z (z + δ),
      G.eval a * G.eval b < 0 := by
  obtain ⟨H, hfac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG z
  have hHz : H.eval z ≠ 0 := fun h => hndvd (dvd_iff_isRoot.mpr h)
  have hnhds : {v : ℝ | 0 < H.eval v * H.eval z} ∈ nhds z :=
    (isOpen_lt continuous_const (H.continuous.mul continuous_const)).mem_nhds
      (mul_self_pos.mpr hHz)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun a ha b hb => ?_⟩
  have hHa : 0 < H.eval a * H.eval z := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1, ha.2])
  have hHb : 0 < H.eval b * H.eval z := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hb.1, hb.2])
  have hab : 0 < H.eval a * H.eval b := by
    have h := mul_pos hHa hHb
    have e : H.eval a * H.eval z * (H.eval b * H.eval z) =
        H.eval a * H.eval b * (H.eval z * H.eval z) := by ring
    rw [e] at h
    exact pos_of_mul_pos_left h (mul_self_nonneg _)
  have hneg : ((a - z) * (b - z)) ^ G.rootMultiplicity z < 0 :=
    hodd.pow_neg (mul_neg_of_neg_of_pos (by linarith [ha.2]) (by linarith [hb.1]))
  rw [hfac]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  calc (a - z) ^ G.rootMultiplicity z * H.eval a * ((b - z) ^ G.rootMultiplicity z * H.eval b)
      = ((a - z) * (b - z)) ^ G.rootMultiplicity z * (H.eval a * H.eval b) := by
        rw [mul_pow]
        ring
    _ < 0 := mul_neg_of_neg_of_pos hneg hab

/-- At an interior root of odd multiplicity, opposite signs at two dyadic points of `[0, 1)`
with one denominator. -/
theorem odd_dyadic_bracket {G : ℝ[X]} (hG : G ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hodd : Odd (G.rootMultiplicity z)) :
    ∃ N a b : ℕ, a < b ∧ b < 2 ^ N ∧
      G.eval ((a : ℝ) / 2 ^ N) * G.eval ((b : ℝ) / 2 ^ N) < 0 := by
  obtain ⟨δ, hδ, hsign⟩ := odd_sign_local hG hodd
  obtain ⟨N₁, a, ha1, ha2⟩ :=
    exists_dyadic_btwn (le_max_right (z - δ) 0) (max_lt (by linarith : z - δ < z) hz.1)
  obtain ⟨N₂, b, hb1, hb2⟩ :=
    exists_dyadic_btwn hz.1.le (lt_min (by linarith : z < z + δ) hz.2)
  have ea : ((a * 2 ^ N₂ : ℕ) : ℝ) / 2 ^ (N₁ + N₂) = (a : ℝ) / 2 ^ N₁ :=
    dyadic_lift N₁ N₂ a
  have eb : ((b * 2 ^ N₁ : ℕ) : ℝ) / 2 ^ (N₁ + N₂) = (b : ℝ) / 2 ^ N₂ := by
    rw [add_comm]
    exact dyadic_lift N₂ N₁ b
  refine ⟨N₁ + N₂, a * 2 ^ N₂, b * 2 ^ N₁, ?_, ?_, ?_⟩
  · rw [← real_dyadic_lt (N := N₁ + N₂), ea, eb]
    exact ha2.trans hb1
  · rw [← real_dyadic_lt_one (N := N₁ + N₂), eb]
    exact hb2.trans_le (min_le_right _ _)
  · rw [ea, eb]
    exact hsign _ ⟨(le_max_left _ _).trans_lt ha1, ha2⟩ _
      ⟨hb1, hb2.trans_le (min_le_left _ _)⟩

/-- At an interior root of odd multiplicity, a negative value at a dyadic point of `[0, 1)`. -/
theorem odd_dyadic_point {G : ℝ[X]} (hG : G ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hodd : Odd (G.rootMultiplicity z)) :
    ∃ N n : ℕ, n < 2 ^ N ∧ G.eval ((n : ℝ) / 2 ^ N) < 0 := by
  obtain ⟨N, a, b, hab, hb, hs⟩ := odd_dyadic_bracket hG hz hodd
  rcases mul_neg_iff.mp hs with ⟨-, h⟩ | ⟨h, -⟩
  · exact ⟨N, b, hb, h⟩
  · exact ⟨N, a, hab.trans hb, h⟩

/-! ### The restricted language -/

/-- The three sign claims on `[0, 1]`. -/
inductive Claim where
  | nonnegative
  | positive
  | firstContact
  deriving DecidableEq

/-- What each claim asserts of `p : ℚ[X]`. -/
def Claim.Holds : Claim → ℚ[X] → Prop
  | .nonnegative, p => ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p
  | .positive, p => ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p
  | .firstContact, p => (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0

/-- Restricted refutation evidence at denominator `2 ^ N`: a dyadic point, or the indices of
two dyadic ends of a bracket of the radical. -/
inductive Witness where
  | point (n : ℕ)
  | bracket (a b : ℕ)

/-- The checks of restricted evidence at denominator `2 ^ N`. Values are rational; the sign
factor of a bracket is `radical p`. A bracket never refutes `Nonnegative`. -/
def Witness.Refutes (N : ℕ) (p : ℚ[X]) : Claim → Witness → Prop
  | .nonnegative, .point n => n ≤ 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) < 0
  | .positive, .point n => n ≤ 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0
  | .firstContact, .point n => n ≤ 2 ^ N ∧
      ((n < 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ∨
        (n = 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≠ 0))
  | .nonnegative, .bracket _ _ => False
  | _, .bracket a b => a < b ∧ b ≤ 2 ^ N ∧
      (radical p).eval ((a : ℚ) / 2 ^ N) * (radical p).eval ((b : ℚ) / 2 ^ N) < 0

/-- Indices scaled by `2 ^ k`: the same points at denominator `2 ^ (N + k)`. -/
def Witness.lift (k : ℕ) : Witness → Witness
  | .point n => .point (n * 2 ^ k)
  | .bracket a b => .bracket (a * 2 ^ k) (b * 2 ^ k)

theorem scale_le {n m k : ℕ} : n * 2 ^ k ≤ m * 2 ^ k ↔ n ≤ m :=
  Nat.mul_le_mul_right_iff (by positivity)

theorem scale_lt {n m k : ℕ} : n * 2 ^ k < m * 2 ^ k ↔ n < m :=
  Nat.mul_lt_mul_right (by positivity)

/-- Monotonicity: evidence at denominator `2 ^ N` is evidence at `2 ^ (N + k)`. -/
theorem Witness.Refutes.lift {N : ℕ} {p : ℚ[X]} {c : Claim} {w : Witness}
    (h : w.Refutes N p c) (k : ℕ) : (w.lift k).Refutes (N + k) p c := by
  have e2 : (2 : ℕ) ^ (N + k) = 2 ^ N * 2 ^ k := pow_add 2 N k
  cases c <;> cases w <;> simp only [Witness.Refutes, Witness.lift] at h ⊢ <;>
    simp only [dyadic_lift_rat, e2, scale_le, scale_lt] at h ⊢
  · exact h
  · exact h
  · exact h
  · obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr ⟨by rw [h3], h4⟩
  · exact h

/-- Evidence at `N` is evidence at every `M ≥ N`. -/
theorem refutes_mono {N M : ℕ} (hNM : N ≤ M) {p : ℚ[X]} {c : Claim}
    (h : ∃ w : Witness, w.Refutes N p c) : ∃ w : Witness, w.Refutes M p c := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  exact ⟨w.lift k, hw.lift k⟩

theorem radical_mul_quotient (p : ℚ[X]) : radical p * (p / radical p) = p :=
  EuclideanDomain.mul_div_cancel' radical_ne_zero radical_dvd_self

/-- A dyadic bracket of any divisor is a D4 bracket. -/
theorem bracketValid_of_dvd {p f : ℚ[X]} (hf : f ∣ p) (hf0 : f ≠ 0) {N a b : ℕ}
    (hab : a < b) (hb : b ≤ 2 ^ N)
    (hs : f.eval ((a : ℚ) / 2 ^ N) * f.eval ((b : ℚ) / 2 ^ N) < 0) :
    BracketValid p f (p / f) ((a : ℚ) / 2 ^ N) ((b : ℚ) / 2 ^ N) :=
  ⟨dyadic_nonneg N a, dyadic_lt.mpr hab, dyadic_le_one.mpr hb,
    (EuclideanDomain.mul_div_cancel' hf0 hf).symm, hs⟩

/-- Soundness, inherited from D4. -/
theorem Witness.Refutes.sound {N : ℕ} {p : ℚ[X]} {c : Claim} {w : Witness}
    (h : w.Refutes N p c) : ¬ c.Holds p := by
  cases c <;> cases w
  · obtain ⟨hn, hv⟩ := h
    exact Refutation.RefutesNonnegative.sound (r := .point ((_ : ℚ) / 2 ^ N))
      ⟨dyadic_nonneg _ _, dyadic_le_one.mpr hn, hv⟩
  · exact h.elim
  · obtain ⟨hn, hv⟩ := h
    exact Refutation.RefutesPositive.sound (r := .point ((_ : ℚ) / 2 ^ N))
      ⟨dyadic_nonneg _ _, dyadic_le_one.mpr hn, hv⟩
  · obtain ⟨hab, hb, hs⟩ := h
    exact Refutation.RefutesPositive.sound (r := .bracket _ _ _ _)
      (bracketValid_of_dvd radical_dvd_self radical_ne_zero hab hb hs)
  · obtain ⟨hn, hv⟩ := h
    refine Refutation.RefutesFirstContact.sound (r := .point ((_ : ℚ) / 2 ^ N))
      ⟨dyadic_nonneg _ _, dyadic_le_one.mpr hn, ?_⟩
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨dyadic_lt_one.mpr h1, h2⟩
    · exact Or.inr ⟨dyadic_eq_one.mpr h1, h2⟩
  · obtain ⟨hab, hb, hs⟩ := h
    exact Refutation.RefutesFirstContact.sound (r := .bracket _ _ _ _)
      (bracketValid_of_dvd radical_dvd_self radical_ne_zero hab hb hs)

/-- A negative interior dyadic value refutes every claim. -/
theorem point_of_neg {p : ℚ[X]} {N n : ℕ} (hn : n < 2 ^ N) (hv : p.eval ((n : ℚ) / 2 ^ N) < 0)
    (c : Claim) : (Witness.point n).Refutes N p c := by
  cases c
  · exact ⟨hn.le, hv⟩
  · exact ⟨hn.le, hv.le⟩
  · exact ⟨hn.le, Or.inl ⟨hn, hv.le⟩⟩

/-- A failing strict claim has a refuting dyadic point or an interior zero of `p ≠ 0`. -/
theorem strict_cases {p : ℚ[X]} {c : Claim} (hc : c ≠ .nonnegative) (h : ¬ c.Holds p) :
    (∃ N n, (Witness.point n).Refutes N p c) ∨
      (p ≠ 0 ∧ ∃ z ∈ Set.Ioo (0 : ℝ) 1, aeval z p = 0) := by
  by_cases hp : p = 0
  · left
    subst hp
    cases c
    · exact absurd rfl hc
    · exact ⟨0, 0, by simp, by simp⟩
    · exact ⟨0, 0, by simp, Or.inl ⟨by simp, by simp⟩⟩
  cases c
  · exact absurd rfl hc
  · simp only [Claim.Holds, not_forall, not_lt] at h
    obtain ⟨u, ⟨hu0, hu1⟩, hle⟩ := h
    rcases eq_or_lt_of_le hu0 with rfl | hu0
    · rw [aeval_zero_cast] at hle
      exact Or.inl ⟨0, 0, by simp, by rw [eval_zero_dyadic]; exact_mod_cast hle⟩
    rcases eq_or_lt_of_le hu1 with rfl | hu1
    · rw [aeval_one_cast] at hle
      exact Or.inl ⟨0, 1, by simp, by rw [eval_one_dyadic]; exact_mod_cast hle⟩
    rcases lt_or_eq_of_le hle with hneg | hzero
    · obtain ⟨N, n, hn, hv⟩ := neg_dyadic ⟨hu0, hu1⟩ hneg
      exact Or.inl ⟨N, n, point_of_neg hn hv _⟩
    · exact Or.inr ⟨hp, u, ⟨hu0, hu1⟩, hzero⟩
  · by_cases hone : aeval (1 : ℝ) p = 0
    · have h' : ¬ ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p := fun h' => h ⟨h', hone⟩
      simp only [not_forall, not_lt] at h'
      obtain ⟨u, ⟨hu0, hu1⟩, hle⟩ := h'
      rcases eq_or_lt_of_le hu0 with rfl | hu0
      · rw [aeval_zero_cast] at hle
        exact Or.inl ⟨0, 0, by simp, Or.inl ⟨by simp, by
          rw [eval_zero_dyadic]; exact_mod_cast hle⟩⟩
      rcases lt_or_eq_of_le hle with hneg | hzero
      · obtain ⟨N, n, hn, hv⟩ := neg_dyadic ⟨hu0, hu1⟩ hneg
        exact Or.inl ⟨N, n, point_of_neg hn hv _⟩
      · exact Or.inr ⟨hp, u, ⟨hu0, hu1⟩, hzero⟩
    · refine Or.inl ⟨0, 1, by simp, Or.inr ⟨by simp, ?_⟩⟩
      rw [eval_one_dyadic]
      intro h1
      apply hone
      rw [aeval_one_cast, h1, Rat.cast_zero]

/-- An interior zero of `p ≠ 0` is bracketed by the radical at dyadic ends. -/
theorem radical_bracket {p : ℚ[X]} (hp : p ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : aeval z p = 0) :
    ∃ N a b : ℕ, a < b ∧ b < 2 ^ N ∧
      (radical p).eval ((a : ℚ) / 2 ^ N) * (radical p).eval ((b : ℚ) / 2 ^ N) < 0 := by
  have hmul := radical_rootMultiplicity hp (algebraMap ℚ ℝ) z
  have hr : (p.map (algebraMap ℚ ℝ)).IsRoot z := by rwa [IsRoot.def, ← aeval_eq_map]
  rw [if_pos hr] at hmul
  obtain ⟨N, a, b, hab, hb, hs⟩ :=
    odd_dyadic_bracket (map_ne_zero' radical_ne_zero _) hz (by rw [hmul]; exact odd_one)
  exact ⟨N, a, b, hab, hb, (eval_dyadic_mul_neg _ N a b).mpr hs⟩

/-- Completeness of the restricted language. -/
theorem Witness.complete {p : ℚ[X]} {c : Claim} (h : ¬ c.Holds p) :
    ∃ N, ∃ w : Witness, w.Refutes N p c := by
  by_cases hc : c = .nonnegative
  · subst hc
    simp only [Claim.Holds, not_forall, not_le] at h
    obtain ⟨u, ⟨hu0, hu1⟩, hneg⟩ := h
    rcases eq_or_lt_of_le hu0 with rfl | hu0
    · rw [aeval_zero_cast] at hneg
      exact ⟨0, .point 0, by simp, by rw [eval_zero_dyadic]; exact_mod_cast hneg⟩
    rcases eq_or_lt_of_le hu1 with rfl | hu1
    · rw [aeval_one_cast] at hneg
      exact ⟨0, .point 1, by simp, by rw [eval_one_dyadic]; exact_mod_cast hneg⟩
    obtain ⟨N, n, hn, hv⟩ := neg_dyadic ⟨hu0, hu1⟩ hneg
    exact ⟨N, _, point_of_neg hn hv _⟩
  rcases strict_cases hc h with ⟨N, n, hw⟩ | ⟨hp, z, hz, hroot⟩
  · exact ⟨N, _, hw⟩
  obtain ⟨N, a, b, hab, hb, hs⟩ := radical_bracket hp hz hroot
  refine ⟨N, .bracket a b, ?_⟩
  cases c
  · exact absurd rfl hc
  · exact ⟨hab, hb.le, hs⟩
  · exact ⟨hab, hb.le, hs⟩

/-- The restricted language decides failure of each claim, for every `p : ℚ[X]`. -/
theorem Witness.refutes_iff (p : ℚ[X]) (c : Claim) :
    (∃ N, ∃ w : Witness, w.Refutes N p c) ↔ ¬ c.Holds p :=
  ⟨fun ⟨_, _, h⟩ => h.sound, Witness.complete⟩

/-! ### Integer form -/

/-- Integer checks at denominator `2 ^ N` for `P : ℤ[X]` with sign factor `F : ℤ[X]`: every
value is a `homogeneous` sum, which has the sign of the rational value; nothing divides. For an
arbitrary `F` a bracket is not sound (`P = 1`, `F = 2X - 1`, ends `0` and `1`). Sufficient: `F`
associated to the radical (`intRefutes_iff`), or `C k * P = F * G` with `k > 0`
(`int_bracket_of_identity`). -/
def Witness.IntRefutes (N : ℕ) (P F : ℤ[X]) : Claim → Witness → Prop
  | .nonnegative, .point n => n ≤ 2 ^ N ∧ homogeneous P n (2 ^ N) < 0
  | .positive, .point n => n ≤ 2 ^ N ∧ homogeneous P n (2 ^ N) ≤ 0
  | .firstContact, .point n => n ≤ 2 ^ N ∧
      ((n < 2 ^ N ∧ homogeneous P n (2 ^ N) ≤ 0) ∨
        (n = 2 ^ N ∧ homogeneous P n (2 ^ N) ≠ 0))
  | .nonnegative, .bracket _ _ => False
  | _, .bracket a b => a < b ∧ b ≤ 2 ^ N ∧
      homogeneous F a (2 ^ N) * homogeneous F b (2 ^ N) < 0

theorem int_dyadic (N n : ℕ) :
    (((n : ℤ) : ℚ) / (((2 : ℤ) ^ N : ℤ) : ℚ)) = (n : ℚ) / 2 ^ N := by
  push_cast
  rfl

theorem int_two_pow_pos (N : ℕ) : (0 : ℤ) < 2 ^ N := by positivity

/-- Sign products are unchanged by a nonzero constant factor. -/
theorem sign_C_mul {c : ℚ} (hc : c ≠ 0) (f : ℚ[X]) (x y : ℚ) :
    (C c * f).eval x * (C c * f).eval y < 0 ↔ f.eval x * f.eval y < 0 := by
  simp only [eval_mul, eval_C]
  have e : c * f.eval x * (c * f.eval y) = (c * c) * (f.eval x * f.eval y) := by ring
  rw [e]
  exact ⟨fun h => (pos_mul_iff (mul_self_pos.mpr hc)).1.mp h,
    fun h => (pos_mul_iff (mul_self_pos.mpr hc)).1.mpr h⟩

/-- Integer checks agree with the rational checks for every integer sign factor associated to
the radical; for `P ≠ 0`, for instance, any integer polynomial equal to a nonzero rational
constant times the quotient `P / gcd P P'` computed over `ℚ`. -/
theorem Witness.intRefutes_iff {P F : ℤ[X]}
    (hF : Associated (F.map (algebraMap ℤ ℚ)) (radical (P.map (algebraMap ℤ ℚ))))
    (N : ℕ) (c : Claim) (w : Witness) :
    w.IntRefutes N P F c ↔ w.Refutes N (P.map (algebraMap ℤ ℚ)) c := by
  obtain ⟨k, hk, hrad⟩ := eq_C_mul_of_associated hF
  have hb (a b : ℕ) : homogeneous F a (2 ^ N) * homogeneous F b (2 ^ N) < 0 ↔
      (radical (P.map (algebraMap ℤ ℚ))).eval ((a : ℚ) / 2 ^ N) *
        (radical (P.map (algebraMap ℤ ℚ))).eval ((b : ℚ) / 2 ^ N) < 0 := by
    rw [bracket_sign F a b (int_two_pow_pos N) (int_two_pow_pos N), int_dyadic, int_dyadic,
      hrad, sign_C_mul hk]
  cases w with
  | point n =>
    obtain ⟨s1, s2, s3⟩ := homogeneous_sign P n (int_two_pow_pos N)
    rw [int_dyadic] at s1 s2 s3
    cases c
    · exact and_congr_right fun _ => s1
    · exact and_congr_right fun _ => s2
    · exact and_congr_right fun _ =>
        or_congr (and_congr_right fun _ => s2) (and_congr_right fun _ => s3)
  | bracket a b =>
    cases c
    · exact Iff.rfl
    · exact and_congr_right fun _ => and_congr_right fun _ => hb a b
    · exact and_congr_right fun _ => and_congr_right fun _ => hb a b

/-- An integer bracket with an exact cofactor identity is a D4 integer bracket: soundness
without trusting that `F` is the radical. -/
theorem int_bracket_of_identity {P F G : ℤ[X]} {k : ℤ} (hk : 0 < k) (hid : C k * P = F * G)
    {N a b : ℕ} (hab : a < b) (hb : b ≤ 2 ^ N)
    (hs : homogeneous F a (2 ^ N) * homogeneous F b (2 ^ N) < 0) :
    IntBracketValid P F G k a (2 ^ N) b (2 ^ N) := by
  refine ⟨hk, int_two_pow_pos N, int_two_pow_pos N, by positivity, ?_, by exact_mod_cast hb,
    hid, hs⟩
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) (int_two_pow_pos N)

theorem holds_int_map (P : ℤ[X]) (c : Claim) :
    c.Holds (P.map (algebraMap ℤ ℚ)) ↔
      match c with
      | .nonnegative => ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u P
      | .positive => ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u P
      | .firstContact =>
        (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u P) ∧ aeval (1 : ℝ) P = 0 := by
  cases c <;> simp only [Claim.Holds, aeval_int_map]

end

end Navier.Semantics.UnitSign.Decision.Search

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.odd_sign_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.odd_sign_local

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.Witness.Refutes.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.Witness.Refutes.sound

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.Witness.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.Witness.complete

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.Witness.Refutes.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.Witness.Refutes.lift

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.Witness.intRefutes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.Witness.intRefutes_iff
