import Navier.Semantics.UnitSign.Decision.Search.Families

/-! The evidence enumerated by the division-free search.

Refutations at denominator `2^N`: a dyadic point `n / 2^N` of `[0, 1]` with a value of the wrong
sign, or two dyadic ends `a / 2^N < b / 2^N` of `[0, 1]` where `radical p`, Mathlib's radical
(for `p ≠ 0` associated to `p / gcd p p'`, `Search.radical_associated_quotient`), has opposite
signs. The language is complete and sound for each claim and every `p : ℚ[X]`, monotone in `N`
(`Search.refutes_mono`), and has a division-free integer form for every integer sign factor
associated to the radical (`Search.Witness.intRefutes_iff`).

Stage `N` (`Search.Stage`): accept evidence at depth `N` (the uniform tiling of depth `N`
passes for the claim's cofactor at its native degree) or refute evidence at denominator `2^N`.

Rival hypotheses, namespace `Search`. T1: the search is total, exclusive and monotone. T2: dyadic
points alone refute every failing claim for squarefree `p`; `Nonnegative` needs points only for
every `p`. T3: the left end of a radical bracket can be fixed at `0` at the same denominator.
T4: the radical is sufficient, not necessary; brackets by `gcd p p'` itself, or by its radical,
are complete, so no squarefree decomposition beyond one gcd is needed to refute. T5: refuting
`Nonnegative` needs no decomposition; accepting needs the half multiplicity of every interior
zero, which the radical does not carry. T6: no bound on the least stage depends on the degree
alone, on either side. -/

namespace Navier.Semantics.UnitSign

open Polynomial UniqueFactorizationMonoid Decision Search

set_option autoImplicit false

noncomputable section

/-- Claim `Nonnegative`: false exactly when `p` is negative at a dyadic point of `[0, 1]`. -/
theorem nonnegative_dyadic_iff (p : ℚ[X]) :
    (∃ N n : ℕ, n ≤ 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) < 0) ↔
      ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p := by
  refine Iff.trans ?_ (Witness.refutes_iff p .nonnegative)
  constructor
  · rintro ⟨N, n, h⟩
    exact ⟨N, .point n, h⟩
  · rintro ⟨N, w, h⟩
    cases w with
    | point n => exact ⟨N, n, h⟩
    | bracket => exact h.elim

/-- Claim `Positive`: false exactly when `p ≤ 0` at a dyadic point of `[0, 1]` or the radical
changes sign between two dyadic points of `[0, 1]` with one denominator. -/
theorem positive_dyadic_iff (p : ℚ[X]) :
    ((∃ N n : ℕ, n ≤ 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ∨
      ∃ N a b : ℕ, a < b ∧ b ≤ 2 ^ N ∧
        (radical p).eval ((a : ℚ) / 2 ^ N) * (radical p).eval ((b : ℚ) / 2 ^ N) < 0) ↔
      ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := by
  refine Iff.trans ?_ (Witness.refutes_iff p .positive)
  constructor
  · rintro (⟨N, n, h⟩ | ⟨N, a, b, h⟩)
    · exact ⟨N, .point n, h⟩
    · exact ⟨N, .bracket a b, h⟩
  · rintro ⟨N, w, h⟩
    cases w with
    | point n => exact Or.inl ⟨N, n, h⟩
    | bracket a b => exact Or.inr ⟨N, a, b, h⟩

/-- Claim `FirstContact`: false exactly when a dyadic point of `[0, 1)` has `p ≤ 0`, or
`p 1 ≠ 0`, or the radical changes sign between two dyadic points of `[0, 1]`. -/
theorem firstContact_dyadic_iff (p : ℚ[X]) :
    ((∃ N n : ℕ, n ≤ 2 ^ N ∧ ((n < 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ∨
        (n = 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≠ 0))) ∨
      ∃ N a b : ℕ, a < b ∧ b ≤ 2 ^ N ∧
        (radical p).eval ((a : ℚ) / 2 ^ N) * (radical p).eval ((b : ℚ) / 2 ^ N) < 0) ↔
      ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0) := by
  refine Iff.trans ?_ (Witness.refutes_iff p .firstContact)
  constructor
  · rintro (⟨N, n, h⟩ | ⟨N, a, b, h⟩)
    · exact ⟨N, .point n, h⟩
    · exact ⟨N, .bracket a b, h⟩
  · rintro ⟨N, w, h⟩
    cases w with
    | point n => exact Or.inl ⟨N, n, h⟩
    | bracket a b => exact Or.inr ⟨N, a, b, h⟩

/-- Integer form, for `P : ℤ[X]` and any `F : ℤ[X]` associated over `ℚ` to the radical of `P`:
every check is the sign of a `homogeneous` sum with denominator `2^N`. -/
theorem int_dyadic_iff {P F : ℤ[X]}
    (hF : Associated (F.map (algebraMap ℤ ℚ)) (radical (P.map (algebraMap ℤ ℚ)))) :
    ((∃ N n : ℕ, n ≤ 2 ^ N ∧ homogeneous P n (2 ^ N) < 0) ↔
        ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u P) ∧
      (((∃ N n : ℕ, n ≤ 2 ^ N ∧ homogeneous P n (2 ^ N) ≤ 0) ∨
        ∃ N a b : ℕ, a < b ∧ b ≤ 2 ^ N ∧
          homogeneous F a (2 ^ N) * homogeneous F b (2 ^ N) < 0) ↔
        ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u P) ∧
      (((∃ N n : ℕ, n ≤ 2 ^ N ∧ ((n < 2 ^ N ∧ homogeneous P n (2 ^ N) ≤ 0) ∨
          (n = 2 ^ N ∧ homogeneous P n (2 ^ N) ≠ 0))) ∨
        ∃ N a b : ℕ, a < b ∧ b ≤ 2 ^ N ∧
          homogeneous F a (2 ^ N) * homogeneous F b (2 ^ N) < 0) ↔
        ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u P) ∧ aeval (1 : ℝ) P = 0)) := by
  have key (c : Claim) :
      (∃ N, ∃ w : Witness, w.IntRefutes N P F c) ↔
        ¬ c.Holds (P.map (algebraMap ℤ ℚ)) := by
    rw [← Witness.refutes_iff]
    exact exists_congr fun N => exists_congr fun w => Witness.intRefutes_iff hF N c w
  have k1 := key .nonnegative
  have k2 := key .positive
  have k3 := key .firstContact
  simp only [holds_int_map] at k1 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rw [← k1]
    constructor
    · rintro ⟨N, n, h⟩
      exact ⟨N, .point n, h⟩
    · rintro ⟨N, w, h⟩
      cases w with
      | point n => exact ⟨N, n, h⟩
      | bracket => exact h.elim
  · rw [← k2]
    constructor
    · rintro (⟨N, n, h⟩ | ⟨N, a, b, h⟩)
      · exact ⟨N, .point n, h⟩
      · exact ⟨N, .bracket a b, h⟩
    · rintro ⟨N, w, h⟩
      cases w with
      | point n => exact Or.inl ⟨N, n, h⟩
      | bracket a b => exact Or.inr ⟨N, a, b, h⟩
  · rw [← k3]
    constructor
    · rintro (⟨N, n, h⟩ | ⟨N, a, b, h⟩)
      · exact ⟨N, .point n, h⟩
      · exact ⟨N, .bracket a b, h⟩
    · rintro ⟨N, w, h⟩
      cases w with
      | point n => exact Or.inl ⟨N, n, h⟩
      | bracket a b => exact Or.inr ⟨N, a, b, h⟩

namespace Decision.Search

/-- T2, claim `Positive`: for squarefree `p`, dyadic points alone refute. -/
theorem positive_points_of_squarefree {p : ℚ[X]} (hp : Squarefree p) :
    (∃ N n : ℕ, n ≤ 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ↔
      ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p :=
  (points_of_squarefree hp (c := .positive) (by decide)).symm

/-- T2, claim `FirstContact`: for squarefree `p`, dyadic points alone refute. -/
theorem firstContact_points_of_squarefree {p : ℚ[X]} (hp : Squarefree p) :
    (∃ N n : ℕ, n ≤ 2 ^ N ∧ ((n < 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ∨
        (n = 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≠ 0))) ↔
      ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0) :=
  (points_of_squarefree hp (c := .firstContact) (by decide)).symm

/-- T3, claim `Positive`: radical brackets from `0` suffice. -/
theorem positive_zeroLeft_iff (p : ℚ[X]) :
    ((∃ N n : ℕ, n ≤ 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ∨
      ∃ N b : ℕ, b ≤ 2 ^ N ∧
        (radical p).eval 0 * (radical p).eval ((b : ℚ) / 2 ^ N) < 0) ↔
      ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p :=
  (zeroLeft_strict_iff p (c := .positive) (by decide)).symm

/-- T3, claim `FirstContact`: radical brackets from `0` suffice. -/
theorem firstContact_zeroLeft_iff (p : ℚ[X]) :
    ((∃ N n : ℕ, n ≤ 2 ^ N ∧ ((n < 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ∨
        (n = 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≠ 0))) ∨
      ∃ N b : ℕ, b ≤ 2 ^ N ∧
        (radical p).eval 0 * (radical p).eval ((b : ℚ) / 2 ^ N) < 0) ↔
      ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0) :=
  (zeroLeft_strict_iff p (c := .firstContact) (by decide)).symm

/-- T4, claim `Positive`: brackets by `gcd p p'` are complete; no quotient, no Yun step. -/
theorem positive_gcd_iff (p : ℚ[X]) :
    ((∃ N n : ℕ, n ≤ 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ∨
      ∃ N a b : ℕ, a < b ∧ b ≤ 2 ^ N ∧ (gcd p (derivative p)).eval ((a : ℚ) / 2 ^ N) *
        (gcd p (derivative p)).eval ((b : ℚ) / 2 ^ N) < 0) ↔
      ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p :=
  (gcd_strict_iff p (c := .positive) (by decide)).symm

/-- T4, claim `FirstContact`: brackets by `gcd p p'` are complete. -/
theorem firstContact_gcd_iff (p : ℚ[X]) :
    ((∃ N n : ℕ, n ≤ 2 ^ N ∧ ((n < 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ∨
        (n = 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≠ 0))) ∨
      ∃ N a b : ℕ, a < b ∧ b ≤ 2 ^ N ∧ (gcd p (derivative p)).eval ((a : ℚ) / 2 ^ N) *
        (gcd p (derivative p)).eval ((b : ℚ) / 2 ^ N) < 0) ↔
      ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0) :=
  (gcd_strict_iff p (c := .firstContact) (by decide)).symm

/-- T4, claim `Positive`: brackets by the radical of `gcd p p'`, a squarefree divisor that is
not the radical of `p` in general (`gcdRadical_ne_radical`), are complete. -/
theorem positive_gcdRadical_iff (p : ℚ[X]) :
    ((∃ N n : ℕ, n ≤ 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) ≤ 0) ∨
      ∃ N a b : ℕ, a < b ∧ b ≤ 2 ^ N ∧
        (radical (gcd p (derivative p))).eval ((a : ℚ) / 2 ^ N) *
          (radical (gcd p (derivative p))).eval ((b : ℚ) / 2 ^ N) < 0) ↔
      ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p :=
  (gcdRadical_strict_iff p (c := .positive) (by decide)).symm

/-- T1: the stage-indexed search is total for every claim and every `p : ℚ[X]`; accept and
refute evidence never coexist at any pair of depths; stages are monotone; the least stage
accepts exactly when the claim holds. -/
theorem search_total (c : Claim) (p : ℚ[X]) :
    (∃ N, Stage N c p) ∧ (∀ N M, ¬ (Accept N c p ∧ Refute M c p)) ∧
      (∀ N M, N ≤ M → Stage N c p → Stage M c p) ∧
      (c.Holds p ↔ Accept (leastStage c p) c p) ∧
      (¬ c.Holds p ↔ Refute (leastStage c p) c p) := by
  obtain ⟨h1, h2⟩ := leastStage_spec c p
  exact ⟨stage_total c p, fun _ _ => stage_exclusive, fun _ _ h => Stage.mono h,
    ⟨h1, Accept.sound⟩, ⟨h2, Refute.sound⟩⟩

theorem cluster_natDegree (q : ℕ) : (Decision.cluster q).natDegree ≤ 2 := by
  unfold Decision.cluster
  compute_degree

/-- T6: for each claim and each `D`, a fixed degree bound has polynomials whose least stage
exceeds `D`, among those where the claim holds (accept side) and among those where it fails
(refute side). -/
theorem stage_depth_unbounded (D : ℕ) :
    (∃ p : ℚ[X], p.natDegree ≤ 3 ∧ Claim.nonnegative.Holds p ∧
      D < leastStage .nonnegative p) ∧
    (∃ p : ℚ[X], p.natDegree ≤ 2 ∧ Claim.positive.Holds p ∧
      D < leastStage .positive p) ∧
    (∃ p : ℚ[X], p.natDegree ≤ 3 ∧ Claim.firstContact.Holds p ∧
      D < leastStage .firstContact p) ∧
    (∃ p : ℚ[X], p.natDegree ≤ 2 ∧ ¬ Claim.nonnegative.Holds p ∧
      D < leastStage .nonnegative p) ∧
    (∃ p : ℚ[X], p.natDegree ≤ 4 ∧ ¬ Claim.positive.Holds p ∧
      D < leastStage .positive p) ∧
    (∃ p : ℚ[X], p.natDegree ≤ 5 ∧ ¬ Claim.firstContact.Holds p ∧
      D < leastStage .firstContact p) := by
  have acc {c : Claim} {p : ℚ[X]} (h : c.Holds p) (hb : ∀ N, Accept N c p → D < N) :
      D < leastStage c p := hb _ ((leastStage_spec c p).1 h)
  have ref {c : Claim} {p : ℚ[X]} (h : ¬ c.Holds p) (hb : ∀ N, Refute N c p → D < N) :
      D < leastStage c p := hb _ ((leastStage_spec c p).2 h)
  have hc2 := natDegree_pow_le (p := Decision.cluster (4 * 2 ^ D)) (n := 2)
  have hcl := cluster_natDegree (4 * 2 ^ D)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hdeg, hh, hb⟩ := nonnegative_accept_unbounded D
    exact ⟨_, hdeg.le, hh, acc hh hb⟩
  · obtain ⟨hdeg, hh, hb⟩ := positive_accept_unbounded D
    exact ⟨_, hdeg.le, hh, acc hh fun N h => hb N h⟩
  · obtain ⟨hdeg, hh, hb⟩ := firstContact_accept_unbounded D
    exact ⟨_, hdeg, hh, acc hh fun N h => hb N h⟩
  · obtain ⟨hh, hb⟩ := nonnegative_refute_unbounded D
    exact ⟨_, hcl, hh, ref hh hb⟩
  · obtain ⟨hh, hb⟩ := positive_refute_unbounded D
    exact ⟨_, by omega, hh, ref hh hb⟩
  · obtain ⟨hh, hb⟩ := firstContact_refute_unbounded D
    refine ⟨_, ?_, hh, ref hh hb⟩
    have h1 : (1 - X : ℚ[X]).natDegree ≤ 1 := by compute_degree
    have := natDegree_mul_le (p := (1 - X : ℚ[X])) (q := Decision.cluster (4 * 2 ^ D) ^ 2)
    omega

end Decision.Search

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.nonnegative_dyadic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.nonnegative_dyadic_iff

/-- info: 'Navier.Semantics.UnitSign.positive_dyadic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_dyadic_iff

/-- info: 'Navier.Semantics.UnitSign.firstContact_dyadic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.firstContact_dyadic_iff

/-- info: 'Navier.Semantics.UnitSign.int_dyadic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.int_dyadic_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.positive_points_of_squarefree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.positive_points_of_squarefree

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.firstContact_points_of_squarefree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.firstContact_points_of_squarefree

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.positive_zeroLeft_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.positive_zeroLeft_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.firstContact_zeroLeft_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.firstContact_zeroLeft_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.positive_gcd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.positive_gcd_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.firstContact_gcd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.firstContact_gcd_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.positive_gcdRadical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.positive_gcdRadical_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.gcdRadical_ne_radical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.gcdRadical_ne_radical

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.search_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.search_total

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.stage_depth_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.stage_depth_unbounded
