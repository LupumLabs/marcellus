import Navier.Semantics.UnitSign.Decision.Search.Dyadic

/-! Variants of the restricted refutation language for the strict claims (`Positive`,
`FirstContact`): which bracket factors and which bracket ends a search needs.

One lemma covers every variant (`strict_iff`): a failing strict claim has a refuting dyadic
point or an interior zero, so a fixed divisor `f` of `p` gives a complete language as soon as
every interior zero yields a negative interior dyadic value or an `f` bracket. Interior zeros
of odd multiplicity yield a negative value; at a zero of even multiplicity `m` of `p`,
`gcd p p'` has the odd multiplicity `m - 1`. Hence brackets by `gcd p p'` itself, or by its
radical, are complete, and squarefree `p` needs no bracket. A bracket `(a, b)` with
`f 0 ≠ 0` gives one of `(0, a)`, `(0, b)`: `f 0 ^ 2 * f a * f b < 0`. -/

namespace Navier.Semantics.UnitSign.Decision.Search

open Polynomial UniqueFactorizationMonoid

set_option autoImplicit false

noncomputable section

/-- A dyadic bracket of `f` at denominator `2 ^ N`. -/
def BracketBy (f : ℚ[X]) (N a b : ℕ) : Prop :=
  a < b ∧ b ≤ 2 ^ N ∧ f.eval ((a : ℚ) / 2 ^ N) * f.eval ((b : ℚ) / 2 ^ N) < 0

theorem BracketBy.sound {f p : ℚ[X]} (hf : f ∣ p) {N a b : ℕ} (h : BracketBy f N a b)
    {c : Claim} (hc : c ≠ .nonnegative) : ¬ c.Holds p := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    have := h.2.2
    simp at this
  have hv := bracketValid_of_dvd hf hf0 h.1 h.2.1 h.2.2
  cases c
  · exact absurd rfl hc
  · exact Refutation.RefutesPositive.sound (r := .bracket _ _ _ _) hv
  · exact Refutation.RefutesFirstContact.sound (r := .bracket _ _ _ _) hv

/-- Completeness criterion for a fixed bracket factor `f ∣ p`, claims `Positive` and
`FirstContact`. -/
theorem strict_iff {f p : ℚ[X]} (hf : f ∣ p)
    (hroot : p ≠ 0 → ∀ z ∈ Set.Ioo (0 : ℝ) 1, aeval z p = 0 →
      (∃ N n : ℕ, n < 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) < 0) ∨
        ∃ N a b, BracketBy f N a b)
    {c : Claim} (hc : c ≠ .nonnegative) :
    ¬ c.Holds p ↔
      (∃ N n, (Witness.point n).Refutes N p c) ∨ ∃ N a b, BracketBy f N a b := by
  constructor
  · intro h
    rcases strict_cases hc h with hpt | ⟨hp, z, hz, hzero⟩
    · exact Or.inl hpt
    rcases hroot hp z hz hzero with ⟨N, n, hn, hv⟩ | hb
    · exact Or.inl ⟨N, n, point_of_neg hn hv c⟩
    · exact Or.inr hb
  · rintro (⟨N, n, hw⟩ | ⟨N, a, b, hb⟩)
    · exact hw.sound
    · exact hb.sound hf hc

/-- An interior zero of odd multiplicity gives a negative interior dyadic value. -/
theorem odd_point {p : ℚ[X]} (hp : p ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hodd : Odd ((p.map (algebraMap ℚ ℝ)).rootMultiplicity z)) :
    ∃ N n : ℕ, n < 2 ^ N ∧ p.eval ((n : ℚ) / 2 ^ N) < 0 := by
  obtain ⟨N, n, hn, hv⟩ := odd_dyadic_point (map_ne_zero' hp _) hz hodd
  exact ⟨N, n, hn, (eval_dyadic_neg p N n).mpr hv⟩

theorem odd_bracket {f : ℚ[X]} (hf : f ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hodd : Odd ((f.map (algebraMap ℚ ℝ)).rootMultiplicity z)) :
    ∃ N a b, BracketBy f N a b := by
  obtain ⟨N, a, b, hab, hb, hs⟩ := odd_dyadic_bracket (map_ne_zero' hf _) hz hodd
  exact ⟨N, a, b, hab, hb.le, (eval_dyadic_mul_neg f N a b).mpr hs⟩

theorem root_iff_map (p : ℚ[X]) (z : ℝ) :
    aeval z p = 0 ↔ (p.map (algebraMap ℚ ℝ)).IsRoot z := by
  rw [IsRoot.def, ← aeval_eq_map]

/-- T2: the real roots of a squarefree `p` have multiplicity one. -/
theorem squarefree_rootMultiplicity {p : ℚ[X]} (hp : Squarefree p) {z : ℝ}
    (hz : aeval z p = 0) : (p.map (algebraMap ℚ ℝ)).rootMultiplicity z = 1 := by
  have hsep : (p.map (algebraMap ℚ ℝ)).Separable :=
    (PerfectField.separable_iff_squarefree.mpr hp).map
  have h1 := rootMultiplicity_le_one_of_separable hsep z
  have h0 := (rootMultiplicity_pos (map_ne_zero' hp.ne_zero _)).mpr ((root_iff_map p z).mp hz)
  omega

/-- T2: for squarefree `p` dyadic points alone refute the strict claims. -/
theorem points_of_squarefree {p : ℚ[X]} (hp : Squarefree p) {c : Claim}
    (hc : c ≠ .nonnegative) :
    ¬ c.Holds p ↔ ∃ N n, (Witness.point n).Refutes N p c := by
  have h := strict_iff (f := 1) (p := p) (one_dvd p) (fun hp0 z hz hzero => Or.inl
    (odd_point hp0 hz (by rw [squarefree_rootMultiplicity hp hzero]; exact odd_one))) hc
  rw [h]
  constructor
  · rintro (h | ⟨N, a, b, -, -, hs⟩)
    · exact h
    · simp only [eval_one, mul_one] at hs
      exact absurd hs (by norm_num)
  · exact Or.inl

/-- T4: brackets by `gcd p p'`, with no quotient, are complete for the strict claims. -/
theorem gcd_strict_iff (p : ℚ[X]) {c : Claim} (hc : c ≠ .nonnegative) :
    ¬ c.Holds p ↔ (∃ N n, (Witness.point n).Refutes N p c) ∨
      ∃ N a b, BracketBy (gcd p (derivative p)) N a b := by
  refine strict_iff (gcd_dvd_left _ _) (fun hp z hz hzero => ?_) hc
  rcases Nat.even_or_odd ((p.map (algebraMap ℚ ℝ)).rootMultiplicity z) with he | ho
  · right
    refine odd_bracket (gcd_ne_zero' hp) hz ?_
    rw [gcd_rootMultiplicity hp]
    have hpos := (rootMultiplicity_pos (map_ne_zero' hp (algebraMap ℚ ℝ))).mpr
      ((root_iff_map p z).mp hzero)
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 1, by omega⟩
  · exact Or.inl (odd_point hp hz ho)

/-- T4: brackets by the radical of `gcd p p'`, a squarefree divisor of `p`, are complete for
the strict claims. -/
theorem gcdRadical_strict_iff (p : ℚ[X]) {c : Claim} (hc : c ≠ .nonnegative) :
    ¬ c.Holds p ↔ (∃ N n, (Witness.point n).Refutes N p c) ∨
      ∃ N a b, BracketBy (radical (gcd p (derivative p))) N a b := by
  refine strict_iff (radical_dvd_self.trans (gcd_dvd_left _ _)) (fun hp z hz hzero => ?_) hc
  rcases Nat.even_or_odd ((p.map (algebraMap ℚ ℝ)).rootMultiplicity z) with he | ho
  · right
    refine odd_bracket radical_ne_zero hz ?_
    have hpos := (rootMultiplicity_pos (map_ne_zero' hp (algebraMap ℚ ℝ))).mpr
      ((root_iff_map p z).mp hzero)
    have hg := gcd_rootMultiplicity hp (algebraMap ℚ ℝ) z
    have hgr : ((gcd p (derivative p)).map (algebraMap ℚ ℝ)).IsRoot z := by
      rw [← rootMultiplicity_pos (map_ne_zero' (gcd_ne_zero' hp) _), hg]
      obtain ⟨k, hk⟩ := he
      omega
    rw [radical_rootMultiplicity (gcd_ne_zero' hp), if_pos hgr]
    exact odd_one
  · exact Or.inl (odd_point hp hz ho)

/-- The two bracket factors differ: at `X + 2` the radical of `gcd p p'` is `1`. -/
theorem gcdRadical_ne_radical :
    radical (gcd (X + 2 : ℚ[X]) (derivative (X + 2))) = 1 ∧ radical (X + 2 : ℚ[X]) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [show derivative (X + 2 : ℚ[X]) = 1 by simp, gcd_one_right, radical_one]
  · rw [Ne, radical_eq_one_iff, not_or]
    refine ⟨X_add_C_ne_zero 2, fun hu => ?_⟩
    have h0 := natDegree_eq_zero_of_isUnit hu
    have h1 : (X + 2 : ℚ[X]).natDegree = 1 := by compute_degree!
    omega

/-- T3: a bracket with `f 0 ≠ 0` gives a bracket from `0` at the same denominator. -/
theorem bracket_zero_left {f : ℚ[X]} {N a b : ℕ} (h : BracketBy f N a b) (h0 : f.eval 0 ≠ 0) :
    ∃ c : ℕ, BracketBy f N 0 c := by
  obtain ⟨hab, hb, hs⟩ := h
  have hsq : 0 < f.eval 0 * f.eval 0 := mul_self_pos.mpr h0
  have hprod :
      (f.eval 0 * f.eval ((a : ℚ) / 2 ^ N)) * (f.eval 0 * f.eval ((b : ℚ) / 2 ^ N)) < 0 := by
    have e : (f.eval 0 * f.eval ((a : ℚ) / 2 ^ N)) * (f.eval 0 * f.eval ((b : ℚ) / 2 ^ N)) =
        (f.eval 0 * f.eval 0) * (f.eval ((a : ℚ) / 2 ^ N) * f.eval ((b : ℚ) / 2 ^ N)) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg hsq hs
  have e0 : f.eval (((0 : ℕ) : ℚ) / 2 ^ N) = f.eval 0 := by simp
  rcases mul_neg_iff.mp hprod with ⟨-, hb'⟩ | ⟨ha', -⟩
  · exact ⟨b, (Nat.zero_le a).trans_lt hab, hb, by rw [e0]; exact hb'⟩
  · refine ⟨a, Nat.pos_of_ne_zero fun ha0 => ?_, hab.le.trans hb, by rw [e0]; exact ha'⟩
    subst ha0
    rw [e0] at ha'
    exact (mul_self_nonneg (f.eval 0)).not_gt ha'

/-- T3: radical brackets with left end `0` are complete for the strict claims. -/
theorem zeroLeft_strict_iff (p : ℚ[X]) {c : Claim} (hc : c ≠ .nonnegative) :
    ¬ c.Holds p ↔ (∃ N n, (Witness.point n).Refutes N p c) ∨
      ∃ N b : ℕ, b ≤ 2 ^ N ∧
        (radical p).eval 0 * (radical p).eval ((b : ℚ) / 2 ^ N) < 0 := by
  have e0 (N : ℕ) : (radical p).eval (((0 : ℕ) : ℚ) / 2 ^ N) = (radical p).eval 0 := by simp
  constructor
  · intro h
    obtain ⟨N, w, hw⟩ := Witness.complete h
    cases w with
    | point n => exact Or.inl ⟨N, n, hw⟩
    | bracket a b =>
      have hb : BracketBy (radical p) N a b := by
        cases c
        · exact absurd rfl hc
        · exact hw
        · exact hw
      by_cases h0 : (radical p).eval 0 = 0
      · left
        have hp0 : p.eval 0 = 0 := by
          rw [← radical_mul_quotient p, eval_mul, h0, zero_mul]
        refine ⟨N, 0, ?_⟩
        cases c
        · exact absurd rfl hc
        · exact ⟨Nat.zero_le _, by simp [hp0]⟩
        · exact ⟨Nat.zero_le _, Or.inl ⟨by positivity, by simp [hp0]⟩⟩
      · obtain ⟨d, hd, hdN, hs⟩ := bracket_zero_left hb h0
        exact Or.inr ⟨N, d, hdN, by rw [← e0 N]; exact hs⟩
  · rintro (⟨N, n, hw⟩ | ⟨N, b, hb, hs⟩)
    · exact hw.sound
    · have hb0 : 0 < b := Nat.pos_of_ne_zero fun hb0 => by
        subst hb0
        rw [← e0 N] at hs
        exact (mul_self_nonneg _).not_gt hs
      exact BracketBy.sound radical_dvd_self ⟨hb0, hb, by rw [e0 N]; exact hs⟩ hc

end

end Navier.Semantics.UnitSign.Decision.Search

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.strict_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.points_of_squarefree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.points_of_squarefree

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.gcd_strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.gcd_strict_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.gcdRadical_strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.gcdRadical_strict_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.zeroLeft_strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.zeroLeft_strict_iff
