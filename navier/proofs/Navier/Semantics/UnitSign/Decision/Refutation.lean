import Navier.Semantics.UnitSign.Language
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.IntermediateValue

/-! Refutations of unit-interval sign claims and D4, D5: the claim on `p : ℚ[X]` is false
exactly when a valid refutation exists.

A refutation is a rational point or a bracket; checks evaluate over `ℚ`, claims over `ℝ`. A
point `x ∈ [0, 1]` refutes by its value. A bracket `p = f * g`, `0 ≤ a < b ≤ 1`,
`f a * f b < 0` puts a zero of `p` in `(a, b)`, strictly before `1`; it refutes `Positive` and
`FirstContact`, never `Nonnegative`. Completeness: if `p` is negative at a point of the
claim's domain, it is negative at some rational point there, by continuity; `p 1 ≠ 0` refutes
`FirstContact` at the point `1`. Otherwise `p` vanishes where the claim needs it positive: at
an endpoint a point refutes; at `z ∈ (0, 1)` the minimal polynomial `f` of `z` over `ℚ`
divides `p` and is separable, so `z` is a simple root of `f` and `f` changes sign across `z`
between rationals. Rational zeros need no special case: their minimal polynomial is linear. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

namespace Decision

/-- Refutation data for a sign claim about `p : ℚ[X]` on `[0, 1]`. -/
inductive Refutation where
  /-- A rational sample point. -/
  | point (x : ℚ)
  /-- A factorization `p = f * g` and rationals `a < b` where `f` takes opposite signs. -/
  | bracket (f g : ℚ[X]) (a b : ℚ)

/-- The checks of a bracket: rational ends in `[0, 1]`, an identity, one sign test. -/
def BracketValid (p f g : ℚ[X]) (a b : ℚ) : Prop :=
  0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ p = f * g ∧ f.eval a * f.eval b < 0

/-- Refutes `Nonnegative`: a point of `[0, 1]` with a negative value. -/
def Refutation.RefutesNonnegative (r : Refutation) (p : ℚ[X]) : Prop :=
  match r with
  | .point x => 0 ≤ x ∧ x ≤ 1 ∧ p.eval x < 0
  | .bracket .. => False

/-- Refutes `Positive`: a point of `[0, 1]` with a value `≤ 0`, or a bracket. -/
def Refutation.RefutesPositive (r : Refutation) (p : ℚ[X]) : Prop :=
  match r with
  | .point x => 0 ≤ x ∧ x ≤ 1 ∧ p.eval x ≤ 0
  | .bracket f g a b => BracketValid p f g a b

/-- Refutes `FirstContact`: a point of `[0, 1)` with a value `≤ 0`, the point `1` with a
nonzero value, or a bracket. -/
def Refutation.RefutesFirstContact (r : Refutation) (p : ℚ[X]) : Prop :=
  match r with
  | .point x => 0 ≤ x ∧ x ≤ 1 ∧ ((x < 1 ∧ p.eval x ≤ 0) ∨ (x = 1 ∧ p.eval x ≠ 0))
  | .bracket f g a b => BracketValid p f g a b

theorem aeval_ratCast (p : ℚ[X]) (x : ℚ) : aeval (x : ℝ) p = ((p.eval x : ℚ) : ℝ) := by
  simpa using aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) x p

/-- A valid bracket puts a real zero of `p` strictly between its ends (intermediate values). -/
theorem BracketValid.root {p f g : ℚ[X]} {a b : ℚ} (h : BracketValid p f g a b) :
    ∃ z ∈ Set.Ioo (a : ℝ) b, aeval z p = 0 := by
  obtain ⟨-, hab, -, hp, hs⟩ := h
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hc : ContinuousOn (fun u : ℝ => aeval u f) (Set.Icc (a : ℝ) b) :=
    f.continuous_aeval.continuousOn
  have key : (0 : ℝ) ∈ (fun u : ℝ => aeval u f) '' Set.Ioo (a : ℝ) b := by
    rcases mul_neg_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine intermediate_value_Ioo' hab' hc ⟨?_, ?_⟩
      · simp only [aeval_ratCast]
        exact_mod_cast hb
      · simp only [aeval_ratCast]
        exact_mod_cast ha
    · refine intermediate_value_Ioo hab' hc ⟨?_, ?_⟩
      · simp only [aeval_ratCast]
        exact_mod_cast ha
      · simp only [aeval_ratCast]
        exact_mod_cast hb
  obtain ⟨z, hz, hfz⟩ := key
  exact ⟨z, hz, by rw [hp, map_mul, show aeval z f = 0 from hfz, zero_mul]⟩

/-- Negativity at an interior point implies negativity at some rational interior point. -/
theorem rat_of_neg {p : ℚ[X]} {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hneg : aeval u p < 0) :
    ∃ x : ℚ, 0 < x ∧ x < 1 ∧ p.eval x < 0 := by
  have hopen : IsOpen ({v : ℝ | aeval v p < 0} ∩ Set.Ioo 0 1) :=
    (isOpen_lt p.continuous_aeval continuous_const).inter isOpen_Ioo
  obtain ⟨x, hx, hx0, hx1⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨u, hneg, hu⟩
  simp only [Set.mem_setOf_eq, aeval_ratCast] at hx
  exact ⟨x, by exact_mod_cast hx0, by exact_mod_cast hx1, by exact_mod_cast hx⟩

/-- At a simple root `z ∈ (0, 1)` a real polynomial takes opposite signs at rationals
`a < z < b` of `[0, 1]`. -/
theorem sign_change {G : ℝ[X]} {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hroot : G.IsRoot z)
    (hsimple : G.derivative.eval z ≠ 0) :
    ∃ a b : ℚ, 0 ≤ a ∧ (a : ℝ) < z ∧ z < b ∧ b ≤ 1 ∧ G.eval (a : ℝ) * G.eval (b : ℝ) < 0 := by
  set H := G /ₘ (X - C z)
  have hG : (X - C z) * H = G := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hH : H.eval z ≠ 0 := by
    have h := hsimple
    rw [← hG, derivative_mul] at h
    simpa using h
  have hnhds : {v : ℝ | 0 < H.eval v * H.eval z} ∩ Set.Ioo 0 1 ∈ nhds z := by
    refine IsOpen.mem_nhds ?_ ⟨mul_self_pos.mpr hH, hz⟩
    exact (isOpen_lt continuous_const (H.continuous.mul continuous_const)).inter isOpen_Ioo
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  obtain ⟨a, hla, haz⟩ := exists_rat_btwn hl
  obtain ⟨b, hzb, hbr⟩ := exists_rat_btwn hr
  obtain ⟨ha, ha0, -⟩ := hsub ⟨hla, haz.trans hr⟩
  obtain ⟨hb, -, hb1⟩ := hsub ⟨hl.trans hzb, hbr⟩
  simp only [Set.mem_setOf_eq] at ha hb
  refine ⟨a, b, by exact_mod_cast ha0.le, haz, hzb, by exact_mod_cast hb1.le, ?_⟩
  have hab : 0 < H.eval (a : ℝ) * H.eval (b : ℝ) := by
    have h := mul_pos ha hb
    have e : H.eval (a : ℝ) * H.eval z * (H.eval (b : ℝ) * H.eval z) =
        H.eval (a : ℝ) * H.eval (b : ℝ) * (H.eval z * H.eval z) := by ring
    rw [e] at h
    exact pos_of_mul_pos_left h (mul_self_nonneg _)
  have hsign : ((a : ℝ) - z) * ((b : ℝ) - z) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [← hG]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  calc ((a : ℝ) - z) * H.eval (a : ℝ) * (((b : ℝ) - z) * H.eval (b : ℝ))
      = (((a : ℝ) - z) * ((b : ℝ) - z)) * (H.eval (a : ℝ) * H.eval (b : ℝ)) := by ring
    _ < 0 := mul_neg_of_neg_of_pos hsign hab

/-- A zero of `p ≠ 0` in `(0, 1)` is bracketed by its minimal polynomial over `ℚ`. -/
theorem bracket_of_root {p : ℚ[X]} (hp : p ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : aeval z p = 0) :
    ∃ (f g : ℚ[X]) (a b : ℚ), BracketValid p f g a b ∧ (a : ℝ) < z ∧ z < b := by
  have hint : IsIntegral ℚ z := isAlgebraic_iff_isIntegral.mp ⟨p, hp, hroot⟩
  obtain ⟨g, hg⟩ := minpoly.dvd ℚ z hroot
  set F := (minpoly ℚ z).map (algebraMap ℚ ℝ)
  have hF0 : F.IsRoot z := by
    rw [IsRoot, eval_map, ← aeval_def, minpoly.aeval]
  have hF1 : F.derivative.eval z ≠ 0 := by
    rw [derivative_map, eval_map, ← aeval_def]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ z)
  obtain ⟨a, b, ha0, haz, hzb, hb1, hs⟩ := sign_change hz hF0 hF1
  refine ⟨minpoly ℚ z, g, a, b, ⟨ha0, ?_, hb1, hg, ?_⟩, haz, hzb⟩
  · exact_mod_cast haz.trans hzb
  · simp only [F, eval_map, ← aeval_def, aeval_ratCast] at hs
    exact_mod_cast hs

/-- Soundness for `Nonnegative`. -/
theorem Refutation.RefutesNonnegative.sound {r : Refutation} {p : ℚ[X]}
    (h : r.RefutesNonnegative p) : ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p := by
  intro hnn
  cases r with
  | point x =>
    obtain ⟨h0, h1, hneg⟩ := h
    have := hnn x ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    rw [aeval_ratCast] at this
    exact (this.trans_lt (by exact_mod_cast hneg)).false
  | bracket => exact h

/-- Soundness for `Positive`. -/
theorem Refutation.RefutesPositive.sound {r : Refutation} {p : ℚ[X]}
    (h : r.RefutesPositive p) : ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := by
  intro hpos
  cases r with
  | point x =>
    obtain ⟨h0, h1, hle⟩ := h
    have := hpos x ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    rw [aeval_ratCast] at this
    exact (this.trans_le (by exact_mod_cast hle)).false
  | bracket f g a b =>
    obtain ⟨z, hz, hpz⟩ := BracketValid.root h
    obtain ⟨h0, -, h1, -⟩ := h
    have hz0 : (0 : ℝ) ≤ z := (show (0 : ℝ) ≤ a by exact_mod_cast h0).trans hz.1.le
    have hz1 : z ≤ 1 := hz.2.le.trans (by exact_mod_cast h1)
    exact (hpos z ⟨hz0, hz1⟩).ne' hpz

/-- Soundness for `FirstContact`. -/
theorem Refutation.RefutesFirstContact.sound {r : Refutation} {p : ℚ[X]}
    (h : r.RefutesFirstContact p) :
    ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0) := by
  rintro ⟨hpos, hone⟩
  cases r with
  | point x =>
    obtain ⟨h0, -, ⟨hlt, hle⟩ | ⟨rfl, hne⟩⟩ := h
    · have := hpos x ⟨by exact_mod_cast h0, by exact_mod_cast hlt⟩
      rw [aeval_ratCast] at this
      exact (this.trans_le (by exact_mod_cast hle)).false
    · rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, aeval_ratCast] at hone
      exact hne (by exact_mod_cast hone)
  | bracket f g a b =>
    obtain ⟨z, hz, hpz⟩ := BracketValid.root h
    obtain ⟨h0, -, h1, -⟩ := h
    have hz0 : (0 : ℝ) ≤ z := (show (0 : ℝ) ≤ a by exact_mod_cast h0).trans hz.1.le
    have hz1 : z < 1 := hz.2.trans_le (by exact_mod_cast h1)
    exact (hpos z ⟨hz0, hz1⟩).ne' hpz

end Decision

open Decision

/-- D5: `Nonnegative` is refuted by rational points alone. -/
theorem nonnegative_point_iff (p : ℚ[X]) :
    (∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ p.eval x < 0) ↔ ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p := by
  constructor
  · rintro ⟨x, hx⟩
    exact Refutation.RefutesNonnegative.sound (r := .point x) hx
  · intro h
    push Not at h
    obtain ⟨u, ⟨hu0, hu1⟩, hneg⟩ := h
    rcases eq_or_lt_of_le hu0 with rfl | hu0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num, aeval_ratCast] at hneg
      exact_mod_cast hneg
    rcases eq_or_lt_of_le hu1 with rfl | hu1
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, aeval_ratCast] at hneg
      exact_mod_cast hneg
    obtain ⟨x, hx0, hx1, hx⟩ := rat_of_neg ⟨hu0, hu1⟩ hneg
    exact ⟨x, hx0.le, hx1.le, hx⟩

/-- D4, claim `Nonnegative`: false exactly when a valid refutation exists. -/
theorem nonnegative_refutation_iff (p : ℚ[X]) :
    (∃ r : Refutation, r.RefutesNonnegative p) ↔ ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p := by
  constructor
  · rintro ⟨r, hr⟩
    exact hr.sound
  · intro h
    obtain ⟨x, hx⟩ := (nonnegative_point_iff p).mpr h
    exact ⟨.point x, hx⟩

/-- D4, claim `Positive`: false exactly when a valid refutation exists. -/
theorem positive_refutation_iff (p : ℚ[X]) :
    (∃ r : Refutation, r.RefutesPositive p) ↔ ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := by
  constructor
  · rintro ⟨r, hr⟩
    exact hr.sound
  · intro h
    by_cases hp : p = 0
    · exact ⟨.point 0, le_rfl, zero_le_one, by simp [hp]⟩
    push Not at h
    obtain ⟨u, ⟨hu0, hu1⟩, hle⟩ := h
    rcases eq_or_lt_of_le hu0 with rfl | hu0
    · refine ⟨.point 0, le_rfl, zero_le_one, ?_⟩
      rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num, aeval_ratCast] at hle
      exact_mod_cast hle
    rcases eq_or_lt_of_le hu1 with rfl | hu1
    · refine ⟨.point 1, zero_le_one, le_rfl, ?_⟩
      rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, aeval_ratCast] at hle
      exact_mod_cast hle
    rcases lt_or_eq_of_le hle with hneg | hzero
    · obtain ⟨x, hx0, hx1, hx⟩ := rat_of_neg ⟨hu0, hu1⟩ hneg
      exact ⟨.point x, hx0.le, hx1.le, hx.le⟩
    · obtain ⟨f, g, a, b, hv, -⟩ := bracket_of_root hp ⟨hu0, hu1⟩ hzero
      exact ⟨.bracket f g a b, hv⟩

/-- D4, claim `FirstContact`: false exactly when a valid refutation exists. -/
theorem firstContact_refutation_iff (p : ℚ[X]) :
    (∃ r : Refutation, r.RefutesFirstContact p) ↔
      ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0) := by
  constructor
  · rintro ⟨r, hr⟩
    exact hr.sound
  · intro h
    by_cases hp : p = 0
    · exact ⟨.point 0, le_rfl, zero_le_one, Or.inl ⟨zero_lt_one, by simp [hp]⟩⟩
    by_cases hone : aeval (1 : ℝ) p = 0
    swap
    · refine ⟨.point 1, zero_le_one, le_rfl, Or.inr ⟨rfl, fun h1 => hone ?_⟩⟩
      rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, aeval_ratCast, h1, Rat.cast_zero]
    have h : ¬ ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p := fun h' => h ⟨h', hone⟩
    push Not at h
    obtain ⟨u, ⟨hu0, hu1⟩, hle⟩ := h
    rcases eq_or_lt_of_le hu0 with rfl | hu0
    · refine ⟨.point 0, le_rfl, zero_le_one, Or.inl ⟨zero_lt_one, ?_⟩⟩
      rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num, aeval_ratCast] at hle
      exact_mod_cast hle
    rcases lt_or_eq_of_le hle with hneg | hzero
    · obtain ⟨x, hx0, hx1, hx⟩ := rat_of_neg ⟨hu0, hu1⟩ hneg
      exact ⟨.point x, hx0.le, hx1.le, Or.inl ⟨hx1, hx.le⟩⟩
    · obtain ⟨f, g, a, b, hv, -⟩ := bracket_of_root hp ⟨hu0, hu1⟩ hzero
      exact ⟨.bracket f g a b, hv⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Decision.BracketValid.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.BracketValid.root

/-- info: 'Navier.Semantics.UnitSign.Decision.bracket_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.bracket_of_root

/-- info: 'Navier.Semantics.UnitSign.Decision.Refutation.RefutesNonnegative.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Refutation.RefutesNonnegative.sound

/-- info: 'Navier.Semantics.UnitSign.Decision.Refutation.RefutesPositive.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Refutation.RefutesPositive.sound

/-- info: 'Navier.Semantics.UnitSign.Decision.Refutation.RefutesFirstContact.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Refutation.RefutesFirstContact.sound

/-- info: 'Navier.Semantics.UnitSign.nonnegative_point_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.nonnegative_point_iff

/-- info: 'Navier.Semantics.UnitSign.nonnegative_refutation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.nonnegative_refutation_iff

/-- info: 'Navier.Semantics.UnitSign.positive_refutation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_refutation_iff

/-- info: 'Navier.Semantics.UnitSign.firstContact_refutation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.firstContact_refutation_iff
