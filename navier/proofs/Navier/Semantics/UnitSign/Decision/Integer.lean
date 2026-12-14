import Navier.Semantics.UnitSign.Decision.Refutation
import Mathlib.RingTheory.Localization.Integral

/-! Integer form of refutations, for `P : ℤ[X]`: exact integer checks without division. A
fixed-width implementation must detect overflow or bound every intermediate value; a wrapped
product can flip a sign test. A point is a pair `n / d` with `d > 0`; its value is read through
the homogenized sum `∑ P_i n^i d^(deg P - i) = d^(deg P) * P (n / d)`, which has the sign of
`P (n / d)`. A bracket carries a scale `k > 0` and `f g : ℤ[X]` with `k * P = f * g`, ends
`na / da` and `nb / db` compared by cross multiplication, and the sign test on the homogenized
values of `f`. Soundness maps integer data to rational data; existence clears denominators,
squaring the integer clearing factor so that the scale is positive. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

namespace Decision

/-- The homogenized value, `d ^ deg P * P (n / d)` for `d ≠ 0`, computed without division. -/
def homogeneous (P : ℤ[X]) (n d : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * n ^ i * d ^ (P.natDegree - i)

/-- Integer refutation data for a sign claim about `P : ℤ[X]` on `[0, 1]`. -/
inductive IntRefutation where
  /-- The rational point `n / d`. -/
  | point (n d : ℤ)
  /-- `k * P = f * g` and ends `na / da < nb / db` where `f` takes opposite signs. -/
  | bracket (k : ℤ) (f g : ℤ[X]) (na da nb db : ℤ)

/-- Integer bracket checks: positive scale and denominators, `0 ≤ na / da < nb / db ≤ 1` by
cross multiplication, the identity `k * P = f * g`, one sign test. -/
def IntBracketValid (P f g : ℤ[X]) (k na da nb db : ℤ) : Prop :=
  0 < k ∧ 0 < da ∧ 0 < db ∧ 0 ≤ na ∧ na * db < nb * da ∧ nb ≤ db ∧ C k * P = f * g ∧
    homogeneous f na da * homogeneous f nb db < 0

/-- Integer refutation of `Nonnegative`. -/
def IntRefutation.RefutesNonnegative (r : IntRefutation) (P : ℤ[X]) : Prop :=
  match r with
  | .point n d => 0 < d ∧ 0 ≤ n ∧ n ≤ d ∧ homogeneous P n d < 0
  | .bracket .. => False

/-- Integer refutation of `Positive`. -/
def IntRefutation.RefutesPositive (r : IntRefutation) (P : ℤ[X]) : Prop :=
  match r with
  | .point n d => 0 < d ∧ 0 ≤ n ∧ n ≤ d ∧ homogeneous P n d ≤ 0
  | .bracket k f g na da nb db => IntBracketValid P f g k na da nb db

/-- Integer refutation of `FirstContact`. -/
def IntRefutation.RefutesFirstContact (r : IntRefutation) (P : ℤ[X]) : Prop :=
  match r with
  | .point n d =>
      0 < d ∧ 0 ≤ n ∧ n ≤ d ∧
        ((n < d ∧ homogeneous P n d ≤ 0) ∨ (n = d ∧ homogeneous P n d ≠ 0))
  | .bracket k f g na da nb db => IntBracketValid P f g k na da nb db

/-- The rational refutation an integer refutation denotes. -/
def IntRefutation.toRat : IntRefutation → Refutation
  | .point n d => .point ((n : ℚ) / d)
  | .bracket k f g na da nb db =>
      .bracket (f.map (algebraMap ℤ ℚ)) (C (k : ℚ)⁻¹ * g.map (algebraMap ℤ ℚ))
        ((na : ℚ) / da) ((nb : ℚ) / db)

theorem homogeneous_cast (P : ℤ[X]) (n : ℤ) {d : ℤ} (hd : d ≠ 0) :
    (homogeneous P n d : ℚ) =
      (d : ℚ) ^ P.natDegree * (P.map (algebraMap ℤ ℚ)).eval ((n : ℚ) / d) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [eval_eq_sum_range' (n := P.natDegree + 1) (natDegree_map_le.trans_lt (Nat.lt_succ_self _)),
    Finset.mul_sum, homogeneous]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, algebraMap_int_eq, eq_intCast, div_pow, ← pow_mul_pow_sub (d : ℚ) hi']
  field_simp

theorem pos_mul_iff {c v : ℚ} (hc : 0 < c) :
    (c * v < 0 ↔ v < 0) ∧ (c * v ≤ 0 ↔ v ≤ 0) ∧ (c * v ≠ 0 ↔ v ≠ 0) := by
  refine ⟨⟨fun h => ?_, fun h => mul_neg_of_pos_of_neg hc h⟩,
    ⟨fun h => ?_, fun h => mul_nonpos_of_nonneg_of_nonpos hc.le h⟩,
    ⟨fun h hv => h (by rw [hv, mul_zero]), fun h => mul_ne_zero hc.ne' h⟩⟩
  · by_contra hv
    exact h.not_ge (mul_nonneg hc.le (not_lt.mp hv))
  · by_contra hv
    exact h.not_gt (mul_pos hc (not_le.mp hv))

/-- Signs of the homogenized value at `(n, d)`, `d > 0`, are the signs of `P (n / d)`. -/
theorem homogeneous_sign (P : ℤ[X]) (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (homogeneous P n d < 0 ↔ (P.map (algebraMap ℤ ℚ)).eval ((n : ℚ) / d) < 0) ∧
      (homogeneous P n d ≤ 0 ↔ (P.map (algebraMap ℤ ℚ)).eval ((n : ℚ) / d) ≤ 0) ∧
      (homogeneous P n d ≠ 0 ↔ (P.map (algebraMap ℤ ℚ)).eval ((n : ℚ) / d) ≠ 0) := by
  have hc : (0 : ℚ) < (d : ℚ) ^ P.natDegree := pow_pos (by exact_mod_cast hd) _
  obtain ⟨h1, h2, h3⟩ := pos_mul_iff (v := (P.map (algebraMap ℤ ℚ)).eval ((n : ℚ) / d)) hc
  rw [← homogeneous_cast P n hd.ne'] at h1 h2 h3
  exact ⟨by rw [← h1]; norm_cast, by rw [← h2]; norm_cast, by rw [← h3]; norm_cast⟩

theorem bracket_sign (f : ℤ[X]) (na nb : ℤ) {da db : ℤ} (hda : 0 < da) (hdb : 0 < db) :
    homogeneous f na da * homogeneous f nb db < 0 ↔
      (f.map (algebraMap ℤ ℚ)).eval ((na : ℚ) / da) *
        (f.map (algebraMap ℤ ℚ)).eval ((nb : ℚ) / db) < 0 := by
  have hc : (0 : ℚ) < (da : ℚ) ^ f.natDegree * (db : ℚ) ^ f.natDegree :=
    mul_pos (pow_pos (by exact_mod_cast hda) _) (pow_pos (by exact_mod_cast hdb) _)
  rw [← (pos_mul_iff hc).1, ← Int.cast_lt (R := ℚ), Int.cast_mul, Int.cast_zero,
    homogeneous_cast f na hda.ne', homogeneous_cast f nb hdb.ne']
  constructor <;> intro h <;> linarith [h]

/-- Ends of an integer bracket, read as rationals. -/
theorem ends_iff {na da nb db : ℤ} (hda : 0 < da) (hdb : 0 < db) :
    (0 ≤ na ↔ 0 ≤ (na : ℚ) / da) ∧ (na * db < nb * da ↔ (na : ℚ) / da < (nb : ℚ) / db) ∧
      (nb ≤ db ↔ (nb : ℚ) / db ≤ 1) := by
  have hda' : (0 : ℚ) < da := by exact_mod_cast hda
  have hdb' : (0 : ℚ) < db := by exact_mod_cast hdb
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hda', zero_mul]
    exact_mod_cast Iff.rfl
  · rw [div_lt_div_iff₀ hda' hdb']
    exact_mod_cast Iff.rfl
  · rw [div_le_one₀ hdb']
    exact_mod_cast Iff.rfl

theorem point_iff {n d : ℤ} (hd : 0 < d) :
    (n < d ↔ (n : ℚ) / d < 1) ∧ (n = d ↔ (n : ℚ) / d = 1) := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · rw [div_lt_one₀ hd']
    exact_mod_cast Iff.rfl
  · rw [div_eq_one_iff_eq hd'.ne']
    exact_mod_cast Iff.rfl

/-- The identity `k * P = f * g` over `ℤ` gives `P = f * (g / k)` over `ℚ`. -/
theorem factor_toRat {P f g : ℤ[X]} {k : ℤ} (hk : 0 < k) (h : C k * P = f * g) :
    P.map (algebraMap ℤ ℚ) =
      f.map (algebraMap ℤ ℚ) * (C (k : ℚ)⁻¹ * g.map (algebraMap ℤ ℚ)) := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm := congrArg (Polynomial.map (algebraMap ℤ ℚ)) h
  have hkC : C (algebraMap ℤ ℚ k) = C (k : ℚ) := by simp
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hkC] at hm
  calc P.map (algebraMap ℤ ℚ)
      = C (k : ℚ)⁻¹ * (C (k : ℚ) * P.map (algebraMap ℤ ℚ)) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hk', C_1, one_mul]
    _ = _ := by rw [hm]; ring

theorem bracket_toRat {P f g : ℤ[X]} {k na da nb db : ℤ}
    (h : IntBracketValid P f g k na da nb db) :
    BracketValid (P.map (algebraMap ℤ ℚ)) (f.map (algebraMap ℤ ℚ))
      (C (k : ℚ)⁻¹ * g.map (algebraMap ℤ ℚ)) ((na : ℚ) / da) ((nb : ℚ) / db) := by
  obtain ⟨hk, hda, hdb, hna, hab, hnb, hfac, hs⟩ := h
  obtain ⟨e1, e2, e3⟩ := ends_iff (na := na) (nb := nb) hda hdb
  exact ⟨e1.mp hna, e2.mp hab, e3.mp hnb, factor_toRat hk hfac,
    (bracket_sign f na nb hda hdb).mp hs⟩

/-- Soundness of the integer form for `Nonnegative`, through the denoted rational data. -/
theorem IntRefutation.RefutesNonnegative.toRat {r : IntRefutation} {P : ℤ[X]}
    (h : r.RefutesNonnegative P) : r.toRat.RefutesNonnegative (P.map (algebraMap ℤ ℚ)) := by
  cases r with
  | point n d =>
    obtain ⟨hd, hn, hnd, hv⟩ := h
    obtain ⟨e1, -, e3⟩ := ends_iff (na := n) (nb := n) hd hd
    exact ⟨e1.mp hn, e3.mp hnd, (homogeneous_sign P n hd).1.mp hv⟩
  | bracket => exact h

theorem IntRefutation.RefutesPositive.toRat {r : IntRefutation} {P : ℤ[X]}
    (h : r.RefutesPositive P) : r.toRat.RefutesPositive (P.map (algebraMap ℤ ℚ)) := by
  cases r with
  | point n d =>
    obtain ⟨hd, hn, hnd, hv⟩ := h
    obtain ⟨e1, -, e3⟩ := ends_iff (na := n) (nb := n) hd hd
    exact ⟨e1.mp hn, e3.mp hnd, (homogeneous_sign P n hd).2.1.mp hv⟩
  | bracket => exact bracket_toRat h

theorem IntRefutation.RefutesFirstContact.toRat {r : IntRefutation} {P : ℤ[X]}
    (h : r.RefutesFirstContact P) : r.toRat.RefutesFirstContact (P.map (algebraMap ℤ ℚ)) := by
  cases r with
  | point n d =>
    obtain ⟨hd, hn, hnd, hv⟩ := h
    obtain ⟨e1, -, e3⟩ := ends_iff (na := n) (nb := n) hd hd
    obtain ⟨p1, p2⟩ := point_iff (n := n) hd
    obtain ⟨s1, s2, s3⟩ := homogeneous_sign P n hd
    refine ⟨e1.mp hn, e3.mp hnd, ?_⟩
    rcases hv with ⟨hlt, hle⟩ | ⟨heq, hne⟩
    · exact Or.inl ⟨p1.mp hlt, s2.mp hle⟩
    · exact Or.inr ⟨p2.mp heq, s3.mp hne⟩
  | bracket => exact bracket_toRat h

/-- Clearing denominators with a positive integer factor. -/
theorem exists_int_multiple (f : ℚ[X]) :
    ∃ (m : ℤ) (F : ℤ[X]), 0 < m ∧ F.map (algebraMap ℤ ℚ) = C (m : ℚ) * f := by
  obtain ⟨b, hb, hF⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨b * b, C b * IsLocalization.integerNormalization (nonZeroDivisors ℤ) f,
    mul_self_pos.mpr hb0, ?_⟩
  rw [Polynomial.map_mul, hF, map_C]
  ext i
  simp only [coeff_C_mul, coeff_smul, algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
  push_cast
  ring

/-- A rational point `x` as the pair `(num x, den x)`. -/
theorem num_den (x : ℚ) : (x.num : ℚ) / ((x.den : ℤ) : ℚ) = x := by
  rw [Int.cast_natCast]
  exact Rat.num_div_den x

/-- An integer bracket for every rational one. -/
theorem int_bracket {P : ℤ[X]} {f g : ℚ[X]} {a b : ℚ}
    (h : BracketValid (P.map (algebraMap ℤ ℚ)) f g a b) :
    ∃ (k : ℤ) (F G : ℤ[X]), IntBracketValid P F G k a.num a.den b.num b.den := by
  obtain ⟨ha0, hab, hb1, hfac, hs⟩ := h
  obtain ⟨mf, F, hmf, hF⟩ := exists_int_multiple f
  obtain ⟨mg, G, hmg, hG⟩ := exists_int_multiple g
  have hda : (0 : ℤ) < a.den := by exact_mod_cast a.den_pos
  have hdb : (0 : ℤ) < b.den := by exact_mod_cast b.den_pos
  obtain ⟨e1, e2, e3⟩ := ends_iff (na := a.num) (nb := b.num) hda hdb
  simp only [num_den] at e1 e2 e3
  refine ⟨mf * mg, F, G, mul_pos hmf hmg, hda, hdb, e1.mpr ha0, e2.mpr hab, e3.mpr hb1, ?_, ?_⟩
  · apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [Polynomial.map_mul, Polynomial.map_mul, hF, hG, map_C, hfac,
      show algebraMap ℤ ℚ (mf * mg) = ((mf * mg : ℤ) : ℚ) by simp, Int.cast_mul, C_mul]
    ring
  · rw [bracket_sign F a.num b.num hda hdb, num_den, num_den, hF]
    simp only [eval_mul, eval_C]
    have e : (mf : ℚ) * f.eval a * ((mf : ℚ) * f.eval b) =
        ((mf : ℚ) * mf) * (f.eval a * f.eval b) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr (by exact_mod_cast hmf.ne')) hs

theorem int_point_bounds (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (0 : ℤ) < x.den ∧ 0 ≤ x.num ∧ x.num ≤ x.den := by
  have hd : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  obtain ⟨e1, -, e3⟩ := ends_iff (na := x.num) (nb := x.num) hd hd
  rw [num_den] at e1 e3
  exact ⟨hd, e1.mpr h0, e3.mpr h1⟩

theorem aeval_int_map (P : ℤ[X]) (u : ℝ) : aeval u (P.map (algebraMap ℤ ℚ)) = aeval u P :=
  aeval_map_algebraMap ℚ u P

end Decision

open Decision

/-- Integer form, claim `Nonnegative`: false exactly when an integer refutation exists. -/
theorem nonnegative_int_refutation_iff (P : ℤ[X]) :
    (∃ r : IntRefutation, r.RefutesNonnegative P) ↔
      ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u P := by
  simp_rw [← aeval_int_map P, ← nonnegative_refutation_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.toRat, hr.toRat⟩
  · rintro ⟨r, hr⟩
    cases r with
    | point x =>
      obtain ⟨h0, h1, hv⟩ := hr
      obtain ⟨hd, hn, hnd⟩ := int_point_bounds x h0 h1
      refine ⟨.point x.num x.den, hd, hn, hnd, ?_⟩
      rw [(homogeneous_sign P x.num hd).1, num_den]
      exact hv
    | bracket => exact hr.elim

/-- Integer form, claim `Positive`: false exactly when an integer refutation exists. -/
theorem positive_int_refutation_iff (P : ℤ[X]) :
    (∃ r : IntRefutation, r.RefutesPositive P) ↔
      ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u P := by
  simp_rw [← aeval_int_map P, ← positive_refutation_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.toRat, hr.toRat⟩
  · rintro ⟨r, hr⟩
    cases r with
    | point x =>
      obtain ⟨h0, h1, hv⟩ := hr
      obtain ⟨hd, hn, hnd⟩ := int_point_bounds x h0 h1
      refine ⟨.point x.num x.den, hd, hn, hnd, ?_⟩
      rw [(homogeneous_sign P x.num hd).2.1, num_den]
      exact hv
    | bracket f g a b =>
      obtain ⟨k, F, G, hv⟩ := int_bracket hr
      exact ⟨.bracket k F G a.num a.den b.num b.den, hv⟩

/-- Integer form, claim `FirstContact`: false exactly when an integer refutation exists. -/
theorem firstContact_int_refutation_iff (P : ℤ[X]) :
    (∃ r : IntRefutation, r.RefutesFirstContact P) ↔
      ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u P) ∧ aeval (1 : ℝ) P = 0) := by
  simp_rw [← aeval_int_map P, ← firstContact_refutation_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.toRat, hr.toRat⟩
  · rintro ⟨r, hr⟩
    cases r with
    | point x =>
      obtain ⟨h0, h1, hv⟩ := hr
      obtain ⟨hd, hn, hnd⟩ := int_point_bounds x h0 h1
      obtain ⟨p1, p2⟩ := point_iff (n := x.num) hd
      obtain ⟨-, s2, s3⟩ := homogeneous_sign P x.num hd
      rw [num_den] at p1 p2 s2 s3
      refine ⟨.point x.num x.den, hd, hn, hnd, ?_⟩
      rcases hv with ⟨hlt, hle⟩ | ⟨heq, hne⟩
      · exact Or.inl ⟨p1.mpr hlt, s2.mpr hle⟩
      · exact Or.inr ⟨p2.mpr heq, s3.mpr hne⟩
    | bracket f g a b =>
      obtain ⟨k, F, G, hv⟩ := int_bracket hr
      exact ⟨.bracket k F G a.num a.den b.num b.den, hv⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Decision.IntRefutation.RefutesNonnegative.toRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.IntRefutation.RefutesNonnegative.toRat

/-- info: 'Navier.Semantics.UnitSign.Decision.IntRefutation.RefutesPositive.toRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.IntRefutation.RefutesPositive.toRat

/-- info: 'Navier.Semantics.UnitSign.Decision.IntRefutation.RefutesFirstContact.toRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.IntRefutation.RefutesFirstContact.toRat

/-- info: 'Navier.Semantics.UnitSign.Decision.int_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.int_bracket

/-- info: 'Navier.Semantics.UnitSign.nonnegative_int_refutation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.nonnegative_int_refutation_iff

/-- info: 'Navier.Semantics.UnitSign.positive_int_refutation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_int_refutation_iff

/-- info: 'Navier.Semantics.UnitSign.firstContact_int_refutation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.firstContact_int_refutation_iff
