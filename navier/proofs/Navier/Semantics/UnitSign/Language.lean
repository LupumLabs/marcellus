import Navier.Semantics.UnitSign.Completeness
import Navier.Semantics.UnitSign.Factorization

/-! T6, language completeness, and the resulting characterizations: each of the three claims
holds for `p : ℚ[X]` exactly when some valid certificate of the matching shape exists. Every
constructed certificate uses scale `1`, the native formal degree `deg h` and a uniform dyadic
tiling. These are characterizations by certificate existence, not a decision procedure: a
search that finds no certificate never refutes a claim by itself. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

/-- The certificate built from a factorization and a uniform depth. -/
def Certificate.ofFactor (α β : ℕ) (s h : ℚ[X]) (D : ℕ) : Certificate where
  scale := 1
  alpha := α
  beta := β
  square := s
  cofactor := h
  degree := h.natDegree
  leaves := uniform D

theorem Certificate.ofFactor_valid {p : ℚ[X]} {α β : ℕ} {s h : ℚ[X]}
    (hfac : p = X ^ α * (1 - X) ^ β * s ^ 2 * h)
    (hh : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u h) :
    ∃ D, (Certificate.ofFactor α β s h D).Valid p := by
  obtain ⟨D, hD⟩ := uniform_complete (h.map (algebraMap ℚ ℝ))
    (fun u hu => by rw [← aeval_eq_eval_map]; exact hh u hu)
  refine ⟨D, ⟨one_pos, by simp [Certificate.ofFactor, hfac], le_rfl, uniform_tiling D, ?_⟩⟩
  exact hD _ (by rw [natDegree_map]; rfl)

/-- T6, claim `Nonnegative`: a nonzero rational polynomial nonnegative on `[0, 1]` has a
certificate at the native degree. -/
theorem complete_nonneg (p : ℚ[X]) (hp : p ≠ 0)
    (hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p) :
    ∃ c : Certificate, c.Valid p ∧ c.degree = c.cofactor.natDegree := by
  obtain ⟨α, β, s, h, hfac, hh⟩ := factorization_complete p hp hnn
  obtain ⟨D, hD⟩ := Certificate.ofFactor_valid hfac hh
  exact ⟨_, hD, rfl⟩

/-- T6, claim `Positive`: no factorization is needed. -/
theorem complete_pos (p : ℚ[X]) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ c : Certificate, c.Valid p ∧ c.PositiveShape ∧ c.degree = c.cofactor.natDegree := by
  obtain ⟨D, hD⟩ := Certificate.ofFactor_valid (α := 0) (β := 0) (s := 1) (p := p)
    (by ring) hpos
  exact ⟨_, hD, ⟨rfl, rfl, natDegree_one, one_ne_zero⟩, rfl⟩

theorem isRoot_one_of_aeval {p : ℚ[X]} (h : aeval (1 : ℝ) p = 0) : p.IsRoot 1 := by
  have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (1 : ℚ) p
  rw [map_one, h] at this
  exact (map_eq_zero_iff _ (algebraMap ℚ ℝ).injective).mp this.symm

/-- T6, claim `FirstContact`: split off the full power of `1 - X`; the square is `1`. -/
theorem complete_firstContact (p : ℚ[X]) (hpos : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p)
    (hone : aeval (1 : ℝ) p = 0) :
    ∃ c : Certificate, c.Valid p ∧ c.FirstContactShape ∧ c.degree = c.cofactor.natDegree := by
  have hp : p ≠ 0 := by
    rintro rfl
    simpa using hpos 0 ⟨le_rfl, zero_lt_one⟩
  obtain ⟨q, hfac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 1
  set m := p.rootMultiplicity 1
  have hm : 1 ≤ m := (rootMultiplicity_pos hp).mpr (isRoot_one_of_aeval hone)
  set h := C ((-1 : ℚ) ^ m) * q
  have hfac' : p = X ^ 0 * (1 - X) ^ m * 1 ^ 2 * h := by
    rw [hfac]
    simp only [h, map_pow, map_neg, map_one]
    rw [show (X - 1 : ℚ[X]) = (-1) * (1 - X) by ring, mul_pow]
    ring
  have hval (u : ℝ) : aeval u p = (1 - u) ^ m * aeval u h := by
    rw [hfac']
    simp
  have hh1 : aeval (1 : ℝ) h ≠ 0 := by
    have hq : ¬ q.IsRoot 1 := fun hr => hndvd (by simpa using dvd_iff_isRoot.mpr hr)
    simp only [h, map_mul, map_pow, map_neg, map_one]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    rw [show (1 : ℝ) = algebraMap ℚ ℝ 1 from (map_one _).symm,
      aeval_algebraMap_apply_eq_algebraMap_eval]
    exact (map_ne_zero_iff _ (algebraMap ℚ ℝ).injective).mpr hq
  have hlt (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) : 0 < aeval u h := by
    have := hpos u hu
    rw [hval] at this
    exact pos_of_mul_pos_right this (pow_pos (sub_pos.mpr hu.2) m).le
  have hh : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u h := by
    have hnn := nonneg_of_finite_exceptions (g := h) (Set.finite_singleton 1)
      (fun u hu hu1 => (hlt u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩).le)
    intro u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact lt_of_le_of_ne (hnn 1 hu) hh1.symm
    · exact hlt u ⟨hu.1, hu1⟩
  obtain ⟨D, hD⟩ := Certificate.ofFactor_valid hfac' hh
  exact ⟨_, hD, ⟨rfl, hm, natDegree_one, one_ne_zero⟩, rfl⟩

/-- Claim `Nonnegative` characterized: soundness (T3) and completeness (T6). -/
theorem nonnegative_iff (p : ℚ[X]) :
    (∃ c : Certificate, c.Valid p) ↔ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p := by
  constructor
  · rintro ⟨c, hc⟩
    exact hc.nonneg
  · intro hnn
    by_cases hp : p = 0
    · -- the zero polynomial: the square `0` absorbs everything
      obtain ⟨D, hD⟩ := Certificate.ofFactor_valid (p := p) (α := 0) (β := 0) (s := 0)
        (h := 1) (by simp [hp]) (fun u _ => by simp)
      exact ⟨_, hD⟩
    · obtain ⟨c, hc, -⟩ := complete_nonneg p hp hnn
      exact ⟨c, hc⟩

/-- Claim `Positive` characterized: soundness and completeness. -/
theorem positive_iff (p : ℚ[X]) :
    (∃ c : Certificate, c.Valid p ∧ c.PositiveShape) ↔
      ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := by
  constructor
  · rintro ⟨c, hc, hs⟩
    exact hc.pos hs
  · intro hpos
    obtain ⟨c, hc, hs, -⟩ := complete_pos p hpos
    exact ⟨c, hc, hs⟩

/-- Claim `FirstContact` characterized: soundness and completeness. -/
theorem firstContact_iff (p : ℚ[X]) :
    (∃ c : Certificate, c.Valid p ∧ c.FirstContactShape) ↔
      (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0 := by
  constructor
  · rintro ⟨c, hc, hs⟩
    exact hc.firstContact hs
  · rintro ⟨hpos, hone⟩
    obtain ⟨c, hc, hs, -⟩ := complete_firstContact p hpos hone
    exact ⟨c, hc, hs⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.complete_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.complete_nonneg

/-- info: 'Navier.Semantics.UnitSign.complete_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.complete_pos

/-- info: 'Navier.Semantics.UnitSign.complete_firstContact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.complete_firstContact

/-- info: 'Navier.Semantics.UnitSign.nonnegative_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.nonnegative_iff

/-- info: 'Navier.Semantics.UnitSign.positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_iff

/-- info: 'Navier.Semantics.UnitSign.firstContact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.firstContact_iff
