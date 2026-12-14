import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! # Ordered spectral covers of Whitney return powers

A return with a fixed projector and three ordered moving eigenvalues has a
four-vertex convex cover of its powers from any fixed depth onward. A finite
prefix extends this cover to every depth. The vertices and weights are indexed
so that different return factors can use independent depths.
-/

namespace Max.WhitneyReturnSpectralTail

open Filter Set
open scoped BigOperators Topology

set_option autoImplicit false
noncomputable section

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- One excursion with fixed projector `Q` and moving projectors `E_a`, `E_b`, `E_c`. -/
def excursion (Q E_a E_b E_c : A) (a b c : ℝ) : A :=
  Q + a • E_a + b • E_b + c • E_c

/-- Tail vertices in order from the fixed projector to the power at the anchor depth. -/
def vertices (Q E_a E_b E_c : A) (a b c : ℝ) (N : ℕ) : Fin 4 → A :=
  ![Q, Q + c ^ N • E_c, Q + c ^ N • E_c + b ^ N • E_b,
    excursion Q E_a E_b E_c a b c ^ N]

/-- Convex weights for the power `s` steps after the anchor. -/
def weights (a b c : ℝ) (s : ℕ) : Fin 4 → ℝ :=
  ![1 - c ^ s, c ^ s - b ^ s, b ^ s - a ^ s, a ^ s]

/-- The initial powers of depths `0 ≤ n < N` followed by the four tail vertices. -/
def refinedVertices (Q E_a E_b E_c : A) (a b c : ℝ) (N : ℕ) : Fin (N + 4) → A :=
  Fin.addCases (fun n : Fin N => excursion Q E_a E_b E_c a b c ^ (n : ℕ))
    (vertices Q E_a E_b E_c a b c N)

private theorem mul_projector_sums {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → A}
    (he : OrthogonalIdempotents e) (x y : ι → ℝ) :
    (∑ i, x i • e i) * (∑ i, y i • e i) = ∑ i, (x i * y i) • e i := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    ← mul_smul, he.mul_eq, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem pow_projector_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → A}
    (he : OrthogonalIdempotents e) (x : ι → ℝ) (n : ℕ)
    (hn : n ≠ 0 ∨ (∑ i, e i) = 1) :
    (∑ i, x i • e i) ^ n = ∑ i, x i ^ n • e i := by
  induction n with
  | zero => simpa using (hn.resolve_left (fun h => h rfl)).symm
  | succ n ih =>
      by_cases hn' : n = 0
      · simp [hn']
      rw [pow_succ, ih (Or.inl hn'), mul_projector_sums he]
      simp only [pow_succ]

variable {Q E_a E_b E_c : A} {a b c : ℝ}

/-- Positive powers raise each eigenvalue separately. At zero the projectors must sum to one. -/
theorem pow_eq_spectral (he : OrthogonalIdempotents ![Q, E_a, E_b, E_c]) (n : ℕ)
    (hn : n ≠ 0 ∨ Q + E_a + E_b + E_c = 1) :
    excursion Q E_a E_b E_c a b c ^ n = Q + a ^ n • E_a + b ^ n • E_b + c ^ n • E_c := by
  have hsum : n ≠ 0 ∨ (∑ i, ![Q, E_a, E_b, E_c] i) = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hn
  simpa [Fin.sum_univ_four, excursion, add_assoc] using
    pow_projector_sum he ![1, a, b, c] n hsum

theorem weights_nonneg (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1)
    (s : ℕ) (i : Fin 4) : 0 ≤ weights a b c s i := by
  have hb := ha.trans hab
  have hc₀ := hb.trans hbc
  fin_cases i
  · exact sub_nonneg.mpr (pow_le_one₀ hc₀.le hc.le)
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hb.le hbc.le s)
  · exact sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab.le s)
  · exact (pow_pos ha s).le

theorem weights_sum (a b c : ℝ) (s : ℕ) : ∑ i, weights a b c s i = 1 := by
  simp [Fin.sum_univ_four, weights]

/-- All four coefficients are strictly positive beyond the anchor. -/
theorem weights_pos (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1)
    {s : ℕ} (hs : 0 < s) (i : Fin 4) : 0 < weights a b c s i := by
  have hb := ha.trans hab
  have hc₀ := hb.trans hbc
  fin_cases i
  · exact sub_pos.mpr (pow_lt_one₀ hc₀.le hc hs.ne')
  · exact sub_pos.mpr (pow_lt_pow_left₀ hbc hb.le hs.ne')
  · exact sub_pos.mpr (pow_lt_pow_left₀ hab ha.le hs.ne')
  · exact pow_pos ha s

/-- Every finite tail power gives the anchor vertex positive weight. -/
theorem weights_last_pos (ha : 0 < a) (s : ℕ) : 0 < weights a b c s 3 :=
  pow_pos ha s

/-- At the anchor the entire weight lies on the last vertex. -/
theorem weights_zero (a b c : ℝ) : weights a b c 0 = ![0, 0, 0, 1] := by
  simp [weights]

/-- The spectral tail identity holds without eigenvalue inequalities. -/
theorem pow_add_eq_sum (he : OrthogonalIdempotents ![Q, E_a, E_b, E_c]) (N s : ℕ)
    (hN : N ≠ 0 ∨ Q + E_a + E_b + E_c = 1) :
    excursion Q E_a E_b E_c a b c ^ (N + s) =
      ∑ i, weights a b c s i • vertices Q E_a E_b E_c a b c N i := by
  have hNs : N + s ≠ 0 ∨ Q + E_a + E_b + E_c = 1 :=
    hN.imp (fun h => Nat.ne_of_gt ((Nat.pos_of_ne_zero h).trans_le (Nat.le_add_right N s))) id
  rw [pow_eq_spectral he (N + s) hNs]
  simp [Fin.sum_univ_four, weights, vertices, pow_eq_spectral he N hN, pow_add]
  module

/-- Each power at or beyond the anchor belongs to the four-vertex hull. -/
theorem pow_add_mem_tailHull (he : OrthogonalIdempotents ![Q, E_a, E_b, E_c])
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1) (N s : ℕ)
    (hN : N ≠ 0 ∨ Q + E_a + E_b + E_c = 1) :
    excursion Q E_a E_b E_c a b c ^ (N + s) ∈
      convexHull ℝ (range (vertices Q E_a E_b E_c a b c N)) :=
  mem_convexHull_of_exists_fintype (weights a b c s) (vertices Q E_a E_b E_c a b c N)
    (weights_nonneg ha hab hbc hc s) (weights_sum a b c s) (fun i => mem_range_self i)
    (pow_add_eq_sum he N s hN).symm

/-- The initial powers and the four tail vertices cover every depth. -/
theorem pow_mem_refinedHull (he : OrthogonalIdempotents ![Q, E_a, E_b, E_c])
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1) (N n : ℕ)
    (hN : N ≠ 0 ∨ Q + E_a + E_b + E_c = 1) :
    excursion Q E_a E_b E_c a b c ^ n ∈
      convexHull ℝ (range (refinedVertices Q E_a E_b E_c a b c N)) := by
  by_cases hn : n < N
  · apply subset_convexHull ℝ _
    exact ⟨Fin.castAdd 4 ⟨n, hn⟩, by rw [refinedVertices, Fin.addCases_left]⟩
  · have includeTail : range (vertices Q E_a E_b E_c a b c N) ⊆
        range (refinedVertices Q E_a E_b E_c a b c N) := by
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.natAdd N i, by rw [refinedVertices, Fin.addCases_right]⟩
    rw [← Nat.add_sub_of_le (Nat.le_of_not_gt hn)]
    exact convexHull_mono includeTail (pow_add_mem_tailHull he ha hab hbc hc N (n - N) hN)

/-- The return powers converge to the fixed projector in a topological real algebra. -/
theorem tendsto_pow [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul ℝ A]
    (he : OrthogonalIdempotents ![Q, E_a, E_b, E_c])
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    Tendsto (fun n : ℕ => excursion Q E_a E_b E_c a b c ^ n) atTop (𝓝 Q) := by
  have ha₀ := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le (hab.trans (hbc.trans hc))
  have hb₀ := tendsto_pow_atTop_nhds_zero_of_lt_one (ha.trans hab).le (hbc.trans hc)
  have hc₀ := tendsto_pow_atTop_nhds_zero_of_lt_one (ha.trans (hab.trans hbc)).le hc
  have moving := ((tendsto_const_nhds (x := Q)).add (ha₀.smul_const E_a)).add (hb₀.smul_const E_b)
    |>.add (hc₀.smul_const E_c)
  simp only [zero_smul, add_zero] at moving
  refine moving.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (pow_eq_spectral he n (Or.inl (Nat.ne_of_gt hn))).symm

end

end Max.WhitneyReturnSpectralTail
