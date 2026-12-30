import Max.Hypotheses.PolyMax.Degree
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Counting separated positive regions of a polynomial

A small common perturbation preserves an interior maximum in every
region. Its critical equations allow pure power reduction.
-/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {σ ι : Type*} {D : ℕ}

private theorem partial_zero (p : MvPolynomial σ ℝ) (x : σ → ℝ)
    (peak : IsLocalMax (fun y => eval y p) x) (i : σ) : eval x (pderiv i p) = 0 := by
  classical
  let line (t : ℝ) (j : σ) := if j = i then t else x j
  have through : line (x i) = x := by ext j; simp [line]; rintro rfl; rfl
  have cont : Continuous line := by
    refine continuous_pi fun j => ?_
    by_cases eq : j = i <;> simp [line, eq, continuous_const, continuous_id']
  have deriv (q : MvPolynomial σ ℝ) :
      HasDerivAt (fun t => eval (line t) q) (eval x (pderiv i q)) (x i) := by
    induction q using MvPolynomial.induction_on with
    | C a => simpa using hasDerivAt_const (x i) a
    | add u v hu hv => simpa [Pi.add_def] using hu.add hv
    | mul_X u j hu =>
      have d : HasDerivAt (fun t => line t j)
          (eval x (pderiv i (X j))) (x i) := by
        by_cases eq : j = i
        · subst j
          simpa [line] using hasDerivAt_id' (x i)
        · simpa [line, eq, pderiv_X_of_ne eq] using hasDerivAt_const (x i) (x j)
      simpa [pderiv_mul, through, Pi.mul_def, mul_comm, add_comm] using hu.mul d
  have h : IsLocalMax (fun y => eval y p) (line (x i)) := through.symm ▸ peak
  exact (h.comp_continuous cont.continuousAt).hasDerivAt_eq_zero (deriv p)

private theorem partial_degree [Fintype σ] {p : MvPolynomial σ ℝ}
    (hd : 0 < D) (deg : p.totalDegree ≤ D) (i : σ) : (pderiv i p).totalDegree < D := by
  classical
  rw [p.as_sum, map_sum]
  apply Nat.lt_of_le_pred hd
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  by_cases zero : s i = 0
  · simp [zero]
  have le := (le_totalDegree hs).trans deg
  have split : (s - Finsupp.single i 1) + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero zero))
  rw [← split, Finsupp.sum_fintype _ _ (by simp)] at le
  simp [sum_add_distrib, Finsupp.single_apply] at le
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  apply Nat.le_pred_of_lt
  simpa [Finsupp.single_apply] using le

variable [Fintype σ]

private def penalty (σ : Type*) [Fintype σ] (D : ℕ) : MvPolynomial σ ℝ :=
  ∑ i, X i ^ (D+1)

private theorem critical_power (p : MvPolynomial σ ℝ) (x : σ → ℝ) {ε : ℝ}
    (he : 0 < ε)
    (peak : IsLocalMax (fun y => eval y (p - C ε * penalty σ D)) x) (i : σ) :
    x i ^ D = eval x (C (ε * ((D:ℝ)+1))⁻¹ * pderiv i p) := by
  classical
  have h := partial_zero _ _ peak i
  have diff : pderiv i (penalty σ D) = ((D : MvPolynomial σ ℝ) + 1) * X i ^ D := by
    rw [penalty, map_sum, sum_eq_single i]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne hj]
    · simp
  rw [map_sub, pderiv_C_mul, diff] at h
  simp only [map_sub, map_mul, eval_C, map_add, map_natCast, map_one, map_pow, eval_X] at h
  rw [map_mul, eval_C, sub_eq_zero.mp h, ← mul_assoc ε, inv_mul_cancel_left₀ (by positivity)]

omit [Fintype σ] in
private theorem keep_peak (p g : MvPolynomial σ ℝ) (a : ℝ) {K : Set (σ → ℝ)}
    (compact : IsCompact K) (inside : ∀ x ∈ K, a < eval x p → K ∈ 𝓝 x)
    (witness : ∃ x ∈ K, a < eval x p) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ x ∈ K, a < eval x p ∧
      IsLocalMax (fun y => eval y (p - C ε * g)) x := by
  obtain ⟨z, hz, pos⟩ := witness
  obtain ⟨u, _, low⟩ := compact.exists_isMinOn ⟨z, hz⟩ g.continuous_eval.continuousOn
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε * (eval z g - eval u g) < eval z p - a :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using sub_pos.mpr pos)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε he
  obtain ⟨x, hx, peak⟩ := compact.exists_isMaxOn ⟨z, hz⟩
    (p - C ε * g).continuous_eval.continuousOn
  have high : eval z (p - C ε * g) ≤ eval x (p - C ε * g) := peak hz
  have lo : eval u g ≤ eval x g := low hx
  simp only [map_sub, map_mul, eval_C] at high
  have hx' : a < eval x p := by
    linarith [mul_le_mul_of_nonneg_left lo (le_of_lt (show 0 < ε from he))]
  exact ⟨x, hx, hx', peak.isLocalMax (inside x hx hx')⟩

/-- Each compact region may use its own level to separate a peak
from the boundary. The polynomial and perturbation are common. -/
theorem peak_bound_levels [Fintype ι] {K : ι → Set (σ → ℝ)} {p : MvPolynomial σ ℝ}
    (a : ι → ℝ) (hd : 0 < D) (deg : p.totalDegree ≤ D)
    (compact : ∀ i, IsCompact (K i))
    (inside : ∀ i x, x ∈ K i → a i < eval x p → K i ∈ 𝓝 x)
    (witness : ∀ i, ∃ x ∈ K i, a i < eval x p)
    (separate : ∀ i j x, x ∈ K i → x ∈ K j → a i < eval x p → i = j) :
    Fintype.card ι ≤ D ^ Fintype.card σ := by
  have all : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ∃ x ∈ K i, a i < eval x p ∧
      IsLocalMax (fun y => eval y (p - C ε * penalty σ D)) x :=
    eventually_all.mpr fun i => keep_peak p _ (a i) (compact i) (inside i) (witness i)
  obtain ⟨ε, he, peaks⟩ := (eventually_mem_nhdsWithin.and all).exists
  choose x mem pos peak using peaks
  refine power_system_bound (x := x) (fun i j eq =>
    separate i j (x i) (mem i) (eq.symm ▸ mem j) (pos i))
    (f := fun i => C (ε * ((D:ℝ)+1))⁻¹ * pderiv i p) (fun i => ?_)
    (fun j => critical_power p (x j) he (peak j))
  exact (totalDegree_mul ..).trans_lt (by simpa only [totalDegree_C, zero_add] using partial_degree hd deg i)

/-- Regions may share boundary points where the polynomial is nonpositive. -/
theorem peak_bound [Fintype ι] {K : ι → Set (σ → ℝ)} {p : MvPolynomial σ ℝ}
    (hd : 0 < D) (deg : p.totalDegree ≤ D)
    (compact : ∀ i, IsCompact (K i))
    (inside : ∀ i x, x ∈ K i → 0 < eval x p → K i ∈ 𝓝 x)
    (witness : ∀ i, ∃ x ∈ K i, 0 < eval x p)
    (separate : ∀ i j x, x ∈ K i → x ∈ K j → 0 < eval x p → i = j) :
    Fintype.card ι ≤ D ^ Fintype.card σ :=
  peak_bound_levels (fun _ => 0) hd deg compact inside witness separate

end
end Max.Hypotheses.PolyMax
