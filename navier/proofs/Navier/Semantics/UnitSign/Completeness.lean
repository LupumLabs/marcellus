import Navier.Semantics.UnitSign.Coefficients
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-! T4, leaf completeness: a polynomial positive on `[0, 1]` passes the leaf test on every leaf
of a uniform dyadic tiling of sufficient depth, at every admissible formal degree.

On `[a, a + w] ⊆ [0, 1]` with `w ≤ 1` each Bernstein coefficient lies within `w * M` of the
left value `p a`, where `M = ∑ |p_j| 2^j`. So a floor `δ ≤ p` on `[0, 1]` and
`M < 2^D * δ` make every leaf of `uniform D` pass. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

theorem choose_sum_fin {N j : ℕ} (hj : j ≤ N) :
    ∑ i : Fin (N + 1), (j.choose i : ℝ) = 2 ^ j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (j.choose i : ℝ)) (N + 1)]
  have h : ∑ i ∈ range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [← h]
  symm
  apply Finset.sum_subset (range_mono (by omega))
  intro i _ hi
  simp only [mem_range, not_lt] at hi
  simp [Nat.choose_eq_zero_of_lt (by omega : j < i)]

theorem mass_fin {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) :
    ∑ j : Fin (N + 1), |p.coeff j| * 2 ^ j.val =
      ∑ j ∈ range (p.natDegree + 1), |p.coeff j| * 2 ^ j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => |p.coeff j| * 2 ^ j) (N + 1)]
  symm
  apply Finset.sum_subset (range_mono (by omega))
  intro j _ hj
  simp only [mem_range, not_lt] at hj
  simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]

theorem restrictAxis_zero {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (a w : ℝ) :
    restrictAxis (powers N p) a w 0 = p.eval a := by
  rw [eval_powers hN]
  simp [restrictAxis]

theorem restrictAxis_succ_bound (N : ℕ) (p : ℝ[X]) {a w : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (i : Fin N) :
    |restrictAxis (powers N p) a w i.succ| ≤
      w * ∑ j : Fin (N + 1), |p.coeff j| * (j.val.choose (i.val + 1) : ℝ) := by
  unfold restrictAxis
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  simp only [powers, Fin.val_succ]
  have hapow : a ^ (j.val - (i.val + 1)) ≤ 1 := pow_le_one₀ ha.1 ha.2
  have hapow0 : 0 ≤ a ^ (j.val - (i.val + 1)) := pow_nonneg ha.1 _
  have hwpow : w ^ (i.val + 1) ≤ w := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hw0 (pow_le_one₀ hw0 hw1)
  have hwpow0 : 0 ≤ w ^ (i.val + 1) := pow_nonneg hw0 _
  have hc : (0 : ℝ) ≤ j.val.choose (i.val + 1) := Nat.cast_nonneg _
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hapow0, abs_of_nonneg hwpow0]
  have h1 : |p.coeff j| * (j.val.choose (i.val + 1) : ℝ) * a ^ (j.val - (i.val + 1)) *
      w ^ (i.val + 1) ≤ |p.coeff j| * (j.val.choose (i.val + 1) : ℝ) * 1 * w := by
    gcongr
  linarith

/-- Drift bound: every coefficient on `[a, a + w] ⊆ [0, 1]` lies within `w * M` of `p a`. -/
theorem restricted_drift {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {a w : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (k : Fin (N + 1)) :
    |restricted N p a w k - p.eval a| ≤
      w * ∑ j ∈ range (p.natDegree + 1), |p.coeff j| * 2 ^ j := by
  unfold restricted controls
  rw [Fin.sum_univ_succ, restrictAxis_zero hN]
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, div_one, mul_one,
    add_sub_cancel_left]
  have hratio (i : Fin N) :
      0 ≤ ((k.val.choose (i.succ : Fin (N + 1)).val : ℝ) /
        N.choose (i.succ : Fin (N + 1)).val) ∧
      ((k.val.choose (i.succ : Fin (N + 1)).val : ℝ) /
        N.choose (i.succ : Fin (N + 1)).val) ≤ 1 := by
    have hpos : (0 : ℝ) < N.choose (i.succ : Fin (N + 1)).val := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (i.succ : Fin (N + 1)).isLt)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
    exact_mod_cast Nat.choose_le_choose _ (Nat.le_of_lt_succ k.isLt)
  calc
    _ ≤ ∑ i : Fin N, |restrictAxis (powers N p) a w i.succ| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hratio i).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hratio i).2
    _ ≤ ∑ i : Fin N, w * ∑ j : Fin (N + 1), |p.coeff j| * (j.val.choose (i.val + 1) : ℝ) :=
      sum_le_sum fun i _ => restrictAxis_succ_bound N p ha hw0 hw1 i
    _ = w * ∑ j : Fin (N + 1), |p.coeff j| * ∑ i : Fin N, (j.val.choose (i.val + 1) : ℝ) := by
      rw [← mul_sum, sum_comm]
      simp_rw [mul_sum]
    _ ≤ w * ∑ j : Fin (N + 1), |p.coeff j| * 2 ^ j.val := by
      gcongr with j _
      rw [← choose_sum_fin (Nat.le_of_lt_succ j.isLt), Fin.sum_univ_succ]
      simp
    _ = _ := by rw [mass_fin hN]

/-- T4, quantitative interval form. -/
theorem passes_of_floor {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {δ : ℝ}
    (hfloor : ∀ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ p.eval u) {a w : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hsmall : w * ∑ j ∈ range (p.natDegree + 1), |p.coeff j| * 2 ^ j < δ) :
    Passes N p a w := by
  have hk (k : Fin (N + 1)) : 0 < restricted N p a w k := by
    have hd := abs_le.mp (restricted_drift hN ha hw0 hw1 k)
    linarith [hfloor a ha]
  exact ⟨fun k => (hk k).le, hk 0, hk (Fin.last N)⟩

/-- T4, quantitative leaf form: depth `d` suffices once `M < 2^d * δ`. -/
theorem leafPositive_of_floor {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {δ : ℝ}
    (hfloor : ∀ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ p.eval u) {l : Leaf}
    (hl : l.index < 2 ^ l.depth)
    (hsmall : ∑ j ∈ range (p.natDegree + 1), |p.coeff j| * 2 ^ j < 2 ^ l.depth * δ) :
    LeafPositive N p l := by
  have hp : (0 : ℝ) < 2 ^ l.depth := by positivity
  have hlow : l.low ∈ Set.Icc (0 : ℝ) 1 := by
    have hi : (l.index : ℝ) < 2 ^ l.depth := by exact_mod_cast hl
    exact ⟨by unfold Leaf.low; positivity, by unfold Leaf.low; rw [div_le_one hp]; linarith⟩
  refine passes_of_floor hN hfloor hlow (Leaf.width_pos l).le ?_ ?_
  · unfold Leaf.width
    rw [div_le_one hp]
    exact one_le_pow₀ (by norm_num)
  · unfold Leaf.width
    rw [one_div, inv_mul_lt_iff₀ hp]
    linarith

/-- T4, quantitative uniform form. -/
theorem uniform_of_floor {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {δ : ℝ}
    (hfloor : ∀ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ p.eval u) {D : ℕ}
    (hsmall : ∑ j ∈ range (p.natDegree + 1), |p.coeff j| * 2 ^ j < 2 ^ D * δ) :
    ∀ l ∈ uniform D, LeafPositive N p l := by
  intro l hl
  obtain ⟨hd, hi⟩ := mem_uniform.mp hl
  subst hd
  exact leafPositive_of_floor hN hfloor hi hsmall

/-- T4, leaf completeness: positivity on `[0, 1]` gives one uniform depth at which every leaf
passes, at every admissible formal degree. -/
theorem uniform_complete (p : ℝ[X]) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    ∃ D : ℕ, ∀ N, p.natDegree ≤ N → ∀ l ∈ uniform D, LeafPositive N p l := by
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one' ℝ)) p.continuous.continuousOn
  set δ := p.eval u₀
  have hδ : 0 < δ := hpos u₀ hu₀
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt
    ((∑ j ∈ range (p.natDegree + 1), |p.coeff j| * 2 ^ j) / δ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨D, fun N hN => uniform_of_floor hN (δ := δ) (fun u hu => hmin hu) ?_⟩
  rwa [div_lt_iff₀ hδ] at hD

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.restricted_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.restricted_drift

/-- info: 'Navier.Semantics.UnitSign.passes_of_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_of_floor

/-- info: 'Navier.Semantics.UnitSign.leafPositive_of_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leafPositive_of_floor

/-- info: 'Navier.Semantics.UnitSign.uniform_of_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.uniform_of_floor

/-- info: 'Navier.Semantics.UnitSign.uniform_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.uniform_complete
