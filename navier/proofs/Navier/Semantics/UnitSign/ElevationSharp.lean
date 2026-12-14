import Navier.Semantics.UnitSign.ElevationBound
import Navier.Semantics.UnitSign.ElevationBound.Quadratic
import Navier.Semantics.UnitSign.ElevationBound.Family
import Navier.Semantics.UnitSign.ElevationBound.Quintic

/-! The sharp price of elevation.

* L7, relative depth `⌈log₂ (2 R / d)⌉`: proved for `d ≤ 2` (`elevation_descent_sharp`); for
  `d = 1` it is L5, for `d = 2` every subinterval of relative width `≤ 1 / R` passes
  (`ElevationBound.passes_descend_two`). Hence at `d = 2` the saving is at most
  `|S| ⌈log₂ R⌉` (`elevation_saving_two`). Refuted at `d = 5`, `R = 20`
  (`elevation_sharp_depth_refuted`). Other degrees, and the count bound for `d ≥ 3`, are not
  decided here.
* L9: `p_k = (2^(3k) X - 1)^2 + 2^(2k)` has one upper root in the disc, `L_2 = k + 1` and
  `L_R = 1` for `2^(k+1) ≤ R ≤ 2^(3k-1)` (`elevation_log_family`); so for every `R ≥ 8` some
  quadratic saves exactly `⌊log₂ R⌋ - 1 ≥ ⌊log₂ R⌋ / 2` leaves (`elevation_log_necessary`),
  against the upper bound `⌈log₂ R⌉` at `d = 2`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial Greedy ElevationBound

set_option autoImplicit false

noncomputable section

/-- L7 for `d ≤ 2`: if `natDegree p ≤ d ≤ R`, `1 ≤ d ≤ 2`, and the cell `a` passes at formal
degree `R`, every descendant `c` with `2 R ≤ d 2^(depth c - depth a)`, that is at relative depth at
least `⌈log₂ (2 R / d)⌉`, passes at degree `d`. -/
theorem elevation_descent_sharp {d R : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hdR : d ≤ R)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) {a c : Leaf} (ha : LeafPositive R p a)
    (hb : a.depth ≤ c.depth ∧ c.index / 2 ^ (c.depth - a.depth) = a.index)
    (hrel : 2 * R ≤ d * 2 ^ (c.depth - a.depth)) : LeafPositive d p c := by
  interval_cases d
  · exact leaf_descend hp hdR ha hb
      ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (by simpa using hrel))
  · exact leaf_descend_two hdR hp ha hb (by omega)

/-- L7 refuted at `d = 5`: `P = 1 + 27360 X^3 - 465120 X^4 + 3720960 X^5` passes on `[0, 1]` at
formal degree `20` (its coefficients are `2 m (m - 1) (m - 2) (m - 4) (m - 5) + 1`), while the cell
`[0, 1/8]`, at relative depth `3 = ⌈log₂ (2 · 20 / 5)⌉`, has degree-`5` coefficient `-43/128`. So
no statement of the form of `elevation_descent_sharp` holds for all degrees `d`. -/
theorem elevation_sharp_depth_refuted :
    let P : ℝ[X] := C 1 + C 27360 * X ^ 3 - C 465120 * X ^ 4 + C 3720960 * X ^ 5
    P.natDegree = 5 ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval u) ∧
      (∀ k : Fin 21, bernstein 20 P k = 2 * k * (k - 1) * (k - 2) * (k - 4) * (k - 5) + 1) ∧
      LeafPositive 20 P ⟨0, 0⟩ ∧ restricted 5 P 0 (1 / 8) 4 = -43 / 128 ∧
      ¬ LeafPositive 5 P ⟨3, 0⟩ ∧ 2 * 20 ≤ 5 * 2 ^ (3 - 0) ∧
      ¬ ∀ (d R : ℕ) (p : ℝ[X]) (a c : Leaf), p.natDegree ≤ d → d ≤ R → LeafPositive R p a →
        a.depth ≤ c.depth → c.index / 2 ^ (c.depth - a.depth) = a.index →
        2 * R ≤ d * 2 ^ (c.depth - a.depth) → LeafPositive d p c := by
  intro P
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval u := by
    intro u hu
    exact passes_pos (by rw [quinticPoly_natDegree]; norm_num) quintic_passes u
      (by simpa using hu)
  refine ⟨quinticPoly_natDegree, hpos, quintic_bernstein, quintic_root, quintic_sub_fails,
    quintic_eighth_fails, by norm_num, fun H => quintic_eighth_fails ?_⟩
  exact H 5 20 quinticPoly ⟨0, 0⟩ ⟨3, 0⟩ quinticPoly_natDegree.le (by norm_num) quintic_root
    (by norm_num) (by norm_num) (by norm_num)

/-- L7 count at `d = 2`: for `p > 0` on `[0, 1]` with `natDegree p ≤ 2 ≤ R`,
`L_2 ≤ L_R + |S| ⌈log₂ R⌉`. -/
theorem elevation_saving_two {R : ℕ} (hR : 2 ≤ R) {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    (Rejected 2 p).ncard + 1 ≤ (Rejected R p).ncard + 1 + (Charge.roots p).card * Nat.clog 2 R :=
  by
  have := (rejected_card_le_of_descent hp hR hpos (Nat.clog 2 R) fun _ _ ha hb hrel =>
    leaf_descend_two hR hp ha hb ((Nat.clog_le_iff_le_pow (by norm_num)).mp hrel)).2
  omega

/-- L9, the family: for `k ≥ 1` and `2^(k+1) ≤ R`, `2 R ≤ 2^(3k)`, the quadratic
`p = (2^(3k) X - 1)^2 + 2^(2k)` is positive on `ℝ`, has one upper root in the disc on `[0, 1]`,
least leaf count `k + 1` at its native degree `2` and `1` at formal degree `R`. -/
theorem elevation_log_family {k R : ℕ} (hk : 1 ≤ k) (hR1 : 2 ^ (k + 1) ≤ R)
    (hR2 : 2 * R ≤ 2 ^ (3 * k)) :
    let p : ℝ[X] := (C ((2 : ℝ) ^ (3 * k)) * X - 1) ^ 2 + C ((2 : ℝ) ^ (2 * k))
    p.natDegree = 2 ∧ (∀ u : ℝ, 0 < p.eval u) ∧ (Charge.roots p).card = 1 ∧
      IsLeast {n | ∃ leaves : List Leaf, DyadicTiling leaves ∧
        (∀ l ∈ leaves, LeafPositive 2 p l) ∧ leaves.length = n} (k + 1) ∧
      IsLeast {n | ∃ leaves : List Leaf, DyadicTiling leaves ∧
        (∀ l ∈ leaves, LeafPositive R p l) ∧ leaves.length = n} 1 := by
  intro p
  have hR : 2 ≤ R := le_trans (by
    have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this) hR1
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u := fun u _ => logFamily_pos k u
  have h2 := (leafCount_charges (logFamily_natDegree k).le hpos).1
  have hRl := (leafCount_charges ((logFamily_natDegree k).le.trans hR) hpos).1
  rw [logFamily_rejected_card hk] at h2
  rw [logFamily_rejected_high hR1 hR2, Set.ncard_empty] at hRl
  exact ⟨logFamily_natDegree k, logFamily_pos k, logFamily_roots_card hk, h2, hRl⟩

/-- L9, the logarithm is necessary: for every `R ≥ 8` some positive quadratic with one upper
root in the disc saves exactly `⌊log₂ R⌋ - 1` leaves by elevation to formal degree `R`, and
`⌊log₂ R⌋ ≤ 2 (⌊log₂ R⌋ - 1)`. -/
theorem elevation_log_necessary {R : ℕ} (hR : 8 ≤ R) :
    ∃ p : ℝ[X], p.natDegree = 2 ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) ∧
      (Charge.roots p).card = 1 ∧
      (Rejected 2 p).ncard + 1 = (Rejected R p).ncard + 1 + (Nat.log 2 R - 1) ∧
      Nat.log 2 R ≤ 2 * (Nat.log 2 R - 1) := by
  have hlog : 3 ≤ Nat.log 2 R := Nat.le_log_of_pow_le (by norm_num) (by simpa using hR)
  set k := Nat.log 2 R - 1 with hk
  have hk2 : 2 ≤ k := by omega
  have hR1 : 2 ^ (k + 1) ≤ R := by
    rw [show k + 1 = Nat.log 2 R by omega]
    exact Nat.pow_log_le_self 2 (by omega)
  have hR2 : 2 * R ≤ 2 ^ (3 * k) := by
    have h1 : R < 2 ^ (k + 2) := by
      rw [show k + 2 = Nat.log 2 R + 1 by omega]
      exact Nat.lt_pow_succ_log_self (by norm_num) R
    have h2 : 2 ^ (k + 3) ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
    omega
  refine ⟨logFamily k, logFamily_natDegree k, fun u _ => logFamily_pos k u,
    logFamily_roots_card (by omega), ?_, by omega⟩
  rw [logFamily_rejected_card (by omega), logFamily_rejected_high hR1 hR2, Set.ncard_empty]
  omega

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.elevation_descent_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_descent_sharp

/-- info: 'Navier.Semantics.UnitSign.elevation_sharp_depth_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_sharp_depth_refuted

/-- info: 'Navier.Semantics.UnitSign.elevation_saving_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_saving_two

/-- info: 'Navier.Semantics.UnitSign.elevation_log_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_log_family

/-- info: 'Navier.Semantics.UnitSign.elevation_log_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_log_necessary
