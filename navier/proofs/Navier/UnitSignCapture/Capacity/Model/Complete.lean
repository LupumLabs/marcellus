import Navier.UnitSignCapture.Capacity.Model.Unreachable
import Navier.UnitSignCapture.Capacity.Quadratic

/-! The declared region (A3): the kernel answers. Every polynomial of formal degree `n ≤ 32`
with `i128` coefficients, positive on `[0, 1]`, whose greedy tiling `Greedy.tiling n` of
`realPoly (sliceCoef p) n` has depth at most 60 and at most 4096 leaves, is accepted by
`verify_unit_sign` under `Positive` and under `Nonnegative` with the trivial certificate
`(1, 0, 0, [1], p, leaves)`, the leaves being that tiling (`verify_region`). By the landed
greedy minimality (`greedy_tiling`, `greedy_length_isLeast`), the hypotheses on the greedy
tiling hold as soon as some accepting dyadic tiling within the caps exists
(`verify_region_of_tiling`). The width bounds are `leaf_caps`; the control test is
`controlsPass_iff`. `verify_quadratic_complete` keeps its landed statement, now a corollary of
`verify_region` and `quadratic_greedy`. -/

namespace Navier.UnitSignCapture.Capacity

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial
  Navier.Semantics.UnitSign

set_option autoImplicit false

/-- The kernel leaf of a dyadic cell, depth and index reduced into `u32` and `u64`. -/
def kernelLeaf (l : Leaf) : kernel.DyadicLeaf :=
  ⟨UScalar.ofNatCore (l.depth % 2 ^ 32) (by simpa using Nat.mod_lt l.depth (by positivity)),
    UScalar.ofNatCore (l.index % 2 ^ 64) (by simpa using Nat.mod_lt l.index (by positivity))⟩

/-- With `l.depth < 2 ^ 32` and `l.index < 2 ^ 64`: `toLeaf (kernelLeaf l) = l`. -/
theorem toLeaf_kernelLeaf {l : Leaf} (depth : l.depth < 2 ^ 32) (index : l.index < 2 ^ 64) :
    toLeaf (kernelLeaf l) = l := by
  unfold toLeaf kernelLeaf
  rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt depth,
    Nat.mod_eq_of_lt index]

theorem leafFits_funext {ok : ℤ → Prop} {h h' : ℕ → ℤ} (same : ∀ i, h i = h' i) {n : ℕ}
    {a s : ℤ} : LeafFits ok h n a s ↔ LeafFits ok h' n a s := by
  rw [show h = h' from funext same]

theorem sliceValue_realPoly (p : Slice I128) {n : ℕ} (length : p.length = n + 1) (u : ℝ) :
    sliceValue p u = (realPoly (sliceCoef p) n).eval u := by
  rw [sliceValue_eq_range, realPoly_eval]
  have : p.val.length = n + 1 := length
  rw [this]

/-- A3, the declared region. For `claim` `Positive` or `Nonnegative`, `p.length = n + 1` with
`n ≤ 32`, `0 < Σ_i p_i u^i` on `[0, 1]`, and the greedy tiling `Greedy.tiling n` of
`realPoly (sliceCoef p) n` of depth at most 60 and at most 4096 leaves: the kernel leaves of
that tiling make `verify_unit_sign claim p (unitCert p leaves)` return `Ok ⟨claim, p⟩`. -/
theorem verify_region (claim : kernel.UnitSignClaim) (notFirst : claim ≠ .FirstContact)
    (p : Slice I128) {n : ℕ} (length : p.length = n + 1) (small : n ≤ 32)
    (positive : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ))
    (depth : ∀ l ∈ Greedy.tiling n (realPoly (sliceCoef p) n), l.depth ≤ 60)
    (count : (Greedy.tiling n (realPoly (sliceCoef p) n)).length ≤ 4096) :
    ∃ leaves : Slice kernel.DyadicLeaf,
      leaves.val.map toLeaf = Greedy.tiling n (realPoly (sliceCoef p) n) ∧
      kernel.verify_unit_sign claim p (unitCert p leaves) = ok (.Ok ⟨claim, p⟩) := by
  set h := sliceCoef p with hh
  have hdeg := realPoly_natDegree h n
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (realPoly h n).eval u := by
    intro u hu
    rw [← sliceValue_realPoly p length]
    exact positive u hu
  obtain ⟨tiles, accepts, -⟩ := greedy_tiling hdeg (rejected_finite hdeg hpos)
  set G := Greedy.tiling n (realPoly h n) with hG
  have small' : ∀ l ∈ G, l.depth < 2 ^ 32 ∧ l.index < 2 ^ 64 := by
    intro l hl
    have dl := depth l hl
    refine ⟨by omega, lt_of_lt_of_le (Greedy.tiling_valid tiles l hl) ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (by norm_num)
  have mapped : (G.map kernelLeaf).map toLeaf = G := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id G]
    apply List.map_congr_left
    intro l hl
    exact toLeaf_kernelLeaf (small' l hl).1 (small' l hl).2
  let leaves : Slice kernel.DyadicLeaf := ⟨G.map kernelLeaf, by
    have : (G.map kernelLeaf).length ≤ 4096 := by rw [List.length_map]; exact count
    scalar_tac⟩
  have fits : p.length ≤ 33 := by omega
  obtain ⟨gw, deg, sameG, canonG, degVal, eq⟩ :=
    verify_unit claim notFirst p p leaves fits fits (fun _ => rfl)
  have degIs : deg.val = n := by omega
  have cover : CoverAccepts gw deg.val leaves := by
    rw [degIs]
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨l₀, rest, hl, -, -⟩ := Greedy.tiling_head tiles
      show 0 < (G.map kernelLeaf).length
      rw [List.length_map, hl]
      simp
    · show (G.map kernelLeaf).length ≤ 4096
      rw [List.length_map]
      exact count
    · show DyadicTiling ((G.map kernelLeaf).map toLeaf)
      rw [mapped]
      exact tiles
    · intro l hl
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
      have back := toLeaf_kernelLeaf (small' g hg).1 (small' g hg).2
      have dep : (kernelLeaf g).depth.val = g.depth := congrArg Leaf.depth back
      have ind : (kernelLeaf g).index.val = g.index := congrArg Leaf.index back
      have coefIs : ∀ i, coef gw i = h i := sameG
      have hBound : ∀ j ≤ n, |h j| ≤ 2 ^ 127 := fun j _ => abs_sliceCoef p j
      refine ⟨by rw [dep]; exact depth g hg, ?_, ?_⟩
      · rw [dep, ind, leafFits_funext coefIs]
        exact leaf_caps (wordRange_of_le (by norm_num)) small (depth g hg)
          (Int.natCast_nonneg _) (by exact_mod_cast Greedy.tiling_valid tiles g hg) hBound
      · rw [dep, ind, show coef gw = h from funext coefIs]
        exact (controlsPass_iff h small g.depth g.index).2 (accepts g hg)
  obtain ⟨r, call, post⟩ := spec_imp_exists (check_leaves_result gw deg leaves (by omega) canonG)
  have ok : r = .Ok () := post.1.2 cover
  refine ⟨leaves, mapped, ?_⟩
  rw [eq, call, ok]
  rfl

/-- A3 from any accepting tiling within the caps. For `claim` `Positive` or `Nonnegative`,
`p.length = n + 1` with `n ≤ 32` and `0 < Σ_i p_i u^i` on `[0, 1]`: if some dyadic tiling
`cells` with `LeafPositive n (realPoly (sliceCoef p) n)` on every cell has every depth at most 60
and at most 4096 cells, the greedy tiling does too, and some leaves make
`verify_unit_sign claim p (unitCert p leaves)` return `Ok ⟨claim, p⟩`. -/
theorem verify_region_of_tiling (claim : kernel.UnitSignClaim)
    (notFirst : claim ≠ .FirstContact) (p : Slice I128) {n : ℕ} (length : p.length = n + 1)
    (small : n ≤ 32)
    (positive : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ))
    (cells : List Leaf) (tiles : DyadicTiling cells)
    (accepts : ∀ l ∈ cells, LeafPositive n (realPoly (sliceCoef p) n) l)
    (depth : ∀ l ∈ cells, l.depth ≤ 60) (count : cells.length ≤ 4096) :
    ∃ leaves : Slice kernel.DyadicLeaf,
      kernel.verify_unit_sign claim p (unitCert p leaves) = ok (.Ok ⟨claim, p⟩) := by
  have hdeg := realPoly_natDegree (sliceCoef p) n
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (realPoly (sliceCoef p) n).eval u := by
    intro u hu
    rw [← sliceValue_realPoly p length]
    exact positive u hu
  obtain ⟨-, -, -, ⟨D, greedyDepth, -, -, -, reach⟩, -⟩ :=
    greedy_tiling hdeg (rejected_finite hdeg hpos)
  obtain ⟨least, -⟩ := greedy_length_isLeast hdeg hpos
  obtain ⟨l, hl, deep⟩ := reach cells tiles accepts
  have greedyCount := least.2 ⟨cells, tiles, accepts, rfl⟩
  obtain ⟨leaves, -, call⟩ := verify_region claim notFirst p length small positive
    (fun g hg => (greedyDepth g hg).trans (deep.trans (depth l hl))) (greedyCount.trans count)
  exact ⟨leaves, call⟩

/-- With `p.length = 3`, `∀ x ∈ p.val, |x.val| < 2 ^ 42` and `0 < Σ_i p_i u^i` for
`u ∈ [0, 1]`: some leaf slice of length at most 43, every leaf of depth at most 42, has
`verify_unit_sign .Positive p (unitCert p leaves) = ok (.Ok ⟨.Positive, p⟩)`. -/
theorem verify_quadratic_complete (p : Slice I128) (three : p.length = 3)
    (height : ∀ x ∈ p.val, |x.val| < 2 ^ 42)
    (positive : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ)) :
    ∃ leaves : Slice kernel.DyadicLeaf, leaves.length ≤ 43 ∧ (∀ l ∈ leaves.val, l.depth.val ≤ 42) ∧
      kernel.verify_unit_sign .Positive p (unitCert p leaves) = ok (.Ok ⟨.Positive, p⟩) := by
  have heights : ∀ i ≤ 2, |sliceCoef p i| < 2 ^ 42 := by
    intro i hi
    have inside : i < p.val.length := by have : p.val.length = 3 := three; omega
    rw [sliceCoef_lt p inside]
    exact height _ (List.getElem_mem inside)
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (realPoly (sliceCoef p) 2).eval u := by
    intro u hu
    rw [← sliceValue_realPoly p three]
    exact positive u hu
  obtain ⟨-, count, each⟩ := quadratic_greedy heights hpos
  obtain ⟨leaves, mapped, call⟩ := verify_region .Positive (by simp) p three (by norm_num)
    positive (fun l hl => (each l hl).1.trans (by norm_num)) (count.trans (by norm_num))
  refine ⟨leaves, ?_, fun l hl => ?_, call⟩
  · have same := congrArg List.length mapped
    rw [List.length_map] at same
    show leaves.val.length ≤ 43
    omega
  · have member : toLeaf l ∈ Greedy.tiling 2 (realPoly (sliceCoef p) 2) := by
      rw [← mapped]
      exact List.mem_map_of_mem hl
    exact (each _ member).1

end Navier.UnitSignCapture.Capacity
