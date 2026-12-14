import Navier.HangingFaceFlux.Quadtree.DualScale
import Navier.HangingFaceFlux.NineCell.DualGapScale

/-! Controls for `DualScale`, one per hypothesis of `strong_dual_scale` and
`hangingSum_dual_scale`. In each, every other hypothesis holds and the conclusion fails. The word
scale `S` needs no control: both theorems hold for every natural `S`, including `0`. That the
scale `6 * 2 ^ D * S` does not suffice for strong duals on a balanced tiling is
`Quadtree.DualGapScale.scale_planar` (seven leaves, `D = 2`, a potential difference `1/48`).

* `balanced_needed`: a tiling of depth `3` whose finest leaves meet a level-one leaf across sides,
  so not `Balanced`; an integral target at which zero has a strong dual with gap zero; every such
  dual has `potential (2,2,0) - potential (1,0,0) = 7/192`, so none has its potentials in
  `(6 * 2 ^ (3 + 1))⁻¹ ℤ`.
* `tiles_needed`: one cell of level `2` at depth `0`, which is not `Tiles 0`; every dual with gap
  zero has trace minus potential `1/24` on the east side, outside `12⁻¹ ℤ` and `6⁻¹ ℤ`.
* `words_needed`: the root cell with mismatch `1/7` on its west side, not in `1⁻¹ ℤ`; every dual
  with gap zero has trace minus potential `1/42` on the east side.
* `strongDual_needed`: the circulation of the four quarters has a dual with gap zero that is not a
  strong dual, and no strong dual has gap zero there.
* `gap_needed`: zero on `diagonalMesh` has a strong and hanging-sum dual of gap `8/3`, and no
  strong or hanging-sum dual has gap zero there.
* `hangingSumDual_needed`: the strong optimum on `sevenMesh` has a strong dual with gap zero that
  is not a hanging-sum dual, and no hanging-sum dual has gap zero there. -/

namespace Navier.HangingFaceFlux.Quadtree.DualScale

open RepairContract.OldOptimum (Side)
open Cell DualGap

/-- On a list `[K]`, gap zero gives `trace K .east - potential K` from (R) on the east side. -/
theorem single_east {D : ℕ} {K : Cell} {u q : Field} {dual : Dual}
    (hb : (squareIncidence D).Boundary [K].toFinset K .east)
    (h : gap D [K] u q dual = 0) :
    dual.trace K .east - dual.potential K =
      side K * (2 * (u K .east - q K .east) + (u K .west - q K .west)) / 6 := by
  have hR := slot_identity (residual_eq_zero h (List.mem_singleton_self K) .east)
  unfold traceFlux at hR
  rw [if_pos hb] at hR
  simp only [sgn, opposite, one_mul] at hR
  apply mul_left_cancel₀ (side_pos K).ne'
  linear_combination hR

/-! ## Balance -/

/-- The four quarters with the south-east one refined, then its child `(2, 2, 1)` at the centre.
The leaves `(3, 4, 2)` and `(3, 4, 3)` meet the level-one leaf `(1, 0, 0)` across sides. -/
def chainMesh : List Cell :=
  [⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨2, 3, 1⟩] ++ Cell.children ⟨2, 2, 1⟩

/-- An integral target at which zero is the strong optimum on `chainMesh`. -/
def chainTarget : Field := table
  [((⟨1, 0, 0⟩, .east), 1), ((⟨1, 0, 0⟩, .south), 1), ((⟨2, 2, 0⟩, .west), -1),
   ((⟨2, 2, 0⟩, .east), -6), ((⟨2, 2, 0⟩, .south), -3), ((⟨2, 3, 0⟩, .west), 1),
   ((⟨2, 3, 0⟩, .south), 1), ((⟨2, 3, 1⟩, .west), -1), ((⟨2, 3, 1⟩, .east), -1),
   ((⟨2, 3, 1⟩, .south), 3), ((⟨2, 3, 1⟩, .north), 2), ((⟨3, 4, 2⟩, .west), -6),
   ((⟨3, 4, 2⟩, .east), 5), ((⟨3, 4, 2⟩, .south), 9), ((⟨3, 4, 2⟩, .north), -3),
   ((⟨3, 5, 2⟩, .south), -1)]

/-- A strong dual with gap zero at zero and `chainTarget` (`chain_facts`), from an exact rational
solve outside Lean; its unread slots are zero. -/
def chainDual : Dual where
  potential := cellTable
    [(⟨1, 0, 1⟩, -1 / 12), (⟨1, 1, 1⟩, -1 / 12), (⟨2, 2, 0⟩, 7 / 192), (⟨2, 3, 0⟩, 95 / 192),
     (⟨2, 3, 1⟩, 23 / 192), (⟨3, 4, 2⟩, 13 / 192), (⟨3, 5, 2⟩, -1 / 64), (⟨3, 5, 3⟩, 1 / 192),
     (⟨3, 4, 3⟩, 1 / 192)]
  trace := table
    [((⟨1, 0, 0⟩, .west), 1 / 12), ((⟨1, 0, 0⟩, .south), 1 / 6), ((⟨1, 0, 0⟩, .north), -1 / 12),
     ((⟨1, 0, 1⟩, .west), -1 / 12), ((⟨1, 0, 1⟩, .east), -1 / 12), ((⟨1, 0, 1⟩, .south), -1 / 12),
     ((⟨1, 0, 1⟩, .north), -1 / 12), ((⟨1, 1, 1⟩, .west), -1 / 12), ((⟨1, 1, 1⟩, .east), -1 / 12),
     ((⟨1, 1, 1⟩, .north), -1 / 12), ((⟨2, 2, 0⟩, .west), -19 / 64), ((⟨2, 2, 0⟩, .east), 37 / 64),
     ((⟨2, 2, 0⟩, .south), -41 / 192), ((⟨2, 3, 0⟩, .west), 37 / 64),
     ((⟨2, 3, 0⟩, .east), 29 / 64), ((⟨2, 3, 0⟩, .south), 37 / 64),
     ((⟨2, 3, 0⟩, .north), 29 / 64), ((⟨2, 3, 1⟩, .east), 47 / 192),
     ((⟨2, 3, 1⟩, .south), 29 / 64), ((⟨2, 3, 1⟩, .north), -11 / 64),
     ((⟨3, 4, 2⟩, .west), -5 / 64), ((⟨3, 4, 2⟩, .east), -1 / 64),
     ((⟨3, 4, 2⟩, .south), 73 / 192), ((⟨3, 4, 2⟩, .north), 1 / 192),
     ((⟨3, 5, 2⟩, .west), -1 / 64), ((⟨3, 5, 2⟩, .east), -1 / 64),
     ((⟨3, 5, 2⟩, .south), -11 / 192), ((⟨3, 5, 2⟩, .north), 1 / 192),
     ((⟨3, 5, 3⟩, .west), 1 / 192), ((⟨3, 5, 3⟩, .east), 1 / 192),
     ((⟨3, 5, 3⟩, .south), 1 / 192), ((⟨3, 5, 3⟩, .north), 1 / 192),
     ((⟨3, 4, 3⟩, .west), 1 / 192), ((⟨3, 4, 3⟩, .east), 1 / 192),
     ((⟨3, 4, 3⟩, .south), 1 / 192), ((⟨3, 4, 3⟩, .north), 1 / 192)]

/-- A strongly tied flow from `(1, 0, 0)` to `(2, 2, 0)`, zero on the boundary. -/
def chainFlow : Field := table
  [((⟨1, 0, 0⟩, .east), 1), ((⟨2, 2, 0⟩, .west), 1), ((⟨2, 2, 0⟩, .east), -1),
   ((⟨2, 3, 0⟩, .west), -1), ((⟨2, 3, 0⟩, .north), -1), ((⟨2, 3, 1⟩, .west), 1),
   ((⟨2, 3, 1⟩, .south), -1), ((⟨3, 4, 2⟩, .west), 1), ((⟨3, 4, 2⟩, .east), 1),
   ((⟨3, 5, 2⟩, .west), 1), ((⟨3, 5, 2⟩, .east), 1), ((⟨3, 5, 3⟩, .west), 1),
   ((⟨3, 5, 3⟩, .east), 1), ((⟨3, 4, 3⟩, .west), 1), ((⟨3, 4, 3⟩, .east), 1)]

theorem chain_facts :
    Tiles 3 chainMesh ∧ ¬ Balanced 3 chainMesh ∧ chainMesh.Nodup ∧
      (∀ K ∈ chainMesh, ∀ s : Side, ((zeroField K s - chainTarget K s) * (1 : ℕ)).den = 1) ∧
      Strong 3 chainMesh zeroField ∧ StrongDual 3 chainMesh chainDual ∧
      gap 3 chainMesh zeroField chainTarget chainDual = 0 ∧ Strong 3 chainMesh chainFlow ∧
      (∀ K ∈ chainMesh, ∀ s, Boundary 3 chainMesh K s → chainFlow K s = 0) ∧
      rate chainFlow ⟨1, 0, 0⟩ = 1 / 2 ∧ rate chainFlow ⟨2, 2, 0⟩ = -1 / 2 ∧
      (∀ K ∈ chainMesh.toFinset, K ≠ ⟨1, 0, 0⟩ ∧ K ≠ ⟨2, 2, 0⟩ → rate chainFlow K = 0) ∧
      -(chainMesh.map fun K => ∑ s : Side, side K ^ 2 *
        (2 * (zeroField K s - chainTarget K s) +
          (zeroField K (opposite s) - chainTarget K (opposite s))) / 6 * chainFlow K s).sum =
        -7 / 384 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `Balanced` is needed in `strong_dual_scale`. On the tiling `chainMesh` of depth `3`, which is
not balanced, the target `chainTarget` is integral, zero is strongly tied and `chainDual` is a
strong dual with gap zero there. Every strong dual with gap zero at zero and `chainTarget` has
`potential (2,2,0) - potential (1,0,0) = 7/192`, so no strong dual with gap zero there has its
potentials on the leaves in `(6 * 2 ^ (3 + 1) * 1)⁻¹ ℤ`. -/
theorem balanced_needed :
    Tiles 3 chainMesh ∧ ¬ Balanced 3 chainMesh ∧
      (∀ K ∈ chainMesh, ∀ s, ∃ z : ℤ, zeroField K s - chainTarget K s = z / (1 : ℕ)) ∧
      StrongDual 3 chainMesh chainDual ∧ gap 3 chainMesh zeroField chainTarget chainDual = 0 ∧
      (∀ dual, StrongDual 3 chainMesh dual → gap 3 chainMesh zeroField chainTarget dual = 0 →
        dual.potential ⟨2, 2, 0⟩ - dual.potential ⟨1, 0, 0⟩ = 7 / 192) ∧
      ¬ ∃ dual : Dual, StrongDual 3 chainMesh dual ∧
        gap 3 chainMesh zeroField chainTarget dual = 0 ∧
        ∀ K ∈ chainMesh, ∃ z : ℤ, dual.potential K = z / (6 * 2 ^ (3 + 1) * (1 : ℕ)) := by
  obtain ⟨ht, hnb, hnd, hw, -, hsd, hg, hc, hb, r1, r2, r0, hm⟩ := chain_facts
  have forced : ∀ dual, StrongDual 3 chainMesh dual →
      gap 3 chainMesh zeroField chainTarget dual = 0 →
        dual.potential ⟨2, 2, 0⟩ - dual.potential ⟨1, 0, 0⟩ = 7 / 192 := by
    intro dual hd hgd
    have h := DualGapScale.planar_potential_test hnd hd hgd hc hb
    rw [hm, Finset.sum_eq_add ⟨1, 0, 0⟩ ⟨2, 2, 0⟩ (by decide)
      (fun K hK hne => by simp [r0 K hK hne]) (fun h => absurd (by decide) h)
      (fun h => absurd (by decide) h), r1, r2] at h
    linarith
  refine ⟨ht, hnb, fun K hK s => words_of_den one_ne_zero (hw K hK s), hsd, hg, forced, ?_⟩
  rintro ⟨dual, hd, hgd, hall⟩
  have hdiff := forced dual hd hgd
  obtain ⟨z1, h1⟩ := hall ⟨2, 2, 0⟩ (by decide)
  obtain ⟨z2, h2⟩ := hall ⟨1, 0, 0⟩ (by decide)
  norm_num at h1 h2
  rw [h1, h2] at hdiff
  have e : ((2 * (z1 - z2) : ℤ) : ℚ) = 7 := by push_cast; linarith
  have e' : 2 * (z1 - z2) = 7 := by exact_mod_cast e
  omega

/-! ## Tiling -/

/-- One cell of level `2` at depth `0`. -/
def deepCell : List Cell := [⟨2, 0, 0⟩]

/-- Mismatch `1` on the west side of the cell of `deepCell` at the zero field. -/
def deepTarget : Field := table [((⟨2, 0, 0⟩, .west), -1)]

/-- A strong and hanging-sum dual with gap zero at zero and `deepTarget` (`tiles_needed`). -/
def deepDual : Dual where
  potential _ := 0
  trace := table [((⟨2, 0, 0⟩, .west), -1 / 12), ((⟨2, 0, 0⟩, .east), 1 / 24)]

/-- `Tiles` is needed in `strong_dual_scale` and `hangingSum_dual_scale`. The list `deepCell`, a
cell of level `2` at depth `0`, is not `Tiles 0` but is `Balanced 0`; the mismatch of zero against
`deepTarget` is integral; `deepDual` is a strong dual and a hanging-sum dual with gap zero. Every
dual with gap zero there has east trace minus potential `1/24`, so no dual with gap zero has its
potential and east trace both in `(6 * 2 ^ (0 + 1) * 1)⁻¹ ℤ`, nor both in `(6 * 2 ^ 0 * 1)⁻¹ ℤ`. -/
theorem tiles_needed :
    ¬ Tiles 0 deepCell ∧ Balanced 0 deepCell ∧
      (∀ K ∈ deepCell, ∀ s, ∃ z : ℤ, zeroField K s - deepTarget K s = z / (1 : ℕ)) ∧
      StrongDual 0 deepCell deepDual ∧ HangingSumDual 0 deepCell deepDual ∧
      gap 0 deepCell zeroField deepTarget deepDual = 0 ∧
      (∀ dual, gap 0 deepCell zeroField deepTarget dual = 0 →
        dual.trace ⟨2, 0, 0⟩ .east - dual.potential ⟨2, 0, 0⟩ = 1 / 24) ∧
      (¬ ∃ dual : Dual, gap 0 deepCell zeroField deepTarget dual = 0 ∧
        (∃ z : ℤ, dual.potential ⟨2, 0, 0⟩ = z / (6 * 2 ^ (0 + 1) * (1 : ℕ))) ∧
        ∃ z : ℤ, dual.trace ⟨2, 0, 0⟩ .east = z / (6 * 2 ^ (0 + 1) * (1 : ℕ))) ∧
      ¬ ∃ dual : Dual, gap 0 deepCell zeroField deepTarget dual = 0 ∧
        (∃ z : ℤ, dual.potential ⟨2, 0, 0⟩ = z / (6 * 2 ^ 0 * (1 : ℕ))) ∧
        ∃ z : ℤ, dual.trace ⟨2, 0, 0⟩ .east = z / (6 * 2 ^ 0 * (1 : ℕ)) := by
  have hb : (squareIncidence 0).Boundary deepCell.toFinset ⟨2, 0, 0⟩ .east := by decide
  have forced : ∀ dual, gap 0 deepCell zeroField deepTarget dual = 0 →
      dual.trace ⟨2, 0, 0⟩ .east - dual.potential ⟨2, 0, 0⟩ = 1 / 24 := by
    intro dual h
    have e1 : deepTarget ⟨2, 0, 0⟩ .east = 0 := by decide +kernel
    have e2 : deepTarget ⟨2, 0, 0⟩ .west = -1 := by decide +kernel
    rw [single_east hb h, e1, e2]
    simp only [side, zeroField]
    norm_num
  have hw : ∀ K ∈ deepCell, ∀ s : Side, ((zeroField K s - deepTarget K s) * (1 : ℕ)).den = 1 := by
    decide +kernel
  refine ⟨by decide, by decide, fun K hK s => words_of_den one_ne_zero (hw K hK s),
    by decide +kernel, by decide +kernel, by decide +kernel, forced, ?_, ?_⟩
  · rintro ⟨dual, hg, ⟨z1, h1⟩, ⟨z2, h2⟩⟩
    have hd := forced dual hg
    norm_num at h1 h2
    rw [h1, h2] at hd
    have e : ((2 * (z2 - z1) : ℤ) : ℚ) = 1 := by push_cast; linarith
    have e' : 2 * (z2 - z1) = 1 := by exact_mod_cast e
    omega
  · rintro ⟨dual, hg, ⟨z1, h1⟩, ⟨z2, h2⟩⟩
    have hd := forced dual hg
    norm_num at h1 h2
    rw [h1, h2] at hd
    have e : ((4 * (z2 - z1) : ℤ) : ℚ) = 1 := by push_cast; linarith
    have e' : 4 * (z2 - z1) = 1 := by exact_mod_cast e
    omega

/-! ## Words -/

/-- The root cell, the only leaf at depth `0`. -/
def rootCell : List Cell := [⟨0, 0, 0⟩]

/-- Mismatch `1/7` on the west side of the root at the zero field. -/
def rootTarget : Field := table [((⟨0, 0, 0⟩, .west), -1 / 7)]

/-- A strong and hanging-sum dual with gap zero at zero and `rootTarget` (`words_needed`). -/
def rootDual : Dual where
  potential _ := 0
  trace := table [((⟨0, 0, 0⟩, .west), -1 / 21), ((⟨0, 0, 0⟩, .east), 1 / 42)]

/-- The word hypothesis is needed in `strong_dual_scale` and `hangingSum_dual_scale`. On the
balanced tiling `rootCell` the mismatch of zero against `rootTarget` is `1/7` on the west side, not
in `1⁻¹ ℤ`; `rootDual` is a strong dual and a hanging-sum dual with gap zero. Every dual with gap
zero there has east trace minus potential `1/42`, so no dual with gap zero has its potential and
east trace both in `(6 * 2 ^ (0 + 1) * 1)⁻¹ ℤ`, which contains `(6 * 2 ^ 0 * 1)⁻¹ ℤ`. -/
theorem words_needed :
    Tiles 0 rootCell ∧ Balanced 0 rootCell ∧
      (¬ ∃ z : ℤ, zeroField ⟨0, 0, 0⟩ .west - rootTarget ⟨0, 0, 0⟩ .west = z / (1 : ℕ)) ∧
      StrongDual 0 rootCell rootDual ∧ HangingSumDual 0 rootCell rootDual ∧
      gap 0 rootCell zeroField rootTarget rootDual = 0 ∧
      (∀ dual, gap 0 rootCell zeroField rootTarget dual = 0 →
        dual.trace ⟨0, 0, 0⟩ .east - dual.potential ⟨0, 0, 0⟩ = 1 / 42) ∧
      ¬ ∃ dual : Dual, gap 0 rootCell zeroField rootTarget dual = 0 ∧
        (∃ z : ℤ, dual.potential ⟨0, 0, 0⟩ = z / (6 * 2 ^ (0 + 1) * (1 : ℕ))) ∧
        ∃ z : ℤ, dual.trace ⟨0, 0, 0⟩ .east = z / (6 * 2 ^ (0 + 1) * (1 : ℕ)) := by
  have hb : (squareIncidence 0).Boundary rootCell.toFinset ⟨0, 0, 0⟩ .east := by decide
  have forced : ∀ dual, gap 0 rootCell zeroField rootTarget dual = 0 →
      dual.trace ⟨0, 0, 0⟩ .east - dual.potential ⟨0, 0, 0⟩ = 1 / 42 := by
    intro dual h
    have e1 : rootTarget ⟨0, 0, 0⟩ .east = 0 := by decide +kernel
    have e2 : rootTarget ⟨0, 0, 0⟩ .west = -1 / 7 := by decide +kernel
    rw [single_east hb h, e1, e2]
    simp only [side, zeroField]
    norm_num
  refine ⟨by decide +kernel, by decide, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, forced, ?_⟩
  · rintro ⟨z, hz⟩
    simp [zeroField, rootTarget, table] at hz
    have e : ((7 * z : ℤ) : ℚ) = 1 := by push_cast; linarith
    have e' : 7 * z = 1 := by exact_mod_cast e
    omega
  · rintro ⟨dual, hg, ⟨z1, h1⟩, ⟨z2, h2⟩⟩
    have hd := forced dual hg
    norm_num at h1 h2
    rw [h1, h2] at hd
    have e : ((7 * (z2 - z1) : ℤ) : ℚ) = 2 := by push_cast; linarith
    have e' : 7 * (z2 - z1) = 2 := by exact_mod_cast e
    omega

/-! ## The class of the given dual and its gap -/

/-- The strong dual hypothesis is needed in `strong_dual_scale`. On the balanced tiling of the
four quarters the circulation `circ ⟨0, 0, 0⟩` against the zero target has integral mismatch and
the dual `jumpDual`, which is not a strong dual, has gap zero there; no strong dual has gap zero
there (`jump_control`). -/
theorem strongDual_needed :
    Tiles 1 quarterMesh ∧ Balanced 1 quarterMesh ∧
      (∀ K ∈ quarterMesh, ∀ s, ∃ z : ℤ, circ ⟨0, 0, 0⟩ K s - zeroField K s = z / (1 : ℕ)) ∧
      ¬ StrongDual 1 quarterMesh jumpDual ∧
      gap 1 quarterMesh (circ ⟨0, 0, 0⟩) zeroField jumpDual = 0 ∧
      ∀ dual, StrongDual 1 quarterMesh dual →
        gap 1 quarterMesh (circ ⟨0, 0, 0⟩) zeroField dual ≠ 0 := by
  obtain ⟨ht, hbal, hnd, hc, hz, hdata, hnot, -, -, hg, hec, hez, -⟩ := jump_control
  have hw : ∀ K ∈ quarterMesh, ∀ s : Side,
      ((circ ⟨0, 0, 0⟩ K s - zeroField K s) * (1 : ℕ)).den = 1 := by decide +kernel
  refine ⟨ht, hbal, fun K hK s => words_of_den one_ne_zero (hw K hK s), hnot, hg, ?_⟩
  intro dual hd hgd
  have := energy_le_of_gap_eq_zero_strong hnd hd hc hz hdata hgd
  rw [hec, hez] at this
  norm_num at this

/-- The gap hypothesis is needed in both theorems. On the balanced tiling `diagonalMesh` the zero
field against `centreTarget` has integral mismatch, `zeroDual` is a strong dual and a hanging-sum
dual with gap `8/3` there, and no strong or hanging-sum dual has gap zero there
(`diagonal_gap_sees_excess`). -/
theorem gap_needed :
    Tiles 2 diagonalMesh ∧ Balanced 2 diagonalMesh ∧
      (∀ K ∈ diagonalMesh, ∀ s, ∃ z : ℤ, zeroField K s - centreTarget K s = z / (1 : ℕ)) ∧
      StrongDual 2 diagonalMesh zeroDual ∧ HangingSumDual 2 diagonalMesh zeroDual ∧
      gap 2 diagonalMesh zeroField centreTarget zeroDual = 8 / 3 ∧
      (∀ dual, StrongDual 2 diagonalMesh dual →
        gap 2 diagonalMesh zeroField centreTarget dual ≠ 0) ∧
      ∀ dual, HangingSumDual 2 diagonalMesh dual →
        gap 2 diagonalMesh zeroField centreTarget dual ≠ 0 := by
  obtain ⟨ht, hbal, -, -, -, hg, hall⟩ := diagonal_gap_sees_excess
  have hw : ∀ K ∈ diagonalMesh, ∀ s : Side,
      ((zeroField K s - centreTarget K s) * (1 : ℕ)).den = 1 := by decide +kernel
  have hs : ∀ dual, StrongDual 2 diagonalMesh dual →
      gap 2 diagonalMesh zeroField centreTarget dual ≠ 0 := by
    intro dual hd h0
    have := hall dual hd
    rw [h0] at this
    norm_num at this
  refine ⟨ht, hbal, fun K hK s => words_of_den one_ne_zero (hw K hK s), by decide +kernel,
    by decide +kernel, hg, hs, fun dual hd => hs dual (strongDual_of_hangingSumDual hd)⟩

/-- The hanging-sum dual hypothesis is needed in `hangingSum_dual_scale`. On the tiling
`sevenMesh` the strong optimum `strongOptimum` against `sevenTarget` has mismatch in `128⁻¹ ℤ`,
and `strongOptimumDual`, which is not a hanging-sum dual, has gap zero there; no hanging-sum dual
has gap zero there (`seven_optima_differ`). -/
theorem hangingSumDual_needed :
    Tiles 2 sevenMesh ∧
      (∀ K ∈ sevenMesh, ∀ s, ∃ z : ℤ, strongOptimum K s - sevenTarget K s = z / (128 : ℕ)) ∧
      ¬ HangingSumDual 2 sevenMesh strongOptimumDual ∧
      gap 2 sevenMesh strongOptimum sevenTarget strongOptimumDual = 0 ∧
      ∀ dual, HangingSumDual 2 sevenMesh dual →
        gap 2 sevenMesh strongOptimum sevenTarget dual ≠ 0 := by
  obtain ⟨ht, -, -, -, -, -, -, -, hall, -⟩ := seven_optima_differ
  obtain ⟨-, -, -, -, -, hnot, -, -, -, hg, -, -⟩ := seven_dual_facts
  have hw : ∀ K ∈ sevenMesh, ∀ s : Side,
      ((strongOptimum K s - sevenTarget K s) * (128 : ℕ)).den = 1 := by decide +kernel
  refine ⟨ht, fun K hK s => words_of_den (by norm_num) (hw K hK s), hnot, hg, ?_⟩
  intro dual hd h0
  have := hall dual hd
  rw [h0] at this
  norm_num at this

end Navier.HangingFaceFlux.Quadtree.DualScale
