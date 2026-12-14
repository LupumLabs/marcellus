import Navier.HangingFaceFlux.NineCell.DualScale
import Navier.HangingFaceFlux.NineCell.DualGapControls
import Navier.HangingFaceFlux.NineCell.DualGapScale

/-! Controls for the octree `DualScale`, one per hypothesis of `strong_dual_scale` and
`hangingSum_dual_scale`. In each, every other hypothesis holds and the conclusion fails. The word
scale `S` needs no control: both theorems hold for every natural `S`. That the scale
`6 * 2 ^ D * S` does not suffice for strong duals on a face-balanced octree is
`NineCell.Octree.DualGap.scale_octree` (fifteen cubes, `D = 2`, a potential difference `1/96`).

* `balanced_needed`: an octree of depth `3` whose finest cubes meet a level-one cube across faces,
  so not `Balanced 3 2`; an integral target at which zero has a strong dual with gap zero; every
  such dual has `potential (1,0,0,0) - potential (2,2,0,0) = 1/768`, so none has its potentials in
  `(6 * 2 ^ (3 + 2))⁻¹ ℤ`.
* `tiles_needed`: one cube of level `3` at depth `0`, which is not `Tiles 0`; every dual with gap
  zero has trace minus potential `1/48` on face `1`, outside `24⁻¹ ℤ` and `6⁻¹ ℤ`.
* `words_needed`: the root cube with mismatch `1/7` on face `0`, not in `1⁻¹ ℤ`; every dual with
  gap zero has trace minus potential `1/42` on face `1`.
* `circ_needed`: the circulation `circ` of the bottom layer of `uniform 1` has the dual `jumpDual`
  with gap zero, which is not a strong dual, and the strong and hanging-sum dual `zeroDual` with
  gap `1/3`; no strong or hanging-sum dual has gap zero there.
* `hangingSumDual_needed`: zero on `oneRefined` against `scaleTarget` has the strong dual
  `scaleDual` with gap zero, which is not a hanging-sum dual; no hanging-sum dual has gap zero
  there, since the hanging-sum field `split` has the data of zero and a smaller mismatch. -/

namespace Navier.HangingFaceFlux.NineCell.Octree.DualScale

open Cube DualGap
open Quadtree.DualScale (words_of_den)

/-- Finite table of cube values; for a repeated key the first entry is used. -/
def cubeTable (t : List (Cube × ℚ)) : Cube → ℚ := fun c => (t.lookup c).getD 0

/-- On a list `[K]`, gap zero gives `trace K 1 - potential K` from (R) on face `1`. -/
theorem single_face {D : ℕ} {K : Cube} {u q : Flux} {dual : Dual}
    (hb : (cubeIncidence D).Boundary [K].toFinset K 1)
    (h : gap D [K] u q dual = 0) :
    dual.trace K 1 - dual.potential K =
      side K * (2 * (u K 1 - q K 1) + (u K 0 - q K 0)) / 6 := by
  have hR := slot_identity (residual_eq_zero_of_gap_eq_zero h (List.mem_singleton_self K) 1)
  unfold traceFlux at hR
  rw [if_pos hb] at hR
  unfold massSlot at hR
  have hs : sgn 1 = 1 := rfl
  have hp : partner 1 = 0 := rfl
  rw [hs, hp, one_mul] at hR
  apply mul_left_cancel₀ (pow_ne_zero 2 (side_ne_zero K))
  linear_combination hR

/-! ## Face balance -/

/-- `uniform 1` with `(1,1,0,0)` refined, then its child `(2,2,1,1)` at the centre of the cube.
Children of `(2,2,1,1)` meet level-one cubes across faces. -/
def chainMesh : List Cube := refine (refine (uniform 1) ⟨1, 1, 0, 0⟩) ⟨2, 2, 1, 1⟩

/-- An integral target at which zero is the strong optimum on `chainMesh`. -/
def chainTarget : Flux := ftable
  [((⟨1, 0, 0, 0⟩, 1), -1), ((⟨2, 2, 0, 1⟩, 2), -5), ((⟨2, 2, 1, 0⟩, 4), 4),
   ((⟨3, 4, 2, 2⟩, 1), 43), ((⟨3, 4, 2, 2⟩, 2), -60), ((⟨3, 4, 2, 2⟩, 3), 74),
   ((⟨3, 4, 2, 2⟩, 4), -108), ((⟨3, 4, 2, 2⟩, 5), 97), ((⟨3, 4, 3, 2⟩, 2), -1),
   ((⟨3, 5, 2, 2⟩, 5), 1), ((⟨3, 5, 2, 3⟩, 4), -1)]

/-- A strong dual with gap zero at zero and `chainTarget` (`chain_facts`), from an exact rational
solve outside Lean: potential `-1/768` on the cubes of level at least two except `(3,4,2,2)`, and
trace `-1/768` on their slots except those listed. -/
def chainDual : Dual where
  potential K := if K = ⟨3, 4, 2, 2⟩ then 1375 / 768 else if 2 ≤ K.l then -1 / 768 else 0
  trace K f := ((([((⟨1, 0, 0, 0⟩, 0), -1 / 12), ((⟨2, 2, 1, 0⟩, 4), 85 / 256),
      ((⟨2, 2, 1, 0⟩, 5), 0), ((⟨2, 2, 0, 1⟩, 2), -107 / 256), ((⟨2, 2, 0, 1⟩, 3), 0),
      ((⟨2, 3, 1, 1⟩, 0), 0),
      ((⟨3, 4, 2, 2⟩, 0), 2063 / 768), ((⟨3, 4, 2, 2⟩, 2), 213 / 256),
      ((⟨3, 4, 2, 2⟩, 3), -11 / 256), ((⟨3, 4, 2, 2⟩, 4), -529 / 768),
      ((⟨3, 5, 2, 2⟩, 4), 5 / 256), ((⟨3, 5, 2, 2⟩, 5), -11 / 256),
      ((⟨3, 4, 3, 2⟩, 2), -11 / 256), ((⟨3, 4, 3, 2⟩, 3), 5 / 256),
      ((⟨3, 5, 2, 3⟩, 4), -11 / 256), ((⟨3, 5, 2, 3⟩, 5), 5 / 256)] :
      List ((Cube × Fin 6) × ℚ)).lookup (K, f)).getD (if 2 ≤ K.l then -1 / 768 else 0))

/-- A strongly tied flow from `(1,0,0,0)` to `(2,2,0,0)`, zero on the boundary. -/
def chainFlow : Flux := ftable
  [((⟨1, 0, 0, 0⟩, 1), 1), ((⟨2, 2, 0, 0⟩, 0), 1), ((⟨2, 2, 0, 0⟩, 3), -2),
   ((⟨2, 2, 0, 0⟩, 5), -1), ((⟨2, 2, 1, 0⟩, 0), 1), ((⟨2, 2, 1, 0⟩, 2), -2),
   ((⟨2, 2, 1, 0⟩, 5), -1), ((⟨2, 2, 0, 1⟩, 0), 1), ((⟨2, 2, 0, 1⟩, 4), -1),
   ((⟨3, 4, 2, 2⟩, 0), 1), ((⟨3, 4, 2, 2⟩, 1), 1), ((⟨3, 4, 2, 2⟩, 3), 1),
   ((⟨3, 4, 2, 2⟩, 4), -1), ((⟨3, 4, 2, 2⟩, 5), -2), ((⟨3, 5, 2, 2⟩, 0), 1),
   ((⟨3, 5, 2, 2⟩, 4), -1), ((⟨3, 4, 3, 2⟩, 0), 1), ((⟨3, 4, 3, 2⟩, 1), 1),
   ((⟨3, 4, 3, 2⟩, 2), 1), ((⟨3, 4, 3, 2⟩, 4), -1), ((⟨3, 5, 3, 2⟩, 0), 1),
   ((⟨3, 5, 3, 2⟩, 4), -1), ((⟨3, 4, 2, 3⟩, 0), 1), ((⟨3, 4, 2, 3⟩, 3), -1),
   ((⟨3, 4, 2, 3⟩, 4), -2), ((⟨3, 4, 3, 3⟩, 0), 1), ((⟨3, 4, 3, 3⟩, 2), -1)]

theorem chain_facts :
    Tiles 3 chainMesh ∧ ¬ Balanced 3 2 chainMesh ∧ chainMesh.Nodup ∧
      (∀ K ∈ chainMesh, ∀ f : Fin 6, ((zeroFlux K f - chainTarget K f) * (1 : ℕ)).den = 1) ∧
      Strong 3 chainMesh zeroFlux ∧ StrongDual 3 chainMesh chainDual ∧
      gap 3 chainMesh zeroFlux chainTarget chainDual = 0 ∧ Strong 3 chainMesh chainFlow ∧
      (∀ K ∈ chainMesh, ∀ f, (cubeIncidence 3).Boundary chainMesh.toFinset K f →
        chainFlow K f = 0) ∧
      rate chainFlow ⟨1, 0, 0, 0⟩ = 1 / 4 ∧ rate chainFlow ⟨2, 2, 0, 0⟩ = -1 / 4 ∧
      (∀ K ∈ chainMesh.toFinset, K ≠ ⟨1, 0, 0, 0⟩ ∧ K ≠ ⟨2, 2, 0, 0⟩ → rate chainFlow K = 0) ∧
      -(chainMesh.map fun K => ∑ f, massSlot zeroFlux chainTarget K f * chainFlow K f).sum =
        1 / 3072 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `Balanced D 2` is needed in `strong_dual_scale`. On the tiling `chainMesh` of depth `3`, which
is not face-balanced, the target `chainTarget` is integral, zero is strongly tied and `chainDual`
is a strong dual with gap zero there. Every strong dual with gap zero at zero and `chainTarget`
has `potential (1,0,0,0) - potential (2,2,0,0) = 1/768`, so no strong dual with gap zero there has
its potentials on the leaves in `(6 * 2 ^ (3 + 2) * 1)⁻¹ ℤ`. -/
theorem balanced_needed :
    Tiles 3 chainMesh ∧ ¬ Balanced 3 2 chainMesh ∧
      (∀ K ∈ chainMesh, ∀ f, ∃ z : ℤ, zeroFlux K f - chainTarget K f = z / (1 : ℕ)) ∧
      StrongDual 3 chainMesh chainDual ∧ gap 3 chainMesh zeroFlux chainTarget chainDual = 0 ∧
      (∀ dual, StrongDual 3 chainMesh dual → gap 3 chainMesh zeroFlux chainTarget dual = 0 →
        dual.potential ⟨1, 0, 0, 0⟩ - dual.potential ⟨2, 2, 0, 0⟩ = 1 / 768) ∧
      ¬ ∃ dual : Dual, StrongDual 3 chainMesh dual ∧
        gap 3 chainMesh zeroFlux chainTarget dual = 0 ∧
        ∀ K ∈ chainMesh, ∃ z : ℤ, dual.potential K = z / (6 * 2 ^ (3 + 2) * (1 : ℕ)) := by
  obtain ⟨ht, hnb, hnd, hw, -, hsd, hg, hc, hb, r1, r2, r0, hm⟩ := chain_facts
  have forced : ∀ dual, StrongDual 3 chainMesh dual →
      gap 3 chainMesh zeroFlux chainTarget dual = 0 →
        dual.potential ⟨1, 0, 0, 0⟩ - dual.potential ⟨2, 2, 0, 0⟩ = 1 / 768 := by
    intro dual hd hgd
    have h := potential_test hnd hd hgd hc hb
    rw [hm, Finset.sum_eq_add ⟨1, 0, 0, 0⟩ ⟨2, 2, 0, 0⟩ (by decide)
      (fun K hK hne => by simp [r0 K hK hne]) (fun h => absurd (by decide) h)
      (fun h => absurd (by decide) h), r1, r2] at h
    linarith
  refine ⟨ht, hnb, fun K hK f => words_of_den one_ne_zero (hw K hK f), hsd, hg, forced, ?_⟩
  rintro ⟨dual, hd, hgd, hall⟩
  have hdiff := forced dual hd hgd
  obtain ⟨z1, h1⟩ := hall ⟨1, 0, 0, 0⟩ (by decide)
  obtain ⟨z2, h2⟩ := hall ⟨2, 2, 0, 0⟩ (by decide)
  norm_num at h1 h2
  rw [h1, h2] at hdiff
  have e : ((4 * (z1 - z2) : ℤ) : ℚ) = 1 := by push_cast; linarith
  have e' : 4 * (z1 - z2) = 1 := by exact_mod_cast e
  omega

/-! ## Tiling -/

/-- One cube of level `3` at depth `0`. -/
def deepCube : List Cube := [⟨3, 0, 0, 0⟩]

/-- Mismatch `1` on face `0` of the cube of `deepCube` at the zero field. -/
def deepTarget : Flux := ftable [((⟨3, 0, 0, 0⟩, 0), -1)]

/-- A strong and hanging-sum dual with gap zero at zero and `deepTarget` (`tiles_needed`). -/
def deepDual : Dual where
  potential _ := 0
  trace := ftable [((⟨3, 0, 0, 0⟩, 0), -1 / 24), ((⟨3, 0, 0, 0⟩, 1), 1 / 48)]

/-- `Tiles` is needed in `strong_dual_scale` and `hangingSum_dual_scale`. The list `deepCube`, a
cube of level `3` at depth `0`, is not `Tiles 0` but is `Balanced 0 2`; the mismatch of zero
against `deepTarget` is integral; `deepDual` is a strong dual and a hanging-sum dual with gap
zero. Every dual with gap zero there has trace minus potential `1/48` on face `1`, so no dual with
gap zero has its potential and that trace both in `(6 * 2 ^ (0 + 2) * 1)⁻¹ ℤ`, nor both in
`(6 * 2 ^ 0 * 1)⁻¹ ℤ`. -/
theorem tiles_needed :
    ¬ Tiles 0 deepCube ∧ Balanced 0 2 deepCube ∧
      (∀ K ∈ deepCube, ∀ f, ∃ z : ℤ, zeroFlux K f - deepTarget K f = z / (1 : ℕ)) ∧
      StrongDual 0 deepCube deepDual ∧ HangingSumDual 0 deepCube deepDual ∧
      gap 0 deepCube zeroFlux deepTarget deepDual = 0 ∧
      (∀ dual, gap 0 deepCube zeroFlux deepTarget dual = 0 →
        dual.trace ⟨3, 0, 0, 0⟩ 1 - dual.potential ⟨3, 0, 0, 0⟩ = 1 / 48) ∧
      (¬ ∃ dual : Dual, gap 0 deepCube zeroFlux deepTarget dual = 0 ∧
        (∃ z : ℤ, dual.potential ⟨3, 0, 0, 0⟩ = z / (6 * 2 ^ (0 + 2) * (1 : ℕ))) ∧
        ∃ z : ℤ, dual.trace ⟨3, 0, 0, 0⟩ 1 = z / (6 * 2 ^ (0 + 2) * (1 : ℕ))) ∧
      ¬ ∃ dual : Dual, gap 0 deepCube zeroFlux deepTarget dual = 0 ∧
        (∃ z : ℤ, dual.potential ⟨3, 0, 0, 0⟩ = z / (6 * 2 ^ 0 * (1 : ℕ))) ∧
        ∃ z : ℤ, dual.trace ⟨3, 0, 0, 0⟩ 1 = z / (6 * 2 ^ 0 * (1 : ℕ)) := by
  have hb : (cubeIncidence 0).Boundary deepCube.toFinset ⟨3, 0, 0, 0⟩ 1 := by decide
  have forced : ∀ dual, gap 0 deepCube zeroFlux deepTarget dual = 0 →
      dual.trace ⟨3, 0, 0, 0⟩ 1 - dual.potential ⟨3, 0, 0, 0⟩ = 1 / 48 := by
    intro dual h
    have e1 : deepTarget ⟨3, 0, 0, 0⟩ 1 = 0 := by decide +kernel
    have e2 : deepTarget ⟨3, 0, 0, 0⟩ 0 = -1 := by decide +kernel
    rw [single_face hb h, e1, e2]
    simp only [side, zeroFlux]
    norm_num
  have hw : ∀ K ∈ deepCube, ∀ f : Fin 6,
      ((zeroFlux K f - deepTarget K f) * (1 : ℕ)).den = 1 := by decide +kernel
  refine ⟨by decide, by decide, fun K hK f => words_of_den one_ne_zero (hw K hK f),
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
    have e : ((8 * (z2 - z1) : ℤ) : ℚ) = 1 := by push_cast; linarith
    have e' : 8 * (z2 - z1) = 1 := by exact_mod_cast e
    omega

/-! ## Words -/

/-- The root cube, the only leaf at depth `0`. -/
def rootCube : List Cube := [⟨0, 0, 0, 0⟩]

/-- Mismatch `1/7` on face `0` of the root at the zero field. -/
def rootTarget : Flux := ftable [((⟨0, 0, 0, 0⟩, 0), -1 / 7)]

/-- A strong and hanging-sum dual with gap zero at zero and `rootTarget` (`words_needed`). -/
def rootDual : Dual where
  potential _ := 0
  trace := ftable [((⟨0, 0, 0, 0⟩, 0), -1 / 21), ((⟨0, 0, 0, 0⟩, 1), 1 / 42)]

/-- The word hypothesis is needed in `strong_dual_scale` and `hangingSum_dual_scale`. On the
face-balanced tiling `rootCube` the mismatch of zero against `rootTarget` is `1/7` on face `0`,
not in `1⁻¹ ℤ`; `rootDual` is a strong dual and a hanging-sum dual with gap zero. Every dual with
gap zero there has trace minus potential `1/42` on face `1`, so no dual with gap zero has its
potential and that trace both in `(6 * 2 ^ (0 + 2) * 1)⁻¹ ℤ`, which contains
`(6 * 2 ^ 0 * 1)⁻¹ ℤ`. -/
theorem words_needed :
    Tiles 0 rootCube ∧ Balanced 0 2 rootCube ∧
      (¬ ∃ z : ℤ, zeroFlux ⟨0, 0, 0, 0⟩ 0 - rootTarget ⟨0, 0, 0, 0⟩ 0 = z / (1 : ℕ)) ∧
      StrongDual 0 rootCube rootDual ∧ HangingSumDual 0 rootCube rootDual ∧
      gap 0 rootCube zeroFlux rootTarget rootDual = 0 ∧
      (∀ dual, gap 0 rootCube zeroFlux rootTarget dual = 0 →
        dual.trace ⟨0, 0, 0, 0⟩ 1 - dual.potential ⟨0, 0, 0, 0⟩ = 1 / 42) ∧
      ¬ ∃ dual : Dual, gap 0 rootCube zeroFlux rootTarget dual = 0 ∧
        (∃ z : ℤ, dual.potential ⟨0, 0, 0, 0⟩ = z / (6 * 2 ^ (0 + 2) * (1 : ℕ))) ∧
        ∃ z : ℤ, dual.trace ⟨0, 0, 0, 0⟩ 1 = z / (6 * 2 ^ (0 + 2) * (1 : ℕ)) := by
  have hb : (cubeIncidence 0).Boundary rootCube.toFinset ⟨0, 0, 0, 0⟩ 1 := by decide
  have forced : ∀ dual, gap 0 rootCube zeroFlux rootTarget dual = 0 →
      dual.trace ⟨0, 0, 0, 0⟩ 1 - dual.potential ⟨0, 0, 0, 0⟩ = 1 / 42 := by
    intro dual h
    have e1 : rootTarget ⟨0, 0, 0, 0⟩ 1 = 0 := by decide +kernel
    have e2 : rootTarget ⟨0, 0, 0, 0⟩ 0 = -1 / 7 := by decide +kernel
    rw [single_face hb h, e1, e2]
    simp only [side, zeroFlux]
    norm_num
  refine ⟨by decide +kernel, by decide, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, forced, ?_⟩
  · rintro ⟨z, hz⟩
    have e2 : rootTarget ⟨0, 0, 0, 0⟩ 0 = -1 / 7 := by decide +kernel
    rw [e2] at hz
    simp only [zeroFlux] at hz
    have e : ((7 * z : ℤ) : ℚ) = 1 := by push_cast; norm_num at hz; linarith
    have e' : 7 * z = 1 := by exact_mod_cast e
    omega
  · rintro ⟨dual, hg, ⟨z1, h1⟩, ⟨z2, h2⟩⟩
    have hd := forced dual hg
    norm_num at h1 h2
    rw [h1, h2] at hd
    have e : ((7 * (z2 - z1) : ℤ) : ℚ) = 4 := by push_cast; linarith
    have e' : 7 * (z2 - z1) = 4 := by exact_mod_cast e
    omega

/-! ## The class of the given dual and its gap -/

/-- The dual class and gap hypotheses are needed in both theorems. On the balanced tiling
`uniform 1` the circulation `circ` against the zero target has integral mismatch; the dual
`jumpDual`, which is not a strong dual, has gap zero there, and `zeroDual`, a strong and
hanging-sum dual, has gap `1/3`; no strong or hanging-sum dual has gap zero there
(`jump_control`). -/
theorem circ_needed :
    Tiles 1 (uniform 1) ∧ Balanced 1 2 (uniform 1) ∧
      (∀ K ∈ uniform 1, ∀ f, ∃ z : ℤ, circ K f - zeroFlux K f = z / (1 : ℕ)) ∧
      ¬ StrongDual 1 (uniform 1) jumpDual ∧ gap 1 (uniform 1) circ zeroFlux jumpDual = 0 ∧
      StrongDual 1 (uniform 1) zeroDual ∧ HangingSumDual 1 (uniform 1) zeroDual ∧
      gap 1 (uniform 1) circ zeroFlux zeroDual = 1 / 3 ∧
      (∀ dual, StrongDual 1 (uniform 1) dual → gap 1 (uniform 1) circ zeroFlux dual ≠ 0) ∧
      ∀ dual, HangingSumDual 1 (uniform 1) dual → gap 1 (uniform 1) circ zeroFlux dual ≠ 0 := by
  obtain ⟨ht, hnd, hc, hz, hdata, hnot, -, -, hg, hec, hez, -⟩ := jump_control
  have hw : ∀ K ∈ uniform 1, ∀ f : Fin 6, ((circ K f - zeroFlux K f) * (1 : ℕ)).den = 1 := by
    decide +kernel
  have hs : ∀ dual, StrongDual 1 (uniform 1) dual → gap 1 (uniform 1) circ zeroFlux dual ≠ 0 := by
    intro dual hd hgd
    have := energy_le_of_gap_eq_zero_strong hnd hd hc hz hdata hgd
    rw [hec, hez] at this
    norm_num at this
  refine ⟨ht, by decide +kernel, fun K hK f => words_of_den one_ne_zero (hw K hK f), hnot, hg,
    by decide +kernel, by decide +kernel, by decide +kernel, hs,
    fun dual hd => hs dual (strongDual_of_hangingSumDual hd)⟩

/-- The hanging-sum dual hypothesis is needed in `hangingSum_dual_scale`. On the tiling
`oneRefined` zero against the integral target `scaleTarget` has the dual `scaleDual` with gap
zero, which is a strong dual and not a hanging-sum dual. The hanging-sum field `split` has the
data of zero and mismatch `47/96`, below the mismatch `33/64` of zero, so no hanging-sum dual has
gap zero at zero (`energy_le_of_gap_eq_zero_hangingSum`). -/
theorem hangingSumDual_needed :
    Tiles 2 oneRefined ∧
      (∀ K ∈ oneRefined, ∀ f, ∃ z : ℤ, zeroFlux K f - scaleTarget K f = z / (1 : ℕ)) ∧
      StrongDual 2 oneRefined scaleDual ∧ ¬ HangingSumDual 2 oneRefined scaleDual ∧
      gap 2 oneRefined zeroFlux scaleTarget scaleDual = 0 ∧
      energy oneRefined zeroFlux scaleTarget = 33 / 64 ∧
      energy oneRefined split scaleTarget = 47 / 96 ∧
      ∀ dual, HangingSumDual 2 oneRefined dual →
        gap 2 oneRefined zeroFlux scaleTarget dual ≠ 0 := by
  obtain ⟨ht, -, hnd, hS, -, hd0, hz, -, -, -, -, -⟩ := split_facts
  obtain ⟨-, -, hsd, hg, -⟩ := scale_facts
  have hcov := covers_of_tiles ht
  have hw : ∀ K ∈ oneRefined, ∀ f : Fin 6,
      ((zeroFlux K f - scaleTarget K f) * (1 : ℕ)).den = 1 := by decide +kernel
  have e0 : energy oneRefined zeroFlux scaleTarget = 33 / 64 := by decide +kernel
  have e1 : energy oneRefined split scaleTarget = 47 / 96 := by decide +kernel
  refine ⟨ht, fun K hK f => words_of_den one_ne_zero (hw K hK f), hsd, by decide +kernel, hg,
    e0, e1, fun dual hd hgd => ?_⟩
  have := energy_le_of_gap_eq_zero_hangingSum hnd hcov hd (hangingSum_of_strong hcov hz) hS
    ⟨fun K hK => (hd0.1 K hK).symm, fun K hK f hf => (hd0.2 K hK f hf).symm⟩ hgd
  rw [e0, e1] at this
  norm_num at this

end Navier.HangingFaceFlux.NineCell.Octree.DualScale
