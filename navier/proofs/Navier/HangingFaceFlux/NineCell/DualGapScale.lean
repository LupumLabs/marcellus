import Navier.HangingFaceFlux.NineCell.DualGapClasses
import Navier.HangingFaceFlux.Quadtree.DualGapControls

/-! O5: the scale of strong duals with gap zero at integral optima. In both witnesses the optimum
is the zero field and the target is integral, so every face value is a word over `S = 1`; the
mesh depth is `D = 2`, and `6 * 2 ^ D = 24`.

* Octree (`scale_octree`): on `oneRefined` with the integral target `scaleTarget`, `scaleDual` is a
  strong dual with gap `0` at the zero field, so zero has the least mismatch among the strongly
  tied fields with its data; every strong dual with gap `0` there has
  `potential (1,0,0,0) - potential (2,2,1,0) = 1/96`, so no such dual has its potentials on the
  cubes of `oneRefined` all in `c + ℤ/24` for any `c`.
* Plane (`Quadtree.DualGapScale.scale_planar`): on `Quadtree.sevenMesh` with the integral target
  `planarTarget`, `planarDual` is a planar strong dual with gap `0` at the zero field; every
  planar strong dual with gap `0` there has `potential (1,0,0) - potential (2,2,1) = 1/48`, so no
  such dual has its potentials on the cells of `sevenMesh` all in `c + ℤ/24`.

Both differences follow from `potential_test` and its planar copy
`Quadtree.DualGapScale.planar_potential_test`, with a strongly tied flow from the coarse cell
through its hanging face. -/

namespace Navier.HangingFaceFlux.Quadtree.DualGapScale

open DualGap
open RepairContract.OldOptimum (Side)

theorem list_eq_zero_of_sum_eq_zero {L : List Cell} {g : Cell → ℚ} (h0 : ∀ K, 0 ≤ g K)
    (h : (L.map g).sum = 0) : ∀ K ∈ L, g K = 0 := by
  induction L with
  | nil => simp
  | cons M L ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have hr : 0 ≤ (L.map g).sum := List.sum_nonneg fun x hx => by
      obtain ⟨K, _, rfl⟩ := List.mem_map.1 hx
      exact h0 K
    have hM : g M = 0 := by linarith [h0 M]
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hM
    · exact ih (by linarith) K hK

theorem list_sum_map_neg (L : List Cell) (g : Cell → ℚ) :
    (L.map fun K => -g K).sum = -(L.map g).sum := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Planar gap zero pins every residual of a cell of `L` to zero. -/
theorem planar_residual_eq_zero {D : ℕ} {L : List Cell} {u q : Field} {dual : Dual}
    (h : gap D L u q dual = 0) {K : Cell} (hK : K ∈ L) (s : Side) :
    residual D L u q dual K s = 0 := by
  have hK0 := list_eq_zero_of_sum_eq_zero (leafGap_nonneg D L u q dual) h K hK
  have hs : side K ^ 2 ≠ 0 := pow_ne_zero 2 (side_pos K).ne'
  unfold leafGap at hK0
  have hi : invForm (residual D L u q dual K) = 0 := by
    rcases div_eq_zero_iff.1 hK0 with h1 | h1
    · linarith
    · exact absurd h1 hs
  unfold invForm at hi
  set r := residual D L u q dual K
  have hx : r .west ^ 2 - r .west * r .east + r .east ^ 2 = 0 := by
    nlinarith [sq_nonneg (r .west - r .east), sq_nonneg (r .west), sq_nonneg (r .east),
      sq_nonneg (r .south - r .north), sq_nonneg (r .south), sq_nonneg (r .north)]
  have hy : r .south ^ 2 - r .south * r .north + r .north ^ 2 = 0 := by linarith
  obtain ⟨h1, h2⟩ := NineCell.Octree.DualGap.axis_terms_zero hx
  obtain ⟨h3, h4⟩ := NineCell.Octree.DualGap.axis_terms_zero hy
  cases s <;> assumption

/-- Planar potential test: on a list without repeated cells, let a planar strong dual have gap
zero at `u` and target `q`, and let `c` be strongly tied and zero on every side meeting no cell of
`L`. Then the potentials weighted by the integrated divergence of `c` sum to minus the mass
pairing of `u - q` with `c`. -/
theorem planar_potential_test {D : ℕ} {L : List Cell} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u q c : Field} (hgap : gap D L u q dual = 0)
    (hc : Strong D L c) (hb : ∀ K ∈ L, ∀ s, Boundary D L K s → c K s = 0) :
    ∑ K ∈ L.toFinset, dual.potential K * rate c K =
      -(L.map fun K => ∑ s : Side,
        side K ^ 2 * (2 * (u K s - q K s) + (u K (opposite s) - q K (opposite s))) / 6 *
          c K s).sum := by
  have htr := trace_pairing_eq_zero_of_levelTied (squareIncidence D) hdual
    (fun K hK M hM s ha => hc K (List.mem_toFinset.1 hK) M (List.mem_toFinset.1 hM) s ha)
    (fun K hK s hB => hb K (List.mem_toFinset.1 hK) s (boundary_iff.1 hB))
  have hp := pairing_eq_rate_sub hnd dual c (D := D)
  rw [htr, sub_zero] at hp
  rw [← hp, pairing, ← list_sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro K hK
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := planar_residual_eq_zero hgap hK s
  unfold DualGap.residual at this
  rw [show dualSlot D L dual K s = -(side K ^ 2 * (2 * (u K s - q K s) +
    (u K (opposite s) - q K (opposite s))) / 6) by linarith]
  ring

/-- An integral target on `sevenMesh` at which zero is the strong optimum. -/
def planarTarget : Field := table
  [((⟨1, 0, 0⟩, .west), 1), ((⟨2, 2, 0⟩, .east), -1), ((⟨2, 2, 0⟩, .south), 6),
   ((⟨2, 2, 0⟩, .north), -3), ((⟨2, 2, 1⟩, .south), -1)]

/-- A planar strong dual; its gap `0` at zero and `planarTarget` is `planar_facts`. -/
def planarDual : Dual where
  potential := cellTable
    [(⟨2, 2, 0⟩, -5 / 48), (⟨2, 3, 0⟩, -1 / 48), (⟨2, 3, 1⟩, -1 / 48), (⟨2, 2, 1⟩, -1 / 48)]
  trace := table
    [((⟨1, 0, 0⟩, .west), 1 / 6), ((⟨2, 2, 0⟩, .west), -7 / 48), ((⟨2, 2, 0⟩, .east), -1 / 48),
     ((⟨2, 2, 0⟩, .south), 13 / 48), ((⟨2, 2, 0⟩, .north), -5 / 48),
     ((⟨2, 3, 0⟩, .west), -1 / 48), ((⟨2, 3, 0⟩, .east), -1 / 48),
     ((⟨2, 3, 0⟩, .south), -1 / 48), ((⟨2, 3, 0⟩, .north), -1 / 48),
     ((⟨2, 3, 1⟩, .west), -1 / 48), ((⟨2, 3, 1⟩, .east), -1 / 48),
     ((⟨2, 3, 1⟩, .south), -1 / 48), ((⟨2, 3, 1⟩, .north), -1 / 48),
     ((⟨2, 2, 1⟩, .west), -1 / 48), ((⟨2, 2, 1⟩, .east), -1 / 48),
     ((⟨2, 2, 1⟩, .south), -5 / 48), ((⟨2, 2, 1⟩, .north), 1 / 48)]

/-- Unit flow from `(1,0,0)` through its hanging east side into `(2,2,0)` and `(2,2,1)`, and on
from `(2,2,0)` into `(2,2,1)`. -/
def planarFlow : Field := table
  [((⟨1, 0, 0⟩, .east), 1), ((⟨2, 2, 0⟩, .west), 1), ((⟨2, 2, 1⟩, .west), 1),
   ((⟨2, 2, 0⟩, .north), 1), ((⟨2, 2, 1⟩, .south), 1)]

theorem planar_facts :
    sevenMesh.Nodup ∧ Strong 2 sevenMesh zeroField ∧ StrongDual 2 sevenMesh planarDual ∧
      gap 2 sevenMesh zeroField planarTarget planarDual = 0 ∧
      planarDual.potential ⟨1, 0, 0⟩ = 0 ∧ planarDual.potential ⟨2, 2, 1⟩ = -1 / 48 ∧
      Strong 2 sevenMesh planarFlow ∧
      (∀ K ∈ sevenMesh, ∀ s, Boundary 2 sevenMesh K s → planarFlow K s = 0) ∧
      rate planarFlow ⟨1, 0, 0⟩ = 1 / 2 ∧ rate planarFlow ⟨2, 2, 1⟩ = -1 / 2 ∧
      (∀ K ∈ sevenMesh.toFinset, K ≠ ⟨1, 0, 0⟩ ∧ K ≠ ⟨2, 2, 1⟩ → rate planarFlow K = 0) ∧
      -(sevenMesh.map fun K => ∑ s : Side, side K ^ 2 *
        (2 * (zeroField K s - planarTarget K s) +
          (zeroField K (opposite s) - planarTarget K (opposite s))) / 6 * planarFlow K s).sum =
        1 / 96 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Plane. On `sevenMesh` (depth `2`) with the integral target `planarTarget`, zero has the least
mismatch among the strongly tied fields with its data, certified by `planarDual` with gap `0`;
every planar strong dual with gap `0` at zero has `potential (1,0,0) - potential (2,2,1) = 1/48`,
so none has its potentials on the cells of `sevenMesh` all in `c + ℤ/24`. -/
theorem scale_planar :
    gap 2 sevenMesh zeroField planarTarget planarDual = 0 ∧ StrongDual 2 sevenMesh planarDual ∧
      (∀ v, Strong 2 sevenMesh v → SameData 2 sevenMesh zeroField v →
        energy sevenMesh zeroField planarTarget ≤ energy sevenMesh v planarTarget) ∧
      ∀ dual, StrongDual 2 sevenMesh dual → gap 2 sevenMesh zeroField planarTarget dual = 0 →
        dual.potential ⟨1, 0, 0⟩ - dual.potential ⟨2, 2, 1⟩ = 1 / 48 ∧
        ¬ ∃ c : ℚ, ∀ K ∈ sevenMesh, ∃ z : ℤ, dual.potential K = c + z / 24 := by
  obtain ⟨hnd, hz, hsd, hg, -, -, hc, hb, r1, r2, r0, hm⟩ := planar_facts
  refine ⟨hg, hsd, fun v hv hs => energy_le_of_gap_eq_zero_strong hnd hsd hz hv hs hg,
    fun dual hd hgd => ?_⟩
  have ht := planar_potential_test hnd hd hgd hc hb
  rw [hm, Finset.sum_eq_add ⟨1, 0, 0⟩ ⟨2, 2, 1⟩ (by decide)
    (fun K hK hne => by simp [r0 K hK hne]) (fun h => absurd (by decide) h)
    (fun h => absurd (by decide) h), r1, r2] at ht
  have hdiff : dual.potential ⟨1, 0, 0⟩ - dual.potential ⟨2, 2, 1⟩ = 1 / 48 := by linarith
  refine ⟨hdiff, fun ⟨c, hcz⟩ => ?_⟩
  obtain ⟨z1, h1⟩ := hcz ⟨1, 0, 0⟩ (by decide)
  obtain ⟨z2, h2⟩ := hcz ⟨2, 2, 1⟩ (by decide)
  have : ((z1 - z2 : ℤ) : ℚ) * 2 = 1 := by push_cast; linarith
  have h' : (z1 - z2) * 2 = 1 := by exact_mod_cast this
  omega

end Navier.HangingFaceFlux.Quadtree.DualGapScale

namespace Navier.HangingFaceFlux.NineCell.Octree.DualGap

open Cube

/-- An integral target on `oneRefined` at which zero is the strong optimum. -/
def scaleTarget : Flux := ftable
  [((⟨1, 0, 0, 0⟩, 0), -1), ((⟨2, 2, 0, 0⟩, 1), 3), ((⟨2, 2, 0, 0⟩, 2), -6),
   ((⟨2, 2, 0, 0⟩, 3), 6), ((⟨2, 2, 0, 0⟩, 4), -6), ((⟨2, 2, 0, 0⟩, 5), 6),
   ((⟨2, 3, 0, 0⟩, 4), 2), ((⟨2, 2, 0, 1⟩, 2), 2), ((⟨2, 3, 0, 1⟩, 4), -1),
   ((⟨2, 2, 1, 1⟩, 2), -1)]

/-- Trace values of `scaleDual` that differ from its default: `-1/96` on the level-two cubes and
`0` elsewhere. -/
def scaleTraceTable : List ((Cube × Fin 6) × ℚ) :=
  [((⟨1, 0, 0, 0⟩, 0), -1 / 6), ((⟨2, 2, 0, 0⟩, 0), 35 / 96), ((⟨2, 2, 0, 1⟩, 2), 5 / 32),
   ((⟨2, 2, 0, 1⟩, 3), -3 / 32), ((⟨2, 2, 1, 1⟩, 2), -3 / 32), ((⟨2, 2, 1, 1⟩, 3), 1 / 32),
   ((⟨2, 3, 0, 0⟩, 4), 5 / 32), ((⟨2, 3, 0, 0⟩, 5), -3 / 32), ((⟨2, 3, 0, 1⟩, 4), -3 / 32),
   ((⟨2, 3, 0, 1⟩, 5), 1 / 32)]

/-- A strong dual; its gap `0` at zero and `scaleTarget` is `scale_facts`. -/
def scaleDual : Dual where
  potential K := if K = ⟨2, 2, 0, 0⟩ then 23 / 96 else if K.l = 2 then -1 / 96 else 0
  trace K f := (scaleTraceTable.lookup (K, f)).getD (if K.l = 2 then -1 / 96 else 0)

/-- Unit flow from `(1,0,0,0)` through its hanging face into the four facing children of
`(1,1,0,0)`, and on inside that layer into `(2,2,1,0)`. -/
def scaleFlow : Flux := ftable
  [((⟨1, 0, 0, 0⟩, 1), 1), ((⟨2, 2, 0, 0⟩, 0), 1), ((⟨2, 2, 1, 0⟩, 0), 1),
   ((⟨2, 2, 0, 1⟩, 0), 1), ((⟨2, 2, 1, 1⟩, 0), 1), ((⟨2, 2, 0, 0⟩, 3), 2),
   ((⟨2, 2, 1, 0⟩, 2), 2), ((⟨2, 2, 1, 1⟩, 4), -1), ((⟨2, 2, 1, 0⟩, 5), -1),
   ((⟨2, 2, 0, 1⟩, 4), -1), ((⟨2, 2, 0, 0⟩, 5), -1)]

theorem scale_facts :
    oneRefined.Nodup ∧ Strong 2 oneRefined zeroFlux ∧ StrongDual 2 oneRefined scaleDual ∧
      gap 2 oneRefined zeroFlux scaleTarget scaleDual = 0 ∧
      Strong 2 oneRefined scaleFlow ∧
      (∀ K ∈ oneRefined, ∀ f, (cubeIncidence 2).Boundary oneRefined.toFinset K f →
        scaleFlow K f = 0) ∧
      rate scaleFlow ⟨1, 0, 0, 0⟩ = 1 / 4 ∧ rate scaleFlow ⟨2, 2, 1, 0⟩ = -1 / 4 ∧
      (∀ K ∈ oneRefined.toFinset, K ≠ ⟨1, 0, 0, 0⟩ ∧ K ≠ ⟨2, 2, 1, 0⟩ → rate scaleFlow K = 0) ∧
      -(oneRefined.map fun K => ∑ f, massSlot zeroFlux scaleTarget K f * scaleFlow K f).sum =
        1 / 384 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Octree. On `oneRefined` (depth `2`) with the integral target `scaleTarget`, zero has the
least mismatch among the strongly tied fields with its data, certified by `scaleDual` with gap
`0`; every strong dual with gap `0` at zero has
`potential (1,0,0,0) - potential (2,2,1,0) = 1/96`, so none has its potentials on the cubes of
`oneRefined` all in `c + ℤ/24`. -/
theorem scale_octree :
    gap 2 oneRefined zeroFlux scaleTarget scaleDual = 0 ∧ StrongDual 2 oneRefined scaleDual ∧
      (∀ v, Strong 2 oneRefined v → SameData 2 oneRefined zeroFlux v →
        energy oneRefined zeroFlux scaleTarget ≤ energy oneRefined v scaleTarget) ∧
      ∀ dual, StrongDual 2 oneRefined dual → gap 2 oneRefined zeroFlux scaleTarget dual = 0 →
        dual.potential ⟨1, 0, 0, 0⟩ - dual.potential ⟨2, 2, 1, 0⟩ = 1 / 96 ∧
        ¬ ∃ c : ℚ, ∀ K ∈ oneRefined, ∃ z : ℤ, dual.potential K = c + z / 24 := by
  obtain ⟨hnd, hz, hsd, hg, hc, hb, r1, r2, r0, hm⟩ := scale_facts
  refine ⟨hg, hsd, fun v hv hs => energy_le_of_gap_eq_zero_strong hnd hsd hz hv hs hg,
    fun dual hd hgd => ?_⟩
  have ht := potential_test hnd hd hgd hc hb
  rw [hm, Finset.sum_eq_add ⟨1, 0, 0, 0⟩ ⟨2, 2, 1, 0⟩ (by decide)
    (fun K hK hne => by simp [r0 K hK hne]) (fun h => absurd (by decide) h)
    (fun h => absurd (by decide) h), r1, r2] at ht
  have hdiff : dual.potential ⟨1, 0, 0, 0⟩ - dual.potential ⟨2, 2, 1, 0⟩ = 1 / 96 := by
    linarith
  refine ⟨hdiff, fun ⟨c, hcz⟩ => ?_⟩
  obtain ⟨z1, h1⟩ := hcz ⟨1, 0, 0, 0⟩ (by decide)
  obtain ⟨z2, h2⟩ := hcz ⟨2, 2, 1, 0⟩ (by decide)
  have : ((z1 - z2 : ℤ) : ℚ) * 4 = 1 := by push_cast; linarith
  have h' : (z1 - z2) * 4 = 1 := by exact_mod_cast this
  omega

end Navier.HangingFaceFlux.NineCell.Octree.DualGap
