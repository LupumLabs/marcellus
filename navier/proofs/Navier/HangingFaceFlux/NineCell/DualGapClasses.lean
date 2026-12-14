import Navier.HangingFaceFlux.NineCell.DualGapControls

/-! O2 and O4: the strong, hanging-sum and face-sum classes on octree leaves.

* `weak_iff_hangingSum`: under `Incidence.Covers` and `QuarterFaces` (every leaf meeting a face
  that meets a strictly finer leaf is one level finer and meets it in a quarter of the face area),
  `Weak` and `HangingSum` agree for every field. `oneRefined`, `checkerMesh` and `faceOnlyMesh`
  satisfy both hypotheses (`quarter_witnesses`); `faceOnlyMesh` is `Balanced 3 2` and not
  `Balanced 3 1`, and its leaves `(1,1,1,0)` and `(3,3,3,0)` are in edge contact
  (`faceOnlyMesh_spec`). On `jumpMesh`, a tiling with a level jump of two
  across a face, a field satisfies `Weak` and not `HangingSum` (`weak_ne_hangingSum_of_jump`).
* `optima_differ`: on `oneRefined`, the dipole `split` of a hanging face is a hanging-sum field
  with mismatch `0` against itself, and every strongly tied field with its data has mismatch at
  least `1/128`, certified by the strong dual `splitDual`. Every hanging-sum dual has gap at
  least `1/128` at every such strongly tied field, and `splitDual` fails the hanging-sum
  inequality (`split_strong_dual_control`). -/

namespace Navier.HangingFaceFlux.NineCell.Octree.DualGap

open Cube

theorem sameData_trans {D : ℕ} {L : List Cube} {u v w : Flux} (h1 : SameData D L u v)
    (h2 : SameData D L v w) : SameData D L u w :=
  ⟨fun K hK => (h1.1 K hK).trans (h2.1 K hK),
    fun K hK f hf => (h1.2 K hK f hf).trans (h2.2 K hK f hf)⟩

/-! ## Face-sum and hanging-sum ties -/

/-- On every face of a leaf that meets a strictly finer leaf of `L`, every leaf of `L` meeting
it is one level finer and has overlap weight a quarter of the face area. -/
def QuarterFaces (D : ℕ) (L : List Cube) : Prop :=
  ∀ K ∈ L, ∀ f, ∀ M ∈ L, FaceAdj D K f M → K.l < M.l → ∀ M' ∈ L, FaceAdj D K f M' →
    M'.l = K.l + 1 ∧ (cubeIncidence D).ovl K f M' = side K ^ 2 / 4

instance (D : ℕ) (L : List Cube) : Decidable (QuarterFaces D L) := by
  unfold QuarterFaces; infer_instance

/-- On a face meeting a strictly finer leaf, the flux sum under `QuarterFaces`. -/
theorem flux_sum_of_quarter {D : ℕ} {L : List Cube} (hq : QuarterFaces D L) (u : Flux)
    {K M : Cube} (hK : K ∈ L) (hM : M ∈ L) {f : Fin 6} (ha : FaceAdj D K f M) (hl : K.l < M.l) :
    (∑ M' ∈ L.toFinset, if (cubeIncidence D).adj K f M' then
        (cubeIncidence D).ovl K f M' * carried u K f M' else 0) =
      side K ^ 2 / 4 * ∑ M' ∈ L.toFinset with FaceAdj D K f M', u M' (partner f) := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M' hM' => ?_
  by_cases ha' : FaceAdj D K f M'
  · obtain ⟨hl', ho⟩ := hq K hK f M hM ha hl M' (List.mem_toFinset.1 hM') ha'
    have hc : carried u K f M' = u M' (partner f) := by
      unfold carried; rw [if_neg (by omega)]
    change (if FaceAdj D K f M' then _ else _) = _
    rw [if_pos ha', if_pos ha', ho, hc]
  · change (if FaceAdj D K f M' then _ else _) = _
    rw [if_neg ha', if_neg ha', mul_zero]

/-- On a face meeting no strictly finer leaf, the flux sum under `Incidence.Covers`. -/
theorem flux_sum_of_coarse {D : ℕ} {L : List Cube} (hcov : (cubeIncidence D).Covers L.toFinset)
    (u : Flux) {K : Cube} (hK : K ∈ L) {f : Fin 6}
    (hB : ¬ (cubeIncidence D).Boundary L.toFinset K f)
    (hno : ¬ ∃ M ∈ L, FaceAdj D K f M ∧ K.l < M.l) :
    (∑ M' ∈ L.toFinset, if (cubeIncidence D).adj K f M' then
        (cubeIncidence D).ovl K f M' * carried u K f M' else 0) = side K ^ 2 * u K f := by
  rw [hcov K (List.mem_toFinset.2 hK) f hB, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M' hM' => ?_
  by_cases ha' : (cubeIncidence D).adj K f M'
  · have hle : M'.l ≤ K.l := by
      by_contra h
      exact hno ⟨M', List.mem_toFinset.1 hM', ha', by omega⟩
    rw [if_pos ha', if_pos ha']
    unfold carried
    rw [if_pos hle]
  · rw [if_neg ha', if_neg ha', zero_mul]

/-- Under `Incidence.Covers` and `QuarterFaces`, `Weak` and `HangingSum` agree for every field. -/
theorem weak_iff_hangingSum {D : ℕ} {L : List Cube} (hcov : (cubeIncidence D).Covers L.toFinset)
    (hq : QuarterFaces D L) (u : Flux) : Weak D L u ↔ HangingSum D L u := by
  have hs : ∀ K : Cube, side K ^ 2 ≠ 0 := fun K => pow_ne_zero 2 (side_ne_zero K)
  constructor
  · rintro ⟨hl, hw⟩
    refine ⟨fun K hK f hB => ?_, hl⟩
    have hK' := List.mem_toFinset.1 hK
    by_cases hfin : ∃ M ∈ L, FaceAdj D K f M ∧ K.l < M.l
    · obtain ⟨M, hM, ha, hlt⟩ := hfin
      rw [flux_sum_of_quarter hq u hK' hM ha hlt, ← hw K hK' f ⟨M, hM, ha, hlt⟩]
      ring
    · rw [flux_sum_of_coarse hcov u hK' hB hfin]
  · rintro ⟨hf, hl⟩
    refine ⟨hl, fun K hK f ⟨M, hM, ha, hlt⟩ => ?_⟩
    have hB : ¬ (cubeIncidence D).Boundary L.toFinset K f :=
      fun h => h M (List.mem_toFinset.2 hM) ha
    have e := hf K (List.mem_toFinset.2 hK) f hB
    rw [flux_sum_of_quarter hq u hK hM ha hlt] at e
    have e' : side K ^ 2 * (4 * u K f) =
        side K ^ 2 * ∑ M' ∈ L.toFinset with FaceAdj D K f M', u M' (partner f) := by
      linear_combination 4 * e
    exact mul_left_cancel₀ (hs K) e'

/-- Level one with `(1,1,0,0)` refined; its faces toward `(1,0,0,0)`, `(1,1,1,0)` and
`(1,1,0,1)` hang. -/
def oneRefined : List Cube := refine (uniform 1) ⟨1, 1, 0, 0⟩

/-- Level one with `(1,1,0,0)` refined and then its child `(2,2,0,0)`, which faces `(1,0,0,0)`;
the face `(0, 1)` of `(1,0,0,0)` meets leaves of levels `2` and `3`. -/
def jumpMesh : List Cube := refine oneRefined ⟨2, 2, 0, 0⟩

/-- `checkerMesh` and `faceOnlyMesh` satisfy `Incidence.Covers` and `QuarterFaces`, and so does
`oneRefined`; `faceOnlyMesh` is not `Balanced 3 1` (`faceOnlyMesh_spec`). -/
theorem quarter_witnesses :
    (cubeIncidence 2).Covers oneRefined.toFinset ∧ QuarterFaces 2 oneRefined ∧
      (cubeIncidence 2).Covers checkerMesh.toFinset ∧ QuarterFaces 2 checkerMesh ∧
      (cubeIncidence 3).Covers faceOnlyMesh.toFinset ∧ QuarterFaces 3 faceOnlyMesh ∧
      ¬ Balanced 3 1 faceOnlyMesh := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, faceOnlyMesh_spec.2.2.2.1⟩ <;> decide +kernel

/-- On `faceOnlyMesh`, face-balanced and not edge-balanced, `Weak` and `HangingSum` agree for
every field. -/
theorem faceOnly_weak_iff (u : Flux) : Weak 3 faceOnlyMesh u ↔ HangingSum 3 faceOnlyMesh u :=
  weak_iff_hangingSum quarter_witnesses.2.2.2.2.1 quarter_witnesses.2.2.2.2.2.1 u

/-- Normal `1` on the face `(0, 1)` of `(1,0,0,0)`, `1` on the facing faces of the three
level-two leaves meeting it and `1/4` on those of the four level-three leaves. -/
def jumpFlow : Flux := ftable
  [((⟨1, 0, 0, 0⟩, 1), 1), ((⟨2, 2, 1, 0⟩, 0), 1), ((⟨2, 2, 0, 1⟩, 0), 1),
   ((⟨2, 2, 1, 1⟩, 0), 1), ((⟨3, 4, 0, 0⟩, 0), 1 / 4), ((⟨3, 4, 1, 0⟩, 0), 1 / 4),
   ((⟨3, 4, 0, 1⟩, 0), 1 / 4), ((⟨3, 4, 1, 1⟩, 0), 1 / 4)]

/-- Control: on `jumpMesh`, a tiling that is not `Balanced 3 2` and fails `QuarterFaces`,
`jumpFlow` is `Weak` (`4 * 1 = 3 * 1 + 4 * (1/4)`) and not `HangingSum`
(`(1/4) * 1 ≠ 3 * (1/16) + 4 * (1/64) * (1/4)`), although `Incidence.Covers` holds. -/
theorem weak_ne_hangingSum_of_jump :
    Tiles 3 jumpMesh ∧ ¬ Balanced 3 2 jumpMesh ∧ (cubeIncidence 3).Covers jumpMesh.toFinset ∧
      ¬ QuarterFaces 3 jumpMesh ∧ Weak 3 jumpMesh jumpFlow ∧ ¬ HangingSum 3 jumpMesh jumpFlow := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Strong and hanging-sum optima -/

/-- A dipole on the hanging face of `(1,0,0,0)`: normal `1` into `(2,2,0,0)` and out of
`(2,2,1,0)` across that face, closed through the face they share. -/
def split : Flux := ftable
  [((⟨2, 2, 0, 0⟩, 0), 1), ((⟨2, 2, 0, 0⟩, 3), 1), ((⟨2, 2, 1, 0⟩, 2), 1),
   ((⟨2, 2, 1, 0⟩, 0), -1)]

/-- Zero potentials and traces `1/16` and `-1/16` on the two slots of `split` facing
`(1,0,0,0)`. -/
def splitDual : Dual where
  potential _ := 0
  trace := ftable [((⟨2, 2, 0, 0⟩, 0), 1 / 16), ((⟨2, 2, 1, 0⟩, 0), -1 / 16)]

theorem split_facts :
    Tiles 2 oneRefined ∧ Balanced 2 0 oneRefined ∧ oneRefined.Nodup ∧
      HangingSum 2 oneRefined split ∧ ¬ Strong 2 oneRefined split ∧
      SameData 2 oneRefined split zeroFlux ∧ Strong 2 oneRefined zeroFlux ∧
      StrongDual 2 oneRefined splitDual ∧ ¬ HangingSumDual 2 oneRefined splitDual ∧
      energy oneRefined split split = 0 ∧ energy oneRefined zeroFlux split = 1 / 48 ∧
      gap 2 oneRefined zeroFlux split splitDual = 5 / 384 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- On `oneRefined` with target `split`, the strong and hanging-sum optima differ. `split` is a
hanging-sum field, not strongly tied, with mismatch `0`; every strongly tied field with the data
of `split` has mismatch at least `1/128`, by `splitDual` at the zero field; and every hanging-sum
dual has gap at least `1/128` at every such strongly tied field. -/
theorem optima_differ :
    Tiles 2 oneRefined ∧ Balanced 2 0 oneRefined ∧ HangingSum 2 oneRefined split ∧
      ¬ Strong 2 oneRefined split ∧ energy oneRefined split split = 0 ∧
      (∀ v, Strong 2 oneRefined v → SameData 2 oneRefined split v →
        1 / 128 ≤ energy oneRefined v split) ∧
      (∀ dual, HangingSumDual 2 oneRefined dual → ∀ v, Strong 2 oneRefined v →
        SameData 2 oneRefined split v → 1 / 128 ≤ gap 2 oneRefined v split dual) := by
  obtain ⟨ht, hb, hnd, hS, hnS, hd0, hz, hsd, -, e1, e2, g⟩ := split_facts
  have hcov := quarter_witnesses.1
  have hlow : ∀ v, Strong 2 oneRefined v → SameData 2 oneRefined split v →
      1 / 128 ≤ energy oneRefined v split := by
    intro v hv hdv
    have := energy_sub_gap_le_of_strong hnd hsd hz hv
      (sameData_trans ⟨fun K hK => (hd0.1 K hK).symm, fun K hK f hf => (hd0.2 K hK f hf).symm⟩
        hdv) (q := split)
    rw [e2, g] at this
    linarith
  refine ⟨ht, hb, hS, hnS, e1, hlow, fun dual hdual v hv hdv => ?_⟩
  have heq := lower_eq_of_hangingSum hnd hcov hdual hS (hangingSum_of_strong hcov hv) hdv
    (q := split)
  rw [e1] at heq
  linarith [hlow v hv hdv, gap_nonneg 2 oneRefined split split dual]

/-- Control: without `HangingSumDual` the hanging-sum inequality fails. `splitDual` is a strong
dual, not a hanging-sum dual; at the zero field, a hanging-sum field with the data of `split`,
`energy - gap = 1/48 - 5/384 = 1/128` exceeds the mismatch `0` of `split`. -/
theorem split_strong_dual_control :
    StrongDual 2 oneRefined splitDual ∧ ¬ HangingSumDual 2 oneRefined splitDual ∧
      HangingSum 2 oneRefined zeroFlux ∧ HangingSum 2 oneRefined split ∧
      SameData 2 oneRefined zeroFlux split ∧
      ¬ energy oneRefined zeroFlux split - gap 2 oneRefined zeroFlux split splitDual ≤
        energy oneRefined split split := by
  obtain ⟨-, -, -, hS, -, hd0, hz, hsd, hnsd, e1, e2, g⟩ := split_facts
  refine ⟨hsd, hnsd, hangingSum_of_strong quarter_witnesses.1 hz, hS,
    ⟨fun K hK => (hd0.1 K hK).symm, fun K hK f hf => (hd0.2 K hK f hf).symm⟩, ?_⟩
  rw [e1, e2, g]
  norm_num

end Navier.HangingFaceFlux.NineCell.Octree.DualGap
