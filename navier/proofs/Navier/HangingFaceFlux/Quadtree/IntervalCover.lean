import Navier.HangingFaceFlux.Quadtree.Conservation
import Navier.HangingFaceFlux.Quadtree.Charts

/-! Geometric coverage of the sides of `squareIncidence D`. For a cell of level at most `D` a side
is a run of unit segments of length `2 ^ (-D)` (`sideRun`), and a cell meeting it occupies a run
along the same axis. Pairwise disjoint runs whose overlap lengths add up to the side cover it. So
under `Separated D L` and every level at most `D` the length identity `Incidence.Covers` is
equivalent to `CoversGeometric`, and `Tiles D L` implies `Separated D L` and both. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)
open Cell Finset

/-! ## Counting -/

/-- Pairwise disjoint pieces of `T` whose sizes add up to the size of `T` fill `T`. -/
theorem biUnion_eq_of_pairwiseDisjoint_of_sum_card {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (piece : ι → Finset α) (T : Finset α) (hsub : ∀ i ∈ s, piece i ⊆ T)
    (hdisj : (s : Set ι).PairwiseDisjoint piece) (hsum : ∑ i ∈ s, #(piece i) = #T) :
    s.biUnion piece = T := by
  apply eq_of_subset_of_card_le (biUnion_subset.mpr hsub)
  rw [card_biUnion hdisj, hsum]

/-- The overlap of two runs of unit segments is a run. -/
theorem run_inter_run (a w c v : ℕ) :
    Ico a (a + w) ∩ Ico c (c + v) = Ico (max a c) (min (a + w) (c + v)) :=
  Ico_inter_Ico

/-- Its length is the saturating difference `min (a + w) (c + v) - max a c`. -/
theorem card_run_inter_run (a w c v : ℕ) :
    #(Ico a (a + w) ∩ Ico c (c + v)) = min (a + w) (c + v) - max a c := by
  rw [run_inter_run, Nat.card_Ico]

/-- The side is the run `[a, a + w)` and neighbour `i` occupies `[c i, c i + v i)`. If distinct
neighbours occupy disjoint runs and the overlap lengths add up to `w`, every unit segment of the
side lies in the run of some neighbour. -/
theorem side_covered {ι : Type*} (s : Finset ι) (a w : ℕ) (c v : ι → ℕ)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => Ico (c i) (c i + v i))
    (hsum : ∑ i ∈ s, (min (a + w) (c i + v i) - max a (c i)) = w) :
    ∀ t ∈ Ico a (a + w), ∃ i ∈ s, t ∈ Ico (c i) (c i + v i) := by
  have hfill : s.biUnion (fun i => Ico a (a + w) ∩ Ico (c i) (c i + v i)) = Ico a (a + w) := by
    apply biUnion_eq_of_pairwiseDisjoint_of_sum_card
    · intro i _
      exact inter_subset_left
    · intro i hi j hj hij
      exact (hdisj hi hj hij).mono inter_subset_right inter_subset_right
    · simp only [card_run_inter_run, hsum, Nat.card_Ico, Nat.add_sub_cancel_left]
  intro t ht
  rw [← hfill, mem_biUnion] at ht
  obtain ⟨i, hi, hti⟩ := ht
  exact ⟨i, hi, (mem_inter.mp hti).2⟩

/-- The converse count: if the runs are disjoint and every unit segment of the side lies in a
neighbour's run, the overlap lengths add up to the side. -/
theorem sum_overlap_eq_of_covered {ι : Type*} (s : Finset ι) (a w : ℕ) (c v : ι → ℕ)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => Ico (c i) (c i + v i))
    (hcover : ∀ t ∈ Ico a (a + w), ∃ i ∈ s, t ∈ Ico (c i) (c i + v i)) :
    ∑ i ∈ s, (min (a + w) (c i + v i) - max a (c i)) = w := by
  have hfill : s.biUnion (fun i => Ico a (a + w) ∩ Ico (c i) (c i + v i)) = Ico a (a + w) := by
    ext t
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨i, _, ht, _⟩
      exact ht
    · intro ht
      obtain ⟨i, hi, hti⟩ := hcover t ht
      exact ⟨i, hi, ht, hti⟩
  have hcard := congrArg card hfill
  rw [card_biUnion fun i hi j hj hij =>
    (hdisj hi hj hij).mono inter_subset_right inter_subset_right] at hcard
  simpa only [card_run_inter_run, Nat.card_Ico, Nat.add_sub_cancel_left] using hcard

/-! ## Runs of the unit-square incidence -/

/-- First unit coordinate of `M` along a side of orientation `s`: `y` for west and east, `x` for
south and north. -/
def tanStart (D : ℕ) (s : Side) (M : Cell) : ℕ :=
  match s with
  | .west | .east => M.y0 D
  | .south | .north => M.x0 D

/-- The unit segments that `M` spans along a side of orientation `s`, in units of `2 ^ (-D)`.
They are `M`'s physical extent only when `M.l ≤ D`. -/
def sideRun (D : ℕ) (s : Side) (M : Cell) : Finset ℕ :=
  Ico (tanStart D s M) (tanStart D s M + M.w D)

theorem overlapUnits_eq (D : ℕ) (K : Cell) (s : Side) (M : Cell) :
    overlapUnits D K s M = min (tanStart D s K + K.w D) (tanStart D s M + M.w D) -
      max (tanStart D s K) (tanStart D s M) := by
  cases s <;> rfl

/-- `overlapUnits` counts the unit segments shared by the two runs. -/
theorem overlapUnits_eq_card (D : ℕ) (K : Cell) (s : Side) (M : Cell) :
    overlapUnits D K s M = #(sideRun D s K ∩ sideRun D s M) := by
  rw [overlapUnits_eq, sideRun, sideRun, card_run_inter_run]

/-- `side_overlaps_disjoint_of_separated` as disjointness of runs. -/
theorem sideRun_disjoint_of_separated {D : ℕ} {L : List Cell} (hsep : Separated D L)
    {K M M' : Cell} {s : Side} (hM : M ∈ L) (hM' : M' ∈ L) (hne : M ≠ M')
    (h : SideAdj D K s M) (h' : SideAdj D K s M') :
    Disjoint (sideRun D s M) (sideRun D s M') := by
  have hd := side_overlaps_disjoint_of_separated hsep hM hM' hne h h'
  rw [sideRun, sideRun, disjoint_left]
  intro x hx hx'
  rw [mem_Ico] at hx hx'
  cases s <;> simp only [tanStart] at hd hx hx' <;> omega

/-- Geometric coverage for `squareIncidence D` on `S`: on every side of a member `K` of `S` that
meets a member of `S`, every unit segment of `K`'s run lies in the run of a member of `S` meeting
that side. Physical when every member has level at most `D`. -/
def CoversGeometric (D : ℕ) (S : Finset Cell) : Prop :=
  ∀ K ∈ S, ∀ s, ¬ (squareIncidence D).Boundary S K s →
    ∀ t ∈ sideRun D s K, ∃ M ∈ S, SideAdj D K s M ∧ t ∈ sideRun D s M

instance (D : ℕ) (S : Finset Cell) : Decidable (CoversGeometric D S) := by
  unfold CoversGeometric; infer_instance

/-- For `K.l ≤ D` the side length is `K.w D` units of `2 ^ (-D)`. -/
theorem side_eq_units {D : ℕ} {K : Cell} (h : K.l ≤ D) : side K = (K.w D : ℚ) / 2 ^ D := by
  have e : (2 : ℚ) ^ D = 2 ^ K.l * 2 ^ (D - K.l) := by rw [← pow_add]; congr 1; omega
  unfold side Cell.w
  rw [e]
  push_cast
  field_simp

/-- With `K.l ≤ D`, the length identity on side `s` of `K` is a count of unit segments. -/
theorem covers_side_iff {D : ℕ} (S : Finset Cell) {K : Cell} (h : K.l ≤ D) (s : Side) :
    (side K = ∑ M ∈ S, if (squareIncidence D).adj K s M then (squareIncidence D).ovl K s M
      else 0) ↔ ∑ M ∈ S with SideAdj D K s M, overlapUnits D K s M = K.w D := by
  rw [side_eq_units h, ← Finset.sum_filter]
  have e : ∑ M ∈ S with SideAdj D K s M, (squareIncidence D).ovl K s M =
      ((∑ M ∈ S with SideAdj D K s M, overlapUnits D K s M : ℕ) : ℚ) / 2 ^ D := by
    simp only [squareIncidence]
    push_cast
    rw [Finset.sum_div]
  change _ = ∑ M ∈ S with SideAdj D K s M, (squareIncidence D).ovl K s M ↔ _
  rw [e, div_left_inj' (by positivity), Nat.cast_inj, eq_comm]

/-- Under `Separated D L` the runs of the leaves meeting side `s` of `K` are pairwise disjoint. -/
theorem sideRun_pairwiseDisjoint {D : ℕ} {L : List Cell} (hsep : Separated D L) (K : Cell)
    (s : Side) :
    ((L.toFinset.filter (SideAdj D K s ·) : Finset Cell) : Set Cell).PairwiseDisjoint
      fun M => Ico (tanStart D s M) (tanStart D s M + M.w D) := by
  intro M hM M' hM' hne
  simp only [coe_filter, List.mem_toFinset, Set.mem_setOf_eq] at hM hM'
  exact sideRun_disjoint_of_separated hsep hM.1 hM'.1 hne hM.2 hM'.2

/-- Under `Separated D L` and every level at most `D`, the length identity `Covers` of
`squareIncidence D` on `L.toFinset` gives geometric coverage. -/
theorem covers_geometric_of_separated {D : ℕ} {L : List Cell} (hsep : Separated D L)
    (hlev : ∀ c ∈ L, c.l ≤ D) (hcov : (squareIncidence D).Covers L.toFinset) :
    CoversGeometric D L.toFinset := by
  intro K hK s hb t ht
  have hsum := (covers_side_iff L.toFinset (hlev K (List.mem_toFinset.1 hK)) s).1
    (hcov K hK s hb)
  simp only [overlapUnits_eq] at hsum
  obtain ⟨M, hM, hMt⟩ := side_covered _ _ _ _ _ (sideRun_pairwiseDisjoint hsep K s) hsum t ht
  rw [mem_filter] at hM
  exact ⟨M, hM.1, hM.2, hMt⟩

/-- The converse: under `Separated D L` and every level at most `D`, geometric coverage gives
`Covers`. -/
theorem covers_of_geometric_of_separated {D : ℕ} {L : List Cell} (hsep : Separated D L)
    (hlev : ∀ c ∈ L, c.l ≤ D) (hgeo : CoversGeometric D L.toFinset) :
    (squareIncidence D).Covers L.toFinset := by
  intro K hK s hb
  rw [covers_side_iff L.toFinset (hlev K (List.mem_toFinset.1 hK)) s]
  simp only [overlapUnits_eq]
  refine sum_overlap_eq_of_covered _ _ _ _ _ (sideRun_pairwiseDisjoint hsep K s) fun t ht => ?_
  obtain ⟨M, hM, ha, hMt⟩ := hgeo K hK s hb t ht
  exact ⟨M, mem_filter.2 ⟨hM, ha⟩, hMt⟩

/-- Under `Separated D L` and every level at most `D`, `Covers` and `CoversGeometric` agree. -/
theorem covers_iff_geometric_of_separated {D : ℕ} {L : List Cell} (hsep : Separated D L)
    (hlev : ∀ c ∈ L, c.l ≤ D) :
    (squareIncidence D).Covers L.toFinset ↔ CoversGeometric D L.toFinset :=
  ⟨covers_geometric_of_separated hsep hlev, covers_of_geometric_of_separated hsep hlev⟩

/-! ## Tilings -/

/-- A tiling is `Separated`: two overlapping leaves would share a unit square of the grid. -/
theorem separated_of_tiles {D : ℕ} {L : List Cell} (ht : Tiles D L) : Separated D L := by
  intro K hK M hM hne ho
  unfold Overlap at ho
  have := x0_add_w_le (ht.1 K hK).1 (ht.1 K hK).2.1
  have := y0_add_w_le (ht.1 K hK).1 (ht.1 K hK).2.2
  have := K.w_pos D
  have := M.w_pos D
  exact hne (tiles_unique ht hK hM (x := max (K.x0 D) (M.x0 D)) (y := max (K.y0 D) (M.y0 D))
    (by omega) (by omega) (by unfold Contains; omega) (by unfold Contains; omega))

/-- Of two distinct leaves of a tiling containing the unit squares `(x, y)` and `(x + 1, y)`, the
first ends and the second starts at `x + 1`. -/
theorem tiles_step_x {D : ℕ} {L : List Cell} (ht : Tiles D L) {A B : Cell} (hA : A ∈ L)
    (hB : B ∈ L) (hne : A ≠ B) {x y : ℕ} (hAc : Contains D A x y) (hBc : Contains D B (x + 1) y) :
    A.x0 D + A.w D = x + 1 ∧ B.x0 D = x + 1 := by
  have := x0_add_w_le (ht.1 B hB).1 (ht.1 B hB).2.1
  have := y0_add_w_le (ht.1 B hB).1 (ht.1 B hB).2.2
  unfold Contains at hAc hBc
  constructor
  · by_contra h
    exact hne (tiles_unique ht hA hB (x := x + 1) (y := y) (by omega) (by omega)
      (by unfold Contains; omega) (by unfold Contains; omega))
  · by_contra h
    exact hne (tiles_unique ht hA hB (x := x) (y := y) (by omega) (by omega)
      (by unfold Contains; omega) (by unfold Contains; omega))

/-- Of two distinct leaves of a tiling containing the unit squares `(x, y)` and `(x, y + 1)`, the
first ends and the second starts at `y + 1`. -/
theorem tiles_step_y {D : ℕ} {L : List Cell} (ht : Tiles D L) {A B : Cell} (hA : A ∈ L)
    (hB : B ∈ L) (hne : A ≠ B) {x y : ℕ} (hAc : Contains D A x y) (hBc : Contains D B x (y + 1)) :
    A.y0 D + A.w D = y + 1 ∧ B.y0 D = y + 1 := by
  have := x0_add_w_le (ht.1 B hB).1 (ht.1 B hB).2.1
  have := y0_add_w_le (ht.1 B hB).1 (ht.1 B hB).2.2
  unfold Contains at hAc hBc
  constructor
  · by_contra h
    exact hne (tiles_unique ht hA hB (x := x) (y := y + 1) (by omega) (by omega)
      (by unfold Contains; omega) (by unfold Contains; omega))
  · by_contra h
    exact hne (tiles_unique ht hA hB (x := x) (y := y) (by omega) (by omega)
      (by unfold Contains; omega) (by unfold Contains; omega))

/-- In a tiling, if side `s` of the leaf `K` meets the leaf `M`, every unit segment `t` of `K`'s
run lies in the run of a leaf meeting that side: the leaf containing the unit square just across
the side at `t`. -/
theorem tiles_across {D : ℕ} {L : List Cell} (ht : Tiles D L) {K M : Cell} (hK : K ∈ L)
    (hM : M ∈ L) {s : Side} (hadj : SideAdj D K s M) {t : ℕ} (htK : t ∈ sideRun D s K) :
    ∃ Q ∈ L, SideAdj D K s Q ∧ t ∈ sideRun D s Q := by
  have := x0_add_w_le (ht.1 K hK).1 (ht.1 K hK).2.1
  have := y0_add_w_le (ht.1 K hK).1 (ht.1 K hK).2.2
  have := x0_add_w_le (ht.1 M hM).1 (ht.1 M hM).2.1
  have := y0_add_w_le (ht.1 M hM).1 (ht.1 M hM).2.2
  have := K.w_pos D
  have := M.w_pos D
  cases s <;> simp only [SideAdj] at hadj <;> simp only [sideRun, tanStart, mem_Ico] at htK ⊢
  · obtain ⟨Q, hQ, hQc⟩ := tiles_cover ht (x := K.x0 D - 1) (y := t) (by omega) (by omega)
    have hne : Q ≠ K := by rintro rfl; unfold Contains at hQc; omega
    have e := (tiles_step_x ht hQ hK hne hQc (by
      rw [show K.x0 D - 1 + 1 = K.x0 D by omega]; unfold Contains; omega)).1
    unfold Contains at hQc
    exact ⟨Q, hQ, by simp only [SideAdj]; omega, by omega⟩
  · obtain ⟨Q, hQ, hQc⟩ := tiles_cover ht (x := K.x0 D + K.w D) (y := t) (by omega) (by omega)
    have hne : K ≠ Q := by rintro rfl; unfold Contains at hQc; omega
    have e := (tiles_step_x ht hK hQ hne (x := K.x0 D + K.w D - 1) (y := t)
      (by unfold Contains; omega)
      (by rw [show K.x0 D + K.w D - 1 + 1 = K.x0 D + K.w D by omega]; exact hQc)).2
    unfold Contains at hQc
    exact ⟨Q, hQ, by simp only [SideAdj]; omega, by omega⟩
  · obtain ⟨Q, hQ, hQc⟩ := tiles_cover ht (x := t) (y := K.y0 D - 1) (by omega) (by omega)
    have hne : Q ≠ K := by rintro rfl; unfold Contains at hQc; omega
    have e := (tiles_step_y ht hQ hK hne hQc (by
      rw [show K.y0 D - 1 + 1 = K.y0 D by omega]; unfold Contains; omega)).1
    unfold Contains at hQc
    exact ⟨Q, hQ, by simp only [SideAdj]; omega, by omega⟩
  · obtain ⟨Q, hQ, hQc⟩ := tiles_cover ht (x := t) (y := K.y0 D + K.w D) (by omega) (by omega)
    have hne : K ≠ Q := by rintro rfl; unfold Contains at hQc; omega
    have e := (tiles_step_y ht hK hQ hne (x := t) (y := K.y0 D + K.w D - 1)
      (by unfold Contains; omega)
      (by rw [show K.y0 D + K.w D - 1 + 1 = K.y0 D + K.w D by omega]; exact hQc)).2
    unfold Contains at hQc
    exact ⟨Q, hQ, by simp only [SideAdj]; omega, by omega⟩

/-- `Tiles D L` gives `CoversGeometric D L.toFinset`. -/
theorem coversGeometric_of_tiles {D : ℕ} {L : List Cell} (ht : Tiles D L) :
    CoversGeometric D L.toFinset := by
  intro K hK s hb t htK
  simp only [Incidence.Boundary, not_forall, not_not] at hb
  obtain ⟨M, hM, ha⟩ := hb
  obtain ⟨Q, hQ, hQa, hQt⟩ :=
    tiles_across ht (List.mem_toFinset.1 hK) (List.mem_toFinset.1 hM) ha htK
  exact ⟨Q, List.mem_toFinset.2 hQ, hQa, hQt⟩

/-- On a tiling the overlap lengths of every side of a leaf that meets a leaf sum to its length. -/
theorem covers_of_tiles {D : ℕ} {L : List Cell} (ht : Tiles D L) :
    (squareIncidence D).Covers L.toFinset :=
  covers_of_geometric_of_separated (separated_of_tiles ht) (fun c hc => (ht.1 c hc).1)
    (coversGeometric_of_tiles ht)

/-- H1 on a tiling. For `Tiles D L` and a field with `Strong D L u`, the outward fluxes of the
leaves sum to the outflow through the sides meeting no leaf. -/
theorem amount_rates_sum_eq_boundary_of_tiles {D : ℕ} {L : List Cell} (ht : Tiles D L)
    {u : Field} (hu : Strong D L u) :
    ∑ K ∈ L.toFinset, rate u K =
      ∑ K ∈ L.toFinset, ∑ s : Side, if Boundary D L K s then sgn s * side K * u K s else 0 := by
  obtain ⟨hf, hl⟩ := fluxTied_of_strong (squareIncidence D) (covers_of_tiles ht)
    fun K hK M hM s ha => hu K (List.mem_toFinset.1 hK) M (List.mem_toFinset.1 hM) s ha
  rw [amount_rates_sum_eq_boundary _ hf hl]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun s _ => if_congr ?_ rfl rfl
  simp only [Incidence.Boundary, Boundary, List.mem_toFinset]
  rfl

end Navier.HangingFaceFlux.Quadtree
