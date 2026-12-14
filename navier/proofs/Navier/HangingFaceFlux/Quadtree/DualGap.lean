import Navier.HangingFaceFlux.Quadtree.DualGapPairing
import Navier.HangingFaceFlux.Quadtree.IntervalCover

/-! Exact primal-dual gap for RT₀ face fields on a cell list, in the rational model of `Flux` and
`Conservation`. The statements are about exact rational fields; they say nothing about
fixed-point words or a word-level verifier.

The mismatch `energy L u q` is the sum over `K ∈ L` of `(u_K - q_K)ᵀ M_K (u_K - q_K)` with the
cell mass `M_K = (h ^ 2 / 6) [[2, 1], [1, 2]]` per axis, `h = side K` (`bil_eq_sum_slot`). A
`Dual` carries a potential per cell and a trace per cell side. Its slot value (`dualSlot`) is
`sgn s * (h * potential K - traceFlux)`, with the integrated trace `traceFlux` of
`DualGapPairing`. The residual is `M_K e_K + dualSlot` with `e = u - q`, the leaf gap is its
`M_K⁻¹`-form (`leafGap_eq_massInv`, `bil_massInv`) and `gap` sums the leaf gaps over `L`.

* `energy_sub_gap_eq`, with no hypotheses: `energy - gap` is `-2 * pairing (u - q)` minus the
  `M⁻¹`-form of the dual slots.
* Strong class (`Strong` fields, `StrongDual`: traces equal across equal-level sides): on a list
  without repeated cells and for `SameData u v`, `energy u - gap u = energy v - gap v`, hence
  `energy u - gap u ≤ energy v`.
* Hanging-sum class (`HangingSum` fields, `HangingSumDual`: `Strong` traces): the same when the
  overlap lengths also satisfy `Incidence.Covers`.

The general theorems assume neither `Balanced` nor `Tiles`; a tiling gives both list hypotheses
(`tiles_nodup`, `covers_of_tiles`). -/

namespace Navier.HangingFaceFlux.Quadtree.DualGap

open RepairContract.OldOptimum (Side)
open Cell

/-- A potential per cell and a trace per cell side. -/
structure Dual where
  potential : Cell → ℚ
  trace : Field

theorem sum_side (f : Side → ℚ) :
    ∑ s : Side, f s = f .west + f .east + f .south + f .north := by
  rw [univ_side]; simp [add_assoc]

theorem list_sum_map_sub (L : List Cell) (f g : Cell → ℚ) :
    (L.map fun K => f K - g K).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-! ## Classes -/

/-- Hanging-sum class: the flux tie `FluxTied` and the equal-level tie `LevelTied` of
`squareIncidence D` on the cells of `L`. On a hanging face whose overlaps are the two fine halves
the flux tie reads `2 u_c = u₁ + u₂`. It is not `Weak`, whose tie has the factor two on every
side meeting a strictly finer leaf; the README states how the two relate. -/
def HangingSum (D : ℕ) (L : List Cell) (u : Field) : Prop :=
  (squareIncidence D).FluxTied L.toFinset u ∧ (squareIncidence D).LevelTied L.toFinset u

instance (D : ℕ) (L : List Cell) (u : Field) : Decidable (HangingSum D L u) := by
  unfold HangingSum; infer_instance

/-- Dual of the strong class: traces equal across every equal-level adjacency. The halves of a
hanging face are independent, and `traceFlux` never reads the coarse slot of a side all of whose
neighbours are finer. -/
def StrongDual (D : ℕ) (L : List Cell) (dual : Dual) : Prop :=
  (squareIncidence D).LevelTied L.toFinset dual.trace

instance (D : ℕ) (L : List Cell) (dual : Dual) : Decidable (StrongDual D L dual) := by
  unfold StrongDual; infer_instance

/-- Dual of the hanging-sum class: traces equal across every adjacency, one trace per hanging
face. -/
def HangingSumDual (D : ℕ) (L : List Cell) (dual : Dual) : Prop := Strong D L dual.trace

instance (D : ℕ) (L : List Cell) (dual : Dual) : Decidable (HangingSumDual D L dual) := by
  unfold HangingSumDual; infer_instance

/-! ## Residual and gap -/

/-- Dual part of the residual on slot `s` of `K`:
`sgn s * (side K * dual.potential K - traceFlux (squareIncidence D) L.toFinset dual.trace K s)`.
-/
def dualSlot (D : ℕ) (L : List Cell) (dual : Dual) (K : Cell) (s : Side) : ℚ :=
  sgn s * (side K * dual.potential K - traceFlux (squareIncidence D) L.toFinset dual.trace K s)

/-- Per-slot residual: `M_K (u_K - q_K)` plus the dual slot. -/
def residual (D : ℕ) (L : List Cell) (u q : Field) (dual : Dual) (K : Cell) (s : Side) : ℚ :=
  side K ^ 2 * (2 * (u K s - q K s) + (u K (opposite s) - q K (opposite s))) / 6 +
    dualSlot D L dual K s

/-- `h ^ 2 / 4` times the `M_K⁻¹`-form: per axis `a ^ 2 - a b + b ^ 2`. -/
def invForm (f : Side → ℚ) : ℚ :=
  f .west ^ 2 - f .west * f .east + f .east ^ 2 + f .south ^ 2 - f .south * f .north +
    f .north ^ 2

/-- `M_K⁻¹` applied to slot values. -/
def massInv (h : ℚ) (f : Side → ℚ) (s : Side) : ℚ := 2 * (2 * f s - f (opposite s)) / h ^ 2

/-- Per-leaf gap, the `M_K⁻¹`-form of the residual. -/
def leafGap (D : ℕ) (L : List Cell) (u q : Field) (dual : Dual) (K : Cell) : ℚ :=
  4 * invForm (residual D L u q dual K) / side K ^ 2

/-- The gap: leaf gaps summed over `L`, each cell counted as often as it occurs. -/
def gap (D : ℕ) (L : List Cell) (u q : Field) (dual : Dual) : ℚ :=
  (L.map (leafGap D L u q dual)).sum

/-- Dual slots paired with a field over `L`, each cell counted as often as it occurs. -/
def pairing (D : ℕ) (L : List Cell) (dual : Dual) (d : Field) : ℚ :=
  (L.map fun K => ∑ s : Side, dualSlot D L dual K s * d K s).sum

/-- The `M⁻¹`-form of the dual slots over `L`. -/
def dualNorm (D : ℕ) (L : List Cell) (dual : Dual) : ℚ :=
  (L.map fun K => 4 * invForm (dualSlot D L dual K) / side K ^ 2).sum

/-- The mismatch term of the residual is the mass-matrix action `M_K e`, the slot gradient of
half the cell mismatch `eᵀ M_K e`. -/
theorem bil_eq_sum_slot (h : ℚ) (e d : Side → ℚ) :
    h ^ 2 * bil e d = ∑ s : Side, h ^ 2 * (2 * e s + e (opposite s)) / 6 * d s := by
  simp only [bil, sum_side, opposite]; ring

/-- `massInv` inverts the cell form. -/
theorem bil_massInv {h : ℚ} (hh : h ≠ 0) (f g : Side → ℚ) :
    h ^ 2 * bil (massInv h f) g = ∑ s : Side, f s * g s := by
  simp only [bil, massInv, sum_side, opposite]; field_simp; ring

/-- The leaf gap is the residual paired with `M_K⁻¹` of itself. -/
theorem leafGap_eq_massInv (D : ℕ) (L : List Cell) (u q : Field) (dual : Dual) (K : Cell) :
    leafGap D L u q dual K =
      ∑ s : Side, residual D L u q dual K s * massInv (side K) (residual D L u q dual K) s := by
  simp only [leafGap, invForm, massInv, sum_side, opposite]; ring

theorem invForm_nonneg (f : Side → ℚ) : 0 ≤ invForm f := by
  unfold invForm
  nlinarith [sq_nonneg (f .west - f .east), sq_nonneg (f .south - f .north),
    sq_nonneg (f .west), sq_nonneg (f .east), sq_nonneg (f .south), sq_nonneg (f .north)]

theorem leafGap_nonneg (D : ℕ) (L : List Cell) (u q : Field) (dual : Dual) (K : Cell) :
    0 ≤ leafGap D L u q dual K := by
  unfold leafGap
  have := invForm_nonneg (residual D L u q dual K)
  positivity

theorem gap_nonneg (D : ℕ) (L : List Cell) (u q : Field) (dual : Dual) :
    0 ≤ gap D L u q dual :=
  List.sum_nonneg fun x hx => by
    obtain ⟨K, _, rfl⟩ := List.mem_map.1 hx
    exact leafGap_nonneg D L u q dual K

/-! ## The gap identity -/

/-- Completing the square on one cell. -/
theorem leaf_energy_sub_gap (D : ℕ) (L : List Cell) (u q : Field) (dual : Dual) (K : Cell) :
    side K ^ 2 * meanSq (fun s => u K s - q K s) - leafGap D L u q dual K =
      -2 * ∑ s : Side, dualSlot D L dual K s * (u K s - q K s) -
        4 * invForm (dualSlot D L dual K) / side K ^ 2 := by
  have hh : side K ≠ 0 := (side_pos K).ne'
  simp only [leafGap, residual, invForm, meanSq, sum_side, opposite]
  field_simp
  ring

theorem list_sum_eq_of_pointwise (L : List Cell) {a b c d : Cell → ℚ}
    (h : ∀ K, a K - b K = -2 * c K - d K) :
    (L.map a).sum - (L.map b).sum = -2 * (L.map c).sum - (L.map d).sum := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons, List.sum_cons]; linarith [h K]

/-- The gap identity, with no hypotheses: `energy - gap` is `-2 * pairing (u - q)` minus the
`M⁻¹`-form of the dual slots. -/
theorem energy_sub_gap_eq (D : ℕ) (L : List Cell) (u q : Field) (dual : Dual) :
    energy L u q - gap D L u q dual = -2 * pairing D L dual (u - q) - dualNorm D L dual :=
  list_sum_eq_of_pointwise L fun K => by
    rw [leaf_energy_sub_gap]
    rfl

theorem pairing_sub (D : ℕ) (L : List Cell) (dual : Dual) (f g : Field) :
    pairing D L dual (f - g) = pairing D L dual f - pairing D L dual g := by
  unfold pairing
  rw [← list_sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro K _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- Moving from `u` to `v` changes `energy - gap` by `-2 * pairing (v - u)`, with no
hypotheses. -/
theorem energy_sub_gap_sub (D : ℕ) (L : List Cell) (u v q : Field) (dual : Dual) :
    energy L v q - gap D L v q dual =
      energy L u q - gap D L u q dual - 2 * pairing D L dual (v - u) := by
  rw [energy_sub_gap_eq, energy_sub_gap_eq]
  have e : v - u = (v - q) - (u - q) := (sub_sub_sub_cancel_right v u q).symm
  rw [e, pairing_sub D L dual (v - q) (u - q)]
  ring

/-! ## The pairing on a leaf list -/

theorem boundary_iff {D : ℕ} {L : List Cell} {K : Cell} {s : Side} :
    (squareIncidence D).Boundary L.toFinset K s ↔ Boundary D L K s := by
  simp only [Incidence.Boundary, Boundary, List.mem_toFinset]
  rfl

/-- Without repeated cells the pairing is the sum of `potential K * rate d K` minus the sum of
`sgn s * traceFlux * d K s`. -/
theorem pairing_eq_rate_sub {D : ℕ} {L : List Cell} (hnd : L.Nodup) (dual : Dual) (d : Field) :
    pairing D L dual d = ∑ K ∈ L.toFinset, dual.potential K * rate d K -
      ∑ K ∈ L.toFinset, ∑ s : Side,
        sgn s * traceFlux (squareIncidence D) L.toFinset dual.trace K s * d K s := by
  unfold pairing
  rw [← List.sum_toFinset _ hnd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [rate_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [dualSlot]
  ring

theorem sameData_sub {D : ℕ} {L : List Cell} {u v : Field} (h : SameData D L u v) :
    (∀ K ∈ L, net (v - u) K = 0) ∧ ∀ K ∈ L, ∀ s, Boundary D L K s → (v - u) K s = 0 := by
  refine ⟨fun K hK => ?_, fun K hK s hs => ?_⟩
  · have := h.1 K hK
    simp only [net, Pi.sub_apply] at this ⊢
    linarith
  · simp only [Pi.sub_apply, h.2 K hK s hs, sub_self]

theorem pairing_eq_zero_of_kernel {D : ℕ} {L : List Cell} (hnd : L.Nodup) {dual : Dual}
    {d : Field} (hnet : ∀ K ∈ L, net d K = 0)
    (htr : ∑ K ∈ L.toFinset, ∑ s : Side,
      sgn s * traceFlux (squareIncidence D) L.toFinset dual.trace K s * d K s = 0) :
    pairing D L dual d = 0 := by
  rw [pairing_eq_rate_sub hnd, htr, sub_zero]
  exact Finset.sum_eq_zero fun K hK => by rw [rate, hnet K (List.mem_toFinset.1 hK)]; ring

/-! ## Strong class -/

/-- The lower bound `energy - gap` of a strong dual is the same at any two strongly tied fields
with the same data, on a list without repeated cells. -/
theorem lower_eq_of_strong {D : ℕ} {L : List Cell} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u v q : Field} (hu : Strong D L u) (hv : Strong D L v)
    (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual = energy L v q - gap D L v q dual := by
  obtain ⟨hnet, hb⟩ := sameData_sub hdata
  have hp : pairing D L dual (v - u) = 0 := by
    refine pairing_eq_zero_of_kernel hnd hnet ?_
    refine trace_pairing_eq_zero_of_levelTied (squareIncidence D) hdual
      (fun K hK M hM s ha => ?_) (fun K hK s hB => hb K (List.mem_toFinset.1 hK) s
        (boundary_iff.1 hB))
    simp only [Pi.sub_apply]
    rw [hu K (List.mem_toFinset.1 hK) M (List.mem_toFinset.1 hM) s ha,
      hv K (List.mem_toFinset.1 hK) M (List.mem_toFinset.1 hM) s ha]
  rw [energy_sub_gap_sub D L u v q dual, hp]
  ring

/-- Strong class. On a list without repeated cells, for a strongly tied `u`, a strong dual and
every strongly tied `v` with the data of `u`, `energy u - gap u ≤ energy v`. -/
theorem energy_sub_gap_le_of_strong {D : ℕ} {L : List Cell} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u v q : Field} (hu : Strong D L u) (hv : Strong D L v)
    (hdata : SameData D L u v) : energy L u q - gap D L u q dual ≤ energy L v q := by
  rw [lower_eq_of_strong hnd hdual hu hv hdata]
  linarith [gap_nonneg D L v q dual]

/-- The excess of `u` over every strongly tied competitor with its data is at most the gap. -/
theorem excess_le_gap_of_strong {D : ℕ} {L : List Cell} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u v q : Field} (hu : Strong D L u) (hv : Strong D L v)
    (hdata : SameData D L u v) : energy L u q - energy L v q ≤ gap D L u q dual := by
  linarith [energy_sub_gap_le_of_strong hnd hdual hu hv hdata (q := q)]

/-- Gap zero: `u` has the least mismatch among the strongly tied fields with its data. -/
theorem energy_le_of_gap_eq_zero_strong {D : ℕ} {L : List Cell} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u v q : Field} (hu : Strong D L u) (hv : Strong D L v)
    (hdata : SameData D L u v) (hgap : gap D L u q dual = 0) : energy L u q ≤ energy L v q := by
  linarith [energy_sub_gap_le_of_strong hnd hdual hu hv hdata (q := q)]

/-- `energy_sub_gap_le_of_strong` on a tiling. -/
theorem energy_sub_gap_le_of_tiles_strong {D : ℕ} {L : List Cell} (ht : Tiles D L)
    {dual : Dual} (hdual : StrongDual D L dual) {u v q : Field} (hu : Strong D L u)
    (hv : Strong D L v) (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual ≤ energy L v q :=
  energy_sub_gap_le_of_strong (tiles_nodup ht) hdual hu hv hdata

/-! ## Hanging-sum class -/

theorem carried_sub (u v : Field) (K : Cell) (s : Side) (M : Cell) :
    carried (v - u) K s M = carried v K s M - carried u K s M := by
  unfold carried; split_ifs <;> rfl

theorem hangingSum_sub {D : ℕ} {L : List Cell} {u v : Field} (hu : HangingSum D L u)
    (hv : HangingSum D L v) : HangingSum D L (v - u) := by
  refine ⟨fun K hK s hB => ?_, fun K hK M hM s ha hl => ?_⟩
  · simp only [Pi.sub_apply, carried_sub]
    rw [mul_sub, hv.1 K hK s hB, hu.1 K hK s hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    split_ifs <;> ring
  · simp only [Pi.sub_apply]
    rw [hu.2 K hK M hM s ha hl, hv.2 K hK M hM s ha hl]

/-- The lower bound `energy - gap` of a hanging-sum dual is the same at any two hanging-sum
fields with the same data, on a list without repeated cells whose overlap lengths satisfy
`Incidence.Covers`. -/
theorem lower_eq_of_hangingSum {D : ℕ} {L : List Cell} (hnd : L.Nodup)
    (hcov : (squareIncidence D).Covers L.toFinset) {dual : Dual}
    (hdual : HangingSumDual D L dual) {u v q : Field} (hu : HangingSum D L u)
    (hv : HangingSum D L v) (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual = energy L v q - gap D L v q dual := by
  obtain ⟨hnet, hb⟩ := sameData_sub hdata
  obtain ⟨hf, hl⟩ := hangingSum_sub hu hv
  have hp : pairing D L dual (v - u) = 0 :=
    pairing_eq_zero_of_kernel hnd hnet (trace_pairing_eq_zero_of_tied (squareIncidence D) hcov
      (fun K hK M hM s ha => hdual K (List.mem_toFinset.1 hK) M (List.mem_toFinset.1 hM) s ha)
      hf hl fun K hK s hB => hb K (List.mem_toFinset.1 hK) s (boundary_iff.1 hB))
  rw [energy_sub_gap_sub D L u v q dual, hp]
  ring

/-- Hanging-sum class. On a list without repeated cells whose overlap lengths satisfy
`Incidence.Covers`, for a hanging-sum `u`, a hanging-sum dual and every hanging-sum `v` with the
data of `u`, `energy u - gap u ≤ energy v`. -/
theorem energy_sub_gap_le_of_hangingSum {D : ℕ} {L : List Cell} (hnd : L.Nodup)
    (hcov : (squareIncidence D).Covers L.toFinset) {dual : Dual}
    (hdual : HangingSumDual D L dual) {u v q : Field} (hu : HangingSum D L u)
    (hv : HangingSum D L v) (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual ≤ energy L v q := by
  rw [lower_eq_of_hangingSum hnd hcov hdual hu hv hdata]
  linarith [gap_nonneg D L v q dual]

/-- The excess of `u` over every hanging-sum competitor with its data is at most the gap. -/
theorem excess_le_gap_of_hangingSum {D : ℕ} {L : List Cell} (hnd : L.Nodup)
    (hcov : (squareIncidence D).Covers L.toFinset) {dual : Dual}
    (hdual : HangingSumDual D L dual) {u v q : Field} (hu : HangingSum D L u)
    (hv : HangingSum D L v) (hdata : SameData D L u v) :
    energy L u q - energy L v q ≤ gap D L u q dual := by
  linarith [energy_sub_gap_le_of_hangingSum hnd hcov hdual hu hv hdata (q := q)]

/-- Gap zero: `u` has the least mismatch among the hanging-sum fields with its data. -/
theorem energy_le_of_gap_eq_zero_hangingSum {D : ℕ} {L : List Cell} (hnd : L.Nodup)
    (hcov : (squareIncidence D).Covers L.toFinset) {dual : Dual}
    (hdual : HangingSumDual D L dual) {u v q : Field} (hu : HangingSum D L u)
    (hv : HangingSum D L v) (hdata : SameData D L u v) (hgap : gap D L u q dual = 0) :
    energy L u q ≤ energy L v q := by
  linarith [energy_sub_gap_le_of_hangingSum hnd hcov hdual hu hv hdata (q := q)]

/-- `energy_sub_gap_le_of_hangingSum` on a tiling. -/
theorem energy_sub_gap_le_of_tiles_hangingSum {D : ℕ} {L : List Cell} (ht : Tiles D L)
    {dual : Dual} (hdual : HangingSumDual D L dual) {u v q : Field} (hu : HangingSum D L u)
    (hv : HangingSum D L v) (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual ≤ energy L v q :=
  energy_sub_gap_le_of_hangingSum (tiles_nodup ht) (covers_of_tiles ht) hdual hu hv hdata

/-! ## Inclusion of the classes -/

/-- Under `Incidence.Covers` a strongly tied field is in the hanging-sum class
(`fluxTied_of_strong`). -/
theorem hangingSum_of_strong {D : ℕ} {L : List Cell}
    (hcov : (squareIncidence D).Covers L.toFinset) {u : Field} (hu : Strong D L u) :
    HangingSum D L u :=
  fluxTied_of_strong (squareIncidence D) hcov fun K hK M hM s ha =>
    hu K (List.mem_toFinset.1 hK) M (List.mem_toFinset.1 hM) s ha

/-- A hanging-sum dual is a strong dual. -/
theorem strongDual_of_hangingSumDual {D : ℕ} {L : List Cell} {dual : Dual}
    (h : HangingSumDual D L dual) : StrongDual D L dual :=
  fun K hK M hM s ha _ => h K (List.mem_toFinset.1 hK) M (List.mem_toFinset.1 hM) s ha

/-- A hanging-sum dual bounds the excess over strongly tied competitors. On a list without
repeated cells whose overlap lengths satisfy `Incidence.Covers`, for a hanging-sum `u`, a
hanging-sum dual and every strongly tied `v` with the data of `u`,
`energy u - gap u ≤ energy v`. -/
theorem energy_sub_gap_le_strong_of_hangingSum {D : ℕ} {L : List Cell} (hnd : L.Nodup)
    (hcov : (squareIncidence D).Covers L.toFinset) {dual : Dual}
    (hdual : HangingSumDual D L dual) {u v q : Field} (hu : HangingSum D L u)
    (hv : Strong D L v) (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual ≤ energy L v q :=
  energy_sub_gap_le_of_hangingSum hnd hcov hdual hu (hangingSum_of_strong hcov hv) hdata

end Navier.HangingFaceFlux.Quadtree.DualGap
