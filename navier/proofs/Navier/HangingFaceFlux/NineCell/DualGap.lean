import Navier.HangingFaceFlux.NineCell.DualGapPairing

/-! O1: exact primal-dual gap for RT₀ face fields on a list of octree leaves, the
three-dimensional lift of the planar `Quadtree.DualGap`. The statements are about exact rational
fields; they say nothing about fixed-point words.

The mismatch `energy L u q` of `Composition` is the sum over `K ∈ L` of
`(u_K - q_K)ᵀ M_K (u_K - q_K)` with the cube mass `M_K = (h ^ 3 / 6) [[2, 1], [1, 2]]` per axis,
`h = side K` (`slot_pairing_self`). A `Dual` carries a potential per cube and a trace per cube
face. Its slot value (`dualSlot`) is `sgn f * (h ^ 2 * potential K - traceFlux)`, with the
integrated trace `traceFlux` of `DualGapPairing` for `cubeIncidence D` on the cubes of `L`. The
residual is `M_K e_K + dualSlot` with `e = u - q`, the leaf gap is its `M_K⁻¹`-form
`4 * invForm r / h ^ 3` (`leafGap_eq_massInv`, `mass_massInv`), and `gap` sums the leaf gaps over
`L`. Against the plane, the cube mass carries `h ^ 3` for `h ^ 2`, the potential `h ^ 2` for `h`,
overlap areas replace overlap lengths, and the leaf gap divides by `h ^ 3` for `h ^ 2`.

* `energy_sub_gap_eq`, with no hypotheses: `energy - gap` is `-2 * pairing (u - q)` minus the
  `M⁻¹`-form of the dual slots.
* Strong class (`Strong` fields, `StrongDual`): on a list without repeated cubes and for
  `SameData D L u v`, `energy u - gap u = energy v - gap v`, hence `energy u - gap u ≤ energy v`.
* Hanging-sum class (`HangingSum` fields, `HangingSumDual`): the same when the overlap weights also
  satisfy `Incidence.Covers`.
* Gap zero pins every residual of a cube of `L` to zero (`residual_eq_zero_of_gap_eq_zero`). On a
  list without repeated cubes, for a strong dual with gap zero at `u` and `q` and a strongly tied
  `c` that vanishes on every face meeting no cube of `L`, the potentials weighted by `rate c` sum
  to minus the mass pairing of `u - q` with `c` (`potential_test`).

The general theorems assume no balance, no tiling and no level bound, and hold for every
resolution `D`; for cubes of level above `D` the overlap weights of `cubeIncidence D` are not the
geometric areas (`ovl_saturates`). `Tiles D L` bounds every level by `D` and gives the list
hypothesis `L.Nodup` (`tiles_nodup`). -/

namespace Navier.HangingFaceFlux.NineCell.Octree.DualGap

open Cube

/-- A potential per cube and a trace per cube face. -/
structure Dual where
  potential : Cube → ℚ
  trace : Flux

theorem list_sum_map_sub (L : List Cube) (f g : Cube → ℚ) :
    (L.map fun K => f K - g K).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem f00 : faceIx 0 0 = 0 := rfl
theorem f01 : faceIx 0 1 = 1 := rfl
theorem f10 : faceIx 1 0 = 2 := rfl
theorem f11 : faceIx 1 1 = 3 := rfl
theorem f20 : faceIx 2 0 = 4 := rfl
theorem f21 : faceIx 2 1 = 5 := rfl
theorem p0 : partner 0 = 1 := rfl
theorem p1 : partner 1 = 0 := rfl
theorem p2 : partner 2 = 3 := rfl
theorem p3 : partner 3 = 2 := rfl
theorem p4 : partner 4 = 5 := rfl
theorem p5 : partner 5 = 4 := rfl

/-! ## Classes -/

/-- Hanging-sum class: the flux tie `FluxTied` and the equal-level tie `LevelTied` of
`cubeIncidence D` on the cubes of `L`. On a face whose overlaps are four quarters of finer leaves
the flux tie reads `4 u_c = u₁ + u₂ + u₃ + u₄`. -/
def HangingSum (D : ℕ) (L : List Cube) (u : Flux) : Prop :=
  (cubeIncidence D).FluxTied L.toFinset u ∧ (cubeIncidence D).LevelTied L.toFinset u

instance (D : ℕ) (L : List Cube) (u : Flux) : Decidable (HangingSum D L u) := by
  unfold HangingSum; infer_instance

/-- Face-sum class: neighbours of equal level share their normal, and on a face of `K` that meets
a strictly finer leaf, four times `K`'s normal is the sum of the normals of the leaves of `L`
meeting that face. It agrees with `HangingSum` under `Incidence.Covers` and `QuarterFaces`
(`weak_iff_hangingSum`), and not on `jumpMesh` (`weak_ne_hangingSum_of_jump`). The predicate
itself does not assume balance. -/
def Weak (D : ℕ) (L : List Cube) (u : Flux) : Prop :=
  (cubeIncidence D).LevelTied L.toFinset u ∧
    ∀ K ∈ L, ∀ f, (∃ M ∈ L, FaceAdj D K f M ∧ K.l < M.l) →
      4 * u K f = ∑ M ∈ L.toFinset with FaceAdj D K f M, u M (partner f)

instance (D : ℕ) (L : List Cube) (u : Flux) : Decidable (Weak D L u) := by
  unfold Weak; infer_instance

/-- Dual of the strong class: traces equal across every equal-level adjacency. The quarters of a
hanging face are independent, and `traceFlux` never reads the coarse slot of a face all of whose
neighbours are finer. -/
def StrongDual (D : ℕ) (L : List Cube) (dual : Dual) : Prop :=
  (cubeIncidence D).LevelTied L.toFinset dual.trace

instance (D : ℕ) (L : List Cube) (dual : Dual) : Decidable (StrongDual D L dual) := by
  unfold StrongDual; infer_instance

/-- Dual of the hanging-sum class: traces equal across every adjacency, one trace per hanging
face. -/
def HangingSumDual (D : ℕ) (L : List Cube) (dual : Dual) : Prop := Strong D L dual.trace

instance (D : ℕ) (L : List Cube) (dual : Dual) : Decidable (HangingSumDual D L dual) := by
  unfold HangingSumDual; infer_instance

/-- Equal sources on every cube of `L` and equal normals on every face meeting no cube of `L`. -/
def SameData (D : ℕ) (L : List Cube) (u v : Flux) : Prop :=
  (∀ K ∈ L, net u K = net v K) ∧
    ∀ K ∈ L, ∀ f, (cubeIncidence D).Boundary L.toFinset K f → u K f = v K f

instance (D : ℕ) (L : List Cube) (u v : Flux) : Decidable (SameData D L u v) := by
  unfold SameData; infer_instance

/-! ## Residual and gap -/

/-- Dual part of the residual on slot `f` of `K`. -/
def dualSlot (D : ℕ) (L : List Cube) (dual : Dual) (K : Cube) (f : Fin 6) : ℚ :=
  sgn f * (side K ^ 2 * dual.potential K -
    traceFlux (cubeIncidence D) L.toFinset dual.trace K f)

/-- Mass part of the residual on slot `f` of `K`: `M_K (u_K - q_K)`. -/
def massSlot (u q : Flux) (K : Cube) (f : Fin 6) : ℚ :=
  side K ^ 3 * (2 * (u K f - q K f) + (u K (partner f) - q K (partner f))) / 6

/-- Per-slot residual: `M_K (u_K - q_K)` plus the dual slot. -/
def residual (D : ℕ) (L : List Cube) (u q : Flux) (dual : Dual) (K : Cube) (f : Fin 6) : ℚ :=
  massSlot u q K f + dualSlot D L dual K f

/-- `h ^ 3 / 4` times the `M_K⁻¹`-form: per axis `a ^ 2 - a b + b ^ 2`. -/
def invForm (r : Fin 6 → ℚ) : ℚ :=
  ∑ t : Fin 3, (r (faceIx t 0) ^ 2 - r (faceIx t 0) * r (faceIx t 1) + r (faceIx t 1) ^ 2)

/-- `M_K⁻¹` applied to slot values, for a cube of side `h ≠ 0` (`mass_massInv`); for `h = 0` it is
`0`, by division by zero. -/
def massInv (h : ℚ) (r : Fin 6 → ℚ) (f : Fin 6) : ℚ := 2 * (2 * r f - r (partner f)) / h ^ 3

/-- Per-leaf gap, the `M_K⁻¹`-form of the residual. -/
def leafGap (D : ℕ) (L : List Cube) (u q : Flux) (dual : Dual) (K : Cube) : ℚ :=
  4 * invForm (residual D L u q dual K) / side K ^ 3

/-- The gap: leaf gaps summed over `L`, each cube counted as often as it occurs. -/
def gap (D : ℕ) (L : List Cube) (u q : Flux) (dual : Dual) : ℚ :=
  (L.map (leafGap D L u q dual)).sum

/-- Dual slots paired with a field over `L`, each cube counted as often as it occurs. -/
def pairing (D : ℕ) (L : List Cube) (dual : Dual) (d : Flux) : ℚ :=
  (L.map fun K => ∑ f, dualSlot D L dual K f * d K f).sum

/-- The `M⁻¹`-form of the dual slots over `L`. -/
def dualNorm (D : ℕ) (L : List Cube) (dual : Dual) : ℚ :=
  (L.map fun K => 4 * invForm (dualSlot D L dual K) / side K ^ 3).sum

theorem side_ne_zero (K : Cube) : side K ≠ 0 := by unfold side; positivity

/-- The mass term of the residual is the slot gradient of half the cube mismatch: paired with
`e` itself, `(2 e_f + e_f') / 6` gives `cellSq e`. -/
theorem slot_pairing_self (e : Fin 6 → ℚ) :
    ∑ f, (2 * e f + e (partner f)) / 6 * e f = cellSq e := by
  simp only [cellSq, Fin.sum_univ_three, Fin.sum_univ_six, f00, f01, f10, f11, f20, f21, p0, p1,
    p2, p3, p4, p5]
  ring

/-- `massInv` inverts the cube mass. -/
theorem mass_massInv {h : ℚ} (hh : h ≠ 0) (r : Fin 6 → ℚ) (f : Fin 6) :
    h ^ 3 * (2 * massInv h r f + massInv h r (partner f)) / 6 = r f := by
  simp only [massInv, partner_partner]
  field_simp
  ring

/-- The leaf gap is the residual paired with `M_K⁻¹` of itself. -/
theorem leafGap_eq_massInv (D : ℕ) (L : List Cube) (u q : Flux) (dual : Dual) (K : Cube) :
    leafGap D L u q dual K =
      ∑ f, residual D L u q dual K f * massInv (side K) (residual D L u q dual K) f := by
  simp only [leafGap, invForm, massInv, Fin.sum_univ_three, Fin.sum_univ_six, f00, f01, f10, f11,
    f20, f21, p0, p1, p2, p3, p4, p5]
  ring

theorem invForm_nonneg (r : Fin 6 → ℚ) : 0 ≤ invForm r := by
  unfold invForm
  refine Finset.sum_nonneg fun t _ => ?_
  nlinarith [sq_nonneg (r (faceIx t 0) - r (faceIx t 1)), sq_nonneg (r (faceIx t 0)),
    sq_nonneg (r (faceIx t 1))]

theorem leafGap_nonneg (D : ℕ) (L : List Cube) (u q : Flux) (dual : Dual) (K : Cube) :
    0 ≤ leafGap D L u q dual K := by
  unfold leafGap
  have := invForm_nonneg (residual D L u q dual K)
  have : 0 < side K := by unfold side; positivity
  positivity

theorem gap_nonneg (D : ℕ) (L : List Cube) (u q : Flux) (dual : Dual) :
    0 ≤ gap D L u q dual :=
  List.sum_nonneg fun x hx => by
    obtain ⟨K, _, rfl⟩ := List.mem_map.1 hx
    exact leafGap_nonneg D L u q dual K

/-! ## The gap identity -/

/-- Completing the square on one cube of side `h`. -/
theorem leaf_identity {h : ℚ} (hh : h ≠ 0) (e d : Fin 6 → ℚ) :
    h ^ 3 * cellSq e - 4 * invForm (fun f => h ^ 3 * (2 * e f + e (partner f)) / 6 + d f) / h ^ 3 =
      -2 * ∑ f, d f * e f - 4 * invForm d / h ^ 3 := by
  simp only [cellSq, invForm, Fin.sum_univ_three, Fin.sum_univ_six, f00, f01, f10, f11, f20, f21,
    p0, p1, p2, p3, p4, p5]
  field_simp
  ring

/-- `leaf_identity` on cube `K`. -/
theorem leaf_energy_sub_gap (D : ℕ) (L : List Cube) (u q : Flux) (dual : Dual) (K : Cube) :
    side K ^ 3 * cellSq (fun f => u K f - q K f) - leafGap D L u q dual K =
      -2 * ∑ f, dualSlot D L dual K f * (u K f - q K f) -
        4 * invForm (dualSlot D L dual K) / side K ^ 3 :=
  leaf_identity (side_ne_zero K) _ _

theorem list_sum_eq_of_pointwise (L : List Cube) {a b c d : Cube → ℚ}
    (h : ∀ K, a K - b K = -2 * c K - d K) :
    (L.map a).sum - (L.map b).sum = -2 * (L.map c).sum - (L.map d).sum := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons, List.sum_cons]; linarith [h K]

/-- The gap identity, with no hypotheses: `energy - gap` is `-2 * pairing (u - q)` minus the
`M⁻¹`-form of the dual slots. -/
theorem energy_sub_gap_eq (D : ℕ) (L : List Cube) (u q : Flux) (dual : Dual) :
    energy L u q - gap D L u q dual = -2 * pairing D L dual (u - q) - dualNorm D L dual :=
  list_sum_eq_of_pointwise L fun K => by exact leaf_energy_sub_gap D L u q dual K

theorem pairing_sub (D : ℕ) (L : List Cube) (dual : Dual) (f g : Flux) :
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
theorem energy_sub_gap_sub (D : ℕ) (L : List Cube) (u v q : Flux) (dual : Dual) :
    energy L v q - gap D L v q dual =
      energy L u q - gap D L u q dual - 2 * pairing D L dual (v - u) := by
  rw [energy_sub_gap_eq, energy_sub_gap_eq]
  have e : v - u = (v - q) - (u - q) := (sub_sub_sub_cancel_right v u q).symm
  rw [e, pairing_sub D L dual (v - q) (u - q)]
  ring

/-! ## The pairing on a leaf list -/

/-- Without repeated cubes the pairing is the sum of `potential K * rate d K` minus the sum of
`sgn f * traceFlux * d K f`. -/
theorem pairing_eq_rate_sub {D : ℕ} {L : List Cube} (hnd : L.Nodup) (dual : Dual) (d : Flux) :
    pairing D L dual d = ∑ K ∈ L.toFinset, dual.potential K * rate d K -
      ∑ K ∈ L.toFinset, ∑ f,
        sgn f * traceFlux (cubeIncidence D) L.toFinset dual.trace K f * d K f := by
  unfold pairing
  rw [← List.sum_toFinset _ hnd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [rate_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [dualSlot]
  ring

theorem sameData_sub {D : ℕ} {L : List Cube} {u v : Flux} (h : SameData D L u v) :
    (∀ K ∈ L, net (v - u) K = 0) ∧
      ∀ K ∈ L, ∀ f, (cubeIncidence D).Boundary L.toFinset K f → (v - u) K f = 0 := by
  refine ⟨fun K hK => ?_, fun K hK f hf => ?_⟩
  · have := h.1 K hK
    simp only [net, Pi.sub_apply, Finset.sum_sub_distrib] at this ⊢
    linarith
  · simp only [Pi.sub_apply, h.2 K hK f hf, sub_self]

theorem pairing_eq_zero_of_kernel {D : ℕ} {L : List Cube} (hnd : L.Nodup) {dual : Dual}
    {d : Flux} (hnet : ∀ K ∈ L, net d K = 0)
    (htr : ∑ K ∈ L.toFinset, ∑ f,
      sgn f * traceFlux (cubeIncidence D) L.toFinset dual.trace K f * d K f = 0) :
    pairing D L dual d = 0 := by
  rw [pairing_eq_rate_sub hnd, htr, sub_zero]
  exact Finset.sum_eq_zero fun K hK => by rw [rate, hnet K (List.mem_toFinset.1 hK)]; ring

theorem strong_toFinset {D : ℕ} {L : List Cube} {u : Flux} (h : Strong D L u) :
    ∀ K ∈ L.toFinset, ∀ M ∈ L.toFinset, ∀ f, (cubeIncidence D).adj K f M →
      u K f = u M (partner f) :=
  fun K hK M hM f ha =>
    strong_iff.1 h K (List.mem_toFinset.1 hK) M (List.mem_toFinset.1 hM) f ha

/-! ## Strong class -/

/-- The lower bound `energy - gap` of a strong dual is the same at any two strongly tied fields
with the same data, on a list without repeated cubes. -/
theorem lower_eq_of_strong {D : ℕ} {L : List Cube} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u v q : Flux} (hu : Strong D L u) (hv : Strong D L v)
    (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual = energy L v q - gap D L v q dual := by
  obtain ⟨hnet, hb⟩ := sameData_sub hdata
  have hp : pairing D L dual (v - u) = 0 := by
    refine pairing_eq_zero_of_kernel hnd hnet ?_
    refine trace_pairing_eq_zero_of_levelTied (cubeIncidence D) hdual
      (fun K hK M hM f ha => ?_) (fun K hK f hB => hb K (List.mem_toFinset.1 hK) f hB)
    simp only [Pi.sub_apply]
    rw [strong_toFinset hu K hK M hM f ha, strong_toFinset hv K hK M hM f ha]
  rw [energy_sub_gap_sub D L u v q dual, hp]
  ring

/-- Strong class. On a list without repeated cubes, for a strongly tied `u`, a strong dual and
every strongly tied `v` with the data of `u`, `energy u - gap u ≤ energy v`. -/
theorem energy_sub_gap_le_of_strong {D : ℕ} {L : List Cube} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u v q : Flux} (hu : Strong D L u) (hv : Strong D L v)
    (hdata : SameData D L u v) : energy L u q - gap D L u q dual ≤ energy L v q := by
  rw [lower_eq_of_strong hnd hdual hu hv hdata]
  linarith [gap_nonneg D L v q dual]

/-- The excess of `u` over every strongly tied competitor with its data is at most the gap, on a
list without repeated cubes and for a strong dual. -/
theorem excess_le_gap_of_strong {D : ℕ} {L : List Cube} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u v q : Flux} (hu : Strong D L u) (hv : Strong D L v)
    (hdata : SameData D L u v) : energy L u q - energy L v q ≤ gap D L u q dual := by
  linarith [energy_sub_gap_le_of_strong hnd hdual hu hv hdata (q := q)]

/-- Gap zero for a strong dual on a list without repeated cubes: `u` has the least mismatch among
the strongly tied fields with its data. -/
theorem energy_le_of_gap_eq_zero_strong {D : ℕ} {L : List Cube} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u v q : Flux} (hu : Strong D L u) (hv : Strong D L v)
    (hdata : SameData D L u v) (hgap : gap D L u q dual = 0) : energy L u q ≤ energy L v q := by
  linarith [energy_sub_gap_le_of_strong hnd hdual hu hv hdata (q := q)]

/-! ## Hanging-sum class -/

theorem carried_sub (u v : Flux) (K : Cube) (f : Fin 6) (M : Cube) :
    carried (v - u) K f M = carried v K f M - carried u K f M := by
  unfold carried; split_ifs <;> rfl

theorem hangingSum_sub {D : ℕ} {L : List Cube} {u v : Flux} (hu : HangingSum D L u)
    (hv : HangingSum D L v) : HangingSum D L (v - u) := by
  refine ⟨fun K hK f hB => ?_, fun K hK M hM f ha hl => ?_⟩
  · simp only [Pi.sub_apply, carried_sub]
    rw [mul_sub, hv.1 K hK f hB, hu.1 K hK f hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    split_ifs <;> ring
  · simp only [Pi.sub_apply]
    rw [hu.2 K hK M hM f ha hl, hv.2 K hK M hM f ha hl]

/-- The lower bound `energy - gap` of a hanging-sum dual is the same at any two hanging-sum
fields with the same data, on a list without repeated cubes whose overlap weights satisfy
`Incidence.Covers`. -/
theorem lower_eq_of_hangingSum {D : ℕ} {L : List Cube} (hnd : L.Nodup)
    (hcov : (cubeIncidence D).Covers L.toFinset) {dual : Dual}
    (hdual : HangingSumDual D L dual) {u v q : Flux} (hu : HangingSum D L u)
    (hv : HangingSum D L v) (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual = energy L v q - gap D L v q dual := by
  obtain ⟨hnet, hb⟩ := sameData_sub hdata
  obtain ⟨hf, hl⟩ := hangingSum_sub hu hv
  have hp : pairing D L dual (v - u) = 0 :=
    pairing_eq_zero_of_kernel hnd hnet (trace_pairing_eq_zero_of_tied (cubeIncidence D) hcov
      (strong_toFinset hdual) hf hl fun K hK f hB => hb K (List.mem_toFinset.1 hK) f hB)
  rw [energy_sub_gap_sub D L u v q dual, hp]
  ring

/-- Hanging-sum class. On a list without repeated cubes whose overlap weights satisfy
`Incidence.Covers`, for a hanging-sum `u`, a hanging-sum dual and every hanging-sum `v` with the
data of `u`, `energy u - gap u ≤ energy v`. -/
theorem energy_sub_gap_le_of_hangingSum {D : ℕ} {L : List Cube} (hnd : L.Nodup)
    (hcov : (cubeIncidence D).Covers L.toFinset) {dual : Dual}
    (hdual : HangingSumDual D L dual) {u v q : Flux} (hu : HangingSum D L u)
    (hv : HangingSum D L v) (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual ≤ energy L v q := by
  rw [lower_eq_of_hangingSum hnd hcov hdual hu hv hdata]
  linarith [gap_nonneg D L v q dual]

/-- The excess of `u` over every hanging-sum competitor with its data is at most the gap, under
the hypotheses of `energy_sub_gap_le_of_hangingSum`. -/
theorem excess_le_gap_of_hangingSum {D : ℕ} {L : List Cube} (hnd : L.Nodup)
    (hcov : (cubeIncidence D).Covers L.toFinset) {dual : Dual}
    (hdual : HangingSumDual D L dual) {u v q : Flux} (hu : HangingSum D L u)
    (hv : HangingSum D L v) (hdata : SameData D L u v) :
    energy L u q - energy L v q ≤ gap D L u q dual := by
  linarith [energy_sub_gap_le_of_hangingSum hnd hcov hdual hu hv hdata (q := q)]

/-- Gap zero under the hypotheses of `energy_sub_gap_le_of_hangingSum`: `u` has the least
mismatch among the hanging-sum fields with its data. -/
theorem energy_le_of_gap_eq_zero_hangingSum {D : ℕ} {L : List Cube} (hnd : L.Nodup)
    (hcov : (cubeIncidence D).Covers L.toFinset) {dual : Dual}
    (hdual : HangingSumDual D L dual) {u v q : Flux} (hu : HangingSum D L u)
    (hv : HangingSum D L v) (hdata : SameData D L u v) (hgap : gap D L u q dual = 0) :
    energy L u q ≤ energy L v q := by
  linarith [energy_sub_gap_le_of_hangingSum hnd hcov hdual hu hv hdata (q := q)]

/-! ## Inclusion of the classes -/

/-- Under `Incidence.Covers` a strongly tied field is in the hanging-sum class. -/
theorem hangingSum_of_strong {D : ℕ} {L : List Cube}
    (hcov : (cubeIncidence D).Covers L.toFinset) {u : Flux} (hu : Strong D L u) :
    HangingSum D L u :=
  fluxTied_of_strong (cubeIncidence D) hcov (strong_toFinset hu)

/-- A hanging-sum dual is a strong dual. -/
theorem strongDual_of_hangingSumDual {D : ℕ} {L : List Cube} {dual : Dual}
    (h : HangingSumDual D L dual) : StrongDual D L dual :=
  fun K hK M hM f ha _ => strong_toFinset h K hK M hM f ha

/-! ## Gap zero -/

theorem axis_terms_zero {a b : ℚ} (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have h2 : a ^ 2 + b ^ 2 + (a - b) ^ 2 = 0 := by linear_combination 2 * h
  have ha : a ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg b, sq_nonneg (a - b)]) (sq_nonneg a)
  have hb : b ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg a, sq_nonneg (a - b)]) (sq_nonneg b)
  exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ha,
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb⟩

theorem eq_zero_of_invForm_eq_zero {r : Fin 6 → ℚ} (h : invForm r = 0) (f : Fin 6) : r f = 0 := by
  unfold invForm at h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by
    nlinarith [sq_nonneg (r (faceIx t 0) - r (faceIx t 1)), sq_nonneg (r (faceIx t 0)),
      sq_nonneg (r (faceIx t 1))]).1 h (axis f) (Finset.mem_univ _)
  obtain ⟨h0, h1⟩ := axis_terms_zero hall
  fin_cases f
  · exact h0
  · exact h1
  · exact h0
  · exact h1
  · exact h0
  · exact h1

theorem list_eq_zero_of_sum_eq_zero {L : List Cube} {g : Cube → ℚ} (h0 : ∀ K, 0 ≤ g K)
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

theorem list_sum_map_neg (L : List Cube) (g : Cube → ℚ) :
    (L.map fun K => -g K).sum = -(L.map g).sum := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Gap zero pins every residual of a cube of `L` to zero. -/
theorem residual_eq_zero_of_gap_eq_zero {D : ℕ} {L : List Cube} {u q : Flux} {dual : Dual}
    (h : gap D L u q dual = 0) {K : Cube} (hK : K ∈ L) (f : Fin 6) :
    residual D L u q dual K f = 0 := by
  have hK0 := list_eq_zero_of_sum_eq_zero (leafGap_nonneg D L u q dual) h K hK
  have hs : side K ^ 3 ≠ 0 := pow_ne_zero 3 (side_ne_zero K)
  unfold leafGap at hK0
  have hi : invForm (residual D L u q dual K) = 0 := by
    rcases div_eq_zero_iff.1 hK0 with h1 | h1
    · linarith
    · exact absurd h1 hs
  exact eq_zero_of_invForm_eq_zero hi f

/-- Potential test. On a list without repeated cubes, let a strong dual have gap zero at `u` and
target `q`, and let `c` be strongly tied and zero on every face meeting no cube of `L`. Then the
potentials weighted by the integrated divergence of `c` sum to minus the mass pairing of `u - q`
with `c`. -/
theorem potential_test {D : ℕ} {L : List Cube} (hnd : L.Nodup) {dual : Dual}
    (hdual : StrongDual D L dual) {u q c : Flux} (hgap : gap D L u q dual = 0)
    (hc : Strong D L c)
    (hb : ∀ K ∈ L, ∀ f, (cubeIncidence D).Boundary L.toFinset K f → c K f = 0) :
    ∑ K ∈ L.toFinset, dual.potential K * rate c K =
      -(L.map fun K => ∑ f, massSlot u q K f * c K f).sum := by
  have htr := trace_pairing_eq_zero_of_levelTied (cubeIncidence D) hdual (strong_toFinset hc)
    (fun K hK f hB => hb K (List.mem_toFinset.1 hK) f hB)
  have hp := pairing_eq_rate_sub hnd dual c (D := D)
  rw [htr, sub_zero] at hp
  rw [← hp, pairing, ← list_sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro K hK
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  have := residual_eq_zero_of_gap_eq_zero hgap hK f
  unfold residual at this
  rw [show dualSlot D L dual K f = -massSlot u q K f by linarith]
  ring

/-! ## Tilings -/

/-- A tiling has no repeated leaf: a repeated cube would contain its lower corner twice. -/
theorem tiles_nodup {D : ℕ} {L : List Cube} (ht : Tiles D L) : L.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro c
  by_contra hc
  have hmem : c ∈ L := List.count_pos_iff.1 (by omega)
  obtain ⟨hl, hi, hj, hk⟩ := ht.1 c hmem
  have hw : 0 < c.w D := Nat.two_pow_pos _
  have hpos : ∀ x : ℕ, x < 2 ^ c.l → x * c.w D < 2 ^ D := by
    intro x hx
    have : x * c.w D < 2 ^ c.l * 2 ^ (D - c.l) :=
      Nat.mul_lt_mul_of_pos_right hx hw
    rwa [← pow_add, Nat.add_sub_cancel' hl] at this
  have hin : Contains D c (c.pos D 0) (c.pos D 1) (c.pos D 2) := by
    simp only [Contains]; omega
  let P : Cube → Bool := fun d => decide (Contains D d (c.pos D 0) (c.pos D 1) (c.pos D 2))
  have h1 : (L.filter P).length = 1 :=
    ht.2 _ (show c.pos D 0 < 2 ^ D from hpos _ hi) _ (show c.pos D 1 < 2 ^ D from hpos _ hj) _
      (show c.pos D 2 < 2 ^ D from hpos _ hk)
  have hcnt : (L.filter P).count c = L.count c := List.count_filter (by simpa [P] using hin)
  have := List.count_le_length (a := c) (l := L.filter P)
  omega

/-- `energy_sub_gap_le_of_strong` on a tiling. -/
theorem energy_sub_gap_le_of_tiles_strong {D : ℕ} {L : List Cube} (ht : Tiles D L)
    {dual : Dual} (hdual : StrongDual D L dual) {u v q : Flux} (hu : Strong D L u)
    (hv : Strong D L v) (hdata : SameData D L u v) :
    energy L u q - gap D L u q dual ≤ energy L v q :=
  energy_sub_gap_le_of_strong (tiles_nodup ht) hdual hu hv hdata

end Navier.HangingFaceFlux.NineCell.Octree.DualGap
