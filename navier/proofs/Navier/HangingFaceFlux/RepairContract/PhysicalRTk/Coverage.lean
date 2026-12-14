import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Dimensions
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.TwoInterval

/-! Patch-level coverage obstruction at `k = 2`, `p = 4`, and instances of the five-cell scalar
dimension. `S_p` is the kernel of the five-cell continuity rows, with the fine traces on `x = 1`
tied to the restrictions of the coarse trace. One padded field of `V_2` has the two hanging-half
densities of `coverage_k2_p4_witness` as its only native defects and zero work against every
element of `S_4`, which proves failure of coverage at this order. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Matrix

/-- Continuity of a broken scalar across one interior face of the five cells. -/
inductive TiedRow
  | vtie (left right : ℕ) (half : Option ℕ) (m : ℕ)
  | hcont (below above m : ℕ)
  deriving DecidableEq

def TiedRow.entry : TiedRow → ℕ → ℕ → ℕ → ℚ
  | .vtie L R half m, ρ, e, d =>
      (if ρ = L then tieCoeff half d m else 0) - (if ρ = R ∧ e = 0 ∧ d = m then 1 else 0)
  | .hcont B A m, ρ, e, d =>
      (if ρ = B ∧ e = m then 1 else 0) - (if ρ = A ∧ d = 0 ∧ e = m then 1 else 0)

def tiedRows (p : ℕ) : List TiedRow :=
  five.vfaces.flatMap (fun f => (List.range (p + 1)).map fun m => TiedRow.vtie f.1 f.2.1 f.2.2 m) ++
    five.hfaces.flatMap (fun f => (List.range (p + 1)).map fun m => TiedRow.hcont f.1 f.2 m)

/-- The entry of a continuity row at a flat scalar index. -/
def tiedEnt (p : ℕ) (row : TiedRow) (j : ℕ) : ℚ :=
  match decodeScalar p j with
  | (ρ, e, d) => row.entry ρ e d

/-- `S_p = ker tiedMatrix p`: the coefficient model of continuous piecewise `Q_{p,p}` on the five
cells. -/
def tiedMatrix (p : ℕ) : Matrix (Fin (tiedRows p).length) (Fin (scalarSize 5 p)) ℚ :=
  listMatrix (tiedEnt p) (tiedRows p) (scalarSize 5 p)

/-- The monomial moment formula for `(ξ, ∇v)` of a field and a scalar monomial on one cell. -/
def pairEntry5 (r c a b r' e d : ℕ) : ℚ :=
  if r = r' then
    (if c = 0 then (if 1 ≤ e then five.hy r * e / ((a + e : ℚ) * (b + d + 1)) else 0)
      else (if 1 ≤ d then five.hx r * d / ((a + e + 1 : ℚ) * (b + d)) else 0))
  else 0

def pairMatrix5 (k p : ℕ) : Matrix (Fin (scalarSize 5 p)) (Fin (fieldSize five.rects.length k)) ℚ :=
  fun s j => match decodeField k j.val, decodeScalar p s.val with
    | (r, c, a, b), (ρ, e, d) => pairEntry5 r c a b ρ e d

theorem toVec_dotProduct {N : ℕ} (s : List (ℕ × ℚ)) (w : Fin N → ℚ) :
    toVec N s ⬝ᵥ w = (s.map fun cv => if h : cv.1 < N then cv.2 * w ⟨cv.1, h⟩ else 0).sum := by
  have h := mulVec_toVec (Matrix.of fun (_ : Unit) (j : Fin N) => w j) s ()
  rw [dotProduct_comm]
  simpa [mulVec, dotProduct] using h

set_option maxHeartbeats 0 in
def coverageFieldData : List (ℕ × ℚ) := [(4, 7/24), (5, 3/4), (6, -2), (17, -7/24), (18, -3/8), (19, 2/3), (32, 1/3), (36, -1/3), (49, 1/3), (66, -1), (70, 1), (80, 1/3), (83, -1/3)]

set_option maxHeartbeats 0 in
def coverageImageData : List (ℕ × ℚ) := [(1, -5/48), (2, -83/720), (3, -53/480), (4, -43/420), (6, -5/48), (7, -83/720), (8, -53/480), (9, -43/420), (11, -5/48), (12, -83/720), (13, -53/480), (14, -43/420), (16, -5/48), (17, -83/720), (18, -53/480), (19, -43/420), (21, -5/48), (22, -83/720), (23, -53/480), (24, -43/420), (26, 1/12), (27, 1/9), (28, 1/8), (29, 2/15), (30, 1/12), (31, 1/12), (32, 1/12), (33, 1/12), (34, 1/12), (35, 1/18), (36, 1/18), (37, 1/18), (38, 1/18), (39, 1/18), (40, 1/24), (41, 1/24), (42, 1/24), (43, 1/24), (44, 1/24), (45, 1/30), (46, 1/30), (47, 1/30), (48, 1/30), (49, 1/30), (51, 1/8), (52, 1/10), (53, 1/12), (54, 1/14), (55, -1/12), (60, -1/18), (65, -1/24), (70, -1/30)]

set_option maxHeartbeats 0 in
def coverageDefectData : List (ℕ × ℚ) := [(45, -1/24), (46, 3/8), (47, -1/2), (48, 1/6), (49, -5/8), (50, 1/2)]

set_option maxHeartbeats 0 in
def tied0Pivots : List (TiedRow × ℕ) :=
  [(.vtie 2 4 (none) 0, 2), (.vtie 0 2 (some 1) 0, 0), (.vtie 0 1 (some 0) 0, 1), (.vtie 1 3 (none) 0, 3)]

set_option maxHeartbeats 0 in
def tied0Data : List (List (ℕ × ℚ)) :=
  [[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)]]

set_option maxHeartbeats 0 in
def tied0FreeList : List ℕ := [4]

set_option maxHeartbeats 0 in
def tied1Pivots : List (TiedRow × ℕ) :=
  [(.vtie 0 2 (some 1) 0, 0), (.hcont 3 4 1, 14), (.vtie 2 4 (none) 0, 10), (.vtie 0 1 (some 0) 1, 5), (.vtie 1 3 (none) 1, 7), (.hcont 1 2 1, 6), (.vtie 0 1 (some 0) 0, 4), (.vtie 1 3 (none) 0, 12), (.vtie 0 2 (some 1) 1, 9), (.vtie 2 4 (none) 1, 11)]

set_option maxHeartbeats 0 in
def tied1Data : List (List (ℕ × ℚ)) :=
  [[(0, -1/2), (1, 1), (4, -1/2), (5, 1/2), (6, 1/2), (7, -1/2), (9, 1/2), (11, -1/2)], [(0, -1), (2, 1)], [(0, -1/2), (3, 1), (4, -1/2), (5, 1/2), (6, 1/2), (7, -1/2), (9, 1/2), (11, -1/2)], [(0, 1), (4, 1), (6, -1), (8, 1), (10, -1)], [(6, -1), (7, 1), (12, -1), (13, 1)], [(14, -1), (15, 1)],
    [(6, 1), (10, 1), (12, 1), (16, 1)], [(11, 1), (17, 1)], [(14, 1), (18, 1)], [(19, 1)]]

set_option maxHeartbeats 0 in
def tied1FreeList : List ℕ := [1, 2, 3, 8, 13, 15, 16, 17, 18, 19]

set_option maxHeartbeats 0 in
def tied4Pivots : List (TiedRow × ℕ) :=
  [(.vtie 0 2 (some 1) 0, 0), (.vtie 0 2 (some 1) 1, 51), (.vtie 0 2 (some 1) 2, 52), (.vtie 0 2 (some 1) 3, 53), (.hcont 3 4 4, 95), (.hcont 3 4 3, 90), (.hcont 3 4 2, 85), (.hcont 3 4 1, 80), (.vtie 2 4 (none) 0, 55), (.hcont 1 2 4, 45), (.hcont 1 2 3, 40), (.hcont 1 2 2, 35), (.vtie 0 1 (some 0) 4, 29), (.vtie 1 3 (none) 4, 34), (.vtie 0 1 (some 0) 3, 28), (.vtie 1 3 (none) 3, 33), (.vtie 0 1 (some 0) 2, 27), (.vtie 1 3 (none) 2, 32), (.vtie 0 1 (some 0) 1, 26), (.vtie 1 3 (none) 1, 31), (.hcont 1 2 1, 30), (.vtie 0 1 (some 0) 0, 25), (.vtie 1 3 (none) 0, 75), (.vtie 0 2 (some 1) 4, 54), (.vtie 2 4 (none) 4, 59), (.vtie 2 4 (none) 3, 58), (.vtie 2 4 (none) 2, 57), (.vtie 2 4 (none) 1, 56)]

set_option maxHeartbeats 0 in
def tied4Data : List (List (ℕ × ℚ)) :=
  [[(0, -1/2), (1, 1), (25, -1/2), (26, 1/2), (30, 1/2), (31, -1/2), (51, 1/2), (56, -1/2)], [(0, -1/4), (2, 1), (25, -1/4), (27, 1/4), (30, 1/4), (32, -1/4), (51, 1/2), (52, 1/4), (56, -1/2), (57, -1/4)], [(0, -1/8), (3, 1), (25, -1/8), (28, 1/8), (30, 1/8), (33, -1/8), (51, 3/8), (52, 3/8), (53, 1/8), (56, -3/8), (57, -3/8), (58, -1/8)], [(0, -1/16), (4, 1), (25, -1/16), (29, 1/16), (30, 1/16), (34, -1/16), (51, 1/4), (52, 3/8), (53, 1/4), (54, 1/16), (56, -1/4), (57, -3/8), (58, -1/4), (59, -1/16)], [(0, -1), (5, 1)], [(0, -1/2), (6, 1), (25, -1/2), (26, 1/2), (30, 1/2), (31, -1/2), (51, 1/2), (56, -1/2)],
    [(0, -1/4), (7, 1), (25, -1/4), (27, 1/4), (30, 1/4), (32, -1/4), (51, 1/2), (52, 1/4), (56, -1/2), (57, -1/4)], [(0, -1/8), (8, 1), (25, -1/8), (28, 1/8), (30, 1/8), (33, -1/8), (51, 3/8), (52, 3/8), (53, 1/8), (56, -3/8), (57, -3/8), (58, -1/8)], [(0, -1/16), (9, 1), (25, -1/16), (29, 1/16), (30, 1/16), (34, -1/16), (51, 1/4), (52, 3/8), (53, 1/4), (54, 1/16), (56, -1/4), (57, -3/8), (58, -1/4), (59, -1/16)], [(0, -1), (10, 1)], [(0, -1/2), (11, 1), (25, -1/2), (26, 1/2), (30, 1/2), (31, -1/2), (51, 1/2), (56, -1/2)], [(0, -1/4), (12, 1), (25, -1/4), (27, 1/4), (30, 1/4), (32, -1/4), (51, 1/2), (52, 1/4), (56, -1/2), (57, -1/4)],
    [(0, -1/8), (13, 1), (25, -1/8), (28, 1/8), (30, 1/8), (33, -1/8), (51, 3/8), (52, 3/8), (53, 1/8), (56, -3/8), (57, -3/8), (58, -1/8)], [(0, -1/16), (14, 1), (25, -1/16), (29, 1/16), (30, 1/16), (34, -1/16), (51, 1/4), (52, 3/8), (53, 1/4), (54, 1/16), (56, -1/4), (57, -3/8), (58, -1/4), (59, -1/16)], [(0, -1), (15, 1)], [(0, -1/2), (16, 1), (25, -1/2), (26, 1/2), (30, 1/2), (31, -1/2), (51, 1/2), (56, -1/2)], [(0, -1/4), (17, 1), (25, -1/4), (27, 1/4), (30, 1/4), (32, -1/4), (51, 1/2), (52, 1/4), (56, -1/2), (57, -1/4)], [(0, -1/8), (18, 1), (25, -1/8), (28, 1/8), (30, 1/8), (33, -1/8), (51, 3/8), (52, 3/8), (53, 1/8), (56, -3/8), (57, -3/8), (58, -1/8)],
    [(0, -1/16), (19, 1), (25, -1/16), (29, 1/16), (30, 1/16), (34, -1/16), (51, 1/4), (52, 3/8), (53, 1/4), (54, 1/16), (56, -1/4), (57, -3/8), (58, -1/4), (59, -1/16)], [(0, -1), (20, 1)], [(0, -1/2), (21, 1), (25, -1/2), (26, 1/2), (30, 1/2), (31, -1/2), (51, 1/2), (56, -1/2)], [(0, -1/4), (22, 1), (25, -1/4), (27, 1/4), (30, 1/4), (32, -1/4), (51, 1/2), (52, 1/4), (56, -1/2), (57, -1/4)], [(0, -1/8), (23, 1), (25, -1/8), (28, 1/8), (30, 1/8), (33, -1/8), (51, 3/8), (52, 3/8), (53, 1/8), (56, -3/8), (57, -3/8), (58, -1/8)], [(0, -1/16), (24, 1), (25, -1/16), (29, 1/16), (30, 1/16), (34, -1/16), (51, 1/4), (52, 3/8), (53, 1/4), (54, 1/16), (56, -1/4), (57, -3/8), (58, -1/4), (59, -1/16)],
    [(30, 1), (31, -1), (35, -1), (36, 1)], [(30, 1), (32, -1), (35, -1), (37, 1)], [(30, 1), (33, -1), (35, -1), (38, 1)], [(30, 1), (34, -1), (35, -1), (39, 1)], [(30, 1), (31, -1), (40, -1), (41, 1)], [(30, 1), (32, -1), (40, -1), (42, 1)],
    [(30, 1), (33, -1), (40, -1), (43, 1)], [(30, 1), (34, -1), (40, -1), (44, 1)], [(30, 1), (31, -1), (45, -1), (46, 1)], [(30, 1), (32, -1), (45, -1), (47, 1)], [(30, 1), (33, -1), (45, -1), (48, 1)], [(30, 1), (34, -1), (45, -1), (49, 1)],
    [(0, 1), (25, 1), (30, -1), (50, 1), (55, -1)], [(30, -1), (35, 1), (55, -1), (60, 1)], [(56, -1), (61, 1)], [(57, -1), (62, 1)], [(58, -1), (63, 1)], [(59, -1), (64, 1)],
    [(30, -1), (40, 1), (55, -1), (65, 1)], [(56, -1), (66, 1)], [(57, -1), (67, 1)], [(58, -1), (68, 1)], [(59, -1), (69, 1)], [(30, -1), (45, 1), (55, -1), (70, 1)],
    [(56, -1), (71, 1)], [(57, -1), (72, 1)], [(58, -1), (73, 1)], [(59, -1), (74, 1)], [(30, -1), (31, 1), (75, -1), (76, 1)], [(30, -1), (32, 1), (75, -1), (77, 1)],
    [(30, -1), (33, 1), (75, -1), (78, 1)], [(30, -1), (34, 1), (75, -1), (79, 1)], [(80, -1), (81, 1)], [(80, -1), (82, 1)], [(80, -1), (83, 1)], [(80, -1), (84, 1)],
    [(85, -1), (86, 1)], [(85, -1), (87, 1)], [(85, -1), (88, 1)], [(85, -1), (89, 1)], [(90, -1), (91, 1)], [(90, -1), (92, 1)],
    [(90, -1), (93, 1)], [(90, -1), (94, 1)], [(95, -1), (96, 1)], [(95, -1), (97, 1)], [(95, -1), (98, 1)], [(95, -1), (99, 1)],
    [(30, 1), (55, 1), (75, 1), (100, 1)], [(56, 1), (101, 1)], [(57, 1), (102, 1)], [(58, 1), (103, 1)], [(59, 1), (104, 1)], [(80, 1), (105, 1)],
    [(106, 1)], [(107, 1)], [(108, 1)], [(109, 1)], [(85, 1), (110, 1)], [(111, 1)],
    [(112, 1)], [(113, 1)], [(114, 1)], [(90, 1), (115, 1)], [(116, 1)], [(117, 1)],
    [(118, 1)], [(119, 1)], [(95, 1), (120, 1)], [(121, 1)], [(122, 1)], [(123, 1)],
    [(124, 1)]]

set_option maxHeartbeats 0 in
def tied4FreeList : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49, 50, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- At `p = 0`, `ker tiedMatrix 0` has dimension `1`. -/
theorem fiveScalar_finrank_zero : Module.finrank ℚ (LinearMap.ker (tiedMatrix 0).mulVecLin) = 1 :=
  finrank_ker_listMatrix _ _ _ 1 tied0Pivots (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun l => tied0Data.getD l.val []) (by decide +kernel)
    (fun l => ⟨tied0FreeList.getD l.val 0 % scalarSize 5 0, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- At `p = 1`, `ker tiedMatrix 1` has dimension `10`. -/
theorem fiveScalar_finrank_one : Module.finrank ℚ (LinearMap.ker (tiedMatrix 1).mulVecLin) = 10 :=
  finrank_ker_listMatrix _ _ _ 10 tied1Pivots (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun l => tied1Data.getD l.val []) (by decide +kernel)
    (fun l => ⟨tied1FreeList.getD l.val 0 % scalarSize 5 1, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tied4_rows_vanish : ∀ l : Fin 97, ∀ row ∈ tiedRows 4,
    sparseDot (tiedEnt 4) (scalarSize 5 4) row (tied4Data.getD l.val []) = 0 := by decide +kernel

/-- The identity block of the `S_4` family. -/
def tied4Free (l : Fin 97) : Fin (scalarSize 5 4) :=
  ⟨tied4FreeList.getD l.val 0 % scalarSize 5 4, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tied4_free : ∀ l l' : Fin 97,
    toVec (scalarSize 5 4) (tied4Data.getD l.val []) (tied4Free l') = if l = l' then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- At `p = 4`, `ker tiedMatrix 4` has dimension `97`. -/
theorem fiveScalar_finrank_four : Module.finrank ℚ (LinearMap.ker (tiedMatrix 4).mulVecLin) = 97 :=
  finrank_ker_listMatrix _ _ _ 97 tied4Pivots (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun l => tied4Data.getD l.val []) tied4_rows_vanish tied4Free tied4_free (by rfl)

/-- The padded coverage field of `V_2`. -/
def coverageField : Fin (fieldSize five.rects.length 2) → ℚ := toVec _ coverageFieldData

set_option maxRecDepth 100000 in
theorem coverageField_mem_rtSpace : coverageField ∈ rtSpace five 2 :=
  toVec_mem_ker (fieldEnt five 2) (padRows five.rects.length 2) _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The native defects of the coverage field: zero except on rows `45, …, 50`, with values the
coefficients of `coverageLower` (rows `45, 46, 47`) and `coverageUpper` (rows `48, 49, 50`). -/
theorem coverageField_defects :
    rowMatrix five 2 (nativeRows five 2) *ᵥ coverageField = sparse _ coverageDefectData ∧
      ∀ m : Fin 3, sparse (90 : ℕ) coverageDefectData ⟨45 + m.val, by omega⟩ = coverageLower m ∧
        sparse (90 : ℕ) coverageDefectData ⟨48 + m.val, by omega⟩ = coverageUpper m := by
  refine ⟨?_, by decide +kernel⟩
  funext i
  rw [coverageField, mulVec_toVec]
  revert i
  decide +kernel

/-- Rows `45, 46, 47` and `48, 49, 50` of `nativeRows five 2` are the tied hanging-face trace
rows of the lower and upper fine cells, degrees `0, 1, 2`. -/
theorem coverage_tie_rows (m : Fin 3) :
    (nativeRows five 2).getD (45 + m.val) (.pad 0 0 0 0) = .vtrace 0 1 (some 0) 0 m.val ∧
      (nativeRows five 2).getD (48 + m.val) (.pad 0 0 0 0) = .vtrace 0 2 (some 1) 0 m.val := by
  fin_cases m <;> exact ⟨rfl, rfl⟩

theorem coverageField_not_native : coverageField ∉ nativeKernel five 2 := by
  intro h
  rw [nativeKernel, padded, ker_fromRows] at h
  have h2 := (Submodule.mem_inf.mp h).2
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, coverageField_defects.1] at h2
  have := congrFun h2 (Fin.cast (by rfl : 90 = (nativeRows five 2).length) 45)
  revert this
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coverageField_image : pairMatrix5 2 4 *ᵥ coverageField = sparse _ coverageImageData := by
  funext s
  rw [coverageField, mulVec_toVec]
  revert s
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coverageImage_tests : ∀ l : Fin 97, toVec (scalarSize 5 4) (tied4Data.getD l.val []) ⬝ᵥ
    sparse _ coverageImageData = 0 := by
  intro l
  rw [toVec_dotProduct]
  revert l
  decide +kernel

/-- Instance `k = 2`, `p = 4` against coverage at `p = k+2`: a padded field of `rtSpace five 2`
outside `nativeKernel five 2` with zero `pairEntry5` work against every element of
`ker tiedMatrix 4`. The witness `coverageField` has the defects of `coverageField_defects`. -/
theorem coverage_k2_p4_patch :
    ∃ ξ ∈ rtSpace five 2, ξ ∉ nativeKernel five 2 ∧
      ∀ v ∈ LinearMap.ker (tiedMatrix 4).mulVecLin, v ⬝ᵥ (pairMatrix5 2 4 *ᵥ ξ) = 0 := by
  refine ⟨coverageField, coverageField_mem_rtSpace, coverageField_not_native, ?_⟩
  intro v hv
  have hK : ∀ l : Fin 97, tiedMatrix 4 *ᵥ toVec (scalarSize 5 4) (tied4Data.getD l.val []) = 0 :=
    fun l => LinearMap.mem_ker.mp (toVec_mem_ker (tiedEnt 4) (tiedRows 4) (scalarSize 5 4)
      (tied4Data.getD l.val []) (tied4_rows_vanish l))
  have hspan : Submodule.span ℚ (Set.range fun l : Fin 97 => toVec (scalarSize 5 4) (tied4Data.getD l.val [])) =
      LinearMap.ker (tiedMatrix 4).mulVecLin :=
    span_eq_ker_of_family _ _ hK tied4Free tied4_free fiveScalar_finrank_four
  rw [← hspan] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
  rw [coverageField_image, sum_dotProduct]
  apply Finset.sum_eq_zero
  intro l _
  rw [smul_dotProduct, coverageImage_tests, smul_zero]

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
