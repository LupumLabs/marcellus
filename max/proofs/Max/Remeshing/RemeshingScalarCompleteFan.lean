import Max.Remeshing.RemeshingScalarThreeStar
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Complete mean-eliminated spoke rows on a passive fan

Each sector has zero mean, and each spoke has both midpoint continuity and
matching integrated normal derivatives. The rim midpoint values are free and
are determined by the means. A common positive scalar factor cancels from the
homogeneous trace equations. The finite row argument uses the cyclic incidence,
the positive sector orientations, and the absolute dot product bound.
Extracting such a fan and finding supported dual cycles in an embedded disk
are separate topological obligations.
-/

namespace Max.RemeshingScalarCompleteFan

open Max.RemeshingWhitneyNoDwellGeometry (Point dot)
open Max.RemeshingScalarCycle (det)
open Max.RemeshingScalarAffine (PlaneAffine dot_self_pos eq_of_three_vertex_values positiveCone)
open Max.RemeshingScalarThreeStar (SpokeMatch)

set_option autoImplicit false

noncomputable section

/-- One unassembled spoke row, with the spoke's own value first and the rim last. -/
def localRow (A c D r s t : ℝ) : ℝ :=
  2 * (A * r - c * s + (c - A) * t) / D

def localDiagonal (A c D : ℝ) : ℝ := (4 * A - 2 * c) / D

def localNeighbor (A c D : ℝ) : ℝ := (2 * A - 4 * c) / D

theorem localRow_after_mean {A c D r s t : ℝ} (mean : r + s + t = 0) :
    localRow A c D r s t = localDiagonal A c D * r + localNeighbor A c D * s := by
  rw [show t = -r - s by linarith only [mean]]
  simp only [localRow, localDiagonal, localNeighbor, div_eq_mul_inv]
  ring

/-- For a counterclockwise cell, the unassembled spoke rows are the
integrated outward conormals of the affine piece in the two spoke directions. -/
theorem spokeTraces_eq_localRows {f : PlaneAffine} {p x y : Point}
    (orientation : 0 < det (x - p) (y - p)) :
    let u := x - p
    let v := y - p
    let r := f.midpoint p x
    let s := f.midpoint p y
    let t := f.midpoint x y
    f.trace p x = localRow (dot u u) (dot u v) (det u v) r s t ∧
      -f.trace p y = localRow (dot v v) (dot u v) (det u v) s r t := by
  intro u v r s t
  have dx : dot f.gradient u = 2 * (t - s) := by
    dsimp only [u, t, s]
    rw [← f.value_sub]
    simp only [PlaneAffine.midpoint]
    ring
  have dy : dot f.gradient v = 2 * (t - r) := by
    dsimp only [v, t, r]
    rw [← f.value_sub]
    simp only [PlaneAffine.midpoint]
    ring
  change 0 < det u v at orientation
  constructor
  · rw [f.trace_eq_det, localRow, eq_div_iff orientation.ne']
    change det f.gradient u * det u v = _
    calc
      _ = dot f.gradient u * dot u v - dot f.gradient v * dot u u := by
        simp only [det, dot]
        ring
      _ = _ := by rw [dx, dy]; ring
  · rw [f.trace_eq_det, localRow, eq_div_iff orientation.ne']
    change -det f.gradient v * det u v = _
    calc
      _ = dot f.gradient v * dot u v - dot f.gradient u * dot v v := by
        simp only [det, dot]
        ring
      _ = _ := by rw [dx, dy]; ring

/-- Nonnegative dot products at all three vertices imply the fan angle bound. -/
theorem dot_bound_of_nonobtuse {p x y : Point}
    (apex : 0 ≤ dot (x - p) (y - p))
    (first : 0 ≤ dot (p - x) (y - x))
    (second : 0 ≤ dot (p - y) (x - y)) :
    |dot (x - p) (y - p)| ≤ min (dot (x - p) (x - p)) (dot (y - p) (y - p)) := by
  rw [abs_of_nonneg apex, le_min_iff]
  have firstDot : dot (p - x) (y - x) =
      dot (x - p) (x - p) - dot (x - p) (y - p) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  have secondDot : dot (p - y) (x - y) =
      dot (y - p) (y - p) - dot (x - p) (y - p) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  exact ⟨by linarith only [firstDot, first], by linarith only [secondDot, second]⟩

private theorem exists_affine_of_values {p x y : Point} (nonparallel : det (x - p) (y - p) ≠ 0)
    (a b c : ℝ) : ∃ q : PlaneAffine, q.value p = a ∧ q.value x = b ∧ q.value y = c := by
  let u := x - p
  let v := y - p
  let D := det u v
  let g : Point := (((b - a) * v.2 - (c - a) * u.2) / D,
    ((c - a) * u.1 - (b - a) * v.1) / D)
  let q : PlaneAffine := ⟨g, a - dot g p⟩
  change D ≠ 0 at nonparallel
  have atApex : q.value p = a := by
    simp only [q, PlaneAffine.value, dot]
    ring
  have alongX : dot g u = b - a := by
    simp only [g, dot]
    field_simp [nonparallel]
    simp only [D, det]
    ring
  have alongY : dot g v = c - a := by
    simp only [g, dot]
    field_simp [nonparallel]
    simp only [D, det]
    ring
  refine ⟨q, atApex, ?_, ?_⟩
  · have dx := q.value_sub p x
    change _ = dot g u at dx
    linarith only [dx, atApex, alongX]
  · have dy := q.value_sub p y
    change _ = dot g v at dy
    linarith only [dy, atApex, alongY]

private theorem localDiagonal_pos {A c D : ℝ} (hA : 0 < A) (hD : 0 < D)
    (bound : |c| ≤ A) : 0 < localDiagonal A c D :=
  div_pos (by linarith only [hA, (abs_le.mp bound).2]) hD

private theorem localNeighbor_le {A c D : ℝ} (hD : 0 < D) (bound : |c| ≤ A) :
    |localNeighbor A c D| ≤ localDiagonal A c D := by
  rw [localNeighbor, localDiagonal, abs_div, abs_of_pos hD, div_le_div_iff_of_pos_right hD,
    abs_le]
  obtain ⟨lower, upper⟩ := abs_le.mp bound
  exact ⟨by linarith only [upper], by linarith only [lower]⟩

private theorem localNeighbor_lt {A c D : ℝ} (hD : 0 < D) (bound : |c| < A) :
    |localNeighbor A c D| < localDiagonal A c D := by
  rw [localNeighbor, localDiagonal, abs_div, abs_of_pos hD, div_lt_div_iff_of_pos_right hD,
    abs_lt]
  obtain ⟨lower, upper⟩ := abs_lt.mp bound
  exact ⟨by linarith only [upper], by linarith only [lower]⟩

private theorem gram_identity (u v : Point) :
    dot u u * dot v v = dot u v ^ 2 + det u v ^ 2 := by
  simp only [dot, det]
  ring

private theorem firstRay_norm_pos {u v : Point} (orientation : 0 < det u v) : 0 < dot u u := by
  apply dot_self_pos
  rintro rfl
  simp [det] at orientation

/-- An equality at one spoke of a nondegenerate cell forces a strict
absolute dot product bound at the other spoke. -/
private theorem strict_bound_at_second {u v : Point} (orientation : 0 < det u v)
    (equality : |dot u v| = dot u u) :
    |dot u v| < dot v v := by
  have square : dot u v ^ 2 = dot u u ^ 2 := by rw [← sq_abs (dot u v), equality]
  have product : dot u u * dot u u < dot u u * dot v v := by
    have gram := gram_identity u v
    rw [square, pow_two (dot u u)] at gram
    linarith only [gram, sq_pos_of_pos orientation]
  rw [equality]
  exact (mul_lt_mul_iff_of_pos_left (firstRay_norm_pos orientation)).mp product

/-- Sector `i` is oriented from the apex through vertex `i` and then vertex
`next i`. A permutation gives exactly one preceding sector for each spoke. -/
structure Fan (ι : Type*) where
  next : Equiv.Perm ι
  apex : Point
  vertex : ι → Point

namespace Fan

variable {ι : Type*} (f : Fan ι)

def ray (i : ι) : Point := f.vertex i - f.apex

def normSq (i : ι) : ℝ := dot (f.ray i) (f.ray i)

def inner (i : ι) : ℝ := dot (f.ray i) (f.ray (f.next i))

def area2 (i : ι) : ℝ := det (f.ray i) (f.ray (f.next i))

def diagonal (i : ι) : ℝ :=
  localDiagonal (f.normSq i) (f.inner i) (f.area2 i) +
    localDiagonal (f.normSq i) (f.inner (f.next.symm i)) (f.area2 (f.next.symm i))

def forward (i : ι) : ℝ := localNeighbor (f.normSq i) (f.inner i) (f.area2 i)

def backward (i : ι) : ℝ :=
  localNeighbor (f.normSq i) (f.inner (f.next.symm i)) (f.area2 (f.next.symm i))

/-- Both incident sectors contribute to the diagonal. The two neighboring
coefficients are taken from their respective sectors after mean elimination. -/
def reducedRow (r : ι → ℝ) (i : ι) : ℝ :=
  f.diagonal i * r i + f.forward i * r (f.next i) + f.backward i * r (f.next.symm i)

def reducedMatrix [DecidableEq ι] : Matrix ι ι ℝ :=
  fun i j => (if j = i then f.diagonal i else 0) +
    (if j = f.next i then f.forward i else 0) +
    (if j = f.next.symm i then f.backward i else 0)

theorem reducedMatrix_mulVec [Fintype ι] [DecidableEq ι] (r : ι → ℝ) :
    f.reducedMatrix.mulVec r = f.reducedRow r := by
  funext i
  simp only [reducedMatrix, reducedRow, Matrix.mulVec, dotProduct, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The row is the complete normal matching equation after eliminating the two
rim values from the corresponding cell means. -/
theorem reducedRow_eq_trace_sub {piece : ι → PlaneAffine}
    (orientation : ∀ i, 0 < f.area2 i)
    (means : ∀ i, (piece i).value f.apex + (piece i).value (f.vertex i) +
      (piece i).value (f.vertex (f.next i)) = 0)
    (midpoints : ∀ i, (piece (f.next.symm i)).midpoint f.apex (f.vertex i) =
      (piece i).midpoint f.apex (f.vertex i)) (i : ι) :
    f.reducedRow (fun j => (piece j).midpoint f.apex (f.vertex j)) i =
      (piece i).trace f.apex (f.vertex i) -
        (piece (f.next.symm i)).trace f.apex (f.vertex i) := by
  let r (i : ι) := (piece i).midpoint f.apex (f.vertex i)
  change f.reducedRow r i = _
  have sector (j : ι) :
      (piece j).trace f.apex (f.vertex j) =
        localDiagonal (f.normSq j) (f.inner j) (f.area2 j) * r j +
        localNeighbor (f.normSq j) (f.inner j) (f.area2 j) * r (f.next j) ∧
      -(piece j).trace f.apex (f.vertex (f.next j)) =
        localNeighbor (f.normSq (f.next j)) (f.inner j) (f.area2 j) * r j +
        localDiagonal (f.normSq (f.next j)) (f.inner j) (f.area2 j) * r (f.next j) := by
    have shared : (piece j).midpoint f.apex (f.vertex (f.next j)) = r (f.next j) := by
      simpa only [r, Equiv.symm_apply_apply] using midpoints (f.next j)
    have mean : r j + r (f.next j) + (piece j).midpoint (f.vertex j) (f.vertex (f.next j)) = 0 := by
      rw [← shared]
      simp only [r, PlaneAffine.midpoint]
      linarith only [means j]
    have traces := spokeTraces_eq_localRows (f := piece j) (orientation j)
    change _ = localRow (f.normSq j) (f.inner j) (f.area2 j) (r j)
        ((piece j).midpoint f.apex (f.vertex (f.next j))) _ ∧
      _ = localRow (f.normSq (f.next j)) (f.inner j) (f.area2 j)
        ((piece j).midpoint f.apex (f.vertex (f.next j))) (r j) _ at traces
    rw [shared, localRow_after_mean mean,
      localRow_after_mean (by linarith only [mean] : r (f.next j) + r j + _ = 0),
      add_comm (localDiagonal (f.normSq (f.next j)) (f.inner j) (f.area2 j) * r (f.next j))]
      at traces
    exact traces
  have outgoing := (sector i).1
  have incoming := (sector (f.next.symm i)).2
  rw [f.next.apply_symm_apply] at incoming
  unfold reducedRow diagonal forward backward
  linear_combination -outgoing - incoming

/-- Every vector in the reduced kernel comes from affine pieces with zero
means and both matching conditions on every spoke. The displayed rim values
are the values eliminated from the rows. -/
theorem exists_affine_of_reducedRows {r : ι → ℝ}
    (orientation : ∀ i, 0 < f.area2 i)
    (rows : ∀ i, f.reducedRow r i = 0) :
    ∃ piece : ι → PlaneAffine,
      (∀ i, (piece i).value f.apex + (piece i).value (f.vertex i) +
        (piece i).value (f.vertex (f.next i)) = 0) ∧
      (∀ i, SpokeMatch (piece (f.next.symm i)) (piece i) f.apex (f.vertex i)) ∧
      (∀ i, (piece i).midpoint f.apex (f.vertex i) = r i) ∧
      (∀ i, (piece i).midpoint (f.vertex i) (f.vertex (f.next i)) = -r i - r (f.next i)) := by
  have cells (i : ι) := exists_affine_of_values (orientation i).ne'
    (2 * (r i + r (f.next i))) (-2 * r (f.next i)) (-2 * r i)
  choose piece apexVal firstVal secondVal using cells
  have means (i : ι) : (piece i).value f.apex + (piece i).value (f.vertex i) +
      (piece i).value (f.vertex (f.next i)) = 0 := by
    rw [apexVal i, firstVal i, secondVal i]
    ring
  have first (i : ι) : (piece i).midpoint f.apex (f.vertex i) = r i := by
    rw [PlaneAffine.midpoint, apexVal i, firstVal i]
    ring
  have second (i : ι) : (piece i).midpoint f.apex (f.vertex (f.next i)) = r (f.next i) := by
    rw [PlaneAffine.midpoint, apexVal i, secondVal i]
    ring
  have midpoints (i : ι) : (piece (f.next.symm i)).midpoint f.apex (f.vertex i) =
      (piece i).midpoint f.apex (f.vertex i) := by
    simpa only [f.next.apply_symm_apply, first i] using second (f.next.symm i)
  refine ⟨piece, means, ?_, first, ?_⟩
  · intro i
    refine ⟨midpoints i, ?_⟩
    have row := f.reducedRow_eq_trace_sub orientation means midpoints i
    rw [funext first, rows i] at row
    linarith only [row]
  · intro i
    rw [PlaneAffine.midpoint, firstVal i, secondVal i]
    ring

private theorem abs_diag_mul_le {d b c x y z : ℝ} (diagonal_nonneg : 0 ≤ d)
    (row : d * x + b * y + c * z = 0) :
    d * |x| ≤ |b| * |y| + |c| * |z| := by
  calc
    d * |x| = |d * x| := by rw [abs_mul, abs_of_nonneg diagonal_nonneg]
    _ = |b * y + c * z| := by rw [show d * x = -(b * y + c * z) by linarith only [row], abs_neg]
    _ ≤ _ := by simpa only [abs_mul] using abs_add_le (b * y) (c * z)

/-- A complete fan with the absolute dot product bound has a trivial
homogeneous spoke kernel. At a maximum of the absolute radial value, both
incident sectors must attain local equality. The outgoing coefficient is
nonzero and its neighbor is strict in that same sector, which is impossible. -/
theorem reducedRows_zero [Fintype ι]
    (orientation : ∀ i, 0 < f.area2 i)
    (bound : ∀ i, |f.inner i| ≤ min (f.normSq i) (f.normSq (f.next i)))
    {r : ι → ℝ} (rows : ∀ i, f.reducedRow r i = 0) : r = 0 := by
  classical
  by_contra nonzero
  obtain ⟨k, hk⟩ := Function.ne_iff.mp nonzero
  obtain ⟨i, _, maximum⟩ := Finset.exists_max_image Finset.univ (fun j => |r j|)
    ⟨k, Finset.mem_univ k⟩
  have maximal (j : ι) : |r j| ≤ |r i| := maximum j (Finset.mem_univ j)
  have positive : 0 < |r i| := (abs_pos.mpr hk).trans_le (maximal k)
  have leftBound (j : ι) : |f.inner j| ≤ f.normSq j := (le_min_iff.mp (bound j)).1
  have rightBound (j : ι) : |f.inner (f.next.symm j)| ≤ f.normSq j := by
    simpa only [f.next.apply_symm_apply] using (le_min_iff.mp (bound (f.next.symm j))).2
  have outward (j : ι) : |f.forward j| ≤
      localDiagonal (f.normSq j) (f.inner j) (f.area2 j) :=
    localNeighbor_le (orientation j) (leftBound j)
  have inward (j : ι) : |f.backward j| ≤
      localDiagonal (f.normSq j) (f.inner (f.next.symm j)) (f.area2 (f.next.symm j)) :=
    localNeighbor_le (orientation (f.next.symm j)) (rightBound j)
  have rowEstimate (j : ι) : f.diagonal j * |r j| ≤
      |f.forward j| * |r (f.next j)| + |f.backward j| * |r (f.next.symm j)| := by
    have diagonal_nonneg : 0 ≤ f.diagonal j := (add_nonneg
      ((abs_nonneg _).trans (outward j)) ((abs_nonneg _).trans (inward j)))
    exact abs_diag_mul_le diagonal_nonneg (rows j)
  have maxRow (j : ι) (atMax : |r j| = |r i|) :
      f.diagonal j ≤ |f.forward j| + |f.backward j| := by
    apply (mul_le_mul_iff_of_pos_right positive).mp
    rw [← atMax, add_mul]
    exact (rowEstimate j).trans (add_le_add
      (mul_le_mul_of_nonneg_left (by rw [atMax]; exact maximal _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (by rw [atMax]; exact maximal _) (abs_nonneg _)))
  have outgoing_eq : |f.forward i| =
      localDiagonal (f.normSq i) (f.inner i) (f.area2 i) := by
    have weak := maxRow i rfl
    unfold diagonal at weak
    linarith only [weak, outward i, inward i]
  have outgoing_nonzero : f.forward i ≠ 0 := by
    apply abs_pos.mp
    rw [outgoing_eq]
    exact localDiagonal_pos (firstRay_norm_pos (orientation i)) (orientation i) (leftBound i)
  have atNext : |r (f.next i)| = |r i| := by
    refine le_antisymm (maximal _) ?_
    by_contra! smaller
    have estimate := (rowEstimate i).trans_lt (add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left smaller (abs_pos.mpr outgoing_nonzero))
      (mul_le_mul_of_nonneg_left (maximal _) (abs_nonneg _)))
    rw [← add_mul] at estimate
    have diagonalBound : |f.forward i| + |f.backward i| ≤ f.diagonal i :=
      add_le_add (outward i) (inward i)
    exact ((mul_lt_mul_iff_of_pos_right positive).mp estimate).not_ge diagonalBound
  have boundEq : |f.inner i| = f.normSq i := by
    refine le_antisymm (leftBound i) ?_
    by_contra! strict
    exact (localNeighbor_lt (orientation i) strict).ne outgoing_eq
  have strictAtNext : |f.backward (f.next i)| <
      localDiagonal (f.normSq (f.next i)) (f.inner (f.next.symm (f.next i)))
        (f.area2 (f.next.symm (f.next i))) := by
    have strict : |f.inner i| < f.normSq (f.next i) :=
      strict_bound_at_second (orientation i) boundEq
    simpa only [backward, Equiv.symm_apply_apply] using
      localNeighbor_lt (orientation i) strict
  exact (add_lt_add_of_le_of_lt (outward (f.next i)) strictAtNext).not_ge
    (maxRow (f.next i) atNext)

theorem reducedMatrix_det_ne_zero [Fintype ι] [DecidableEq ι]
    (orientation : ∀ i, 0 < f.area2 i)
    (bound : ∀ i, |f.inner i| ≤ min (f.normSq i) (f.normSq (f.next i))) :
    f.reducedMatrix.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro r s equal
  apply sub_eq_zero.mp
  apply f.reducedRows_zero orientation bound
  rw [← f.reducedMatrix_mulVec, Matrix.mulVec_sub, equal, sub_self]
  exact fun _ => rfl

private theorem affine_eq_zero_of_rows {piece : ι → PlaneAffine}
    (orientation : ∀ i, 0 < f.area2 i)
    (means : ∀ i, (piece i).value f.apex + (piece i).value (f.vertex i) +
      (piece i).value (f.vertex (f.next i)) = 0)
    (matched : ∀ i, SpokeMatch (piece (f.next.symm i)) (piece i) f.apex (f.vertex i))
    (kernel : ∀ r, (∀ i, f.reducedRow r i = 0) → r = 0) :
    ∀ i, piece i = ⟨0, 0⟩ := by
  let r (i : ι) := (piece i).midpoint f.apex (f.vertex i)
  have rows : ∀ i, f.reducedRow r i = 0 := by
    intro i
    rw [f.reducedRow_eq_trace_sub orientation means (fun j => (matched j).1), (matched i).2, sub_self]
  have rZero : r = 0 := kernel r rows
  intro i
  have first : (piece i).midpoint f.apex (f.vertex i) = 0 := congrFun rZero i
  have second : (piece i).midpoint f.apex (f.vertex (f.next i)) = 0 := by
    have shared := (matched (f.next i)).1
    rw [f.next.symm_apply_apply] at shared
    exact shared.trans (congrFun rZero (f.next i))
  have zeroValue (x : Point) : (⟨0, 0⟩ : PlaneAffine).value x = 0 := by
    simp [PlaneAffine.value]
  apply eq_of_three_vertex_values (orientation i).ne'
  all_goals
    simp only [PlaneAffine.midpoint] at first second
    rw [zeroValue]
    linarith only [first, second, means i]

/-- Exact nonsingularity of the complete reduced matrix suffices to kill the
whole passive star, including the rim values. -/
theorem affine_eq_zero_of_det_ne_zero [Fintype ι] [DecidableEq ι] {piece : ι → PlaneAffine}
    (orientation : ∀ i, 0 < f.area2 i) (nonsingular : f.reducedMatrix.det ≠ 0)
    (means : ∀ i, (piece i).value f.apex + (piece i).value (f.vertex i) +
      (piece i).value (f.vertex (f.next i)) = 0)
    (matched : ∀ i, SpokeMatch (piece (f.next.symm i)) (piece i) f.apex (f.vertex i)) :
    ∀ i, piece i = ⟨0, 0⟩ := by
  apply f.affine_eq_zero_of_rows orientation means matched
  have unit := (Matrix.isUnit_iff_isUnit_det f.reducedMatrix).mpr (isUnit_iff_ne_zero.mpr nonsingular)
  have injective := Matrix.mulVec_injective_iff_isUnit.mpr unit
  intro r rows
  apply injective
  rw [f.reducedMatrix_mulVec, Matrix.mulVec_zero]
  exact funext rows

/-- The absolute dot product bound makes a source-free fan vanish. -/
theorem affine_eq_zero [Fintype ι] {piece : ι → PlaneAffine}
    (orientation : ∀ i, 0 < f.area2 i)
    (bound : ∀ i, |f.inner i| ≤ min (f.normSq i) (f.normSq (f.next i)))
    (means : ∀ i, (piece i).value f.apex + (piece i).value (f.vertex i) +
      (piece i).value (f.vertex (f.next i)) = 0)
    (matched : ∀ i, SpokeMatch (piece (f.next.symm i)) (piece i) f.apex (f.vertex i)) :
    ∀ i, piece i = ⟨0, 0⟩ :=
  f.affine_eq_zero_of_rows orientation means matched (fun _ => f.reducedRows_zero orientation bound)

end Fan

namespace Controls

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

private def fiveCycle : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 3, 4, 0]
  invFun := ![4, 0, 1, 2, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] private theorem fiveCycle_apply (i : Fin 5) : fiveCycle i = ![1, 2, 3, 4, 0] i := rfl

@[simp] private theorem fiveCycle_symm_apply (i : Fin 5) :
    fiveCycle.symm i = ![4, 0, 1, 2, 3] i := rfl

def rightAngleFan : Fan (Fin 5) :=
  ⟨fiveCycle, 0, ![(1, 0), (1, 1), (-1, 1), (-1, -1), (1, -1)]⟩

theorem rightAngle_orientation (i : Fin 5) : 0 < rightAngleFan.area2 i := by
  fin_cases i <;> norm_num [rightAngleFan, Fan.area2, Fan.ray, det]

theorem rightAngle_bound (i : Fin 5) :
    |rightAngleFan.inner i| ≤ min (rightAngleFan.normSq i)
      (rightAngleFan.normSq (rightAngleFan.next i)) := by
  fin_cases i <;>
    norm_num [rightAngleFan, Fan.inner, Fan.normSq, Fan.ray, dot, le_min_iff]

/-- The first row attains equality, and the neighboring off-diagonals
have an asymmetric zero. -/
theorem rightAngle_matrix :
    rightAngleFan.reducedMatrix =
      !![4, -2, 0, 0, -2; 0, 10, 2, 0, 0; 0, 2, 8, 2, 0; 0, 0, 2, 8, 2; 0, 0, 0, 2, 10] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightAngleFan, Fan.reducedMatrix, Fan.diagonal, Fan.forward, Fan.backward,
      Fan.normSq, Fan.inner, Fan.area2, Fan.ray, dot, det, localDiagonal, localNeighbor,
      Fin.ext_iff]

theorem rightAngle_slack :
    (fun i => rightAngleFan.diagonal i - (|rightAngleFan.forward i| + |rightAngleFan.backward i|)) =
      ![0, 8, 4, 4, 8] := by
  funext i
  fin_cases i <;>
    norm_num [rightAngleFan, Fan.diagonal, Fan.forward, Fan.backward, Fan.normSq, Fan.inner,
      Fan.area2, Fan.ray, dot, det, localDiagonal, localNeighbor]

theorem negativeDotEquality :
    let u : Point := (1, 0)
    let v : Point := (-1, 1)
    let c := dot u v
    let D := det u v
    c = -dot u u ∧
      |localNeighbor (dot u u) c D| = localDiagonal (dot u u) c D ∧
      |localNeighbor (dot v v) c D| < localDiagonal (dot v v) c D := by
  norm_num [dot, det, localNeighbor, localDiagonal]

def singularParameter : ℝ := (Real.sqrt 226 - 14) / 3

theorem singularParameter_spec :
    1 / 3 < singularParameter ∧ singularParameter < 7 / 20 ∧
      3 * singularParameter ^ 2 + 28 * singularParameter - 10 = 0 := by
  have lower : (15 : ℝ) < Real.sqrt 226 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have upper : Real.sqrt 226 < (301 / 20 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have square : Real.sqrt 226 ^ 2 = 226 := Real.sq_sqrt (by norm_num)
  unfold singularParameter
  exact ⟨by linarith only [lower], by linarith only [upper], by nlinarith only [square]⟩

def singularFan (s : ℝ) : Fan (Fin 5) :=
  ⟨fiveCycle, 0, ![(2, 0), (s, s), (-1, 2), (-1, -2), (s, -s)]⟩

def singularMode (s : ℝ) : Fin 5 → ℝ := ![0, 2 - 2 * s, 10 * s - 4, 4 - 10 * s, 2 * s - 2]

private theorem singularFan_area2 (s : ℝ) (i : Fin 5) :
    (singularFan s).area2 i = ![2 * s, 3 * s, 4, 3 * s, 2 * s] i := by
  fin_cases i <;> norm_num [singularFan, Fan.area2, Fan.ray, det] <;> ring

theorem singularFan_orientation {s : ℝ} (positive : 0 < s) (i : Fin 5) :
    0 < (singularFan s).area2 i := by
  rw [singularFan_area2]
  fin_cases i <;> norm_num <;> positivity

set_option maxHeartbeats 600000 in
/-- The five sectors of the singular control have disjoint open interiors. -/
theorem singularFan_disjoint_sectors {s : ℝ} (positive : 0 < s) {i j : Fin 5} (distinct : i ≠ j) :
    let f := singularFan s
    Disjoint (positiveCone (f.ray i) (f.ray (f.next i)))
      (positiveCone (f.ray j) (f.ray (f.next j))) := by
  dsimp only
  rw [Set.disjoint_left]
  rintro _ ⟨a, b, aPos, bPos, rfl⟩ ⟨c, d, cPos, dPos, equality⟩
  have first := congrArg Prod.fst equality
  have second := congrArg Prod.snd equality
  have aS := mul_pos aPos positive
  have bS := mul_pos bPos positive
  have cS := mul_pos cPos positive
  have dS := mul_pos dPos positive
  fin_cases i <;> fin_cases j <;>
    norm_num [singularFan, Fan.ray, Prod.fst_add, Prod.snd_add, Prod.fst_smul,
      Prod.snd_smul, smul_eq_mul, Fin.ext_iff] at first second distinct <;>
    linarith only [aPos, bPos, cPos, dPos, aS, bS, cS, dS, first, second]

theorem singularFan_rows {s : ℝ} (positive : 0 < s) :
    (singularFan s).reducedRow (singularMode s) =
      ![0, 0, 2 * (3 * s ^ 2 + 28 * s - 10) / s, -2 * (3 * s ^ 2 + 28 * s - 10) / s, 0] := by
  funext i
  fin_cases i <;>
    simp only [Fan.reducedRow, Fan.diagonal, Fan.forward, Fan.backward, singularFan_area2] <;>
    norm_num [Fan.normSq, Fan.inner, singularFan, singularMode, Fan.ray, dot, localDiagonal,
      localNeighbor] <;>
    field_simp [positive.ne'] <;> ring

/-- Exact nonzero kernel of the positively oriented algebraic five-fan. -/
theorem singularFan_kernel :
    singularMode singularParameter ≠ 0 ∧
      (singularFan singularParameter).reducedRow (singularMode singularParameter) = 0 := by
  obtain ⟨lower, upper, polynomial⟩ := singularParameter_spec
  constructor
  · intro equality
    have entry : 2 - 2 * singularParameter = 0 := congrFun equality 1
    linarith only [entry, upper]
  · rw [singularFan_rows (by linarith only [lower] : 0 < singularParameter), polynomial]
    funext i
    fin_cases i <;> norm_num

theorem singularFan_det_zero : (singularFan singularParameter).reducedMatrix.det = 0 := by
  by_contra nonsingular
  let f := singularFan singularParameter
  have unit := (Matrix.isUnit_iff_isUnit_det f.reducedMatrix).mpr
    (isUnit_iff_ne_zero.mpr nonsingular)
  have injective := Matrix.mulVec_injective_iff_isUnit.mpr unit
  refine singularFan_kernel.1 (injective ?_)
  rw [f.reducedMatrix_mulVec, Matrix.mulVec_zero]
  exact singularFan_kernel.2

theorem singularFan_bound_fails :
    let f := singularFan singularParameter
    ¬ ∀ i, |f.inner i| ≤ min (f.normSq i) (f.normSq (f.next i)) := by
  intro f bound
  have bad := (abs_le.mp (le_min_iff.mp (bound 0)).2).2
  have positive : 0 < singularParameter := by linarith only [singularParameter_spec.1]
  have short : singularParameter < 1 := by linarith only [singularParameter_spec.2.1]
  have product := mul_pos positive (sub_pos.mpr short)
  norm_num [f, singularFan, Fan.normSq, Fan.inner, Fan.ray, dot] at bad
  nlinarith only [product, bad]

/-- The kernel gives homogeneous affine data with a nonzero rim port. -/
theorem singularFan_affine_mode :
    let f := singularFan singularParameter
    ∃ piece : Fin 5 → PlaneAffine,
      (∀ i, (piece i).value f.apex + (piece i).value (f.vertex i) +
        (piece i).value (f.vertex (f.next i)) = 0) ∧
      (∀ i, SpokeMatch (piece (f.next.symm i)) (piece i) f.apex (f.vertex i)) ∧
      (piece 0).midpoint (f.vertex 0) (f.vertex (f.next 0)) ≠ 0 := by
  intro f
  have positive : 0 < singularParameter := by linarith only [singularParameter_spec.1]
  obtain ⟨piece, means, matched, _, rims⟩ := f.exists_affine_of_reducedRows
    (singularFan_orientation positive) (congrFun singularFan_kernel.2)
  refine ⟨piece, means, matched, ?_⟩
  intro zero
  rw [rims 0] at zero
  norm_num [f, singularFan, singularMode] at zero
  linarith only [zero, singularParameter_spec.2.1]

end Controls

end
end Max.RemeshingScalarCompleteFan

/-- info: 'Max.RemeshingScalarCompleteFan.spokeTraces_eq_localRows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.spokeTraces_eq_localRows

/-- info: 'Max.RemeshingScalarCompleteFan.Fan.reducedRow_eq_trace_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Fan.reducedRow_eq_trace_sub

/-- info: 'Max.RemeshingScalarCompleteFan.Fan.exists_affine_of_reducedRows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Fan.exists_affine_of_reducedRows

/-- info: 'Max.RemeshingScalarCompleteFan.Fan.reducedRows_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Fan.reducedRows_zero

/-- info: 'Max.RemeshingScalarCompleteFan.Fan.reducedMatrix_det_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Fan.reducedMatrix_det_ne_zero

/-- info: 'Max.RemeshingScalarCompleteFan.Fan.affine_eq_zero_of_det_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Fan.affine_eq_zero_of_det_ne_zero

/-- info: 'Max.RemeshingScalarCompleteFan.Fan.affine_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Fan.affine_eq_zero

/-- info: 'Max.RemeshingScalarCompleteFan.Controls.rightAngle_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Controls.rightAngle_matrix

/-- info: 'Max.RemeshingScalarCompleteFan.Controls.rightAngle_slack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Controls.rightAngle_slack

/-- info: 'Max.RemeshingScalarCompleteFan.Controls.negativeDotEquality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Controls.negativeDotEquality

/-- info: 'Max.RemeshingScalarCompleteFan.Controls.singularFan_disjoint_sectors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Controls.singularFan_disjoint_sectors

/-- info: 'Max.RemeshingScalarCompleteFan.Controls.singularFan_det_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Controls.singularFan_det_zero

/-- info: 'Max.RemeshingScalarCompleteFan.Controls.singularFan_affine_mode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCompleteFan.Controls.singularFan_affine_mode
