import Navier.HangingFaceFluxSource.RT0Repair.Numerators
import Navier.HangingFaceFluxSource.RangeKernel.RT0RepairBinding
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness.Forms

/-! Specifications of the captured RT₀ numerators and witness score. The mismatch and dual
numerator specifications are `RangeKernel.RT0.mismatch_numerator_spec_of_range` and
`RangeKernel.RT0.dual_numerator_spec_of_range`, from the range checker. The witness score
specification is by hand. -/

open Aeneas Aeneas.Std Result

namespace Navier.HangingFaceFluxSource.RT0Repair

open NavierRt0RepairSource
open Navier.HangingFaceFluxSource.RangeKernel.RT0 (widen)

private theorem wordBounds (x : I32) : -(2 : ℤ) ^ 31 ≤ x.val ∧ x.val < 2 ^ 31 :=
  x.hBounds

private theorem differenceBounds (x y : I32) :
    -(2 : ℤ) ^ 32 ≤ x.val - y.val ∧ x.val - y.val ≤ 2 ^ 32 := by
  have hx := wordBounds x
  have hy := wordBounds y
  omega

private theorem productBound {x y xBound yBound : ℤ} (hx : |x| ≤ xBound) (hy : |y| ≤ yBound) :
    |x * y| ≤ xBound * yBound := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

private theorem face_difference_spec (q c : leaf.Rt0Faces) :
    leaf.face_difference q c ⦃ d =>
      d.west.val = q.west.val - c.west.val ∧ d.east.val = q.east.val - c.east.val ∧
      d.south.val = q.south.val - c.south.val ∧ d.north.val = q.north.val - c.north.val ⦄ := by
  have hqw := widen q.west
  have hcw := widen c.west
  have hqe := widen q.east
  have hce := widen c.east
  have hqs := widen q.south
  have hcs := widen c.south
  have hqn := widen q.north
  have hcn := widen c.north
  unfold leaf.face_difference
  step*

/-- The captured squared mismatch is exact and fits the signed accumulator, by
`RangeKernel.RT0.mismatch_numerator_spec_of_range`. -/
@[step]
theorem mismatch_numerator_spec (q c : leaf.Rt0Patch) :
    leaf.mismatch_numerator q c ⦃ n => n.val = mismatchNumerator q c ∧
      0 ≤ n.val ∧ n.val ≤ (2 : ℤ) ^ 70 ⦄ :=
  RangeKernel.RT0.mismatch_numerator_spec_of_range q c

/-- The captured dual numerator is exact for every signed witness amplitude, by
`RangeKernel.RT0.dual_numerator_spec_of_range`. -/
@[step]
theorem dual_numerator_spec (q c : leaf.Rt0Patch) (a : I32) :
    leaf.dual_numerator q c a ⦃ n => n.val = dualNumerator q c a.val ∧
      |n.val| ≤ (2 : ℤ) ^ 69 ⦄ :=
  RangeKernel.RT0.dual_numerator_spec_of_range q c a

/-! ### The submitted weak witness -/

section Witness

open Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness
  (d0 d1 mass km mk cross rowMeans colMeans scoreForm loadForm energyForm block xIdx yIdx xIdx_val
    yIdx_val cellOf southEnd northEnd xWeight yWeight)

/-- The word of a submitted witness at node `(i, j)` in the documented layout. -/
def nodeWord (w : leaf.Rt0WeakWitness) (i j : ℕ) : ℤ :=
  ((w.nodes.val.getD i (Array.repeat 5#usize 0#i32)).val.getD j 0#i32).val

def nodeWords (w : leaf.Rt0WeakWitness) (i : Fin 7) (j : Fin 5) : ℤ := nodeWord w i j

/-- Face-word differences of the target and candidate in sweep cell order. -/
def westDifference (q c : leaf.Rt0Patch) : Fin 5 → ℤ :=
  ![q.coarse.west.val - c.coarse.west.val, q.lower_left.west.val - c.lower_left.west.val,
    q.lower_right.west.val - c.lower_right.west.val, q.upper_right.west.val - c.upper_right.west.val,
    q.upper_left.west.val - c.upper_left.west.val]

def eastDifference (q c : leaf.Rt0Patch) : Fin 5 → ℤ :=
  ![q.coarse.east.val - c.coarse.east.val, q.lower_left.east.val - c.lower_left.east.val,
    q.lower_right.east.val - c.lower_right.east.val, q.upper_right.east.val - c.upper_right.east.val,
    q.upper_left.east.val - c.upper_left.east.val]

def southDifference (q c : leaf.Rt0Patch) : Fin 5 → ℤ :=
  ![q.coarse.south.val - c.coarse.south.val, q.lower_left.south.val - c.lower_left.south.val,
    q.lower_right.south.val - c.lower_right.south.val,
    q.upper_right.south.val - c.upper_right.south.val,
    q.upper_left.south.val - c.upper_left.south.val]

def northDifference (q c : leaf.Rt0Patch) : Fin 5 → ℤ :=
  ![q.coarse.north.val - c.coarse.north.val, q.lower_left.north.val - c.lower_left.north.val,
    q.lower_right.north.val - c.lower_right.north.val,
    q.upper_right.north.val - c.upper_right.north.val,
    q.upper_left.north.val - c.upper_left.north.val]

/-- The score numerator `5L − E` of the witness against the target minus the candidate. -/
def scoreNumerator (q c : leaf.Rt0Patch) (w : leaf.Rt0WeakWitness) : ℤ :=
  scoreForm (westDifference q c) (eastDifference q c) (southDifference q c)
    (northDifference q c) (nodeWords w)

private def quadWords (q : leaf.Quadratic) : Fin 3 → ℤ := ![q.start.val, q.middle.val, q.«end».val]

private def blockWords (b : leaf.Block) : Fin 3 → Fin 3 → ℤ :=
  ![quadWords b.west, quadWords b.center, quadWords b.east]

private def QuadBound (B : ℤ) (q : leaf.Quadratic) : Prop :=
  |q.start.val| ≤ B ∧ |q.middle.val| ≤ B ∧ |q.«end».val| ≤ B

private def BlockBound (B : ℤ) (b : leaf.Block) : Prop :=
  QuadBound B b.west ∧ QuadBound B b.center ∧ QuadBound B b.east

private theorem row_spec (a : Array I32 5#usize) (y : Usize) (hy : y.val + 2 < 5) :
    leaf.row a y ⦃ q => (∀ l : Fin 3, quadWords q l = (a.val.getD (y.val + l) 0#i32).val) ∧
      QuadBound (2 ^ 31) q ⦄ := by
  have hlen : a.val.length = 5 := a.property
  unfold leaf.row
  step*
  have b0 := wordBounds i
  have b3 := wordBounds i3
  have b6 := wordBounds i6
  have h0 : y.val < a.val.length := by omega
  have h1 : y.val + 1 < a.val.length := by omega
  have h2 : y.val + 2 < a.val.length := by omega
  refine ⟨fun l => ?_, ?_⟩
  · fin_cases l <;>
      simp [quadWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, i1_post, i4_post, i7_post,
        i_post, i3_post, i6_post, i2_post, i5_post]
  · simp only [QuadBound, abs_le, i1_post, i4_post, i7_post, widen]
    omega

private theorem block_spec (w : leaf.Rt0WeakWitness) (x y : Usize) (hx : x.val + 2 < 7)
    (hy : y.val + 2 < 5) :
    leaf.block w x y ⦃ b => (∀ k l : Fin 3, blockWords b k l = nodeWord w (x.val + k) (y.val + l)) ∧
      BlockBound (2 ^ 31) b ⦄ := by
  have hlen : w.nodes.val.length = 7 := w.nodes.property
  have h0 : x.val < w.nodes.val.length := by omega
  have h1 : x.val + 1 < w.nodes.val.length := by omega
  have h2 : x.val + 2 < w.nodes.val.length := by omega
  unfold leaf.block
  step as ⟨a0, ha0⟩
  step with row_spec a0 y hy as ⟨q0, hq0, bq0⟩
  step as ⟨i, hi⟩
  step as ⟨a1, ha1⟩
  step with row_spec a1 y hy as ⟨q1, hq1, bq1⟩
  step as ⟨i1, hi1⟩
  step as ⟨a2, ha2⟩
  step with row_spec a2 y hy as ⟨q2, hq2, bq2⟩
  refine ⟨fun k l => ?_, ⟨bq0, bq1, bq2⟩⟩
  have row (r : ℕ) (hr : r < 7) (a : Array I32 5#usize) (ha : a = w.nodes.val[r]'(by omega))
      (q : leaf.Quadratic) (hq : ∀ l : Fin 3, quadWords q l = (a.val.getD (y.val + l) 0#i32).val) :
      quadWords q l = nodeWord w r (y.val + l) := by
    have hr' : r < w.nodes.val.length := by omega
    have e : w.nodes.val.getD r (Array.repeat 5#usize 0#i32) = a := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', ha]
    rw [hq l, nodeWord, e]
  fin_cases k
  · exact row x.val (by omega) a0 ha0 q0 hq0
  · exact row (x.val + 1) (by omega) a1 (by simp only [ha1, hi]) q1 hq1
  · exact row (x.val + 2) (by omega) a2 (by simp only [ha2, hi1]) q2 hq2

private theorem start_slope_spec (q : leaf.Quadratic) (h : QuadBound (2 ^ 31) q) :
    leaf.start_slope q ⦃ n => n.val = d0 (quadWords q) ∧ |n.val| ≤ 2 ^ 34 ⦄ := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [abs_le] at h0 h1 h2
  unfold leaf.start_slope
  step*
  refine ⟨?_, abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩⟩
  simp only [quadWords, d0, *, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem end_slope_spec (q : leaf.Quadratic) (h : QuadBound (2 ^ 31) q) :
    leaf.end_slope q ⦃ n => n.val = d1 (quadWords q) ∧ |n.val| ≤ 2 ^ 34 ⦄ := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [abs_le] at h0 h1 h2
  unfold leaf.end_slope
  step*
  refine ⟨?_, abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩⟩
  simp only [quadWords, d1, *, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

private theorem weighted_mean_spec (q : leaf.Quadratic) (h : QuadBound (2 ^ 31) q) :
    leaf.weighted_mean q ⦃ n => n.val = q.start.val + 4 * q.middle.val + q.«end».val ∧
      |n.val| ≤ 6 * 2 ^ 31 ⦄ := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [abs_le] at h0 h1 h2
  unfold leaf.weighted_mean
  step*
  refine ⟨by simp only [*], abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩⟩

private theorem mass_spec (p q : leaf.Quadratic) (hp : QuadBound (2 ^ 34) p)
    (hq : QuadBound (2 ^ 34) q) :
    leaf.mass p q ⦃ n => n.val = mass (quadWords p) (quadWords q) ∧ |n.val| ≤ 34 * 2 ^ 68 ⦄ := by
  obtain ⟨p0, p1, p2⟩ := hp
  obtain ⟨q0, q1, q2⟩ := hq
  have p0' := abs_le.mp p0
  have p1' := abs_le.mp p1
  have p2' := abs_le.mp p2
  have q0' := abs_le.mp q0
  have q1' := abs_le.mp q1
  have q2' := abs_le.mp q2
  unfold leaf.mass
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have b3 : |i3.val| ≤ 7 * 2 ^ 34 := abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩
  have m4 := abs_le.mp (productBound p0 b3)
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  have b9 : |i9.val| ≤ 20 * 2 ^ 34 := abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩
  have m10 := abs_le.mp (productBound p1 b9)
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  have b14 : |i14.val| ≤ 7 * 2 ^ 34 := abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩
  have m15 := abs_le.mp (productBound p2 b14)
  step as ⟨i15, hi15⟩
  step as ⟨n, hn⟩
  refine ⟨?_, abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩⟩
  simp only [hn, hi15, hi14, hi13, hi12, hi11, hi10, hi9, hi8, hi7, hi6, hi5, hi4, hi3, hi2, hi1,
    hi, mass, quadWords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring


private def transposed (b : leaf.Block) : leaf.Block :=
  ⟨⟨b.west.start, b.center.start, b.east.start⟩, ⟨b.west.middle, b.center.middle, b.east.middle⟩,
    ⟨b.west.«end», b.center.«end», b.east.«end»⟩⟩

private theorem transpose_spec (b : leaf.Block) : leaf.transpose b ⦃ t => t = transposed b ⦄ := by
  unfold leaf.transpose
  simp only [WP.spec_ok, transposed]

private theorem transposed_bound {B : ℤ} {b : leaf.Block} (h : BlockBound B b) :
    BlockBound B (transposed b) := by
  obtain ⟨⟨w0, w1, w2⟩, ⟨c0, c1, c2⟩, ⟨e0, e1, e2⟩⟩ := h
  exact ⟨⟨w0, c0, e0⟩, ⟨w1, c1, e1⟩, ⟨w2, c2, e2⟩⟩

private theorem mk_transposed (b : leaf.Block) : mk (blockWords (transposed b)) = km (blockWords b) := by
  simp only [mk, km, mass, d0, d1, blockWords, quadWords, transposed, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem cross_transposed (s n : ℤ) (b : leaf.Block) :
    cross s n (rowMeans (blockWords (transposed b))) = cross s n (colMeans (blockWords b)) := by
  simp only [cross, rowMeans, colMeans, blockWords, quadWords, transposed, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem slope_energy_spec (b : leaf.Block) (h : BlockBound (2 ^ 31) b) :
    leaf.slope_energy b ⦃ n => n.val = mk (blockWords b) ∧ |n.val| ≤ 102 * 2 ^ 68 ⦄ := by
  obtain ⟨hw, hc, he⟩ := h
  unfold leaf.slope_energy
  step with start_slope_spec b.west hw as ⟨s0, v0, b0⟩
  step with start_slope_spec b.center hc as ⟨s1, v1, b1⟩
  step with start_slope_spec b.east he as ⟨s2, v2, b2⟩
  step with end_slope_spec b.west hw as ⟨t0, u0, c0⟩
  step with end_slope_spec b.center hc as ⟨t1, u1, c1⟩
  step with end_slope_spec b.east he as ⟨t2, u2, c2⟩
  have hs : QuadBound (2 ^ 34) ⟨s0, s1, s2⟩ := ⟨b0, b1, b2⟩
  have ht : QuadBound (2 ^ 34) ⟨t0, t1, t2⟩ := ⟨c0, c1, c2⟩
  step with mass_spec _ _ hs hs as ⟨m0, n0, d0b⟩
  step with mass_spec _ _ hs ht as ⟨m1, n1, d1b⟩
  have d0' := abs_le.mp d0b
  have d1' := abs_le.mp d1b
  step as ⟨r, hr⟩
  step with mass_spec _ _ ht ht as ⟨m2, n2, d2b⟩
  have d2' := abs_le.mp d2b
  step as ⟨n, hn⟩
  refine ⟨?_, abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩⟩
  rw [hn, hr, n0, n1, n2]
  simp only [mk, mass, quadWords, blockWords, v0, v1, v2, u0, u1, u2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem rectangle_energy_spec (b : leaf.Block) (xw yw : I128) (h : BlockBound (2 ^ 31) b)
    (hx : |xw.val| ≤ 4) (hy : |yw.val| ≤ 4) :
    leaf.rectangle_energy b xw yw ⦃ n =>
      n.val = xw.val * km (blockWords b) + yw.val * mk (blockWords b) ∧ |n.val| ≤ 2 ^ 78 ⦄ := by
  unfold leaf.rectangle_energy
  step with transpose_spec b as ⟨t, ht⟩
  step with slope_energy_spec t (ht ▸ transposed_bound h) as ⟨e, ve, be⟩
  have m1 := abs_le.mp (productBound hx be)
  step as ⟨i1, hi1⟩
  step with slope_energy_spec b h as ⟨e2, ve2, be2⟩
  have m3 := abs_le.mp (productBound hy be2)
  step as ⟨i3, hi3⟩
  step as ⟨n, hn⟩
  refine ⟨?_, abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩⟩
  rw [hn, hi1, hi3, ve, ve2, ht, mk_transposed]

private theorem cross_spec (first last : I128) (b : leaf.Block) (h : BlockBound (2 ^ 31) b)
    (hf : |first.val| ≤ 2 ^ 33) (hl : |last.val| ≤ 2 ^ 33) :
    leaf.cross first last b ⦃ n =>
      n.val = cross first.val last.val (rowMeans (blockWords b)) ∧ |n.val| ≤ 2 ^ 71 ⦄ := by
  obtain ⟨hw, hc, he⟩ := h
  unfold leaf.cross
  step with weighted_mean_spec b.west hw as ⟨mw, vw, bw⟩
  step with weighted_mean_spec b.center hc as ⟨mc, vc, bc⟩
  step with weighted_mean_spec b.east he as ⟨me, ve, be⟩
  have bw' := abs_le.mp bw
  have bc' := abs_le.mp bc
  have be' := abs_le.mp be
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have b3 : |i3.val| ≤ 60 * 2 ^ 31 := abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩
  have m4 := abs_le.mp (productBound hf b3)
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have b7 : |i7.val| ≤ 60 * 2 ^ 31 := abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩
  have m8 := abs_le.mp (productBound hl b7)
  step as ⟨i8, hi8⟩
  step as ⟨n, hn⟩
  refine ⟨?_, abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩⟩
  simp only [hn, hi8, hi7, hi6, hi5, hi4, hi3, hi2, hi1, hi, vw, vc, ve, cross, rowMeans,
    blockWords, quadWords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem rectangle_load_spec (b : leaf.Block) (west east south north : I128)
    (h : BlockBound (2 ^ 31) b) (hw : |west.val| ≤ 2 ^ 33) (he : |east.val| ≤ 2 ^ 33)
    (hs : |south.val| ≤ 2 ^ 33) (hn : |north.val| ≤ 2 ^ 33) :
    leaf.rectangle_load b west east south north ⦃ n =>
      n.val = cross west.val east.val (rowMeans (blockWords b)) +
        cross south.val north.val (colMeans (blockWords b)) ∧ |n.val| ≤ 2 ^ 72 ⦄ := by
  unfold leaf.rectangle_load
  step with cross_spec west east b h hw he as ⟨x, vx, bx⟩
  step with transpose_spec b as ⟨t, ht⟩
  step with cross_spec south north t (ht ▸ transposed_bound h) hs hn as ⟨y, vy, by'⟩
  have bx' := abs_le.mp bx
  have by'' := abs_le.mp by'
  step as ⟨n, hn'⟩
  refine ⟨?_, abs_le.mpr ⟨by scalar_tac, by scalar_tac⟩⟩
  rw [hn', vx, vy, ht, cross_transposed]

private theorem block_words_eq (w : leaf.Rt0WeakWitness) (b : leaf.Block) (a : Fin 3) (r : Fin 2)
    (x y : ℕ) (hx : x = 2 * a.val) (hy : y = 2 * r.val)
    (h : ∀ k l : Fin 3, blockWords b k l = nodeWord w (x + k) (y + l)) :
    blockWords b = block (nodeWords w) a r := by
  funext k l
  rw [h k l]
  simp only [block, nodeWords, xIdx_val, yIdx_val, hx, hy]

/-- The score form on the six rectangles of the fixed grid, in the order of the captured sums. -/
private theorem scoreForm_expand (W E S N : Fin 5 → ℤ) (c : Fin 7 → Fin 5 → ℤ) :
    scoreForm W E S N c = 5 * (
      (cross (W 0) (E 0) (rowMeans (block c 0 0)) +
        cross (2 * S 0) (S 0 + N 0) (colMeans (block c 0 0))) +
      (cross (W 0) (E 0) (rowMeans (block c 0 1)) +
        cross (S 0 + N 0) (2 * N 0) (colMeans (block c 0 1))) +
      (cross (W 1) (E 1) (rowMeans (block c 1 0)) + cross (S 1) (N 1) (colMeans (block c 1 0))) +
      (cross (W 4) (E 4) (rowMeans (block c 1 1)) + cross (S 4) (N 4) (colMeans (block c 1 1))) +
      (cross (W 2) (E 2) (rowMeans (block c 2 0)) + cross (S 2) (N 2) (colMeans (block c 2 0))) +
      (cross (W 3) (E 3) (rowMeans (block c 2 1)) + cross (S 3) (N 3) (colMeans (block c 2 1)))) -
    ((1 * km (block c 0 0) + 4 * mk (block c 0 0)) + (1 * km (block c 0 1) + 4 * mk (block c 0 1)) +
      (2 * km (block c 1 0) + 2 * mk (block c 1 0)) + (2 * km (block c 1 1) + 2 * mk (block c 1 1)) +
      (2 * km (block c 2 0) + 2 * mk (block c 2 0)) +
      (2 * km (block c 2 1) + 2 * mk (block c 2 1))) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  simp only [scoreForm, loadForm, energyForm, Fin.sum_univ_three, Fin.sum_univ_two,
    show cellOf 0 0 = 0 from rfl, show cellOf 0 1 = 0 from rfl, show cellOf 1 0 = 1 from rfl,
    show cellOf 2 0 = 2 from rfl, show cellOf 2 1 = 3 from rfl, show cellOf 1 1 = 4 from rfl,
    xWeight, yWeight, southEnd, northEnd, if_neg h10, if_neg h20, if_neg h01, if_true]
  ring

/-- The captured witness score is the score numerator and fits the signed accumulator. -/
@[step]
theorem witness_score_spec (q c : leaf.Rt0Patch) (w : leaf.Rt0WeakWitness) :
    leaf.witness_score q c w ⦃ n => n.val = scoreNumerator q c w ∧ |n.val| ≤ (2 : ℤ) ^ 82 ⦄ := by
  have bcw := differenceBounds q.coarse.west c.coarse.west
  have bce := differenceBounds q.coarse.east c.coarse.east
  have bcs := differenceBounds q.coarse.south c.coarse.south
  have bcn := differenceBounds q.coarse.north c.coarse.north
  have b1w := differenceBounds q.lower_left.west c.lower_left.west
  have b1e := differenceBounds q.lower_left.east c.lower_left.east
  have b1s := differenceBounds q.lower_left.south c.lower_left.south
  have b1n := differenceBounds q.lower_left.north c.lower_left.north
  have b2w := differenceBounds q.lower_right.west c.lower_right.west
  have b2e := differenceBounds q.lower_right.east c.lower_right.east
  have b2s := differenceBounds q.lower_right.south c.lower_right.south
  have b2n := differenceBounds q.lower_right.north c.lower_right.north
  have b3w := differenceBounds q.upper_right.west c.upper_right.west
  have b3e := differenceBounds q.upper_right.east c.upper_right.east
  have b3s := differenceBounds q.upper_right.south c.upper_right.south
  have b3n := differenceBounds q.upper_right.north c.upper_right.north
  have b4w := differenceBounds q.upper_left.west c.upper_left.west
  have b4e := differenceBounds q.upper_left.east c.upper_left.east
  have b4s := differenceBounds q.upper_left.south c.upper_left.south
  have b4n := differenceBounds q.upper_left.north c.upper_left.north
  unfold leaf.witness_score
  step with face_difference_spec as ⟨co, cw, ce, cs, cn⟩
  step with face_difference_spec as ⟨ll, llw, lle, lls, lln⟩
  step with face_difference_spec as ⟨lr, lrw, lre, lrs, lrn⟩
  step with face_difference_spec as ⟨ur, urw, ure, urs, urn⟩
  step with face_difference_spec as ⟨ul, ulw, ule, uls, uln⟩
  step with block_spec w 0#usize 0#usize (by scalar_tac) (by scalar_tac) as ⟨B00, h00, k00⟩
  step with block_spec w 0#usize 2#usize (by scalar_tac) (by scalar_tac) as ⟨B01, h01, k01⟩
  step with block_spec w 2#usize 0#usize (by scalar_tac) (by scalar_tac) as ⟨B10, h10, k10⟩
  step with block_spec w 2#usize 2#usize (by scalar_tac) (by scalar_tac) as ⟨B11, h11, k11⟩
  step with block_spec w 4#usize 0#usize (by scalar_tac) (by scalar_tac) as ⟨B20, h20, k20⟩
  step with block_spec w 4#usize 2#usize (by scalar_tac) (by scalar_tac) as ⟨B21, h21, k21⟩
  have one : |(1#i128).val| ≤ 4 := by decide
  have two : |(2#i128).val| ≤ 4 := by decide
  have four : |(4#i128).val| ≤ 4 := by decide
  step with rectangle_energy_spec B00 _ _ k00 one four as ⟨e0, ve0, be0⟩
  step with rectangle_energy_spec B01 _ _ k01 one four as ⟨e1, ve1, be1⟩
  have be0' := abs_le.mp be0
  have be1' := abs_le.mp be1
  step as ⟨s1, hs1⟩
  step with rectangle_energy_spec B10 _ _ k10 two two as ⟨e2, ve2, be2⟩
  have be2' := abs_le.mp be2
  step as ⟨s2, hs2⟩
  step with rectangle_energy_spec B11 _ _ k11 two two as ⟨e3, ve3, be3⟩
  have be3' := abs_le.mp be3
  step as ⟨s3, hs3⟩
  step with rectangle_energy_spec B20 _ _ k20 two two as ⟨e4, ve4, be4⟩
  have be4' := abs_le.mp be4
  step as ⟨s4, hs4⟩
  step with rectangle_energy_spec B21 _ _ k21 two two as ⟨e5, ve5, be5⟩
  have be5' := abs_le.mp be5
  step as ⟨energy, hEnergy⟩
  have bound (x : I128) (y : ℤ) (hx : x.val = y) (hy : -(2 : ℤ) ^ 32 ≤ y ∧ y ≤ 2 ^ 32) :
      |x.val| ≤ 2 ^ 33 := by
    rw [hx, abs_le]
    omega
  step as ⟨middle, hMiddle⟩
  step as ⟨southEnd0, hSouth0⟩
  step with rectangle_load_spec B00 co.west co.east southEnd0 middle k00 (bound _ _ cw bcw)
    (bound _ _ ce bce) (by rw [hSouth0, cs, abs_le]; omega)
    (by rw [hMiddle, cs, cn, abs_le]; omega) as ⟨l0, vl0, bl0⟩
  step as ⟨northEnd1, hNorth1⟩
  step with rectangle_load_spec B01 co.west co.east middle northEnd1 k01 (bound _ _ cw bcw)
    (bound _ _ ce bce) (by rw [hMiddle, cs, cn, abs_le]; omega)
    (by rw [hNorth1, cn, abs_le]; omega) as ⟨l1, vl1, bl1⟩
  have bl0' := abs_le.mp bl0
  have bl1' := abs_le.mp bl1
  step as ⟨t1, ht1⟩
  step with rectangle_load_spec B10 ll.west ll.east ll.south ll.north k10 (bound _ _ llw b1w)
    (bound _ _ lle b1e) (bound _ _ lls b1s) (bound _ _ lln b1n) as ⟨l2, vl2, bl2⟩
  have bl2' := abs_le.mp bl2
  step as ⟨t2, ht2⟩
  step with rectangle_load_spec B11 ul.west ul.east ul.south ul.north k11 (bound _ _ ulw b4w)
    (bound _ _ ule b4e) (bound _ _ uls b4s) (bound _ _ uln b4n) as ⟨l3, vl3, bl3⟩
  have bl3' := abs_le.mp bl3
  step as ⟨t3, ht3⟩
  step with rectangle_load_spec B20 lr.west lr.east lr.south lr.north k20 (bound _ _ lrw b2w)
    (bound _ _ lre b2e) (bound _ _ lrs b2s) (bound _ _ lrn b2n) as ⟨l4, vl4, bl4⟩
  have bl4' := abs_le.mp bl4
  step as ⟨t4, ht4⟩
  step with rectangle_load_spec B21 ur.west ur.east ur.south ur.north k21 (bound _ _ urw b3w)
    (bound _ _ ure b3e) (bound _ _ urs b3s) (bound _ _ urn b3n) as ⟨l5, vl5, bl5⟩
  have bl5' := abs_le.mp bl5
  step as ⟨load, hLoad⟩
  step as ⟨scaled, hScaled⟩
  step as ⟨n, hn⟩
  have hval : n.val = 5 * (l0.val + l1.val + l2.val + l3.val + l4.val + l5.val) -
      (e0.val + e1.val + e2.val + e3.val + e4.val + e5.val) := by
    rw [hn, hScaled, hLoad, ht4, ht3, ht2, ht1, hEnergy, hs4, hs3, hs2, hs1]
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩
  rotate_left
  · rw [hval]
    linarith only [be0'.1, be1'.1, be2'.1, be3'.1, be4'.1, be5'.2, be0'.2, be1'.2, be2'.2, be3'.2,
      be4'.2, be5'.1, bl0'.1, bl1'.1, bl2'.1, bl3'.1, bl4'.1, bl5'.1]
  · rw [hval]
    linarith only [be0'.1, be1'.1, be2'.1, be3'.1, be4'.1, be5'.1, be0'.2, be1'.2, be2'.2, be3'.2,
      be4'.2, be5'.2, bl0'.2, bl1'.2, bl2'.2, bl3'.2, bl4'.2, bl5'.2]
  have e00 := block_words_eq w B00 0 0 ((0#usize : Usize).val) ((0#usize : Usize).val)
    (by decide) (by decide) h00
  have e01 := block_words_eq w B01 0 1 ((0#usize : Usize).val) ((2#usize : Usize).val)
    (by decide) (by decide) h01
  have e10 := block_words_eq w B10 1 0 ((2#usize : Usize).val) ((0#usize : Usize).val)
    (by decide) (by decide) h10
  have e11 := block_words_eq w B11 1 1 ((2#usize : Usize).val) ((2#usize : Usize).val)
    (by decide) (by decide) h11
  have e20 := block_words_eq w B20 2 0 ((4#usize : Usize).val) ((0#usize : Usize).val)
    (by decide) (by decide) h20
  have e21 := block_words_eq w B21 2 1 ((4#usize : Usize).val) ((2#usize : Usize).val)
    (by decide) (by decide) h21
  rw [hval, vl0, vl1, vl2, vl3, vl4, vl5, ve0, ve1, ve2, ve3, ve4, ve5, e00, e01, e10, e11, e20,
    e21, scoreNumerator, scoreForm_expand]
  simp only [cross, westDifference, eastDifference, southDifference, northDifference,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, hSouth0, hNorth1, hMiddle, cw, ce,
    cs, cn, llw, lle, lls, lln, lrw, lre, lrs, lrn, urw, ure, urs, urn, ulw, ule, uls, uln]

end Witness

end Navier.HangingFaceFluxSource.RT0Repair
