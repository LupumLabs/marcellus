import Max.Generated.TetrahedronMotionSource
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Exact integer arithmetic for the captured affine tetrahedron verifier. -/

namespace Max.TetrahedronMotionNativeArithmetic

open Aeneas Aeneas.Std Result WP
open MaxTetrahedronMotionSource.tetrahedral.motion

set_option autoImplicit false

abbrev PointWords := Std.Array I16 3#usize
abbrev VertexWords := Std.Array PointWords 4#usize
abbrev EdgeWords := I128 × I128 × I128
abbrev EdgesWords := EdgeWords × EdgeWords × EdgeWords

private def wordAt {α : Type} {n : Usize} (words : Std.Array α n) (i : Fin n.val) : α :=
  words.val[i.val]'(words.property.symm ▸ i.isLt)

def decodeVertex (vertices : VertexWords) (i : Fin 4) (k : Fin 3) : ℤ :=
  (wordAt (wordAt vertices i) k).val

/-- Edges point from vertex zero to vertices one, two and three, in array order. -/
def tickEdges (vertices : VertexWords) (i k : Fin 3) : ℤ :=
  decodeVertex vertices i.succ k - decodeVertex vertices 0 k

def edgeWord (w : EdgesWords) (i : Fin 3) : EdgeWords :=
  ![w.1, w.2.1, w.2.2] i

@[simp] theorem edgeWord_zero (w : EdgesWords) : edgeWord w 0 = w.1 := rfl
@[simp] theorem edgeWord_one (w : EdgesWords) : edgeWord w 1 = w.2.1 := rfl
@[simp] theorem edgeWord_two (w : EdgesWords) : edgeWord w 2 = w.2.2 := rfl

def decodeEdge (a : EdgeWords) (k : Fin 3) : ℤ :=
  ![a.1.val, a.2.1.val, a.2.2.val] k

def decodeEdges (w : EdgesWords) (i : Fin 3) : Fin 3 → ℤ :=
  decodeEdge (edgeWord w i)

def EdgeBound (limit : ℤ) (a : EdgeWords) : Prop :=
  ∀ k, |decodeEdge a k| < limit

def EdgesBound (limit : ℤ) (w : EdgesWords) : Prop :=
  ∀ i, EdgeBound limit (edgeWord w i)

theorem edgesBound_mono {r s : ℤ} {w : EdgesWords}
    (h : EdgesBound r w) (larger : r ≤ s) : EdgesBound s w :=
  fun i k => (h i k).trans_le larger

/-- The interpolation numerator at grid point `j`, with denominator `n`. -/
def scaledEdges (start finish : Fin 3 → Fin 3 → ℤ) (n j : ℤ) (i k : Fin 3) : ℤ :=
  (n - j) * start i k + j * finish i k

def detInt (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) +
    a 1 * (b 2 * c 0 - b 0 * c 2) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

def Oriented (positive : Bool) (volume : ℤ) : Prop :=
  if positive then 0 < volume else volume < 0

/-- The six choices using edges from both interval endpoints, in verifier order. -/
def MixedSigns (positive : Bool) (lower upper : Fin 3 → Fin 3 → ℤ) : Prop :=
  Oriented positive (detInt (upper 0) (lower 1) (lower 2)) ∧
  Oriented positive (detInt (lower 0) (upper 1) (lower 2)) ∧
  Oriented positive (detInt (lower 0) (lower 1) (upper 2)) ∧
  Oriented positive (detInt (lower 0) (upper 1) (upper 2)) ∧
  Oriented positive (detInt (upper 0) (lower 1) (upper 2)) ∧
  Oriented positive (detInt (upper 0) (upper 1) (lower 2))

private theorem readWord {α : Type} {n : Usize} (words : Std.Array α n)
    (index : Usize) (i : Fin n.val) (value : index.val = i.val) :
    words.index_usize index = ok (wordAt words i) := by
  have inside : index.val < words.val.length := by
    rw [words.property, value]
    exact i.isLt
  simp only [Std.Array.index_usize, Std.Array.getElem?_Usize_eq,
    List.getElem?_eq_getElem inside, wordAt]
  congr 3

private theorem fits_i128 {value limit : ℤ} (bound : |value| < limit)
    (limitFits : limit ≤ 2 ^ 126) : I128.min ≤ value ∧ value ≤ I128.max := by
  rw [abs_lt] at bound
  rw [I128.min_eq, I128.max_eq]
  omega

private theorem mul_i128 {a b : I128} {r s : ℤ}
    (ha : |a.val| < r) (hb : |b.val| < s) (budget : r * s ≤ 2 ^ 126) :
    ∃ p : I128, a * b = ok p ∧ p.val = a.val * b.val ∧ |p.val| < r * s := by
  have rPos := (abs_nonneg a.val).trans_lt ha
  have bound : |a.val * b.val| < r * s := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha.le (abs_nonneg b.val)).trans_lt
      (mul_lt_mul_of_pos_left hb rPos)
  have fits := fits_i128 bound budget
  obtain ⟨p, run, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨p, run, value, value ▸ bound⟩

private theorem add_i128 {a b : I128} {r s : ℤ}
    (ha : |a.val| < r) (hb : |b.val| < s) (budget : r + s ≤ 2 ^ 126) :
    ∃ p : I128, a + b = ok p ∧ p.val = a.val + b.val ∧ |p.val| < r + s := by
  have bound := (abs_add_le a.val b.val).trans_lt (add_lt_add ha hb)
  have fits := fits_i128 bound budget
  obtain ⟨p, run, value⟩ := spec_imp_exists (I128.add_spec fits.1 fits.2)
  exact ⟨p, run, value, value ▸ bound⟩

private theorem sub_i128 {a b : I128} {r s : ℤ}
    (ha : |a.val| < r) (hb : |b.val| < s) (budget : r + s ≤ 2 ^ 126) :
    ∃ p : I128, a - b = ok p ∧ p.val = a.val - b.val ∧ |p.val| < r + s := by
  have bound : |a.val - b.val| < r + s := by
    rw [sub_eq_add_neg]
    exact (abs_add_le a.val (-b.val)).trans_lt (add_lt_add ha (by simpa only [abs_neg] using hb))
  have fits := fits_i128 bound budget
  obtain ⟨p, run, value⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
  exact ⟨p, run, value, value ▸ bound⟩

private theorem widen_i16 (x : I16) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem widen_u16 (x : U16) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have small : x.val < 2 ^ 16 := x.bv.isLt
  have bound : (x.val : ℤ) ≤ IScalar.max .I128 := by
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 x bound

private theorem subtract_ticks (base tip : I16) :
    ∃ d : I128, IScalar.cast .I128 tip - IScalar.cast .I128 base = ok d ∧
      d.val = tip.val - base.val ∧ |d.val| < (2 ^ 16 : ℤ) := by
  have bound : |(IScalar.cast .I128 tip).val - (IScalar.cast .I128 base).val| < 2 ^ 16 := by
    have baseLo : -(2 : ℤ) ^ 15 ≤ base.val := base.hmin
    have baseHi : base.val < (2 : ℤ) ^ 15 := base.hmax
    have tipLo : -(2 : ℤ) ^ 15 ≤ tip.val := tip.hmin
    have tipHi : tip.val < (2 : ℤ) ^ 15 := tip.hmax
    rw [widen_i16, widen_i16, abs_lt]
    omega
  have fits := fits_i128 bound (by decide)
  obtain ⟨d, run, value⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
  exact ⟨d, run, by rwa [widen_i16, widen_i16] at value, value ▸ bound⟩

private theorem edge_spec (base tip : PointWords) :
    ∃ a : EdgeWords, edge base tip = ok a ∧
      (∀ k, decodeEdge a k = (wordAt tip k).val - (wordAt base k).val) ∧
      EdgeBound (2 ^ 16) a := by
  obtain ⟨x, xRun, xVal, xBound⟩ := subtract_ticks (wordAt base (0 : Fin 3)) (wordAt tip (0 : Fin 3))
  obtain ⟨y, yRun, yVal, yBound⟩ := subtract_ticks (wordAt base (1 : Fin 3)) (wordAt tip (1 : Fin 3))
  obtain ⟨z, zRun, zVal, zBound⟩ := subtract_ticks (wordAt base (2 : Fin 3)) (wordAt tip (2 : Fin 3))
  refine ⟨(x, y, z), ?_, ?_, ?_⟩
  · simp only [edge, lift, bind_tc_ok,
      readWord base 0#usize (0 : Fin 3) rfl, readWord base 1#usize (1 : Fin 3) rfl,
      readWord base 2#usize (2 : Fin 3) rfl, readWord tip 0#usize (0 : Fin 3) rfl,
      readWord tip 1#usize (1 : Fin 3) rfl, readWord tip 2#usize (2 : Fin 3) rfl,
      xRun, yRun, zRun]
  · intro k
    fin_cases k
    · exact xVal
    · exact yVal
    · exact zVal
  · intro k
    fin_cases k
    · exact xBound
    · exact yBound
    · exact zBound

/-- Forming the three tick differences executes exactly for all signed 16-bit vertices. -/
theorem edges_spec (vertices : VertexWords) :
    ∃ w : EdgesWords, edges vertices = ok w ∧ decodeEdges w = tickEdges vertices ∧
      EdgesBound (2 ^ 16) w := by
  let base := wordAt vertices (0 : Fin 4)
  obtain ⟨a, aRun, aVal, aBound⟩ := edge_spec base (wordAt vertices (1 : Fin 4))
  obtain ⟨b, bRun, bVal, bBound⟩ := edge_spec base (wordAt vertices (2 : Fin 4))
  obtain ⟨c, cRun, cVal, cBound⟩ := edge_spec base (wordAt vertices (3 : Fin 4))
  refine ⟨(a, b, c), ?_, ?_, ?_⟩
  · dsimp only [base] at aRun bRun cRun
    simp only [edges, bind_tc_ok,
      readWord vertices 0#usize (0 : Fin 4) rfl, readWord vertices 1#usize (1 : Fin 4) rfl,
      readWord vertices 2#usize (2 : Fin 4) rfl, readWord vertices 3#usize (3 : Fin 4) rfl,
      aRun, bRun, cRun]
  · funext i k
    fin_cases i
    · exact aVal k
    · exact bVal k
    · exact cVal k
  · intro i
    fin_cases i
    · exact aBound
    · exact bBound
    · exact cBound

private theorem scale_coordinate (a b left right : I128)
    (ha : |a.val| < (2 ^ 16 : ℤ)) (hb : |b.val| < (2 ^ 16 : ℤ))
    (hl : |left.val| < (2 ^ 16 : ℤ)) (hr : |right.val| < (2 ^ 16 : ℤ)) :
    ∃ p q sum : I128, left * a = ok p ∧ right * b = ok q ∧ p + q = ok sum ∧
      sum.val = left.val * a.val + right.val * b.val ∧ |sum.val| < (2 ^ 33 : ℤ) := by
  obtain ⟨p, pRun, pVal, pBound⟩ := mul_i128 hl ha (by decide)
  obtain ⟨q, qRun, qVal, qBound⟩ := mul_i128 hr hb (by decide)
  obtain ⟨sum, sumRun, sumVal, sumBound⟩ := add_i128 pBound qBound (by decide)
  exact ⟨p, q, sum, pRun, qRun, sumRun, by rw [sumVal, pVal, qVal], sumBound⟩

private theorem scale_edge_spec (a b : EdgeWords) (left right : I128)
    (ha : EdgeBound (2 ^ 16) a) (hb : EdgeBound (2 ^ 16) b)
    (hl : |left.val| < (2 ^ 16 : ℤ)) (hr : |right.val| < (2 ^ 16 : ℤ)) :
    ∃ out : EdgeWords, scale_edge a b left right = ok out ∧
      (∀ k, decodeEdge out k = left.val * decodeEdge a k + right.val * decodeEdge b k) ∧
      EdgeBound (2 ^ 33) out := by
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, by', bz⟩
  obtain ⟨px, qx, x, pxRun, qxRun, xRun, xVal, xBound⟩ :=
    scale_coordinate ax bx left right (ha 0) (hb 0) hl hr
  obtain ⟨py, qy, y, pyRun, qyRun, yRun, yVal, yBound⟩ :=
    scale_coordinate ay by' left right (ha 1) (hb 1) hl hr
  obtain ⟨pz, qz, z, pzRun, qzRun, zRun, zVal, zBound⟩ :=
    scale_coordinate az bz left right (ha 2) (hb 2) hl hr
  refine ⟨(x, y, z), ?_, ?_, ?_⟩
  · simp only [scale_edge, uncurry_apply_pair, bind_tc_ok,
      pxRun, qxRun, xRun, pyRun, qyRun, yRun, pzRun, qzRun, zRun]
  · intro k
    fin_cases k
    · exact xVal
    · exact yVal
    · exact zVal
  · intro k
    fin_cases k
    · exact xBound
    · exact yBound
    · exact zBound

private theorem widen_u16_bound (x : U16) : |(UScalar.hcast .I128 x).val| < (2 ^ 16 : ℤ) := by
  have small : x.val < 2 ^ 16 := x.bv.isLt
  rw [widen_u16, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast small

/-- Each interpolated coordinate is the exact numerator, with magnitude below `2 ^ 33`. -/
theorem edges_at_spec (start finish : EdgesWords) (n j : U16)
    (hs : EdgesBound (2 ^ 16) start) (he : EdgesBound (2 ^ 16) finish)
    (hpoint : j.val ≤ n.val) :
    ∃ w : EdgesWords, edges_at start finish n j = ok w ∧
      decodeEdges w = scaledEdges (decodeEdges start) (decodeEdges finish) n.val j.val ∧
      EdgesBound (2 ^ 33) w := by
  rcases start with ⟨a, b, c⟩
  rcases finish with ⟨u, v, w⟩
  let right := UScalar.hcast .I128 j
  obtain ⟨left, leftRun, leftVal, _⟩ :=
    sub_i128 (widen_u16_bound n) (widen_u16_bound j) (by decide)
  have rightValue : right.val = (j.val : ℤ) := widen_u16 j
  have leftValue : left.val = (n.val : ℤ) - (j.val : ℤ) := by
    rw [leftVal, widen_u16, widen_u16]
  have hl : |left.val| < (2 ^ 16 : ℤ) := by
    have nSmall : n.val < 2 ^ 16 := n.bv.isLt
    rw [leftValue, abs_lt]
    omega
  have hr : |right.val| < (2 ^ 16 : ℤ) := widen_u16_bound j
  obtain ⟨outA, aRun, aVal, aBound⟩ := scale_edge_spec a u left right (hs 0) (he 0) hl hr
  obtain ⟨outB, bRun, bVal, bBound⟩ := scale_edge_spec b v left right (hs 1) (he 1) hl hr
  obtain ⟨outC, cRun, cVal, cBound⟩ := scale_edge_spec c w left right (hs 2) (he 2) hl hr
  refine ⟨(outA, outB, outC), ?_, ?_, ?_⟩
  · dsimp only [right] at aRun bRun cRun
    simp only [edges_at, lift, bind_tc_ok, uncurry_apply_pair, leftRun, aRun, bRun, cRun]
  · funext i k
    rw [scaledEdges, ← leftValue, ← rightValue]
    fin_cases i
    · exact aVal k
    · exact bVal k
    · exact cVal k
  · intro i
    fin_cases i
    · exact aBound
    · exact bBound
    · exact cBound

private theorem determinant_term (a b c d e : I128)
    (ha : |a.val| < (2 ^ 33 : ℤ)) (hb : |b.val| < (2 ^ 33 : ℤ))
    (hc : |c.val| < (2 ^ 33 : ℤ)) (hd : |d.val| < (2 ^ 33 : ℤ))
    (he : |e.val| < (2 ^ 33 : ℤ)) :
    ∃ p q minor term : I128, b * c = ok p ∧ d * e = ok q ∧ p - q = ok minor ∧
      a * minor = ok term ∧ term.val = a.val * (b.val * c.val - d.val * e.val) ∧
      |term.val| < (2 ^ 100 : ℤ) := by
  obtain ⟨p, pRun, pVal, pBound⟩ := mul_i128 hb hc (by decide)
  obtain ⟨q, qRun, qVal, qBound⟩ := mul_i128 hd he (by decide)
  obtain ⟨minor, minorRun, minorVal, minorBound⟩ := sub_i128 pBound qBound (by decide)
  obtain ⟨term, termRun, termVal, termBound⟩ := mul_i128 ha minorBound (by decide)
  exact ⟨p, q, minor, term, pRun, qRun, minorRun, termRun,
    by rw [termVal, minorVal, pVal, qVal], termBound⟩

/-- The captured determinant computes the integer cross-dot expansion. Every intermediate
fits: each two-product difference is below `2 ^ 67` in magnitude and each term below
`2 ^ 100`. -/
theorem determinant_spec (a b c : EdgeWords)
    (ha : EdgeBound (2 ^ 33) a) (hb : EdgeBound (2 ^ 33) b) (hc : EdgeBound (2 ^ 33) c) :
    ∃ d : I128, determinant a b c = ok d ∧
      d.val = detInt (decodeEdge a) (decodeEdge b) (decodeEdge c) := by
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, by', bz⟩
  rcases c with ⟨cx, cy, cz⟩
  obtain ⟨px, qx, mx, tx, pxRun, qxRun, mxRun, txRun, txVal, txBound⟩ :=
    determinant_term ax by' cz bz cy (ha 0) (hb 1) (hc 2) (hb 2) (hc 1)
  obtain ⟨py, qy, my, ty, pyRun, qyRun, myRun, tyRun, tyVal, tyBound⟩ :=
    determinant_term ay bz cx bx cz (ha 1) (hb 2) (hc 0) (hb 0) (hc 2)
  obtain ⟨pz, qz, mz, tz, pzRun, qzRun, mzRun, tzRun, tzVal, tzBound⟩ :=
    determinant_term az bx cy by' cx (ha 2) (hb 0) (hc 1) (hb 1) (hc 0)
  obtain ⟨xy, xyRun, xyVal, xyBound⟩ := add_i128 txBound tyBound (by decide)
  obtain ⟨d, dRun, dVal, _⟩ := add_i128 xyBound tzBound (by decide)
  refine ⟨d, ?_, ?_⟩
  · simp only [determinant, uncurry_apply_pair, bind_tc_ok,
      pxRun, qxRun, mxRun, txRun, pyRun, qyRun, myRun, tyRun, xyRun,
      pzRun, qzRun, mzRun, tzRun, dRun]
  · rw [dVal, xyVal, txVal, tyVal, tzVal]
    rfl

/-- The sign comparison is strict and follows the starting polarity. -/
theorem has_orientation_spec (d : I128) (positive : Bool) :
    ∃ pass : Bool, has_orientation d positive = ok pass ∧
      (pass = true ↔ Oriented positive d.val) := by
  cases positive
  · refine ⟨decide (d < 0#i128), rfl, ?_⟩
    simp [Oriented, IScalar.lt_equiv]
  · refine ⟨decide (0#i128 < d), rfl, ?_⟩
    simp [Oriented, IScalar.lt_equiv]

private theorem determinant_sign (a b c : EdgeWords) (positive : Bool)
    (ha : EdgeBound (2 ^ 33) a) (hb : EdgeBound (2 ^ 33) b) (hc : EdgeBound (2 ^ 33) c) :
    ∃ (d : I128) (pass : Bool), determinant a b c = ok d ∧
      has_orientation d positive = ok pass ∧
      (pass = true ↔ Oriented positive (detInt (decodeEdge a) (decodeEdge b) (decodeEdge c))) := by
  obtain ⟨d, dRun, dVal⟩ := determinant_spec a b c ha hb hc
  obtain ⟨pass, passRun, sign⟩ := has_orientation_spec d positive
  exact ⟨d, pass, dRun, passRun, dVal ▸ sign⟩

private theorem if_ok_and (a b : Bool) : (if a then ok b else ok false) = ok (a && b) := by
  cases a <;> rfl

/-- The short-circuiting check returns true exactly when all six mixed determinants
have the specified strict sign. -/
theorem mixed_pass_spec (lower upper : EdgesWords) (positive : Bool)
    (hlo : EdgesBound (2 ^ 33) lower) (hhi : EdgesBound (2 ^ 33) upper) :
    ∃ pass : Bool, mixed_pass lower upper positive = ok pass ∧
      (pass = true ↔ MixedSigns positive (decodeEdges lower) (decodeEdges upper)) := by
  rcases lower with ⟨a, b, c⟩
  rcases upper with ⟨u, v, w⟩
  obtain ⟨d₁, p₁, dRun₁, pRun₁, s₁⟩ := determinant_sign u b c positive (hhi 0) (hlo 1) (hlo 2)
  obtain ⟨d₂, p₂, dRun₂, pRun₂, s₂⟩ := determinant_sign a v c positive (hlo 0) (hhi 1) (hlo 2)
  obtain ⟨d₃, p₃, dRun₃, pRun₃, s₃⟩ := determinant_sign a b w positive (hlo 0) (hlo 1) (hhi 2)
  obtain ⟨d₄, p₄, dRun₄, pRun₄, s₄⟩ := determinant_sign a v w positive (hlo 0) (hhi 1) (hhi 2)
  obtain ⟨d₅, p₅, dRun₅, pRun₅, s₅⟩ := determinant_sign u b w positive (hhi 0) (hlo 1) (hhi 2)
  obtain ⟨d₆, p₆, dRun₆, pRun₆, s₆⟩ := determinant_sign u v c positive (hhi 0) (hhi 1) (hlo 2)
  refine ⟨p₁ && (p₂ && (p₃ && (p₄ && (p₅ && p₆)))), ?_, ?_⟩
  · simp only [mixed_pass, uncurry_apply_pair, bind_tc_ok,
      dRun₁, pRun₁, dRun₂, pRun₂, dRun₃, pRun₃,
      dRun₄, pRun₄, dRun₅, pRun₅, dRun₆, pRun₆, if_ok_and]
  · simp only [Bool.and_eq_true_iff, s₁, s₂, s₃, s₄, s₅, s₆, MixedSigns,
      decodeEdges, edgeWord_zero, edgeWord_one, edgeWord_two]

end Max.TetrahedronMotionNativeArithmetic
