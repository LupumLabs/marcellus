import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A reached row discontinuity at a rounding tie

This is the `N = 16`, `b = 0`, `λ = 1/40` slice. Windows are numbered from zero.
The cut is outgoing at window index four and the query is incoming after window five.
The two word tables are witnesses whose margins are checked against the recurrence.
-/

namespace Navier.FrozenAnchorSpan.Branch

open Filter Set
open scoped Topology

set_option autoImplicit false
set_option warningAsError true

abbrev Node := Fin 17

private def step : ℚ := 1 / 16
private def quantum : ℚ := 1 / 64
private def strength : ℚ := 1 / 40

def branchRadius : ℚ := 1 / 1000

private def shifted (k : ℕ) : Bool := k % 2 == 1
private def boundary (i : Node) : Prop := i = 0 ∨ i = 16
private instance (i : Node) : Decidable (boundary i) := inferInstanceAs (Decidable (_ ∨ _))

private def node (s : Bool) (i : Node) : ℚ :=
  if boundary i then (i.val : ℚ) * step
  else ((i.val : ℚ) + if s then 1 / 3 else 0) * step

private def leftWidth (s : Bool) (i : Node) : ℚ := node s i - node s (i - 1)
private def rightWidth (s : Bool) (i : Node) : ℚ := node s (i + 1) - node s i
private def bump (s : Bool) (i : Node) : ℚ := node s i * (1 - node s i) / 2

private def initialSlope (i : Node) : ℚ := node false i ^ 2 - node false i

private def initial {K : Type*} [Field K] (a : K) (i : Node) : K :=
  (node false i : K) + a * (initialSlope i : K)

private def leftMean {K : Type*} [Field K] (s : Bool) (z : Node → K) (i : Node) : K :=
  (z i - z (i - 1)) / (leftWidth s i : K)

private def rightMean {K : Type*} [Field K] (s : Bool) (z : Node → K) (i : Node) : K :=
  (z (i + 1) - z i) / (rightWidth s i : K)

private def flux {K : Type*} [Field K] (s : Bool) (z : Node → K) (i : Node) : K :=
  if boundary i then 0
  else
    let l := leftMean s z i - 1
    let r := rightMean s z i - 1
    (bump s i : K) * (1 + (strength : K) * (l ^ 2 + r ^ 2) / 2) - (strength : K) * (r - l) / 4

private def remap {K : Type*} [Field K] (s : Bool) (z : Node → K) (i : Node) : K :=
  if boundary i then z i
  else if s then
    if i = 1 then (z 0 + 3 * z 1) / 4 else (z (i - 1) + 2 * z i) / 3
  else (2 * z i + z (i + 1)) / 3

/-- Nearest integer, with the even integer selected at a midpoint. -/
noncomputable def nearestEven (x : ℝ) : ℤ :=
  let lower := ⌊x⌋
  let midpoint := (lower : ℝ) + 1 / 2
  if x < midpoint then lower
  else if midpoint < x then lower + 1
  else if lower % 2 = 0 then lower else lower + 1

private theorem nearestEven_of_open_interval {x : ℝ} {w : ℤ}
    (lo : (w : ℝ) - 1 / 2 < x) (hi : x < (w : ℝ) + 1 / 2) : nearestEven x = w := by
  by_cases hx : x < (w : ℝ)
  · have floor_eq : ⌊x⌋ = w - 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have midpoint_lt : ((w - 1 : ℤ) : ℝ) + 1 / 2 < x := by push_cast; linarith
    simp only [nearestEven, floor_eq, if_neg (not_lt.mpr midpoint_lt.le), if_pos midpoint_lt,
      sub_add_cancel]
  · have floor_eq : ⌊x⌋ = w := Int.floor_eq_iff.mpr ⟨le_of_not_gt hx, by linarith⟩
    simp only [nearestEven, floor_eq, if_pos hi]

private theorem nearestEven_zero : nearestEven 0 = 0 :=
  nearestEven_of_open_interval (by norm_num) (by norm_num)

private theorem nearestEven_even_upper {w : ℤ} (h : (w - 1) % 2 ≠ 0) :
    nearestEven ((w : ℝ) - 1 / 2) = w := by
  have floor_eq : ⌊(w : ℝ) - 1 / 2⌋ = w - 1 :=
    Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have midpoint : ((w - 1 : ℤ) : ℝ) + 1 / 2 = (w : ℝ) - 1 / 2 := by push_cast; ring
  simp only [nearestEven, floor_eq, midpoint, lt_irrefl, if_false, if_neg h, sub_add_cancel]

private noncomputable def scaledFlux (s : Bool) (z : Node → ℝ) (i : Node) : ℝ :=
  flux s z i / (quantum : ℝ)

private def idealStep {K : Type*} [Field K] (k : ℕ) (z : Node → K) : Node → K :=
  remap (shifted k) (fun i => z i - (step : K) * flux (shifted k) z i)

/-- Starting states of the exact ideal history. The parity of `k` determines its mesh. -/
def idealStart {K : Type*} [Field K] (a : K) : ℕ → Node → K
  | 0 => initial a
  | k + 1 => idealStep k (idealStart a k)

/-- Starting states obtained using the actual nearest-even words. -/
noncomputable def roundedStart (a : ℝ) : ℕ → Node → ℝ
  | 0 => initial a
  | k + 1 =>
    let z := roundedStart a k
    remap (shifted k) (fun i =>
      z i - ((step * quantum : ℚ) : ℝ) * (nearestEven (scaledFlux (shifted k) z i) : ℝ))

noncomputable def reachedWord (a : ℝ) (k : ℕ) (i : Node) : ℤ :=
  nearestEven (scaledFlux (shifted k) (roundedStart a k) i)

private def signed {K : Type*} [Neg K] (positive : Bool) (t : K) : K :=
  if positive then t else -t

/-- The six candidate word arrays. The `true` side uses `a = t`, the other uses `a = -t`. -/
def branchWords (positive : Bool) (k : ℕ) : Node → ℤ :=
  if shifted k then ![0, 2, 4, 5, 6, 7, 8, 8, 8, 8, 7, 7, 6, 4, 3, 1, 0]
  else if k = 0 ∧ !positive then ![0, 2, 4, 5, 6, 7, 8, 8, 8, 8, 8, 7, 6, 5, 4, 2, 0]
  else if (k = 4 ∧ !positive) ∨ (k = 2 ∧ positive) then
    ![0, 2, 3, 5, 6, 7, 7, 8, 8, 8, 8, 7, 6, 5, 3, 2, 0]
  else ![0, 2, 3, 5, 6, 7, 7, 8, 8, 8, 7, 7, 6, 5, 3, 2, 0]

private def roundedBase (positive : Bool) : ℕ → Node → ℚ
  | 0 => node false
  | k + 1 => remap (shifted k) (fun i =>
      roundedBase positive k i - (step * quantum) * (branchWords positive k i : ℚ))

private def roundedSlope (positive : Bool) : ℕ → Node → ℚ
  | 0 => fun i => signed positive (initialSlope i)
  | k + 1 => remap (shifted k) (roundedSlope positive k)

private noncomputable def branchStart (positive : Bool) (k : ℕ) (t : ℝ) (i : Node) : ℝ :=
  (roundedBase positive k i : ℝ) + t * (roundedSlope positive k i : ℝ)

private structure Quadratic where
  constant : ℚ
  linear : ℚ
  quadratic : ℚ

private noncomputable def Quadratic.eval (p : Quadratic) (t : ℝ) : ℝ :=
  (p.constant : ℝ) + t * ((p.linear : ℝ) + t * (p.quadratic : ℝ))

private def Quadratic.positiveThrough (p : Quadratic) : Bool :=
  if p.constant = 0 then
    if p.linear = 0 then decide (0 < p.quadratic)
    else decide (branchRadius * |p.quadratic| < p.linear)
  else decide (branchRadius * (|p.linear| + branchRadius * |p.quadratic|) < p.constant)

private theorem Quadratic.eval_pos {p : Quadratic} (h : p.positiveThrough = true) {t : ℝ}
    (ht : 0 < t) (hr : t ≤ (branchRadius : ℝ)) : 0 < p.eval t := by
  have absQuadratic : |t * (p.quadratic : ℝ)| ≤ (branchRadius : ℝ) * |(p.quadratic : ℝ)| := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  unfold Quadratic.positiveThrough at h
  split_ifs at h with hc hl
  · have hq : (0 : ℝ) < (p.quadratic : ℝ) := by
      exact_mod_cast (of_decide_eq_true h : 0 < p.quadratic)
    simpa only [Quadratic.eval, hc, hl, Rat.cast_zero, zero_add] using mul_pos ht (mul_pos ht hq)
  · have margin : (branchRadius : ℝ) * |(p.quadratic : ℝ)| < (p.linear : ℝ) := by
      exact_mod_cast (of_decide_eq_true h : branchRadius * |p.quadratic| < p.linear)
    have hinner : 0 < (p.linear : ℝ) + t * (p.quadratic : ℝ) := by
      linarith only [(abs_le.mp absQuadratic).1, margin]
    simpa only [Quadratic.eval, hc, Rat.cast_zero, zero_add] using mul_pos ht hinner
  · have margin : (branchRadius : ℝ) * (|(p.linear : ℝ)| +
        (branchRadius : ℝ) * |(p.quadratic : ℝ)|) < (p.constant : ℝ) := by
      exact_mod_cast (of_decide_eq_true h :
        branchRadius * (|p.linear| + branchRadius * |p.quadratic|) < p.constant)
    have absTail : |t * ((p.linear : ℝ) + t * (p.quadratic : ℝ))| ≤
        (branchRadius : ℝ) * (|(p.linear : ℝ)| + (branchRadius : ℝ) * |(p.quadratic : ℝ)|) := by
      rw [abs_mul, abs_of_pos ht]
      have hInner := (abs_add_le (p.linear : ℝ) (t * (p.quadratic : ℝ))).trans
        (add_le_add le_rfl absQuadratic)
      exact (mul_le_mul_of_nonneg_left hInner ht.le).trans
        (mul_le_mul_of_nonneg_right hr
          (add_nonneg (abs_nonneg _) (mul_nonneg (ht.le.trans hr) (abs_nonneg _))))
    unfold Quadratic.eval
    linarith only [(abs_le.mp absTail).1, margin]

private def fluxPolynomial (positive : Bool) (k : ℕ) (i : Node) : Quadratic :=
  let s := shifted k
  let base := roundedBase positive k
  let slope := roundedSlope positive k
  let l := leftMean s base i - 1
  let r := rightMean s base i - 1
  let dl := leftMean s slope i
  let dr := rightMean s slope i
  ⟨flux s base i / quantum,
   strength * (bump s i * (l * dl + r * dr) - (dr - dl) / 4) / quantum,
   strength * bump s i * (dl ^ 2 + dr ^ 2) / 2 / quantum⟩

private def lowerMargin (p : Quadratic) (word : ℤ) : Quadratic :=
  ⟨p.constant - word + 1 / 2, p.linear, p.quadratic⟩

private def upperMargin (p : Quadratic) (word : ℤ) : Quadratic :=
  ⟨word + 1 / 2 - p.constant, -p.linear, -p.quadratic⟩

private theorem scaledFlux_branch (positive : Bool) (k : ℕ) (i : Node) (t : ℝ)
    (hi : ¬ boundary i) :
    scaledFlux (shifted k) (branchStart positive k t) i = (fluxPolynomial positive k i).eval t := by
  simp only [scaledFlux, fluxPolynomial, Quadratic.eval, flux, if_neg hi, leftMean, rightMean,
    branchStart, Rat.cast_id, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow,
    Rat.cast_one, Rat.cast_ofNat]
  ring

private def checked (positive : Bool) (k : Fin 6) (i : Node) : Bool :=
  let w := branchWords positive k.val i
  if boundary i then decide (w = 0)
  else
    let p := fluxPolynomial positive k.val i
    (lowerMargin p w).positiveThrough && (upperMargin p w).positiveThrough

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem margin_certificate : ∀ (positive : Bool) (k : Fin 6) (i : Node),
    checked positive k i = true := by
  decide +kernel

private theorem branch_rounds (positive : Bool) (k : Fin 6) (i : Node) {t : ℝ}
    (ht : 0 < t) (hr : t ≤ (branchRadius : ℝ)) :
    nearestEven (scaledFlux (shifted k.val) (branchStart positive k.val t) i) =
      branchWords positive k.val i := by
  have cert := margin_certificate positive k i
  by_cases hb : boundary i
  · have w := of_decide_eq_true (by simpa only [checked, if_pos hb] using cert :
      decide (branchWords positive k.val i = 0) = true)
    simp only [scaledFlux, flux, if_pos hb, zero_div, nearestEven_zero, w]
  · simp only [checked, if_neg hb, Bool.and_eq_true] at cert
    have lower := Quadratic.eval_pos cert.1 ht hr
    have upper := Quadratic.eval_pos cert.2 ht hr
    rw [scaledFlux_branch _ _ _ _ hb]
    apply nearestEven_of_open_interval
    · simp only [lowerMargin, Quadratic.eval, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_one, Rat.cast_ofNat] at lower ⊢
      linarith only [lower]
    · simp only [upperMargin, Quadratic.eval, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg] at upper ⊢
      linarith only [upper]

private theorem remap_cast (s : Bool) (z : Node → ℚ) (i : Node) :
    remap s (fun j => (z j : ℝ)) i = ((remap s z i : ℚ) : ℝ) := by
  unfold remap
  split_ifs <;> push_cast <;> rfl

private theorem remap_affine (s : Bool) (u v : Node → ℝ) (t : ℝ) (i : Node) :
    remap s (fun j => u j + t * v j) i = remap s u i + t * remap s v i := by
  unfold remap
  split_ifs <;> ring

private theorem branchStart_succ (positive : Bool) (k : ℕ) (t : ℝ) :
    branchStart positive (k + 1) t = remap (shifted k) (fun i => branchStart positive k t i -
      ((step * quantum : ℚ) : ℝ) * (branchWords positive k i : ℝ)) := by
  funext i
  have h : (fun j => branchStart positive k t j -
      ((step * quantum : ℚ) : ℝ) * (branchWords positive k j : ℝ)) =
    (fun j => ((roundedBase positive k j -
      step * quantum * (branchWords positive k j : ℚ) : ℚ) : ℝ) +
      t * (roundedSlope positive k j : ℝ)) := by
    funext j
    simp only [branchStart, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
    ring
  rw [h, remap_affine, remap_cast, remap_cast]
  rfl

/-- On both punctured half-intervals the actual reached states agree with the branch replay. -/
private theorem branch_reached (positive : Bool) {t : ℝ} (ht : 0 < t)
    (hr : t ≤ (branchRadius : ℝ)) (k : ℕ) (hk : k ≤ 6) :
    roundedStart (signed positive t) k = branchStart positive k t := by
  induction k with
  | zero =>
    funext i
    cases positive <;> simp [roundedStart, initial, branchStart, roundedBase, roundedSlope, signed]
  | succ k ih =>
    have hk' : k < 6 := hk
    have reach := ih hk'.le
    rw [roundedStart, branchStart_succ, reach]
    congr 1
    funext i
    rw [branch_rounds positive ⟨k, hk'⟩ i ht hr]

/-- All six actual nearest-even word arrays are fixed on each punctured half-interval. -/
theorem reached_words (positive : Bool) (k : Fin 6) (i : Node) {t : ℝ} (ht : 0 < t)
    (hr : t ≤ (branchRadius : ℝ)) :
    reachedWord (if positive then t else -t) k.val i = branchWords positive k.val i := by
  change reachedWord (signed positive t) k.val i = _
  rw [reachedWord, branch_reached positive ht hr k.val k.isLt.le]
  exact branch_rounds positive k i ht hr

private theorem flux_cast (s : Bool) (z : Node → ℚ) (i : Node) :
    flux s (fun j => (z j : ℝ)) i = ((flux s z i : ℚ) : ℝ) := by
  unfold flux
  split_ifs <;> simp only [leftMean, rightMean, Rat.cast_id, Rat.cast_zero, Rat.cast_sub, Rat.cast_add,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]

private theorem flat_word {i : Node} {w : ℤ}
    (phase : flux false (node false) i / quantum = (w : ℚ) - 1 / 2)
    (parity : (w - 1) % 2 ≠ 0) : reachedWord 0 0 i = w := by
  have hInit : roundedStart 0 0 = fun j => (node false j : ℝ) := by
    funext j
    simp only [roundedStart, initial, zero_mul, add_zero]
  have h : scaledFlux false (roundedStart 0 0) i = ((flux false (node false) i / quantum : ℚ) : ℝ) := by
    simp only [scaledFlux, hInit, Rat.cast_div, flux_cast]
  change nearestEven (scaledFlux false (roundedStart 0 0) i) = w
  rw [h, phase]
  push_cast
  exact nearestEven_even_upper parity

/-- The four first-window midpoints are rounded to the even word at the flat parameter. -/
theorem first_tie_words {t : ℝ} (ht : 0 < t) (hr : t ≤ (branchRadius : ℝ)) :
    let sites : List Node := [2, 6, 10, 14]
    sites.map (reachedWord (-t) 0) = [4, 8, 8, 4] ∧
    sites.map (reachedWord 0 0) = [4, 8, 8, 4] ∧
    sites.map (reachedWord t 0) = [3, 7, 7, 3] := by
  dsimp only
  have hminus : reachedWord (-t) 0 = branchWords false 0 :=
    funext fun i => reached_words false 0 i ht hr
  have hplus : reachedWord t 0 = branchWords true 0 :=
    funext fun i => reached_words true 0 i ht hr
  rw [hminus, hplus]
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  have h2 := flat_word (i := 2) (w := 4) (by decide +kernel) (by decide +kernel)
  have h6 := flat_word (i := 6) (w := 8) (by decide +kernel) (by decide +kernel)
  have h10 := flat_word (i := 10) (w := 8) (by decide +kernel) (by decide +kernel)
  have h14 := flat_word (i := 14) (w := 4) (by decide +kernel) (by decide +kernel)
  simp [h2, h6, h10, h14]

private def leftFactor (s : Bool) (i : Node) : ℚ := step / leftWidth s i * strength
private def rightFactor (s : Bool) (i : Node) : ℚ := step / rightWidth s i * strength

private def secant {K : Type*} [Field K] (s : Bool) (rounded ideal v : Node → K) (i : Node) : K :=
  if boundary i then v i
  else
    let ml := (leftMean s rounded i + leftMean s ideal i) / 2 - 1
    let mr := (rightMean s rounded i + rightMean s ideal i) / 2 - 1
    let α := (leftFactor s i : K) * (1 / 4 + (bump s i : K) * ml)
    let β := (rightFactor s i : K) * (1 / 4 - (bump s i : K) * mr)
    α * v (i - 1) + (1 - α - β) * v i + β * v (i + 1)

private def hatWeight (s : Bool) (i : Node) : ℚ :=
  let dl := leftWidth s i
  let dr := rightWidth s i
  if i = 0 then dr ^ 2 / 8 - 3 * dr / 16
  else if i = 16 then 3 * dl / 16 - dl ^ 2 / 8
  else (12 * node s i - 6) * (dl + dr) / 32 + (dr ^ 2 - dl ^ 2) / 8

private def coordinateProbe {K : Type*} [Field K] (i j : Node) : K := if j = i then 1 else 0

private def suffixColumn {K : Type*} [Field K] (rounded ideal : ℕ → Node → K) (i : Node) : K :=
  let afterFirst := secant false (rounded 4) (ideal 4) (coordinateProbe i)
  let incoming := secant true (rounded 5) (ideal 5) (remap false afterFirst)
  ∑ j : Node, (hatWeight true j : K) * incoming j

/-- The reached coefficient on a single cut probe for `c = 1/4` outgoing and `T = 3/8` incoming.
For an interior `i`, the coordinate probe is pinned to zero at both endpoints. -/
noncomputable def reachedRow (a : ℝ) (i : Node) : ℝ := suffixColumn (roundedStart a) (idealStart a) i

/-- The polynomial continuation of the reached row from either side of the tie. -/
noncomputable def branchRow (positive : Bool) (t : ℝ) (i : Node) : ℝ :=
  suffixColumn (fun k => branchStart positive k t) (idealStart (signed positive t)) i

theorem branch_row_reached (positive : Bool) {t : ℝ} (ht : 0 < t) (hr : t ≤ (branchRadius : ℝ))
    (i : Node) :
    reachedRow (if positive then t else -t) i = branchRow positive t i := by
  change reachedRow (signed positive t) i = _
  simp only [reachedRow, branchRow, suffixColumn,
    branch_reached positive ht hr 4 (by decide), branch_reached positive ht hr 5 (by decide)]

private theorem idealStart_cast (a : ℚ) (k : ℕ) :
    idealStart (a : ℝ) k = fun i => ((idealStart a k i : ℚ) : ℝ) := by
  induction k with
  | zero =>
    funext i
    simp only [idealStart, initial, Rat.cast_id, Rat.cast_add, Rat.cast_mul]
  | succ k ih =>
    funext i
    simp only [idealStart, idealStep, ih, ← remap_cast, Rat.cast_sub, Rat.cast_mul, Rat.cast_id,
      flux_cast]

private theorem secant_cast (s : Bool) (rounded ideal v : Node → ℚ) (i : Node) :
    secant s (fun j => (rounded j : ℝ)) (fun j => (ideal j : ℝ)) (fun j => (v j : ℝ)) i =
      ((secant s rounded ideal v i : ℚ) : ℝ) := by
  unfold secant
  split_ifs
  · rfl
  · simp only [leftMean, rightMean, Rat.cast_id, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat]

private theorem coordinateProbe_cast (i j : Node) :
    (coordinateProbe i j : ℝ) = ((coordinateProbe i j : ℚ) : ℝ) := by
  unfold coordinateProbe
  split_ifs <;> simp

private theorem suffixColumn_cast (rounded ideal : ℕ → Node → ℚ) (i : Node) :
    suffixColumn (fun k j => (rounded k j : ℝ)) (fun k j => (ideal k j : ℝ)) i =
      ((suffixColumn rounded ideal i : ℚ) : ℝ) := by
  simp only [suffixColumn, Rat.cast_sum, Rat.cast_mul, Rat.cast_id, ← secant_cast, ← remap_cast,
    ← coordinateProbe_cast]

private def baseRow (positive : Bool) (i : Node) : ℚ :=
  suffixColumn (roundedBase positive) (idealStart 0) i

private theorem branchRow_zero (positive : Bool) (i : Node) :
    branchRow positive 0 i = (baseRow positive i : ℝ) := by
  unfold branchRow baseRow
  have hRounded : (fun k => branchStart positive k 0) = fun k j => (roundedBase positive k j : ℝ) := by
    funext k j
    simp only [branchStart, zero_mul, add_zero]
  have hIdeal : idealStart (signed positive (0 : ℝ)) = fun k j =>
      ((idealStart (0 : ℚ) k j : ℚ) : ℝ) := by
    have h0 : signed positive (0 : ℝ) = ((0 : ℚ) : ℝ) := by cases positive <;> simp [signed]
    rw [h0]
    funext k
    exact idealStart_cast 0 k
  rw [hRounded, hIdeal, suffixColumn_cast]

private theorem continuous_remap (s : Bool) (z : ℝ → Node → ℝ)
    (hz : ∀ i, Continuous fun t => z t i) (i : Node) : Continuous fun t => remap s (z t) i := by
  unfold remap
  split_ifs <;> fun_prop (disch := exact hz _)

private theorem continuous_flux (s : Bool) (z : ℝ → Node → ℝ)
    (hz : ∀ i, Continuous fun t => z t i) (i : Node) : Continuous fun t => flux s (z t) i := by
  unfold flux
  split_ifs
  · exact continuous_const
  · unfold leftMean rightMean
    fun_prop (disch := exact hz _)

private theorem continuous_idealStart (a : ℝ → ℝ) (ha : Continuous a) (k : ℕ) (i : Node) :
    Continuous fun t => idealStart (a t) k i := by
  induction k generalizing i with
  | zero =>
    simp only [idealStart, initial]
    fun_prop
  | succ k ih =>
    simp only [idealStart, idealStep]
    refine continuous_remap _ _ (fun j => ?_) i
    exact (ih j).sub (continuous_const.mul (continuous_flux (shifted k) _ ih j))

private theorem continuous_secant (s : Bool) (r z v : ℝ → Node → ℝ)
    (hr : ∀ i, Continuous fun t => r t i) (hz : ∀ i, Continuous fun t => z t i)
    (hv : ∀ i, Continuous fun t => v t i) (i : Node) :
    Continuous fun t => secant s (r t) (z t) (v t) i := by
  unfold secant
  split_ifs
  · exact hv i
  · unfold leftMean rightMean
    fun_prop (disch := first | exact hr _ | exact hz _ | exact hv _)

private theorem continuous_suffixColumn (r z : ℝ → ℕ → Node → ℝ)
    (hr : ∀ k i, Continuous fun t => r t k i) (hz : ∀ k i, Continuous fun t => z t k i)
    (i : Node) : Continuous fun t => suffixColumn (r t) (z t) i := by
  unfold suffixColumn
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  refine continuous_secant _ _ _ _ (hr 5) (hz 5) (fun l => ?_) j
  refine continuous_remap _ _ (fun m => ?_) l
  exact continuous_secant false (fun t => r t 4) (fun t => z t 4) (fun _ => coordinateProbe i)
    (hr 4) (hz 4) (fun _ => continuous_const) m

theorem continuous_branchRow (positive : Bool) (i : Node) :
    Continuous fun t => branchRow positive t i := by
  unfold branchRow
  apply continuous_suffixColumn
  · intro k j
    unfold branchStart
    fun_prop
  · intro k j
    have ha : Continuous (signed positive : ℝ → ℝ) := by
      cases positive
      · exact continuous_neg
      · exact continuous_id
    exact continuous_idealStart (signed positive) ha k j

private theorem eventually_in_branch :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ (branchRadius : ℝ) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < (branchRadius : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num [branchRadius]))
  filter_upwards [hpos, hsmall] with t ht hr
  exact ⟨ht, hr.le⟩

/-- The branch values at zero are the real one-sided limits of the actually reached rows. -/
theorem branch_limit (positive : Bool) (i : Node) :
    Tendsto (fun t => reachedRow (if positive then t else -t) i) (𝓝[>] (0 : ℝ))
      (𝓝 (branchRow positive 0 i)) := by
  refine (continuous_branchRow positive i).continuousWithinAt.tendsto.congr' ?_
  filter_upwards [eventually_in_branch] with t ht
  exact (branch_row_reached positive ht.1 ht.2 i).symm

/-- A checked rational checkpoint at the third remap shares the ideal prefix in the replay. -/
private def flatIdealThird (i : Node) : ℚ :=
  let numerators : Node → ℕ := ![0,
    127744898052215882052011153747, 224735778058455248111247529702,
    322973424479576832831895722306, 422436728921391974034248284125,
    523125468384073408750521504510, 625039612972091392509788125437,
    728179142429606260168590061482, 832544045849739303406068885621,
    938134321674373053584087188590, 1044949977694122750813626167365,
    1152991031048478998922709915722, 1262257508226121607849604052077,
    1372749443899403966748312013246, 1484466411094786026107072527025,
    1597361000419780906708044272850, 1673106110681818081341210624000]
  (numerators i : ℚ) / 1673106110681818081341210624000

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem flatIdealThird_exact : ∀ i, idealStart (0 : ℚ) 3 i = flatIdealThird i := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rational_site_four_gap :
    (19 / 100000000 : ℚ) < baseRow false 4 - baseRow true 4 ∧
      baseRow false 4 - baseRow true 4 < 191 / 1000000000 := by
  have atFour : idealStart (0 : ℚ) 4 = idealStep 3 flatIdealThird := by
    rw [idealStart, funext flatIdealThird_exact]
  have atFive : idealStart (0 : ℚ) 5 = idealStep 4 (idealStep 3 flatIdealThird) := by
    rw [idealStart, atFour]
  simp only [baseRow, suffixColumn, atFour, atFive]
  decide +kernel

/-- The limiting cut coefficient at the fourth interior node separates the two sides. -/
theorem limiting_site_four_gap :
    (19 / 100000000 : ℝ) < branchRow false 0 4 - branchRow true 0 4 ∧
      branchRow false 0 4 - branchRow true 0 4 < 191 / 1000000000 := by
  simp only [branchRow_zero]
  constructor
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr rational_site_four_gap.1
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr rational_site_four_gap.2

private def interior : Finset Node := Finset.univ.filter (fun i => ¬ boundary i)

/-- The row one-norm distance on the endpoint-pinned cut cube. -/
noncomputable def rowDistance (a a' : ℝ) : ℝ :=
  ∑ i ∈ interior, |reachedRow a i - reachedRow a' i|

/-- Arbitrarily close admitted parameters on opposite sides have separated reached rows. -/
theorem opposite_row_gap : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
    (19 / 100000000 : ℝ) < rowDistance (-t) t := by
  have hminus := branch_limit false 4
  have hplus := branch_limit true 4
  change Tendsto (fun t => reachedRow (-t) 4) _ _ at hminus
  change Tendsto (fun t => reachedRow t 4) _ _ at hplus
  filter_upwards [(hminus.sub hplus).eventually_const_lt limiting_site_four_gap.1] with t ht
  have coordinate := Finset.single_le_sum
    (f := fun i => |reachedRow (-t) i - reachedRow t i|)
    (fun i _ => abs_nonneg _) (show (4 : Node) ∈ interior by decide +kernel)
  exact ht.trans_le ((le_abs_self _).trans coordinate)

/-- No vanishing modulus can bound the row distance for this width with zero mesh allowance. -/
theorem no_zero_allowance_modulus (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ¬ ∀ a a' : ℝ, |a| ≤ 1 / 20 → |a'| ≤ 1 / 20 → rowDistance a a' ≤ ω |a - a'| := by
  intro bound
  have twice : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : ContinuousWithinAt (fun t : ℝ => 2 * t) (Ioi 0) 0 :=
        (continuous_id.const_mul 2).continuousWithinAt
      simpa only [mul_zero] using hcont.tendsto
    · filter_upwards [eventually_in_branch] with t ht
      exact mul_pos (by norm_num) ht.1
  have bad : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [opposite_row_gap, eventually_in_branch,
      (hω.comp twice).eventually_lt_const (show (0 : ℝ) < 19 / 100000000 by norm_num)]
      with t hgap ht hsmall
    have ha : |t| ≤ (1 / 20 : ℝ) := by
      rw [abs_of_pos ht.1]
      exact ht.2.trans (by norm_num [branchRadius])
    have hd : |-t - t| = 2 * t := by rw [abs_of_nonpos (by linarith only [ht.1])]; ring
    have upper := bound (-t) t (by simpa only [abs_neg] using ha) ha
    rw [hd] at upper
    exact (lt_irrefl _ (hgap.trans_le (upper.trans hsmall.le)))
  exact bad.exists.choose_spec

end Navier.FrozenAnchorSpan.Branch
