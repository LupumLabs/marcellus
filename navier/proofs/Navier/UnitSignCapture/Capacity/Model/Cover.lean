import Navier.UnitSignCapture.Capacity.Model.Complete

/-! Acceptance decided in the Lean kernel. `passL` is the kernel leaf test computed as list
arithmetic (`roundsL_spec`: the lists hold `accCoef` and `powerCoef` below 33; `passL_spec`:
`passL` gives `ControlsPass`). `splitCover split d c` bisects below `c` the cells where `split`
holds, with fuel `d`; its leaves tile `c` (`splitCover_contiguous`) at depth at most
`c.depth + d` (`splitCover_depth`). `verify_of_cover`: if `passL` holds on every leaf of such a
cover of `[0, 1]` within the caps, `verify_unit_sign` accepts the trivial certificate, by
`verify_region_of_tiling`. A concrete cover is checked with `decide +kernel`. -/

namespace Navier.UnitSignCapture.Capacity

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial
  Navier.Semantics.UnitSign

set_option autoImplicit false

/-! The kernel leaf test as list arithmetic. -/

/-- The list form of `stepCoef`: `low · poly_k + high · poly_(k-1) + factor · other_k`. -/
def stepL (poly : List ℤ) (low high factor : ℤ) (other : List ℤ) : List ℤ :=
  List.zipWith (fun x o => x + factor * o)
    (List.zipWith (fun c p => low * c + high * p) poly (0 :: poly)) other

/-- `x` and 32 zeros. -/
def unitL (x : ℤ) : List ℤ := x :: List.replicate 32 0

/-- The accumulator and the power after `m` rounds of `leaf_controls` on the leaf `(a, s)` at
formal degree `n`. -/
def roundsL (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => (unitL (h n), unitL 1)
  | m + 1 =>
    let r := roundsL h n a s m
    let power := stepL r.2 s s 0 (unitL 0)
    (stepL r.1 a (a + 1) (h (n - (m + 1))) power, power)

/-- The kernel leaf test on the controls `c`: `0 < c_0`, `0 < c_n`, every `c_k` nonnegative. -/
def controlsL (n : ℕ) (c : List ℤ) : Bool :=
  decide (0 < c.getD 0 0) && decide (0 < c.getD n 0) && c.all fun x => decide (0 ≤ x)

/-- The kernel leaf test on the leaf `l` at formal degree `n`. -/
def passL (h : ℕ → ℤ) (n : ℕ) (l : Leaf) : Bool :=
  controlsL n (roundsL h n (l.index : ℤ) (2 ^ l.depth) n).1

theorem unitL_spec (x : ℤ) :
    (unitL x).length = 33 ∧ ∀ k < 33, (unitL x).getD k 0 = if k = 0 then x else 0 := by
  refine ⟨by simp [unitL], fun k inside => ?_⟩
  rcases k with _ | k
  · simp [unitL]
  · rw [show (unitL x).getD (k + 1) 0 = (List.replicate 32 (0 : ℤ)).getD k 0 from rfl,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]
    simp

theorem stepL_spec {poly other : List ℤ} (hp : poly.length = 33) (ho : other.length = 33)
    (low high factor : ℤ) {P O : ℕ → ℤ} (hP : ∀ k < 33, poly.getD k 0 = P k)
    (hO : ∀ k < 33, other.getD k 0 = O k) :
    (stepL poly low high factor other).length = 33 ∧
      ∀ k < 33, (stepL poly low high factor other).getD k 0 = stepCoef P low high factor O k := by
  have length : (stepL poly low high factor other).length = 33 := by
    simp [stepL, hp, ho]
  refine ⟨length, fun k inside => ?_⟩
  have hp' : k < poly.length := by omega
  have ho' : k < other.length := by omega
  have shifted : k < (0 :: poly).length := by simp; omega
  have unfolded : (stepL poly low high factor other).getD k 0 =
      low * poly[k] + high * (0 :: poly)[k] + factor * other[k] := by
    rw [List.getD_eq_getElem _ _ (by omega : k < (stepL poly low high factor other).length)]
    simp only [stepL, List.getElem_zipWith]
  rw [unfolded]
  unfold stepCoef prev
  rw [← hP k inside, ← hO k inside, List.getD_eq_getElem _ _ hp', List.getD_eq_getElem _ _ ho']
  rcases k with _ | k
  · simp
  · have before := hP k (by omega)
    rw [List.getD_eq_getElem _ _ (by omega : k < poly.length)] at before
    simp [before]

/-- For every `m`: both lists of `roundsL h n a s m` have 33 entries, and entry `k < 33` is
`accCoef h n a s m k` and `powerCoef s m k`. -/
theorem roundsL_spec (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) (m : ℕ) :
    (roundsL h n a s m).1.length = 33 ∧ (roundsL h n a s m).2.length = 33 ∧
      ∀ k < 33, (roundsL h n a s m).1.getD k 0 = accCoef h n a s m k ∧
        (roundsL h n a s m).2.getD k 0 = powerCoef s m k := by
  induction m with
  | zero =>
    simp only [roundsL]
    refine ⟨(unitL_spec _).1, (unitL_spec _).1, fun k inside => ⟨?_, ?_⟩⟩
    · exact ((unitL_spec _).2 k inside).trans rfl
    · exact ((unitL_spec _).2 k inside).trans rfl
  | succ m ih =>
    obtain ⟨accLength, powerLength, same⟩ := ih
    obtain ⟨zeroLength, zero⟩ := unitL_spec 0
    obtain ⟨stepLength, stepSame⟩ := stepL_spec powerLength zeroLength s s 0
      (P := powerCoef s m) (O := fun _ => 0) (fun k inside => (same k inside).2)
      (fun k inside => by rw [zero k inside]; simp)
    obtain ⟨accStepLength, accStepSame⟩ := stepL_spec accLength stepLength a (a + 1)
      (h (n - (m + 1))) (P := accCoef h n a s m) (O := powerCoef s (m + 1))
      (fun k inside => (same k inside).1) (fun k inside => (stepSame k inside).trans rfl)
    simp only [roundsL]
    refine ⟨accStepLength, stepLength, fun k inside => ⟨?_, ?_⟩⟩
    · exact (accStepSame k inside).trans rfl
    · exact (stepSame k inside).trans rfl

/-- With `n < 33` and `passL h n l = true`:
`ControlsPass (accCoef h n l.index (2 ^ l.depth) n) n`. -/
theorem passL_spec (h : ℕ → ℤ) {n : ℕ} (small : n < 33) (l : Leaf)
    (pass : passL h n l = true) :
    ControlsPass (accCoef h n l.index (2 ^ l.depth) n) n := by
  obtain ⟨length, -, same⟩ := roundsL_spec h n l.index (2 ^ l.depth) n
  simp only [passL, controlsL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at pass
  obtain ⟨⟨first, last⟩, all⟩ := pass
  refine ⟨?_, ?_, fun k inside => ?_⟩
  · rw [← (same 0 (by omega)).1]
    exact first
  · rw [← (same n small).1]
    exact last
  · have lt : k < (roundsL h n l.index (2 ^ l.depth) n).1.length := by omega
    rw [← (same k inside).1, List.getD_eq_getElem _ _ lt]
    exact all _ (List.getElem_mem _)

/-! The leaves. -/

/-- Bisection below `c` with fuel `n`: a cell where `split` holds is split while fuel remains;
every other cell is a leaf. -/
def splitCover (split : Leaf → Bool) : ℕ → Leaf → List Leaf
  | 0, c => [c]
  | n + 1, c =>
    if split c then
      splitCover split n (Greedy.leftChild c) ++ splitCover split n (Greedy.rightChild c)
    else [c]

theorem splitCover_contiguous (split : Leaf → Bool) (n : ℕ) (c : Leaf) :
    Contiguous c.low (splitCover split n c) c.high := by
  induction n generalizing c with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [splitCover]
    split_ifs
    · have left := ih (Greedy.leftChild c)
      have right := ih (Greedy.rightChild c)
      rw [Greedy.leftChild_low, Greedy.leftChild_high] at left
      rw [Greedy.rightChild_high] at right
      exact left.append right
    · exact ⟨rfl, rfl⟩

theorem splitCover_depth (split : Leaf → Bool) (n : ℕ) (c : Leaf) :
    ∀ l ∈ splitCover split n c, l.depth ≤ c.depth + n := by
  induction n generalizing c with
  | zero =>
    intro l member
    rw [splitCover, List.mem_singleton] at member
    rw [member]
    omega
  | succ n ih =>
    intro l member
    simp only [splitCover] at member
    split_ifs at member
    · rcases List.mem_append.mp member with left | right
      · have := ih _ l left
        simp only [Greedy.leftChild] at this
        omega
      · have := ih _ l right
        simp only [Greedy.rightChild] at this
        omega
    · rw [List.mem_singleton] at member
      rw [member]
      omega

/-- The cell `c` holds `1 / A` in its interior: `c.index · A < 2 ^ c.depth < (c.index + 1) · A`. -/
def contains (A : ℕ) (c : Leaf) : Bool :=
  decide (c.index * A < 2 ^ c.depth) && decide (2 ^ c.depth < (c.index + 1) * A)

/-- Acceptance from a decided cover. For `claim` `Positive` or `Nonnegative`,
`p.length = n + 1` with `n ≤ 32`, `sliceCoef p = h` and `0 < Σ_i p_i u^i` on `[0, 1]`: if
`passL h n` holds on every leaf of `splitCover split d Greedy.root`, `d ≤ 60`, and there are at
most 4096 leaves, then `verify_unit_sign claim p (unitCert p leaves)` returns `Ok ⟨claim, p⟩`
for some `leaves`. -/
theorem verify_of_cover (claim : kernel.UnitSignClaim) (notFirst : claim ≠ .FirstContact)
    (p : Slice I128) (h : ℕ → ℤ) {n : ℕ} (length : p.length = n + 1) (small : n ≤ 32)
    (same : ∀ i, sliceCoef p i = h i)
    (positive : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ))
    (split : Leaf → Bool) {d : ℕ} (passes : (splitCover split d Greedy.root).all (passL h n))
    (deep : d ≤ 60) (count : (splitCover split d Greedy.root).length ≤ 4096) :
    ∃ leaves : Slice kernel.DyadicLeaf,
      kernel.verify_unit_sign claim p (unitCert p leaves) = ok (.Ok ⟨claim, p⟩) := by
  have tiles : DyadicTiling (splitCover split d Greedy.root) := by
    have := splitCover_contiguous split d Greedy.root
    rwa [Greedy.root_low, Greedy.root_high] at this
  refine verify_region_of_tiling claim notFirst p length small positive _ tiles
    (fun l member => ?_) (fun l member => ?_) count
  · rw [show sliceCoef p = h from funext same]
    exact (controlsPass_iff h small l.depth l.index).1
      (passL_spec h (by omega) l (List.all_eq_true.mp passes l member))
  · have := splitCover_depth split d Greedy.root l member
    simp only [Greedy.root] at this
    omega

end Navier.UnitSignCapture.Capacity
