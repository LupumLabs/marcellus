import Navier.CarrierOccupancy.Budget
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A single carrier chord through one pivot, observed by a family of affine moment rows. -/

namespace Navier.CarrierOccupancy

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The fixed left and right affine pieces of one observed field and its value at the pivot. -/
structure PivotMoment (K : Type*) where
  leftSlope : K
  leftIntercept : K
  rightSlope : K
  rightIntercept : K
  target : K

namespace PivotMoment

variable (m : PivotMoment K)

def left (x : K) : K := m.leftSlope * x + m.leftIntercept

def right (y : K) : K := m.rightSlope * y + m.rightIntercept

/-- The cross-multiplied unsplit chord equation in the original carrier coordinates. -/
def Chord (p x y : K) : Prop :=
  (y - x) * m.target = (y - p) * m.left x + (p - x) * m.right y

/-- The same row in reciprocal distances from the pivot, on the strict straddling branch. -/
def ReciprocalRow (p u v : K) : Prop :=
  (m.left p - m.target) * u + (m.right p - m.target) * v = m.leftSlope - m.rightSlope

theorem chord_iff_balance (p x y : K) :
    m.Chord p x y ↔
      (m.left p - m.target) * (y - p) + (m.right p - m.target) * (p - x) =
        (m.leftSlope - m.rightSlope) * (p - x) * (y - p) := by
  unfold Chord left right
  constructor <;> intro h <;> linear_combination -h

theorem chord_iff_reciprocal {p x y : K} (hx : x < p) (hy : p < y) :
    m.Chord p x y ↔ m.ReciprocalRow p (p - x)⁻¹ (y - p)⁻¹ := by
  rw [m.chord_iff_balance]
  unfold ReciprocalRow
  have hl := (sub_pos.mpr hx).ne'
  have hr := (sub_pos.mpr hy).ne'
  constructor
  · intro h
    field_simp [hl, hr]
    linear_combination h
  · intro h
    field_simp [hl, hr] at h
    linear_combination h

theorem chord_at_left {p y : K} (hy : p < y) :
    m.Chord p p y ↔ m.left p = m.target := by
  rw [m.chord_iff_balance]
  simp [sub_eq_zero, (sub_pos.mpr hy).ne']

theorem chord_at_right {p x : K} (hx : x < p) :
    m.Chord p x p ↔ m.right p = m.target := by
  rw [m.chord_iff_balance]
  simp [sub_eq_zero, (sub_pos.mpr hx).ne']

/-- With a compatible right pivot value, the row at a fixed predecessor is independent
of the positive distance to the output. -/
theorem chord_iff_of_right_eq {p x y : K} (hy : p < y) (hr : m.right p = m.target) :
    m.Chord p x y ↔ m.left p - m.target = (m.leftSlope - m.rightSlope) * (p - x) := by
  rw [m.chord_iff_balance, hr, sub_self, zero_mul, add_zero]
  exact mul_left_inj' (sub_pos.mpr hy).ne'

end PivotMoment

/-- All rows use the same pair of reciprocal carrier distances. -/
def reciprocalFiber (moments : ι → PivotMoment K) (p : K) : Set (K × K) :=
  {z | ∀ i, (moments i).ReciprocalRow p z.1 z.2}

theorem reciprocalFiber_convex (moments : ι → PivotMoment K) (p : K) :
    Convex K (reciprocalFiber moments p) := by
  intro z hz w hw a b _ _ hab i
  let m := moments i
  change (m.left p - m.target) * (a * z.1 + b * w.1) +
    (m.right p - m.target) * (a * z.2 + b * w.2) = m.leftSlope - m.rightSlope
  have h₁ : m.ReciprocalRow p z.1 z.2 := hz i
  have h₂ : m.ReciprocalRow p w.1 w.2 := hw i
  unfold PivotMoment.ReciprocalRow at h₁ h₂
  linear_combination a * h₁ + b * h₂ + (m.leftSlope - m.rightSlope) * hab

/-- Inverting a positive reciprocal distance recovers the original left carrier coordinate. -/
def reciprocalLeftDomain (p : K) (input : Set K) : Set K :=
  {u | 0 < u ∧ p - u⁻¹ ∈ input}

def reciprocalRightDomain (p : K) (output : Set K) : Set K :=
  {v | 0 < v ∧ p + v⁻¹ ∈ output}

theorem reciprocalLeftDomain_ordConnected (p : K) {input : Set K}
    (h : input.OrdConnected) : (reciprocalLeftDomain p input).OrdConnected := by
  refine ⟨?_⟩
  intro u hu v hv w hw
  have hwpos := lt_of_lt_of_le hu.1 hw.1
  exact ⟨hwpos, h.out hu.2 hv.2
    ⟨sub_le_sub_left (inv_anti₀ hu.1 hw.1) p, sub_le_sub_left (inv_anti₀ hwpos hw.2) p⟩⟩

theorem reciprocalRightDomain_ordConnected (p : K) {output : Set K}
    (h : output.OrdConnected) : (reciprocalRightDomain p output).OrdConnected := by
  refine ⟨?_⟩
  intro u hu v hv w hw
  have hwpos := lt_of_lt_of_le hu.1 hw.1
  exact ⟨hwpos, h.out hv.2 hu.2
    ⟨add_le_add_right (inv_anti₀ hwpos hw.2) p, add_le_add_right (inv_anti₀ hu.1 hw.1) p⟩⟩

/-- The feasible pairs in reciprocal coordinates are a product of input/output domains
intersected with the common affine fiber. -/
def reciprocalPairs (moments : ι → PivotMoment K) (p : K) (input output : Set K) :
    Set (K × K) :=
  (reciprocalLeftDomain p input ×ˢ reciprocalRightDomain p output) ∩ reciprocalFiber moments p

theorem reciprocalPairs_convex (moments : ι → PivotMoment K) (p : K) {input output : Set K}
    (hi : input.OrdConnected) (ho : output.OrdConnected) :
    Convex K (reciprocalPairs moments p input output) :=
  ((reciprocalLeftDomain_ordConnected p hi).convex.prod
    (reciprocalRightDomain_ordConnected p ho).convex).inter (reciprocalFiber_convex moments p)

/-- Physical outputs admitting one strict predecessor shared by every observed field. -/
def strictPivotImage (moments : ι → PivotMoment K) (p : K) (input output : Set K) : Set K :=
  {y | y ∈ output ∧ p < y ∧ ∃ x ∈ input, x < p ∧ ∀ i, (moments i).Chord p x y}

theorem mem_strictPivotImage_iff (moments : ι → PivotMoment K) (p : K)
    (input output : Set K) (y : K) :
    y ∈ strictPivotImage moments p input output ↔
      p < y ∧ (y - p)⁻¹ ∈ Prod.snd '' reciprocalPairs moments p input output := by
  constructor
  · rintro ⟨hyd, hy, x, hxi, hx, h⟩
    refine ⟨hy, ⟨((p - x)⁻¹, (y - p)⁻¹), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩⟩
    · exact ⟨inv_pos.mpr (sub_pos.mpr hx), by simpa using hxi⟩
    · exact ⟨inv_pos.mpr (sub_pos.mpr hy), by simpa using hyd⟩
    · exact fun i ↦ ((moments i).chord_iff_reciprocal hx hy).mp (h i)
  · rintro ⟨hy, ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hf⟩, hveq⟩⟩
    change v = (y - p)⁻¹ at hveq
    subst v
    have hx : p - u⁻¹ < p := sub_lt_self p (inv_pos.mpr hu.1)
    refine ⟨?_, hy, p - u⁻¹, hu.2, hx, fun i ↦ ((moments i).chord_iff_reciprocal hx hy).mpr ?_⟩
    · simpa using hv.2
    · simpa using hf i

/-- Every output between two reachable strict outputs has a common predecessor, over either
the rationals or the reals. No continuity or completeness of the field is needed. -/
theorem strictPivotImage_ordConnected (moments : ι → PivotMoment K) (p : K) {input output : Set K}
    (hi : input.OrdConnected) (ho : output.OrdConnected) :
    (strictPivotImage moments p input output).OrdConnected := by
  have hs : (Prod.snd '' reciprocalPairs moments p input output).OrdConnected :=
    ((reciprocalPairs_convex moments p hi ho).linear_image (LinearMap.snd K K K)).ordConnected
  refine ⟨?_⟩
  intro y₀ h₀ y₁ h₁ y hy
  rw [mem_strictPivotImage_iff] at h₀ h₁ ⊢
  have hpy := lt_of_lt_of_le h₀.1 hy.1
  exact ⟨hpy, hs.out h₁.2 h₀.2
    ⟨inv_anti₀ (sub_pos.mpr hpy) (sub_le_sub_right hy.2 p),
     inv_anti₀ (sub_pos.mpr h₀.1) (sub_le_sub_right hy.1 p)⟩⟩

/-- Outputs of the complete one-pivot transition. A positive chord spends one occupancy unit
and draws its predecessor from `input`. A zero chord uses `zeroInput`, stays at the pivot,
and checks the target value on both affine representatives. -/
def onePivotImage (moments : ι → PivotMoment K) (p : K) (input zeroInput output : Set K) :
    Set K :=
  {y | y ∈ output ∧ p ≤ y ∧
    ((∃ x ∈ input, x ≤ p ∧ x < y ∧ ∀ i, (moments i).Chord p x y) ∨
     (y = p ∧ p ∈ zeroInput ∧
        ∀ i, (moments i).left p = (moments i).target ∧ (moments i).right p = (moments i).target))}

omit [IsStrictOrderedRing K] in
private theorem predecessor_above {moments : ι → PivotMoment K} {p y : K}
    {input zeroInput output : Set K} (hpy : p < y)
    (hy : y ∈ onePivotImage moments p input zeroInput output) :
    ∃ x ∈ input, x ≤ p ∧ x < y ∧ ∀ i, (moments i).Chord p x y :=
  hy.2.2.resolve_right fun h ↦ hpy.ne' h.1

private theorem right_eq_of_pivot_mem {moments : ι → PivotMoment K} {p : K}
    {input zeroInput output : Set K} (hp : p ∈ onePivotImage moments p input zeroInput output) :
    ∀ i, (moments i).right p = (moments i).target := by
  rcases hp.2.2 with ⟨x, _, _, hx, h⟩ | ⟨_, _, h⟩
  · exact fun i ↦ ((moments i).chord_at_right hx).mp (h i)
  · exact fun i ↦ (h i).2

private theorem strict_of_no_left_pivot {moments : ι → PivotMoment K} {p y : K}
    {input zeroInput output : Set K}
    (hn : ¬ (p ∈ input ∧ ∀ i, (moments i).left p = (moments i).target))
    (hpy : p < y) (hy : y ∈ onePivotImage moments p input zeroInput output) :
    y ∈ strictPivotImage moments p input output := by
  obtain ⟨x, hxi, hxp, _, h⟩ := predecessor_above hpy hy
  refine ⟨hy.1, hpy, x, hxi, lt_of_le_of_ne hxp ?_, h⟩
  rintro rfl
  exact hn ⟨hxi, fun i ↦ ((moments i).chord_at_left hpy).mp (h i)⟩

/-- The full one-pivot image is an interval for arbitrarily many jointly observed rows.
The zero-cost state can be any set: its only possible contribution is a compatible pivot. -/
theorem onePivotImage_ordConnected (moments : ι → PivotMoment K) (p : K)
    {input output : Set K} (zeroInput : Set K) (hi : input.OrdConnected)
    (ho : output.OrdConnected) : (onePivotImage moments p input zeroInput output).OrdConnected := by
  apply Set.ordConnected_of_Ioo
  intro a ha b hb _ y hy
  have hdom := ho.out ha.1 hb.1 ⟨hy.1.le, hy.2.le⟩
  have hpy := ha.2.1.trans_lt hy.1
  have hpb := hpy.trans hy.2
  refine ⟨hdom, hpy.le, Or.inl ?_⟩
  by_cases hleft : p ∈ input ∧ ∀ i, (moments i).left p = (moments i).target
  · exact ⟨p, hleft.1, le_rfl, hpy, fun i ↦ ((moments i).chord_at_left hpy).mpr (hleft.2 i)⟩
  rcases eq_or_lt_of_le ha.2.1 with hpa | hpa
  · subst a
    have hright := right_eq_of_pivot_mem ha
    obtain ⟨x, hxi, hxp, _, hx⟩ := predecessor_above hpb hb
    exact ⟨x, hxi, hxp, hxp.trans_lt hpy, fun i ↦
      ((moments i).chord_iff_of_right_eq hpy (hright i)).mpr
        (((moments i).chord_iff_of_right_eq hpb (hright i)).mp (hx i))⟩
  · obtain ⟨_, _, x, hxi, hxp, hx⟩ := (strictPivotImage_ordConnected moments p hi ho).out
      (strict_of_no_left_pivot hleft hpa ha) (strict_of_no_left_pivot hleft hpb hb)
      ⟨hy.1.le, hy.2.le⟩
    exact ⟨x, hxi, hxp.le, hxp.trans hpy, hx⟩

namespace Budget.Cell

/-- A sweep cell with one fixed carrier pivot and a shared family of observed moments.
The optional mask can forbid spending occupancy on this middle label. -/
def onePivot (moments : ι → PivotMoment K) (p : K) (output : Set K)
    (positiveEnabled : Bool := true) : Cell K where
  rightDomain := output
  zeroAllowed y := y = p ∧
    ∀ i, (moments i).left p = (moments i).target ∧ (moments i).right p = (moments i).target
  positiveAllowed x y := positiveEnabled = true ∧ x ≤ p ∧ p ≤ y ∧
    ∀ i, (moments i).Chord p x y

omit [IsStrictOrderedRing K] in
theorem onePivot_advance_eq (moments : ι → PivotMoment K) (p : K) (output keep spend : Set K)
    (positiveEnabled : Bool) :
    (onePivot moments p output positiveEnabled).advance keep spend =
      onePivotImage moments p (if positiveEnabled then spend else ∅) keep output := by
  ext y
  constructor
  · rintro (⟨hy, hk, rfl, h⟩ | ⟨hy, x, hxi, hxy, he, hxp, hpy, h⟩)
    · exact ⟨hy, le_rfl, Or.inr ⟨rfl, hk, h⟩⟩
    · exact ⟨hy, hpy, Or.inl ⟨x, by simpa [he] using hxi, hxp, hxy, h⟩⟩
  · rintro ⟨hy, hpy, (⟨x, hxi, hxp, hxy, h⟩ | ⟨rfl, hk, h⟩)⟩
    · by_cases he : positiveEnabled = true
      · exact Or.inr ⟨hy, x, by simpa [he] using hxi, hxy, he, hxp, hpy, h⟩
      · simp [he] at hxi
    · exact Or.inl ⟨hy, hk, rfl, h⟩

/-- One-pivot cells discharge the local obligation of the at-most occupancy recurrence. -/
theorem onePivot_preservesOrdConnected (moments : ι → PivotMoment K) (p : K)
    {output : Set K} (ho : output.OrdConnected) (leftDomain : Set K)
    (positiveEnabled : Bool := true) :
    (onePivot moments p output positiveEnabled).PreservesOrdConnected leftDomain := by
  intro keep spend _ _ _ hs
  rw [onePivot_advance_eq]
  apply onePivotImage_ordConnected _ _ _ _ ho
  cases positiveEnabled
  · exact Set.ordConnected_empty
  · exact hs

end Budget.Cell

namespace PivotMoment

/-- With the right endpoint held fixed, the original chord equation is linear in the left one. -/
def predecessorCoeff (m : PivotMoment K) (p y : K) : K :=
  (y - p) * m.leftSlope - m.right y + m.target

def predecessorRhs (m : PivotMoment K) (p y : K) : K :=
  y * m.target - (y - p) * m.leftIntercept - p * m.right y

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem chord_iff_predecessor (m : PivotMoment K) (p x y : K) :
    m.Chord p x y ↔ m.predecessorCoeff p y * x = m.predecessorRhs p y := by
  unfold Chord predecessorCoeff predecessorRhs left
  constructor <;> intro h <;> linear_combination -h

def overReal (m : PivotMoment ℚ) : PivotMoment ℝ :=
  ⟨m.leftSlope, m.leftIntercept, m.rightSlope, m.rightIntercept, m.target⟩

theorem real_chord_iff_predecessor (m : PivotMoment ℚ) (p y : ℚ) (x : ℝ) :
    m.overReal.Chord p x y ↔ (m.predecessorCoeff p y : ℝ) * x = (m.predecessorRhs p y : ℝ) := by
  rw [chord_iff_predecessor]
  simp [predecessorCoeff, predecessorRhs, right, overReal]

theorem real_chord_iff (m : PivotMoment ℚ) (p x y : ℚ) :
    m.overReal.Chord p x y ↔ m.Chord p x y := by
  rw [real_chord_iff_predecessor, chord_iff_predecessor]
  norm_cast

end PivotMoment

/-- The mediant of the two reduced rational bounds. -/
def pivotMediant (lo hi : ℚ) : ℚ :=
  ((lo.num + hi.num : ℤ) : ℚ) / ((lo.den + hi.den : ℕ) : ℚ)

private theorem cast_num_eq (a : ℚ) : (a.num : ℚ) = a * a.den :=
  (div_eq_iff (Nat.cast_ne_zero.mpr a.den_ne_zero)).mp a.num_div_den

private theorem pivotMediant_self (a : ℚ) : pivotMediant a a = a := by
  unfold pivotMediant
  rw [Nat.cast_add, Int.cast_add, cast_num_eq]
  have hd : 0 < (a.den : ℚ) := Nat.cast_pos.mpr a.den_pos
  rw [div_eq_iff (add_pos hd hd).ne', mul_add]

theorem pivotMediant_between {lo hi : ℚ} (h : lo < hi) :
    lo < pivotMediant lo hi ∧ pivotMediant lo hi < hi := by
  unfold pivotMediant
  rw [Nat.cast_add, Int.cast_add, cast_num_eq, cast_num_eq]
  have hl : 0 < (lo.den : ℚ) := Nat.cast_pos.mpr lo.den_pos
  have hr : 0 < (hi.den : ℚ) := Nat.cast_pos.mpr hi.den_pos
  constructor
  · rw [lt_div_iff₀ (add_pos hl hr), mul_add, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_right h hr
  · rw [div_lt_iff₀ (add_pos hl hr), mul_add, add_lt_add_iff_right]
    exact mul_lt_mul_of_pos_right h hl

/-- One candidate for positive-chord backtracking at a rational output. Use the first row
with nonzero predecessor coefficient, or the mediant of the geometrically clipped bounds. -/
def rationalPivotPredecessor (rows : List (PivotMoment ℚ)) (p y lo hi : ℚ) : ℚ :=
  match rows.find? (fun m ↦ decide (m.predecessorCoeff p y ≠ 0)) with
  | some m => m.predecessorRhs p y / m.predecessorCoeff p y
  | none => pivotMediant lo (min hi (min p y))

private theorem mediant_admissible {lo hi p y : ℚ} {input : Set ℝ}
    (inside : Set.Ioo (lo : ℝ) (hi : ℝ) ⊆ input) (bounds : input ⊆ Set.Icc (lo : ℝ) (hi : ℝ))
    {x : ℝ} (hx : x ∈ input) (hxp : x ≤ p) (hxy : x < y) :
    let q := pivotMediant lo (min hi (min p y))
    (q : ℝ) ∈ input ∧ (q : ℝ) ≤ p ∧ (q : ℝ) < y := by
  let upper := min hi (min p y)
  have lower_le := (bounds hx).1
  have le_upper : x ≤ (upper : ℝ) := by
    simpa only [upper, Rat.cast_min, le_min_iff] using And.intro (bounds hx).2 ⟨hxp, hxy.le⟩
  have hle : lo ≤ upper := by exact_mod_cast lower_le.trans le_upper
  change (pivotMediant lo upper : ℝ) ∈ input ∧
    (pivotMediant lo upper : ℝ) ≤ p ∧ (pivotMediant lo upper : ℝ) < y
  rcases eq_or_lt_of_le hle with heq | hlt
  · have heqReal : (upper : ℝ) = lo := by exact_mod_cast heq.symm
    have heqx : (lo : ℝ) = x := le_antisymm lower_le (le_upper.trans heqReal.le)
    simpa only [← heq, pivotMediant_self, heqx] using And.intro hx ⟨hxp, hxy⟩
  · obtain ⟨hlo, hup⟩ := pivotMediant_between hlt
    have hl : (lo : ℝ) < pivotMediant lo upper := by exact_mod_cast hlo
    have hu : (pivotMediant lo upper : ℝ) < (upper : ℝ) := by exact_mod_cast hup
    rw [show (upper : ℝ) = min (hi : ℝ) (min p y) by simp [upper], lt_min_iff, lt_min_iff] at hu
    exact ⟨inside ⟨hl, hu.1⟩, hu.2.1.le, hu.2.2⟩

/-- At a fixed rational output, existence of any real positive-chord predecessor is equivalent
to the single computed rational candidate passing the geometry and all original rows. The
input can include or exclude either rational endpoint. -/
theorem real_predecessor_iff_rationalPivotPredecessor (rows : List (PivotMoment ℚ))
    (p y lo hi : ℚ) (input : Set ℝ)
    (inside : Set.Ioo (lo : ℝ) (hi : ℝ) ⊆ input) (bounds : input ⊆ Set.Icc (lo : ℝ) (hi : ℝ)) :
    (∃ x ∈ input, x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ x < (y : ℝ) ∧
      ∀ m ∈ rows, m.overReal.Chord p x y) ↔
    let q := rationalPivotPredecessor rows p y lo hi
    (q : ℝ) ∈ input ∧ q ≤ p ∧ p ≤ y ∧ q < y ∧ ∀ m ∈ rows, m.Chord p q y := by
  constructor
  · rintro ⟨x, hx, hxp, hpy, hxy, hall⟩
    dsimp only
    unfold rationalPivotPredecessor
    generalize hfind : rows.find? (fun m ↦ decide (m.predecessorCoeff p y ≠ 0)) = result
    cases result with
    | none =>
      obtain ⟨hq, hqp, hqy⟩ := mediant_admissible inside bounds hx hxp hxy
      refine ⟨hq, by exact_mod_cast hqp, by exact_mod_cast hpy, by exact_mod_cast hqy,
        fun m hm ↦ ?_⟩
      have hc : m.predecessorCoeff p y = 0 := by simpa using List.find?_eq_none.mp hfind m hm
      have hr := (m.real_chord_iff_predecessor p y x).mp (hall m hm)
      rw [hc, Rat.cast_zero, zero_mul] at hr
      rw [m.chord_iff_predecessor, hc, zero_mul]
      exact_mod_cast hr
    | some m =>
      have hc : m.predecessorCoeff p y ≠ 0 := by simpa using List.find?_some hfind
      have hr := (m.real_chord_iff_predecessor p y x).mp (hall m (List.mem_of_find?_eq_some hfind))
      have hq : ((m.predecessorRhs p y / m.predecessorCoeff p y : ℚ) : ℝ) = x := by
        rw [Rat.cast_div, div_eq_iff (by exact_mod_cast hc)]
        simpa only [mul_comm] using hr.symm
      refine ⟨hq.symm ▸ hx, ?_, by exact_mod_cast hpy, ?_, fun r hr ↦ (r.real_chord_iff p _ y).mp ?_⟩
      · exact_mod_cast hq.trans_le hxp
      · exact_mod_cast hq.trans_lt hxy
      · rw [hq]
        exact hall r hr
  · rintro ⟨hq, hqp, hpy, hqy, hall⟩
    exact ⟨_, hq, by exact_mod_cast hqp, by exact_mod_cast hpy, by exact_mod_cast hqy,
      fun m hm ↦ (m.real_chord_iff p _ y).mpr (hall m hm)⟩

end Navier.CarrierOccupancy
