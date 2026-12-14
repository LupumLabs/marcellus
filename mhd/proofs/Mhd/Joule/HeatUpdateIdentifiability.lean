import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identifying a heat-driven material update along a hidden direction

A face reads a positive weighted sum of the resistivities in its two endpoint slots.
Along a line of materials with the same face readings, the frozen current and time step
can supply fixed heat coefficients. A cell with local heat `c * r` and calibrated
relative sensitivity `α` then contributes a quadratic term `α * c * r²` to its update.
The coefficients describe the particular step under examination.
-/

namespace Mhd.HeatUpdateIdentifiability

variable {K Cell Face : Type*}

/-- A scalar polynomial in the material or in the parameter of a material line.
`curvature` is the coefficient of the square. -/
structure Quadratic (K : Type*) where
  offset : K
  gain : K
  curvature : K

section Algebra

variable [Field K]

def Quadratic.eval (p : Quadratic K) (x : K) : K :=
  p.offset + p.gain * x + p.curvature * x ^ 2

/-- The exposure includes the squared frozen current, step duration and slot geometry. -/
def relativeHeatLaw (offset gain sensitivity exposure : K) : Quadratic K :=
  ⟨offset, gain, sensitivity * exposure⟩

theorem relativeHeatLaw_eval (offset gain sensitivity exposure r : K) :
    (relativeHeatLaw offset gain sensitivity exposure).eval r =
      offset + r * (gain + sensitivity * (exposure * r)) := by
  unfold relativeHeatLaw Quadratic.eval
  ring

/-- A row may have two slots owned by the same cell. -/
structure SeriesRow (Cell K : Type*) where
  left : Cell
  right : Cell
  leftWeight : K
  rightWeight : K

def SeriesRow.read (e : SeriesRow Cell K) (r : Cell → K) : K :=
  e.leftWeight * r e.left + e.rightWeight * r e.right

def along (r h : Cell → K) (t : K) : Cell → K := fun i => r i + t * h i

def update (law : Cell → Quadratic K) (r : Cell → K) : Cell → K :=
  fun i => (law i).eval (r i)

theorem SeriesRow.read_along (e : SeriesRow Cell K) (r h : Cell → K) (t : K) :
    e.read (along r h t) = e.read r + t * e.read h := by
  unfold read along
  ring

theorem SeriesRow.read_along_hidden (e : SeriesRow Cell K) (r h : Cell → K)
    (hidden : e.read h = 0) (t : K) : e.read (along r h t) = e.read r := by
  rw [e.read_along, hidden, mul_zero, add_zero]

/-- A common affine gain gives the reduced step directly, including distinct cell offsets. -/
theorem SeriesRow.read_common_affine (e : SeriesRow Cell K) (offset r : Cell → K) (gain : K) :
    e.read (update (fun i => ⟨offset i, gain, 0⟩) r) = e.read offset + gain * e.read r := by
  simp only [read, update, Quadratic.eval]
  ring

/-- The constant, linear and quadratic coefficients of one post-update face reading. -/
def SeriesRow.profile (e : SeriesRow Cell K) (law : Cell → Quadratic K)
    (r h : Cell → K) : Quadratic K where
  offset := e.read (update law r)
  gain := e.read (fun i => ((law i).gain + 2 * (law i).curvature * r i) * h i)
  curvature := e.read (fun i => (law i).curvature * (h i) ^ 2)

theorem SeriesRow.read_update_along (e : SeriesRow Cell K) (law : Cell → Quadratic K)
    (r h : Cell → K) (t : K) :
    e.read (update law (along r h t)) = (e.profile law r h).eval t := by
  simp only [profile, Quadratic.eval, read, update, along]
  ring

/-- For distinct parameters the collision condition depends only on their sum. -/
theorem Quadratic.eval_eq_iff (p : Quadratic K) (t u : K) :
    p.eval t = p.eval u ↔ t = u ∨ p.gain + (t + u) * p.curvature = 0 := by
  have difference : p.eval t - p.eval u = (t - u) * (p.gain + (t + u) * p.curvature) := by
    unfold eval
    ring
  rw [← sub_eq_zero, difference, mul_eq_zero, sub_eq_zero]

/-- The full post-update observation vector has one common reflection parameter across all faces. -/
theorem post_update_collision_iff (rows : Face → SeriesRow Cell K) (law : Cell → Quadratic K)
    (r h : Cell → K) {t u : K} (distinct : t ≠ u) :
    (∀ e, (rows e).read (update law (along r h t)) =
      (rows e).read (update law (along r h u))) ↔
    ∀ e, ((rows e).profile law r h).gain + (t + u) * ((rows e).profile law r h).curvature = 0 := by
  simp only [SeriesRow.read_update_along, Quadratic.eval_eq_iff, distinct, false_or]

/-- Two calibrated readouts cancel their quadratic term and recover the signed parameter.
They can be different faces of one experiment or measurements on reset copies of the same line. -/
theorem recover_parameter (p q : Quadratic K)
    (independent : p.gain * q.curvature - q.gain * p.curvature ≠ 0) (t : K) :
    (q.curvature * (p.eval t - p.offset) - p.curvature * (q.eval t - q.offset)) /
      (p.gain * q.curvature - q.gain * p.curvature) = t := by
  apply (div_eq_iff independent).2
  unfold Quadratic.eval
  ring

end Algebra

section Ordered

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def ConstantOn {O : Type*} (D : Set K) (read : K → O) : Prop :=
  ∀ ⦃t⦄, t ∈ D → ∀ ⦃u⦄, u ∈ D → read t = read u

/-- Exact signed observability on the admitted interval. A collision occurs precisely
when every face admits the same reflection `t ↦ s - t` with center strictly inside
that interval. A reflection centered at an endpoint pairs only that endpoint with itself. -/
theorem post_update_injOn_iff (rows : Face → SeriesRow Cell K) (law : Cell → Quadratic K)
    (r h : Cell → K) (lo hi : K) :
    Set.InjOn (fun t e => (rows e).read (update law (along r h t))) (Set.Icc lo hi) ↔
      ¬ ∃ s, 2 * lo < s ∧ s < 2 * hi ∧ ∀ e,
        ((rows e).profile law r h).gain + s * ((rows e).profile law r h).curvature = 0 := by
  constructor
  · rintro injective ⟨s, left, right, reflection⟩
    have collide {x y : K} (hx : x ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi)
        (diff : x ≠ y) (sum : x + y = s) : False := by
      have same := (post_update_collision_iff rows law r h diff).mpr
        (by simpa only [sum] using reflection)
      exact diff (injective hx hy (funext same))
    by_cases half : s ≤ lo + hi
    · exact collide (x := lo) (y := s - lo) ⟨le_rfl, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith) (by ring)
    · exact collide (x := s - hi) (y := hi) ⟨by linarith, by linarith⟩
        ⟨by linarith, le_rfl⟩ (by linarith) (by ring)
  · intro unreflected t ht u hu same
    by_contra diff
    have interior : 2 * lo < t + u ∧ t + u < 2 * hi := by
      rcases lt_or_gt_of_ne diff with lt | gt <;> constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
    exact unreflected ⟨t + u, interior.1, interior.2,
      (post_update_collision_iff rows law r h diff).mp (fun e => congrFun same e)⟩

/-- Three distinct admissible parameters test constancy on a line, even when material
constraints admit only a bounded or one-sided part of the line. -/
theorem Quadratic.constantOn_iff (p : Quadratic K) (D : Set K)
    {x y z : K} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : x < y) (hyz : y < z) :
    ConstantOn D p.eval ↔ p.gain = 0 ∧ p.curvature = 0 := by
  constructor
  · intro constant
    have first := ((p.eval_eq_iff x y).mp (constant hx hy)).resolve_left hxy.ne
    have second := ((p.eval_eq_iff x z).mp (constant hx hz)).resolve_left (hxy.trans hyz).ne
    have factor : (y - z) * p.curvature = 0 := by linear_combination first - second
    have hc := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr hyz.ne)
    exact ⟨by simpa [hc] using first, hc⟩
  · rintro ⟨hg, hc⟩ t _ u _
    simp [eval, hg, hc]

/-- Any certified range pays for curvature even if the gain vanishes at the midpoint.
The bound is attained when the vertex of a convex quadratic is that midpoint. -/
theorem Quadratic.certificate_width (p : Quadratic K) {lo hi lower upper : K} (order : lo ≤ hi)
    (cover : ∀ t ∈ Set.Icc lo hi, lower ≤ p.eval t ∧ p.eval t ≤ upper) :
    p.curvature * (hi - lo) ^ 2 / 4 ≤ upper - lower := by
  let mid := (lo + hi) / 2
  have hm : mid ∈ Set.Icc lo hi := by
    constructor <;> dsimp [mid] <;> linarith
  have difference : p.eval lo + p.eval hi - 2 * p.eval mid =
      p.curvature * (hi - lo) ^ 2 / 2 := by
    unfold eval
    dsimp [mid]
    ring
  linarith only [difference, (cover _ ⟨le_rfl, order⟩).2,
    (cover _ ⟨order, le_rfl⟩).2, (cover _ hm).1]

private theorem row_coefficients_zero_iff
    (w v x y b c d f r s : K) (hw : 0 < w) (hv : 0 < v)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hidden : w * x + v * y = 0) :
    (w * ((b + 2 * d * r) * x) + v * ((c + 2 * f * s) * y) = 0 ∧
      w * (d * x ^ 2) + v * (f * y ^ 2) = 0) ↔
    (x = 0 ∧ y = 0) ∨ (d = 0 ∧ f = 0 ∧ b = c) := by
  constructor
  · rintro ⟨gainZero, curvatureZero⟩
    by_cases hx : x = 0
    · have vy : v * y = 0 := by simpa [hx] using hidden
      exact Or.inl ⟨hx, (mul_eq_zero.mp vy).resolve_left hv.ne'⟩
    · have hy : y ≠ 0 := by
        intro hy
        have wx : w * x = 0 := by simpa [hy] using hidden
        exact hx ((mul_eq_zero.mp wx).resolve_left hw.ne')
      have zeros := (add_eq_zero_iff_of_nonneg
        (mul_nonneg hw.le (mul_nonneg hd (sq_nonneg x)))
        (mul_nonneg hv.le (mul_nonneg hf (sq_nonneg y)))).mp curvatureZero
      have dZero := (mul_eq_zero.mp ((mul_eq_zero.mp zeros.1).resolve_left hw.ne')).resolve_right
        (pow_ne_zero 2 hx)
      have fZero := (mul_eq_zero.mp ((mul_eq_zero.mp zeros.2).resolve_left hv.ne')).resolve_right
        (pow_ne_zero 2 hy)
      have gains : (w * x) * (b - c) = 0 := by
        simp only [dZero, fZero, mul_zero, zero_mul, add_zero] at gainZero
        linear_combination gainZero - c * hidden
      exact Or.inr ⟨dZero, fZero,
        sub_eq_zero.mp ((mul_eq_zero.mp gains).resolve_left (mul_ne_zero hw.ne' hx))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · simp
    · simp only [mul_zero, zero_mul, add_zero, and_true]
      linear_combination b * hidden

/-- Exact update-safety boundary on a nontrivial admissible interval. Every moving edge
must have zero heat curvature at both endpoints and the same affine gain on both.
Offsets are unrestricted, and a stationary edge can carry any calibrated coefficients. -/
theorem post_update_constant_iff (rows : Face → SeriesRow Cell K) (law : Cell → Quadratic K)
    (r h : Cell → K) {lo hi : K} (width : lo < hi)
    (weights : ∀ e, 0 < (rows e).leftWeight ∧ 0 < (rows e).rightWeight)
    (heating : ∀ i, 0 ≤ (law i).curvature) (hidden : ∀ e, (rows e).read h = 0) :
    ConstantOn (Set.Icc lo hi) (fun t e => (rows e).read (update law (along r h t))) ↔
      ∀ e, (h (rows e).left = 0 ∧ h (rows e).right = 0) ∨
        ((law (rows e).left).curvature = 0 ∧ (law (rows e).right).curvature = 0 ∧
          (law (rows e).left).gain = (law (rows e).right).gain) := by
  let mid := (lo + hi) / 2
  have leftMid : lo < mid := by dsimp [mid]; linarith
  have rightMid : mid < hi := by dsimp [mid]; linarith
  have first : lo ∈ Set.Icc lo hi := ⟨le_rfl, width.le⟩
  have middle : mid ∈ Set.Icc lo hi := ⟨leftMid.le, rightMid.le⟩
  have last : hi ∈ Set.Icc lo hi := ⟨width.le, le_rfl⟩
  have perRow (e : Face) := ((rows e).profile law r h).constantOn_iff
    (Set.Icc lo hi) first middle last leftMid rightMid
  have physical (e : Face) := row_coefficients_zero_iff
    _ _ _ _ (law (rows e).left).gain (law (rows e).right).gain _ _
    (r (rows e).left) (r (rows e).right) (weights e).1 (weights e).2
    (heating (rows e).left) (heating (rows e).right) (hidden e)
  simp only [SeriesRow.read_update_along]
  constructor
  · intro constant e
    exact (physical e).mp ((perRow e).mp (fun {_} ht {_} hu => congrFun (constant ht hu) e))
  · intro allRows t ht u hu
    funext e
    exact (perRow e).mpr ((physical e).mpr (allRows e)) ht hu

/-- A calibrated one-sided heating experiment identifies both materials from the before
and after face readings. Nonnegativity fixes the sign of the heated cell's square.
The two affine gains agree, and both offsets may be arbitrary. -/
theorem identify_slots_after_one_sided_heating (e : SeriesRow Cell K) (law : Cell → Quadratic K)
    {r s : Cell → K} (leftWeight : 0 < e.leftWeight) (rightWeight : 0 < e.rightWeight)
    (active : 0 < (law e.left).curvature) (inactive : (law e.right).curvature = 0)
    (commonGain : (law e.left).gain = (law e.right).gain)
    (hr : 0 ≤ r e.left) (hs : 0 ≤ s e.left)
    (initial : e.read r = e.read s) (next : e.read (update law r) = e.read (update law s)) :
    r e.left = s e.left ∧ r e.right = s e.right := by
  simp only [SeriesRow.read, update, Quadratic.eval, inactive, ← commonGain] at initial next
  have square : (e.leftWeight * (law e.left).curvature) * ((r e.left) ^ 2 - (s e.left) ^ 2) = 0 := by
    linear_combination next - (law e.left).gain * initial
  have left := (sq_eq_sq₀ hr hs).mp (sub_eq_zero.mp
    ((mul_eq_zero.mp square).resolve_left (mul_ne_zero leftWeight.ne' active.ne')))
  rw [left, add_right_inj] at initial
  exact ⟨left, mul_left_cancel₀ rightWeight.ne' initial⟩

end Ordered

section AdaptiveDrives

/-- Both series slots receive the same current, exposure time and calibrated relative
sensitivity during this step. Later steps may choose different values. -/
structure SeriesDrive (K : Type*) [Zero K] [LT K] [LE K] where
  voltage : K
  duration : K
  sensitivity : K
  duration_pos : 0 < duration
  sensitivity_nonneg : 0 ≤ sensitivity

/-- The squared heat contrast measures the magnitude of the imbalance without an owner label. -/
structure SeriesReading (K : Type*) where
  resistance : K
  current : K
  totalHeat : K
  squaredHeatContrast : K

variable [Field K] [LinearOrder K]

/-- The two state coordinates here are the resistances of the slots, including their
respective geometry weights. -/
def SeriesDrive.current (drive : SeriesDrive K) (x : K × K) : K :=
  drive.voltage / (x.1 + x.2)

def SeriesDrive.localHeat (drive : SeriesDrive K) (x : K × K) : K × K :=
  let exposure := drive.duration * (drive.current x) ^ 2
  (exposure * x.1, exposure * x.2)

def SeriesDrive.read (drive : SeriesDrive K) (x : K × K) : SeriesReading K :=
  let q := drive.localHeat x
  ⟨x.1 + x.2, drive.current x, q.1 + q.2, (q.1 - q.2) ^ 2⟩

def SeriesDrive.advance (drive : SeriesDrive K) (x : K × K) : K × K :=
  let q := drive.localHeat x
  (x.1 * (1 + drive.sensitivity * q.1), x.2 * (1 + drive.sensitivity * q.2))

theorem SeriesDrive.advance_positive [IsStrictOrderedRing K] (drive : SeriesDrive K)
    {x : K × K} (hx : 0 < x.1)
    (hy : 0 < x.2) : 0 < (drive.advance x).1 ∧ 0 < (drive.advance x).2 := by
  have exposure := mul_nonneg drive.duration_pos.le (sq_nonneg (drive.current x))
  have factor (z : K) (hz : 0 < z) :=
    add_pos_of_pos_of_nonneg (zero_lt_one' K) (mul_nonneg drive.sensitivity_nonneg
      (mul_nonneg exposure hz.le))
  exact ⟨mul_pos hx (factor _ hx), mul_pos hy (factor _ hy)⟩

theorem SeriesDrive.localHeat_swap (drive : SeriesDrive K) (x : K × K) :
    drive.localHeat x.swap = (drive.localHeat x).swap := by
  simp [localHeat, current, add_comm]

theorem SeriesDrive.read_swap (drive : SeriesDrive K) (x : K × K) :
    drive.read x.swap = drive.read x := by
  simp only [read, localHeat_swap, current, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm x.2 x.1, add_comm (drive.localHeat x).2, sub_sq_comm]

theorem SeriesDrive.advance_swap (drive : SeriesDrive K) (x : K × K) :
    drive.advance x.swap = (drive.advance x).swap := by
  simp [advance, localHeat_swap]

/-- At each step the policy sees the readings from earlier steps, most recent first. -/
def seriesHistory (policy : List (SeriesReading K) → SeriesDrive K) :
    ℕ → List (SeriesReading K) → K × K → List (SeriesReading K)
  | 0, history, _ => history
  | n + 1, history, x =>
    let drive := policy history
    seriesHistory policy n (drive.read x :: history) (drive.advance x)

/-- Even a history-dependent choice of voltage, duration and common sensitivity yields
the same entire electrical and magnitude transcript on the two swapped materials. -/
theorem adaptive_history_swap (policy : List (SeriesReading K) → SeriesDrive K) (n : ℕ)
    (history : List (SeriesReading K)) (x : K × K) :
    seriesHistory policy n history x.swap = seriesHistory policy n history x := by
  induction n generalizing history x with
  | zero => rfl
  | succ n ih =>
    simp only [seriesHistory, SeriesDrive.read_swap, SeriesDrive.advance_swap]
    exact ih _ _

end AdaptiveDrives

namespace UnequalSlots

/-- Geometry weights two and one, with positive materials on the test interval. -/
def row : SeriesRow Bool ℚ := ⟨false, true, 2, 1⟩
def base (i : Bool) : ℚ := if i then 2 else 1
def direction (i : Bool) : ℚ := if i then -2 else 1
def exposure (i : Bool) : ℚ := if i then 1 else 2
def law (i : Bool) : Quadratic ℚ := relativeHeatLaw 0 1 1 (exposure i)
def material (t : ℚ) : Bool → ℚ := along base direction t
def slots (t : ℚ) : ℚ × ℚ := (row.leftWeight * material t false, row.rightWeight * material t true)
def drive : SeriesDrive ℚ := ⟨4, 1, 1, by decide, by decide⟩

theorem positive_material {t : ℚ} (ht : t ∈ Set.Icc (-(1/2)) (1/2)) (i : Bool) :
    0 < material t i := by
  obtain ⟨lower, upper⟩ := ht
  cases i <;> norm_num [material, along, base, direction] <;> linarith

theorem frozen_evidence (t : ℚ) :
    row.read (material t) = 4 ∧ (drive.read (slots t)).current = 1 ∧
      (drive.read (slots t)).totalHeat = 4 := by
  have total : (slots t).1 + (slots t).2 = 4 := by
    simp [slots, material, along, row, base, direction]
    ring
  have current : drive.current (slots t) = 1 := by norm_num [SeriesDrive.current, total, drive]
  change (slots t).1 + (slots t).2 = 4 ∧ drive.current (slots t) = 1 ∧
    (drive.localHeat (slots t)).1 + (drive.localHeat (slots t)).2 = 4
  refine ⟨total, current, ?_⟩
  simpa only [SeriesDrive.localHeat, current, show drive.duration = 1 by rfl, one_pow, one_mul]
    using total

theorem post_update (t : ℚ) : row.read (update law (material t)) = 12 + 8 * t ^ 2 := by
  change row.read (update law (along base direction t)) = _
  rw [SeriesRow.read_update_along]
  simp [row, SeriesRow.profile, SeriesRow.read, update, Quadratic.eval,
    law, relativeHeatLaw, exposure, base, direction]
  ring

theorem advance_eq_weighted_update (t : ℚ) :
    drive.advance (slots t) =
      (row.leftWeight * update law (material t) row.left,
       row.rightWeight * update law (material t) row.right) := by
  have current : drive.current (slots t) = 1 := (frozen_evidence t).2.1
  simp only [SeriesDrive.advance, SeriesDrive.localHeat, current, one_pow, mul_one]
  apply Prod.ext <;> simp [slots, row, law, relativeHeatLaw, update, Quadratic.eval,
    exposure, drive] <;> ring

theorem next_current (t : ℚ) : drive.current (drive.advance (slots t)) = 4 / (12 + 8 * t ^ 2) := by
  rw [advance_eq_weighted_update]
  change 4 / row.read (update law (material t)) = _
  rw [post_update]

/-- The present data and total are exact for the entire positive interval; its tight
post-update resistance interval has endpoints 12 and 14. -/
theorem sharp_range (lower upper : ℚ) :
    (∀ t ∈ Set.Icc (-(1/2)) (1/2), row.read (update law (material t)) ∈ Set.Icc lower upper) ↔
      lower ≤ 12 ∧ 14 ≤ upper := by
  simp only [post_update]
  constructor
  · intro cover
    have atZero := (cover 0 (by norm_num)).1
    have atHalf := (cover (1/2) (by norm_num)).2
    norm_num at atZero atHalf
    exact ⟨atZero, atHalf⟩
  · rintro ⟨lowerBound, upperBound⟩ t ⟨left, right⟩
    constructor
    · nlinarith [sq_nonneg t]
    · nlinarith [mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right)]

/-- Two positive states have different local depositions and next currents under the
same fixed drive. The two oriented extremes have equal post-update resistance. -/
theorem unequal_weight_control :
    drive.localHeat (slots 0) = (2, 2) ∧ drive.localHeat (slots (1/2)) = (3, 1) ∧
      drive.current (drive.advance (slots 0)) = 1/3 ∧
      drive.current (drive.advance (slots (1/2))) = 2/7 ∧
      row.read (update law (material (-(1/2)))) = row.read (update law (material (1/2))) := by
  simp only [post_update, next_current]
  norm_num [SeriesDrive.localHeat, SeriesDrive.current, slots, row, material,
    along, base, direction, drive]

theorem slots_neg (t : ℚ) : slots (-t) = (slots t).swap := by
  apply Prod.ext <;> dsimp [slots, row, material, along, base, direction] <;> ring

/-- The first slot's heat under the specified unit-current reference drive cannot be
reconstructed from any finite adaptive history of the permitted symmetric measurements. -/
theorem no_oriented_heat_decoder (policy : List (SeriesReading ℚ) → SeriesDrive ℚ) (n : ℕ) :
    ¬ ∃ decode : List (SeriesReading ℚ) → ℚ, ∀ t ∈ Set.Icc (-(1/2)) (1/2),
      decode (seriesHistory policy n [] (slots t)) = (drive.localHeat (slots t)).1 := by
  rintro ⟨decode, correct⟩
  have pos := correct (1/2) (by norm_num)
  have neg := correct (-(1/2)) (by norm_num)
  rw [slots_neg, adaptive_history_swap] at neg
  have clash := pos.symm.trans neg
  norm_num [SeriesDrive.localHeat, SeriesDrive.current, drive, slots, row, material,
    along, base, direction] at clash

end UnequalSlots

/-- Opposite signs of the quadratic coefficients allow cancellation on a moving edge.
Both updated materials stay positive throughout the test interval. -/
theorem opposite_curvatures_control {t : ℚ} (ht : t ∈ Set.Icc (-(1/2)) (1/2)) :
    0 < (1 + t) ^ 2 ∧ 0 < 4 * (1 - t) - (1 - t) ^ 2 ∧
      (1 + t) ^ 2 + (4 * (1 - t) - (1 - t) ^ 2) = 4 := by
  obtain ⟨lo, hi⟩ := ht
  have left : 0 < 1 + t := by linarith
  have right : 0 < 1 - t := by linarith
  have multiplier : 0 < 4 - (1 - t) := by linarith
  exact ⟨sq_pos_of_ne_zero left.ne', by nlinarith [mul_pos right multiplier], by ring⟩

/--
info: 'Mhd.HeatUpdateIdentifiability.post_update_constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms post_update_constant_iff

/--
info: 'Mhd.HeatUpdateIdentifiability.Quadratic.certificate_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Quadratic.certificate_width

/--
info: 'Mhd.HeatUpdateIdentifiability.post_update_injOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms post_update_injOn_iff

/--
info: 'Mhd.HeatUpdateIdentifiability.recover_parameter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recover_parameter

/--
info: 'Mhd.HeatUpdateIdentifiability.identify_slots_after_one_sided_heating' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms identify_slots_after_one_sided_heating

/--
info: 'Mhd.HeatUpdateIdentifiability.adaptive_history_swap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_history_swap

/--
info: 'Mhd.HeatUpdateIdentifiability.UnequalSlots.sharp_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnequalSlots.sharp_range

/--
info: 'Mhd.HeatUpdateIdentifiability.UnequalSlots.no_oriented_heat_decoder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnequalSlots.no_oriented_heat_decoder

end Mhd.HeatUpdateIdentifiability
