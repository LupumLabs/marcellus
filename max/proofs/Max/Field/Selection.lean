import Max.Generated.FieldCourantSource
import Max.Field.Courant
import Mathlib.Analysis.Real.Sqrt

/-! The CFL test on stored spacings and material extrema. -/

namespace Max.Field.Selection

open Aeneas Aeneas.Std Result
open MaxFieldCourantSource.field
open Courant

set_option autoImplicit false
noncomputable section

/-- Binary64 spacing above one, twice the unit roundoff. -/
def epsilon : ℝ := 1 / 2 ^ 52
def lower := 1 - epsilon
def upper := 1 + epsilon

/-- Bound each operation on the normal trace. Outside those operands the
rounding map can be extended by the identity. The guard can reject a value
but must return it unchanged on success. -/
structure Arithmetic where
  round : ℝ → ℝ
  lo : ∀ x, 0 ≤ x → lower * x ≤ round x
  hi : ∀ x, 0 ≤ x → round x ≤ upper * x
  normal : ℝ → Bool

private def copyReal : core.marker.Copy ℝ := ⟨{clone := ok}⟩
private def fromByte : core.convert.From ℝ U8 := ⟨fun n => ok n.val⟩
private def compareReal : core.cmp.PartialOrd ℝ ℝ where
  partialEqInst := { eq := fun x y => ok (decide (x = y)) }
  partial_cmp x y := ok (some (if x < y then .lt else if y < x then .gt else .eq))
  lt x y := ok (decide (x < y))
  gt x y := ok (decide (y < x))

private def times (r : ℝ → ℝ) : MaxFieldCourantSource.core.ops.arith.Mul ℝ ℝ ℝ :=
  ⟨fun x y => ok (r (x * y))⟩

private def ratio (r : ℝ → ℝ) : MaxFieldCourantSource.core.ops.arith.Div ℝ ℝ ℝ :=
  ⟨fun x y => ok (r (x / y))⟩

private def guard (a : Arithmetic) (x : ℝ) : Result (core.result.Result ℝ Unit) :=
  ok (if a.normal x then .Ok x else .Err ())

private def value {T : Type} : Result (core.result.Result T Unit) → Option T
  | ok (.Ok x) => some x
  | _ => none

def addAxis (a : Arithmetic) (s h : ℝ) : Option ℝ :=
  value (courant.add_axis copyReal fromByte (ratio a.round) (times a.round)
    ⟨fun x y => ok (a.round (x + y))⟩ (BuiltinFn _ _) s h (guard a))

def limit (a : Arithmetic) (least most rate : ℝ) : Option (ℝ × ℝ) :=
  value (courant.limit copyReal fromByte (ratio a.round) (times a.round)
    ⟨fun x y => ok (a.round (x - y))⟩ (BuiltinFnOnce _ _) (BuiltinFn _ _)
    least most rate epsilon (fun x => ok (a.round (Real.sqrt x))) (guard a))

/-- The candidate product can underflow. No error bound on it is needed. -/
inductive Request where
  | fixed (seconds : ℝ)
  | cfl (fraction : ℝ)

def seconds (request : Request) (round down : ℝ → ℝ) (cap : ℝ) : Result (Option ℝ) := do
  let dt ← match request with
    | .fixed t => ok t
    | .cfl f =>
      courant.fraction copyReal fromByte compareReal (times round)
        (BuiltinFnOnce _ _) (BuiltinFnOnce _ _) f cap (fun x => ok (down x))
        (fun p => ok (min p.1 p.2))
  let allow ← courant.admits fromByte compareReal dt cap
  ok (if allow then some dt else none)

private theorem admits_eq (dt cap : ℝ) :
    courant.admits fromByte compareReal dt cap = ok (decide (0 < dt ∧ dt < cap)) := by
  by_cases h : 0 < dt <;> simp [courant.admits, fromByte, compareReal, h]

private theorem fraction_eq (round down : ℝ → ℝ) (f cap : ℝ) :
    courant.fraction copyReal fromByte compareReal (times round)
      (BuiltinFnOnce _ _) (BuiltinFnOnce _ _) f cap (fun x => ok (down x))
      (fun p => ok (min p.1 p.2)) =
    ok (if f < 1 then min (round (f * cap)) (down cap) else round (f * cap)) := by
  by_cases h : f < 1 <;> simp [courant.fraction, fromByte, times, BuiltinFnOnce, compareReal, h]

theorem seconds_iff (req : Request) (round down : ℝ → ℝ) (cap dt : ℝ) :
    seconds req round down cap = ok (some dt) ↔
    0 < dt ∧ dt < cap ∧ dt = match req with
      | .fixed t => t
      | .cfl f => if f < 1 then min (round (f * cap)) (down cap) else round (f * cap) := by
  cases req <;> simp [seconds, fraction_eq, admits_eq] <;> grind

private theorem axis_eq (a : Arithmetic) (s h v : ℝ) (run : addAxis a s h = some v) :
    v = a.round (s + a.round (a.round (1 / h) * a.round (1 / h))) := by
  by_cases h₀ : a.normal h <;> by_cases h₁ : a.normal (a.round h⁻¹) <;>
    by_cases h₂ : a.normal (a.round (a.round h⁻¹ * a.round h⁻¹)) <;>
    simp [addAxis, courant.add_axis, fromByte, BuiltinFn, guard, ratio, times, value,
      core.result.Result.Insts.CoreOpsTry.branch, h₀, h₁, h₂,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at run
  simpa using run.symm

private def frequency (a : Arithmetic) (least most rate : ℝ) :=
  a.round (a.round (most / least) * rate)

private def cutoff (a : Arithmetic) (omegaSq : ℝ) :=
  a.round (a.round (1 / a.round (Real.sqrt omegaSq)) *
    a.round (1 - a.round (16 * epsilon)))

private theorem limit_eq (a : Arithmetic) (least most rate speed cap : ℝ)
    (run : limit a least most rate = some (speed, cap)) :
    speed = a.round (most / least) ∧ cap = cutoff a (frequency a least most rate) := by
  by_cases h₀ : a.normal (a.round (most / least)) <;>
    by_cases h₁ : a.normal (frequency a least most rate) <;>
    by_cases h₂ : a.normal (a.round (a.round (Real.sqrt (frequency a least most rate)))⁻¹) <;>
    simp [frequency] at h₁ h₂ <;>
    simp [limit, courant.limit, fromByte, BuiltinFnOnce, BuiltinFn, guard, ratio, times, value,
      core.result.Result.Insts.CoreOpsTry.branch, h₀, h₁, h₂,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at run
  exact ⟨run.1.symm, by simpa [cutoff, frequency] using run.2.symm⟩

private theorem lower_pos : 0 < lower := by norm_num [lower, epsilon]
private theorem lower_le : lower ≤ 1 := by norm_num [lower, epsilon]
private theorem upper_pos : 0 < upper := by norm_num [upper, epsilon]

/-- The absent third direction in a plane contributes exactly zero. -/
structure Spacing where
  x : {h : ℝ // 0 < h}
  y : {h : ℝ // 0 < h}
  z : Option {h : ℝ // 0 < h}

def Spacing.inverse (h : Spacing) : Axes ℝ :=
  ⟨1 / h.x.val, 1 / h.y.val, h.z.elim 0 (fun z => 1 / z.val)⟩

def sumSquares (a : Arithmetic) (h : Spacing) : Option ℝ := do
  let x ← addAxis a 0 h.x.val
  let y ← addAxis a x h.y.val
  match h.z with
  | none => some y
  | some z => addAxis a y z.val

private theorem add_bound (a : Arithmetic) (n : ℕ) (s q h v : ℝ)
    (loss : 3 ≤ n) (start : lower ^ n * q ≤ s) (hq : 0 ≤ q) (width : 0 < h)
    (run : addAxis a s h = some v) :
    lower ^ (n + 1) * (q + (1 / h) ^ 2) ≤ v := by
  have l := lower_pos
  have ir := a.lo (1 / h) (by positivity)
  have ip := le_trans (by positivity : 0 ≤ lower * (1 / h)) ir
  have sq : lower ^ n * (1 / h) ^ 2 ≤ a.round (a.round (1 / h) * a.round (1 / h)) := by
    calc
      _ ≤ lower ^ 3 * (1 / h) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one l.le lower_le loss) (sq_nonneg _)
      _ = lower * (lower * (1 / h) * (lower * (1 / h))) := by ring
      _ ≤ lower * (a.round (1 / h) * a.round (1 / h)) := by gcongr
      _ ≤ _ := a.lo _ (mul_nonneg ip ip)
  rw [axis_eq a s h v run, pow_succ', mul_assoc, mul_add (lower ^ n)]
  exact (mul_le_mul_of_nonneg_left (add_le_add start sq) l.le).trans
    (a.lo _ (add_nonneg (le_trans (by positivity) start) (le_trans (by positivity) sq)))

private theorem sum_bound (a : Arithmetic) (h : Spacing) (v : ℝ)
    (run : sumSquares a h = some v) : lower ^ 6 * rate h.inverse ≤ v := by
  unfold sumSquares at run
  cases hx : addAxis a 0 h.x.val with
  | none => simp [hx] at run
  | some x =>
    have bx := add_bound a 3 0 0 h.x.val x (by decide) (by simp) le_rfl h.x.property hx
    rw [zero_add] at bx
    cases hy : addAxis a x h.y.val with
    | none => simp [hx, hy] at run
    | some y =>
      have xy := add_bound a 4 _ _ _ _ (by decide) bx (sq_nonneg _) h.y.property hy
      cases hz : h.z with
      | none =>
        simp [hx, hy, hz] at run
        subst v
        simp only [Spacing.inverse, rate, hz, Option.elim_none, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one lower_pos.le lower_le (by decide : 5 ≤ 6))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans xy
      | some z =>
        simp [hx, hy, hz] at run
        simp only [Spacing.inverse, rate, hz, Option.elim_some]
        exact add_bound a 5 _ _ _ _ (by decide) xy
          (add_nonneg (sq_nonneg _) (sq_nonneg _)) z.property run

private theorem margin_bound (a : Arithmetic) :
    0 ≤ a.round (1 - a.round (16 * epsilon)) ∧
    a.round (1 - a.round (16 * epsilon)) ≤ upper * (1 - lower * (16 * epsilon)) := by
  have e : 0 ≤ 16 * epsilon := by norm_num [epsilon]
  have left := a.lo _ e
  have right := a.hi _ e
  have pos : 0 ≤ 1 - a.round (16 * epsilon) :=
    sub_nonneg.mpr (right.trans (by norm_num [upper, epsilon]))
  exact ⟨(mul_nonneg lower_pos.le pos).trans (a.lo _ pos),
    (a.hi _ pos).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left left 1) upper_pos.le)⟩

/-- Eight factors of the lower rounding bound precede the square root.
Taking the root halves the exponent. Rounding it costs one more factor. -/
private theorem root_bound (a : Arithmetic) (least most q s : ℝ)
    (eps : 0 < least) (nu : 0 < most) (qh : 0 < q) (sum : lower ^ 6 * q ≤ s) :
    lower ^ 5 * Real.sqrt (most / least * q) ≤
      a.round (Real.sqrt (frequency a least most s)) := by
  have l := lower_pos
  have sp := a.lo (most / least) (by positivity)
  have sp0 := lt_of_lt_of_le (by positivity : 0 < lower * (most / least)) sp
  have s0 := lt_of_lt_of_le (by positivity : 0 < lower ^ 6 * q) sum
  have bound : lower ^ 8 * (most / least * q) ≤ frequency a least most s := by
    calc
      _ = lower * (lower * (most / least) * (lower ^ 6 * q)) := by ring
      _ ≤ lower * (a.round (most / least) * s) := by gcongr
      _ ≤ _ := a.lo _ (mul_nonneg sp0.le s0.le)
  have root : lower ^ 4 * Real.sqrt (most / least * q) ≤
      Real.sqrt (frequency a least most s) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    exact bound
  rw [show lower ^ 5 = lower * lower ^ 4 from pow_succ' _ _, mul_assoc]
  exact (mul_le_mul_of_nonneg_left root l.le).trans (a.lo _ (Real.sqrt_nonneg _))

private theorem cutoff_strict (a : Arithmetic) (freq r : ℝ) (pos : 0 < r)
    (root : lower ^ 5 * r ≤ a.round (Real.sqrt freq)) :
    cutoff a freq * r < 1 := by
  have l := lower_pos
  have u := upper_pos
  have denom : 0 < a.round (Real.sqrt freq) := lt_of_lt_of_le (by positivity) root
  have raw := a.hi (1 / a.round (Real.sqrt freq)) (by positivity)
  have raw0 := (mul_nonneg l.le (by positivity)).trans
    (a.lo (1 / a.round (Real.sqrt freq)) (by positivity))
  have inv := div_le_div₀ zero_le_one le_rfl (by positivity) root
  have limit := raw.trans (mul_le_mul_of_nonneg_left inv u.le)
  obtain ⟨m0, m⟩ := margin_bound a
  calc
    _ ≤ upper * (a.round (1 / a.round (Real.sqrt freq)) *
        a.round (1 - a.round (16 * epsilon))) * r :=
      mul_le_mul_of_nonneg_right (a.hi _ (mul_nonneg raw0 m0)) pos.le
    _ ≤ upper * (upper * (1 / (lower ^ 5 * r)) *
        (upper * (1 - lower * (16 * epsilon)))) * r := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul limit m m0 (by positivity)) u.le) pos.le
    _ = upper ^ 3 * (1 - lower * (16 * epsilon)) / lower ^ 5 := by
      field_simp
    _ < 1 := by norm_num [lower, upper, epsilon]

/-- Only acceptance matters here. Range and step refusals both yield none. -/
def select (a : Arithmetic) (h : Spacing) (least most : ℝ) (req : Request)
    (round down : ℝ → ℝ) : Result (Option ℝ) :=
  match sumSquares a h with
  | none => ok none
  | some s =>
    match limit a least most s with
    | none => ok none
    | some (_, cap) => seconds req round down cap

theorem admissible (a : Arithmetic) (h : Spacing) (least most : ℝ) (req : Request)
    (round down : ℝ → ℝ) (dt : ℝ) (eps : 0 < least) (nu : 0 < most)
    (run : select a h least most req round down = ok (some dt)) :
    0 < dt ∧ most * dt ^ 2 * rate h.inverse < least := by
  unfold select at run
  cases hs : sumSquares a h with
  | none => simp [hs] at run
  | some s =>
    cases hl : limit a least most s with
    | none => simp [hs, hl] at run
    | some out =>
      obtain ⟨speed, cap⟩ := out
      simp only [hs, hl, seconds_iff] at run
      obtain ⟨dt0, below, _⟩ := run
      refine ⟨dt0, ?_⟩
      have pos : 0 < rate h.inverse := by
        have hx := h.x.property
        simp only [rate, Spacing.inverse]
        positivity
      have root := root_bound a least most _ s eps nu pos (sum_bound a h s hs)
      have sq : 0 < most / least * rate h.inverse := by positivity
      have omega := Real.sqrt_pos_of_pos sq
      rw [(limit_eq a least most s speed cap hl).2] at below
      have strict := (mul_lt_mul_of_pos_right below omega).trans (cutoff_strict a _ _ omega root)
      have scaled := pow_lt_pow_left₀ strict (mul_pos dt0 omega).le (by decide : 2 ≠ 0)
      rw [mul_pow, Real.sq_sqrt sq.le, one_pow] at scaled
      apply (div_lt_one eps).mp
      convert scaled using 1
      ring

theorem nonnegative {I E F : Type} [Fintype I] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] (g : Mesh I E F) (e : E → ℝ) (b next : F → ℝ)
    (eps nu : I → ℝ) (a : Arithmetic) (h : Spacing) (least most : ℝ) (req : Request)
    (round down : ℝ → ℝ) (dt volume : ℝ) (vol : 0 ≤ volume)
    (dielectric : 0 < least) (magnetic : 0 < most)
    (floor : ∀ i, least ≤ eps i) (rel : ∀ i, 0 ≤ nu i) (cap : ∀ i, nu i ≤ most)
    (run : select a h least most req round down = ok (some dt))
    (faraday : ∀ i, g.faces next i = (g.cell e b eps nu i).next h.inverse dt) :
    0 ≤ g.energy e b next eps nu volume :=
  g.nonnegative e b next eps nu h.inverse dt volume least most vol floor rel cap
    (admissible a h least most req round down dt dielectric magnetic run).2 faraday

/-- The exact interpretation accepts every fixed step in the open interval. -/
def exactOps : Arithmetic where
  round := id
  lo x hx := by simpa using mul_le_mul_of_nonneg_right lower_le hx
  hi x hx := by
    have u : 1 ≤ upper := by norm_num [upper, epsilon]
    simpa using mul_le_mul_of_nonneg_right u hx
  normal _ := true

theorem fixed_iff (h : Spacing) (least most dt : ℝ) :
    select exactOps h least most (.fixed dt) id id = ok (some dt) ↔
    0 < dt ∧ dt < (1 / Real.sqrt (most / least * rate h.inverse)) * (1 - 16 * epsilon) := by
  have axis (s d : ℝ) : addAxis exactOps s d = some (s + (1 / d) ^ 2) := by
    simp [addAxis, exactOps, courant.add_axis, fromByte, BuiltinFn, guard, ratio, times,
      core.result.Result.Insts.CoreOpsTry.branch, value, sq]
  have sum : sumSquares exactOps h = some (rate h.inverse) := by
    cases hz : h.z <;> simp [sumSquares, axis, hz, rate, Spacing.inverse]
  have bound (s : ℝ) : limit exactOps least most s =
      some (most / least, (1 / Real.sqrt (most / least * s)) * (1 - 16 * epsilon)) := by
    simp [limit, exactOps, courant.limit, fromByte, BuiltinFnOnce, BuiltinFn, guard,
      ratio, times, core.result.Result.Insts.CoreOpsTry.branch, value]
  simp [select, sum, bound, seconds_iff]

end
end Max.Field.Selection

/-- info: 'Max.Field.Selection.seconds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Selection.seconds_iff

/-- info: 'Max.Field.Selection.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Selection.admissible

/-- info: 'Max.Field.Selection.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Selection.nonnegative

/-- info: 'Max.Field.Selection.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Selection.fixed_iff
