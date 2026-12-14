import Max.Generated.RotationPolygonSource
import Max.BackwardEuler.AttenuatedPolygonCertificate
import Max.Heat.ResistancePatchAdmission

/-! Admission binds every supplied rational matrix entry to the planar rotation, reset and physical energy. -/

namespace Max.RotationPolygonRegistration

open Aeneas Aeneas.Std Result WP ControlFlow
open MaxRotationPolygonSource.rotation_polygon
open NeutralQuadraticEnvelope (State Label energy)
open AttenuatedPolygonCertificate (damping)

noncomputable section
set_option autoImplicit false

/-- The four fixed resource limits accepted by the public constructor. -/
structure ResourceProfile (l : PolygonLimits) : Prop where
  precision : 0 < l.max_precision.val ∧ l.max_precision.val ≤ 32
  vertices : 0 < l.max_vertices.val ∧ l.max_vertices.val ≤ 4096
  coordinate_words : 0 < l.coordinate_words.val ∧ l.coordinate_words.val ≤ 4
  weight_words : 0 < l.weight_words.val ∧ l.weight_words.val ≤ 10

def numeratorAt (a : Std.Array I64 9#usize) (i : ℕ) : I64 :=
  a.val[i]?.getD 0#i64

/-- Row-major rational coefficient of an original matrix in the physical (x,y,t) basis. -/
def matrixEntry (m : PolygonMatrix) (i : Fin 9) : ℝ :=
  ((numeratorAt m.numerator i.val).val : ℝ) / m.denominator.val

private def applyEntries (e : Fin 9 → ℝ) (x : State) : State :=
  (⟨e 0 * x.1.re + e 1 * x.1.im + e 2 * x.2,
    e 3 * x.1.re + e 4 * x.1.im + e 5 * x.2⟩,
    e 6 * x.1.re + e 7 * x.1.im + e 8 * x.2)

/-- Apply an original encoded matrix to the three physical coordinates. -/
def matrixAction (m : PolygonMatrix) (x : State) : State := applyEntries (matrixEntry m) x

def registeredStep (r : PolygonRegistration) : Label → State → State
  | .rotation => matrixAction r.rotation
  | .reset => matrixAction r.reset

def registeredRun (r : PolygonRegistration) : List Label → State → State
  | [], x => x
  | l :: ls, x => registeredRun r ls (registeredStep r l x)

/-- The metric supplied to the constructor, evaluated as xᵀ M x. -/
def registeredEnergy (r : PolygonRegistration) (x : State) : ℝ :=
  let y := matrixAction r.metric x
  x.1.re * y.1.re + x.1.im * y.1.im + x.2 * y.2

def rotationEntries (b : ℕ) (i : Fin 9) : ℝ :=
  let ρ := (damping b : ℝ)
  ([3 * ρ / 5, -(4 * ρ / 5), 0, 4 * ρ / 5, 3 * ρ / 5, 0, 0, 0, 1] : List ℝ)[i.val]?.getD 0

def resetEntries (i : Fin 9) : ℝ := ([0, 0, 0, 0, 0, 0, 1/4, 0, 1] : List ℝ)[i.val]?.getD 0

def metricEntries (i : Fin 9) : ℝ := ([1, 0, 0, 0, 1, 0, 0, 0, 1] : List ℝ)[i.val]?.getD 0

/-- The public inputs, cached damping and complete original matrices bound by registration. -/
structure Admitted (p : RotationResetPolygon) (r : PolygonRegistration) (limits : PolygonLimits) : Prop where
  registration_eq : p.registration = r
  limits_eq : p.limits = limits
  profile : ResourceProfile limits
  precision : 0 < r.precision.val ∧ r.precision.val ≤ limits.max_precision.val
  numerator : p.damping.numerator.val = 2 ^ r.precision.val - 1
  rotation_denominator : p.damping.rotation_denominator.val = 5 * 2 ^ r.precision.val
  positive_denominators : 0 < r.rotation.denominator.val ∧ 0 < r.reset.denominator.val ∧
    0 < r.metric.denominator.val
  rotation_entries : matrixEntry r.rotation = rotationEntries r.precision.val
  reset_entries : matrixEntry r.reset = resetEntries
  metric_entries : matrixEntry r.metric = metricEntries

theorem Admitted.step {p : RotationResetPolygon} {r : PolygonRegistration} {limits : PolygonLimits}
    (h : Admitted p r limits) (l : Label) (x : State) :
    registeredStep r l x = AttenuatedRotationReset.step (damping r.precision.val : ℝ) l x := by
  cases l with
  | rotation =>
    simp only [registeredStep, matrixAction, h.rotation_entries, AttenuatedRotationReset.step,
      AttenuatedRotationReset.rotate_coordinates, applyEntries, rotationEntries]
    apply Prod.ext
    · apply Complex.ext <;> norm_num <;> ring
    · norm_num
  | reset =>
    simp only [registeredStep, matrixAction, h.reset_entries, AttenuatedRotationReset.step,
      NeutralQuadraticEnvelope.reset, NeutralQuadraticEnvelope.resetWith, applyEntries, resetEntries]
    apply Prod.ext
    · apply Complex.ext <;> norm_num
    · norm_num
      ring

theorem Admitted.run {p : RotationResetPolygon} {r : PolygonRegistration} {limits : PolygonLimits}
    (h : Admitted p r limits) (ls : List Label) (x : State) :
    registeredRun r ls x = AttenuatedRotationReset.run (damping r.precision.val : ℝ) ls x := by
  induction ls generalizing x with
  | nil => rfl
  | cons l ls ih => rw [registeredRun, AttenuatedRotationReset.run, h.step, ih]

theorem Admitted.energy {p : RotationResetPolygon} {r : PolygonRegistration} {limits : PolygonLimits}
    (h : Admitted p r limits) (x : State) : registeredEnergy r x = energy x := by
  norm_num [registeredEnergy, matrixAction, h.metric_entries, applyEntries, metricEntries,
    NeutralQuadraticEnvelope.energy, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem bind_ok {α β : Type} {op : Result α} {f : α → Result β} {y : β}
    (run : (op >>= f) = ok y) : ∃ v, op = ok v ∧ f v = ok y := by
  cases op <;> simp_all

private theorem signed_product {ty : IScalarTy} {x y z : IScalar ty} (run : x * y = ok z) :
    z.val = x.val * y.val := by
  change IScalar.tryMk ty (x.val * y.val) = ok z at run
  have spec := IScalar.tryMk_eq ty (x.val * y.val)
  rw [run] at spec
  exact spec.1

private theorem u64_to_i128 (x : U64) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have bound : (x.val : ℤ) ≤ IScalar.max .I128 := by
    have small : x.val < 2 ^ 64 := x.hmax
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 x bound

private theorem read_numerator (a : Std.Array I64 9#usize) (i : Usize) (bound : i.val < 9) :
    a.index_usize i = ok (numeratorAt a i.val) := by
  have inBounds : i.val < a.val.length := by simpa [a.property] using bound
  simp [numeratorAt, Std.Array.index_usize, List.getElem?_eq_getElem inBounds]

/-- On success every signed numerator satisfies the checked integer cross product. -/
theorem matches_cross (m : PolygonMatrix) (n : Std.Array I64 9#usize) (d : U64)
    (run : m.matches n d = ok true) : 0 < m.denominator.val ∧
      ∀ k : Fin 9, (numeratorAt m.numerator k.val).val * (d.val : ℤ) =
        (numeratorAt n k.val).val * (m.denominator.val : ℤ) := by
  by_cases zero : m.denominator = 0#u64
  · simp [PolygonMatrix.matches, zero] at run
  have positive := Nat.pos_of_ne_zero (fun hz => zero (UScalar.eq_of_val_eq hz))
  refine ⟨positive, ?_⟩
  simp only [PolygonMatrix.matches, zero, if_false, PolygonMatrix.matches_loop] at run
  let atIndex (k : ℕ) := (numeratorAt m.numerator k).val * (d.val : ℤ) =
    (numeratorAt n k).val * (m.denominator.val : ℤ)
  let body := PolygonMatrix.matches_loop.body m.numerator m.denominator n d
  have advance (i next : Usize) (move : body i = ok (cont next)) : next.val = i.val + 1 ∧ atIndex i.val := by
    by_cases more : i.val < 9
    · simp only [body, PolygonMatrix.matches_loop.body, if_pos (show i < 9#usize from more),
        read_numerator _ i more, lift, bind_tc_ok] at move
      obtain ⟨x, xr, move⟩ := bind_ok move
      obtain ⟨y, yr, move⟩ := bind_ok move
      split at move
      · simp at move
      · rename_i same
        have equal : x.val = y.val := by simpa using same
        obtain ⟨j, jr, move⟩ := bind_ok move
        have identical : j = next := by simpa using move
        subst j
        have fit : i.val + (1#usize : Usize).val ≤ Usize.max := by scalar_tac
        obtain ⟨_, inc, value⟩ := spec_imp_exists (Usize.add_spec fit)
        rw [jr] at inc
        cases inc
        refine ⟨value, ?_⟩
        have xv := signed_product xr
        have yv := signed_product yr
        rw [IScalar.val_mod_pow_greater_numBits .I128 _ (by decide), u64_to_i128] at xv yv
        exact xv.symm.trans (equal.trans yv)
    · simp [body, PolygonMatrix.matches_loop.body, UScalar.lt_equiv, more] at move
  have stop (i : Usize) (move : body i = ok (done true)) : 9 ≤ i.val := by
    by_contra! inside
    simp only [body, PolygonMatrix.matches_loop.body, if_pos (show i < 9#usize from inside),
      read_numerator _ i inside, lift, bind_tc_ok] at move
    obtain ⟨x, _, move⟩ := bind_ok move
    obtain ⟨y, _, move⟩ := bind_ok move
    split at move
    · simp at move
    · obtain ⟨j, _, move⟩ := bind_ok move
      simp at move
  intro k
  exact ResistancePatchAdmission.scan_sound body 0#usize 9 atIndex true advance stop run
    k.val (by simp) k.isLt

/-- Decode the full rational matrix, allowing equivalent positive-denominator encodings. -/
private theorem matches_entries (m : PolygonMatrix) (n : Std.Array I64 9#usize) (d : U64)
    (hd : 0 < d.val) (run : m.matches n d = ok true) :
    0 < m.denominator.val ∧ matrixEntry m = matrixEntry ⟨n, d⟩ := by
  obtain ⟨positive, cross⟩ := matches_cross m n d run
  refine ⟨positive, funext fun k => ?_⟩
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr positive.ne') (Nat.cast_ne_zero.mpr hd.ne')).2
  exact_mod_cast cross k

private theorem resource_profile (l : PolygonLimits) (run : l.valid = ok true) : ResourceProfile l := by
  simp [PolygonLimits.valid, UScalar.eq_equiv, UScalar.le_equiv] at run
  split_ifs at run <;> simp_all
  constructor <;> omega

private def rotationNumbers (a minusB b last : I64) : Std.Array I64 9#usize :=
  Std.Array.make 9#usize [a, minusB, 0#i64, b, a, 0#i64, 0#i64, 0#i64, last]

private def resetNumbers : Std.Array I64 9#usize :=
  Std.Array.make 9#usize [0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 1#i64, 0#i64, 4#i64]

private def metricNumbers : Std.Array I64 9#usize :=
  Std.Array.make 9#usize [1#i64, 0#i64, 0#i64, 0#i64, 1#i64, 0#i64, 0#i64, 0#i64, 1#i64]

private theorem reset_numbers : matrixEntry ⟨resetNumbers, 4#u64⟩ = resetEntries := by
  funext i
  fin_cases i <;> norm_num [matrixEntry, resetEntries, numeratorAt, resetNumbers, Std.Array.make]

private theorem metric_numbers : matrixEntry ⟨metricNumbers, 1#u64⟩ = metricEntries := by
  funext i
  fin_cases i <;> norm_num [matrixEntry, metricEntries, numeratorAt, metricNumbers, Std.Array.make]

private theorem rotation_numbers (precision : ℕ) (n den : U64) (a minusB b last : I64)
    (nv : n.val = 2 ^ precision - 1) (dv : den.val = 5 * 2 ^ precision)
    (av : a.val = 3 * (n.val : ℤ)) (bv : b.val = 4 * (n.val : ℤ))
    (minus : minusB.val = -b.val) (lastVal : last.val = (den.val : ℤ)) :
    matrixEntry ⟨rotationNumbers a minusB b last, den⟩ = rotationEntries precision := by
  have one : 1 ≤ 2 ^ precision := Nat.one_le_pow _ _ (by decide)
  have nr : (n.val : ℝ) = (2 : ℝ)^precision - 1 := by rw [nv, Nat.cast_sub one]; push_cast; rfl
  have dr : (den.val : ℝ) = 5 * (2 : ℝ)^precision := by rw [dv]; push_cast; rfl
  funext i
  fin_cases i <;>
    norm_num [matrixEntry, numeratorAt, rotationNumbers, Std.Array.make, rotationEntries,
      damping, av, minus, bv, lastVal, nr, dr] <;> field_simp

private theorem checked_guard {α ε : Type} {check : Result Bool}
    {next : Result (core.result.Result α ε)} {error : ε} {out : α}
    (run : (check >>= fun b => if b then next else ok (.Err error)) = ok (.Ok out)) :
    check = ok true ∧ next = ok (.Ok out) := by
  obtain ⟨yes, ran, finish⟩ := bind_ok run
  cases yes <;> simp_all

private theorem shift_one (b : U8) (bound : b.val ≤ 32) (m : U64) (run : 1#u64 <<< b = ok m) :
    m.val = 2 ^ b.val := by
  obtain ⟨_, ran, value, _⟩ := spec_imp_exists (U64.ShiftLeft_spec 1#u64 b (by omega))
  rw [run] at ran
  cases ran
  have fits : 2 ^ b.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  simpa only [Nat.shiftLeft_eq, show (1#u64 : U64).val = 1 by decide, Nat.one_mul,
    U64.size, U64.numBits, UScalarTy.U64_numBits_eq,
    Nat.mod_eq_of_lt fits] using value

private theorem u64_to_i64 (x : U64) (bound : x.val ≤ 5 * 2 ^ 32) :
    (UScalar.hcast .I64 x).val = (x.val : ℤ) := by
  have fits : (x.val : ℤ) ≤ IScalar.max .I64 := by
    norm_num [IScalar.max, IScalarTy.numBits, I64.max_eq]
    omega
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x fits

/-- Successful native registration binds the original limits, both actions and every metric entry. -/
theorem register_sound {p : RotationResetPolygon} {r : PolygonRegistration} {limits : PolygonLimits}
    (run : RotationResetPolygon.register r limits = ok (.Ok p)) : Admitted p r limits := by
  unfold RotationResetPolygon.register at run
  obtain ⟨valid, run⟩ := checked_guard run
  have profile := resource_profile limits valid
  by_cases zero : r.precision = 0#u8
  · simp [zero] at run
  by_cases above : r.precision > limits.max_precision
  · simp [zero, above] at run
  simp only [zero, above, if_false, lift, bind_tc_ok] at run
  have positive := Nat.pos_of_ne_zero (fun hz => zero (UScalar.eq_of_val_eq hz))
  have upper : r.precision.val ≤ limits.max_precision.val := Nat.le_of_not_gt above
  have bBound := upper.trans profile.precision.2
  obtain ⟨m, shift, run⟩ := bind_ok run
  obtain ⟨n, sub, run⟩ := bind_ok run
  obtain ⟨den, mul, run⟩ := bind_ok run
  have mv := shift_one r.precision bBound m shift
  have mPos : 0 < m.val := mv ▸ Nat.pow_pos (by decide)
  have mSmall : m.val ≤ 2 ^ 32 := mv ▸ Nat.pow_le_pow_right (by decide) bBound
  have subSpec := UScalar.sub_equiv m 1#u64
  rw [sub] at subSpec
  have sum : m.val = n.val + 1 := subSpec.2.1
  have nv : n.val = 2 ^ r.precision.val - 1 := by omega
  have mulSpec := UScalar.tryMk_eq .U64 (5 * m.val)
  change UScalar.tryMk .U64 (5 * m.val) = ok den at mul
  rw [mul] at mulSpec
  have dv : den.val = 5 * 2 ^ r.precision.val := mulSpec.1.trans (congrArg (5 * ·) mv)
  have denPos : 0 < den.val := by rw [dv]; positivity
  have nc := u64_to_i64 n (by omega)
  have dc := u64_to_i64 den (by have t := mulSpec.1; omega)
  obtain ⟨a, ar, run⟩ := bind_ok run
  obtain ⟨b, br, run⟩ := bind_ok run
  obtain ⟨minusB, neg, run⟩ := bind_ok run
  have av : a.val = 3 * (n.val : ℤ) := by simpa [nc] using signed_product ar
  have bv : b.val = 4 * (n.val : ℤ) := by simpa [nc] using signed_product br
  have negSpec := IScalar.tryMk_eq .I64 (-b.val)
  change IScalar.tryMk .I64 (-b.val) = ok minusB at neg
  rw [neg] at negSpec
  obtain ⟨rot, run⟩ := checked_guard run
  obtain ⟨reset, run⟩ := checked_guard run
  obtain ⟨metric, run⟩ := checked_guard run
  have stored : p = ⟨r, limits, ⟨n, den⟩⟩ := by simpa only [ok.injEq, core.result.Result.Ok.injEq] using run.symm
  obtain ⟨rotPos, rotEq⟩ := matches_entries r.rotation (rotationNumbers a minusB b (UScalar.hcast .I64 den))
    den denPos rot
  obtain ⟨resetPos, resetEq⟩ := matches_entries r.reset resetNumbers 4#u64 (by decide) reset
  obtain ⟨metricPos, metricEq⟩ := matches_entries r.metric metricNumbers 1#u64 (by decide) metric
  subst p
  exact ⟨rfl, rfl, profile, ⟨positive, upper⟩, nv, dv, ⟨rotPos, resetPos, metricPos⟩,
    rotEq.trans (rotation_numbers _ _ _ _ _ _ _ nv dv av bv negSpec.1 dc),
    resetEq.trans reset_numbers, metricEq.trans metric_numbers⟩

/-- info: 'Max.RotationPolygonRegistration.register_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms register_sound

end
end Max.RotationPolygonRegistration
