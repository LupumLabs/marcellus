import Navier.Barrier.Rational
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp

/-! Exact native Ratio values under explicit, successful integer-operation laws. -/

open Aeneas Aeneas.Std Result WP NavierBarrierRationalSource

namespace Navier.SourceProofs.Barrier.Rational

variable [IntegerTypes] [ops : Operations]

/-- Total algebraic laws; native bounded or partial correspondence remains separate. -/
structure IntegerLaws where
  integer : Integer → ℤ
  clone : ∀ a, ops.clone a = ok a
  zero : ∃ a, ops.zero = ok a ∧ integer a = 0
  one : ∃ a, ops.one = ok a ∧ integer a = 1
  set_one : ∀ a, ∃ b, ops.set_one a = ok b ∧ integer b = 1
  from_i64 : ∀ a, ∃ b, ops.from_i64 a = ok b ∧ integer b = a.val
  is_zero : ∀ a, ops.is_zero a = ok (decide (integer a = 0))
  equal : ∀ a b, ops.eq a b = ok (decide (integer a = integer b))
  partial_cmp : ∀ a b, ops.partial_cmp a b =
    ok (some (if integer a < integer b then .lt else if integer a = integer b then .eq else .gt))
  add : ∀ a b, ∃ c, ops.add a b = ok c ∧ integer c = integer a + integer b
  sub : ∀ a b, ∃ c, ops.sub a b = ok c ∧ integer c = integer a - integer b
  mul : ∀ a b, ∃ c, ops.mul a b = ok c ∧ integer c = integer a * integer b
  div : ∀ a b, integer b ≠ 0 → integer b ∣ integer a →
    ∃ c, ops.div a b = ok c ∧ integer c * integer b = integer a
  gcd : ∀ a b, ∃ c, ops.gcd a b = ok c ∧ integer c = (Int.gcd (integer a) (integer b) : ℤ)
  lcm : ∀ a b, ∃ c, ops.lcm a b = ok c ∧ integer c = (Int.lcm (integer a) (integer b) : ℤ)

def IntegerLaws.value (law : IntegerLaws) (a : Value) : ℚ :=
  (law.integer a.numer : ℚ) / (law.integer a.denom : ℚ)

def IntegerLaws.WellFormed (law : IntegerLaws) (a : Value) : Prop :=
  law.integer a.denom ≠ 0

def normalize (a : Value) : Result Value :=
  num_rational.Ratio.reduce num_bigint.bigint.BigInt.Insts.CoreCloneClone
    num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError a

def construct (n d : Integer) : Result Value :=
  num_rational.Ratio.new num_bigint.bigint.BigInt.Insts.CoreCloneClone
    num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError n d

def integer_less (a b : Integer) : Result Bool :=
  num_bigint.bigint.BigInt.Insts.CoreCmpPartialOrdBigInt.lt a b

theorem integer_less_spec (law : IntegerLaws) (a b : Integer) :
    integer_less a b = ok (decide (law.integer a < law.integer b)) := by
  simp only [integer_less, Aeneas.Std.core.cmp.PartialOrd.lt.default,
    Aeneas.Std.core.cmp.PartialOrd.lt_body, law.partial_cmp, bind_tc_ok]
  by_cases h : law.integer a < law.integer b <;>
    by_cases e : law.integer a = law.integer b <;> simp [h, e]

private theorem normalize_eq (a : Value) : normalize a = (do
    let dz ← ops.is_zero a.denom
    massert (¬ dz)
    let nz ← ops.is_zero a.numer
    if nz then
      let d ← ops.set_one a.denom
      ok { a with denom := d }
    else
      let same ← ops.eq a.numer a.denom
      if same then
        let n ← ops.set_one a.numer
        let d ← ops.set_one a.denom
        ok { numer := n, denom := d }
      else
        let g ← ops.gcd a.numer a.denom
        let _ ← ops.zero
        let gc ← ops.clone g
        let n ← ops.div a.numer gc
        let _ ← ops.zero
        let d ← ops.div a.denom g
        let z ← ops.zero
        let negative ← integer_less d z
        if negative then
          let _ ← ops.zero
          let z1 ← ops.zero
          let n1 ← ops.sub z1 n
          let _ ← ops.zero
          let z2 ← ops.zero
          let d1 ← ops.sub z2 d
          ok { numer := n1, denom := d1 }
        else ok { numer := n, denom := d }) := by
  simp! only [normalize, num_rational.Ratio.reduce,
    num_rational.Ratio.Insts.Num_traitsIdentitiesOne.set_one,
    num_rational.Ratio.reduce.replace_with,
    num_rational.Ratio.reduce.closure.Insts.CoreOpsFunctionFnOnceTupleTT.call_once,
    num_rational.Ratio.reduce.closure_1.Insts.CoreOpsFunctionFnOnceTupleTT.call_once,
    num_rational.Ratio.reduce.closure_2.Insts.CoreOpsFunctionFnOnceTupleTT.call_once,
    num_rational.Ratio.reduce.closure_3.Insts.CoreOpsFunctionFnOnceTupleTT.call_once,
    core.mem.replace, integer_less]
  simp! only [bind_assoc_eq]

omit [IntegerTypes] ops in
private theorem quotient_cancel (a b n d g : ℤ) (gn : g ≠ 0) (dn : d ≠ 0)
    (an : n * g = a) (bd : d * g = b) :
    (n : ℚ) / d = (a : ℚ) / b := by
  rw [← an, ← bd]
  push_cast
  field_simp

/-- Normalization succeeds for every nonzero denominator, including negative ones. -/
theorem normalize_spec (law : IntegerLaws) (a : Value) (valid : law.WellFormed a) :
    ∃ b, normalize a = ok b ∧ 0 < law.integer b.denom ∧ law.value b = law.value a := by
  obtain ⟨z, hz, vz⟩ := law.zero
  obtain ⟨d1, hd1, vd1⟩ := law.set_one a.denom
  rw [normalize_eq, law.is_zero, law.is_zero]
  change law.integer a.denom ≠ 0 at valid
  simp only [valid, decide_false, bind_tc_ok, Bool.false_eq_true, not_false_eq_true, massert]
  by_cases nz : law.integer a.numer = 0
  · simp only [nz, decide_true, ite_true, hd1, bind_tc_ok]
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp; omega
    · simp [IntegerLaws.value, nz, vd1]
  · simp only [nz, decide_false, Bool.false_eq_true, ite_false, law.equal, bind_tc_ok]
    by_cases same : law.integer a.numer = law.integer a.denom
    · obtain ⟨n1, hn1, vn1⟩ := law.set_one a.numer
      simp only [same, decide_true, ite_true, hn1, hd1, bind_tc_ok]
      refine ⟨_, rfl, ?_, ?_⟩
      · dsimp; omega
      · simp [IntegerLaws.value, vn1, vd1, same, valid]
    · obtain ⟨g, hg, vg⟩ := law.gcd a.numer a.denom
      have gp : 0 < law.integer g := by
        rw [vg]; exact_mod_cast Int.gcd_pos_of_ne_zero_right _ valid
      obtain ⟨n, hn, vn⟩ := law.div a.numer g (ne_of_gt gp) (vg ▸ Int.gcd_dvd_left _ _)
      obtain ⟨d, hd, vd⟩ := law.div a.denom g (ne_of_gt gp) (vg ▸ Int.gcd_dvd_right _ _)
      have dn : law.integer d ≠ 0 := by intro h; rw [h, zero_mul] at vd; exact valid vd.symm
      have exact_value := quotient_cancel _ _ _ _ _ (ne_of_gt gp) dn vn vd
      simp only [same, decide_false, Bool.false_eq_true, ite_false, hg, hz, law.clone,
        hn, hd, bind_tc_ok, integer_less_spec law, vz]
      by_cases negative : law.integer d < 0
      · obtain ⟨nn, hnn, vnn⟩ := law.sub z n
        obtain ⟨dd, hdd, vdd⟩ := law.sub z d
        simp only [negative, decide_true, ite_true, hnn, hdd, bind_tc_ok]
        refine ⟨_, rfl, ?_, ?_⟩
        · dsimp; rw [vdd, vz]; omega
        · simpa [IntegerLaws.value, vnn, vdd, vz] using exact_value
      · simp only [negative, decide_false, Bool.false_eq_true, ite_false]
        exact ⟨_, rfl, by dsimp; omega, exact_value⟩


theorem construct_spec (law : IntegerLaws) (n d : Integer) (valid : law.integer d ≠ 0) :
    ∃ b, construct n d = ok b ∧ 0 < law.integer b.denom ∧
      law.value b = (law.integer n : ℚ) / law.integer d := by
  exact normalize_spec law ⟨n, d⟩ valid

theorem integer_spec (law : IntegerLaws) (a : Std.I64) :
    ∃ b, barrier.arithmetic.integer a = ok b ∧ law.integer b.denom = 1 ∧
      law.value b = (a.val : ℚ) := by
  obtain ⟨n, hn, vn⟩ := law.from_i64 a
  obtain ⟨d, hd, vd⟩ := law.one
  refine ⟨⟨n, d⟩, ?_, vd, ?_⟩
  · change (do let n ← ops.from_i64 a; let d ← ops.one; ok (⟨n, d⟩ : Value)) = _
    simp [hn, hd]
  · simp [IntegerLaws.value, vn, vd]

private theorem clone_spec (law : IntegerLaws) (a : Value) :
    num_rational.Ratio.Insts.CoreCloneClone.clone
      num_bigint.bigint.BigInt.Insts.CoreCloneClone a = ok a := by
  change (do let n ← ops.clone a.numer; let d ← ops.clone a.denom; ok (⟨n, d⟩ : Value)) = _
  simp [law.clone]

private theorem common_divisor (law : IntegerLaws) (a b : Integer)
    (nonzero : law.integer a ≠ 0 ∨ law.integer b ≠ 0) :
    ∃ g x y, ops.gcd a b = ok g ∧ ops.div a g = ok x ∧ ops.div b g = ok y ∧
      0 < law.integer g ∧ law.integer x * law.integer g = law.integer a ∧
      law.integer y * law.integer g = law.integer b := by
  obtain ⟨g, hg, vg⟩ := law.gcd a b
  have positive : 0 < law.integer g := by
    rw [vg]
    rcases nonzero with h | h
    · exact_mod_cast Int.gcd_pos_of_ne_zero_left _ h
    · exact_mod_cast Int.gcd_pos_of_ne_zero_right _ h
  obtain ⟨x, hx, vx⟩ := law.div a g (ne_of_gt positive) (vg ▸ Int.gcd_dvd_left _ _)
  obtain ⟨y, hy, vy⟩ := law.div b g (ne_of_gt positive) (vg ▸ Int.gcd_dvd_right _ _)
  exact ⟨g, x, y, hg, hx, hy, positive, vx, vy⟩

private theorem quotient_nonzero (law : IntegerLaws) (a q g : Integer)
    (nonzero : law.integer a ≠ 0) (factor : law.integer q * law.integer g = law.integer a) :
    law.integer q ≠ 0 := by
  intro h
  rw [h, zero_mul] at factor
  exact nonzero factor.symm

/-- Cross-cancellation preserves multiplication even when an input numerator is zero. -/
theorem mul_spec (law : IntegerLaws) (a b : Value)
    (ha : law.WellFormed a) (hb : law.WellFormed b) :
    ∃ c, Binary.mul.compute a b = ok c ∧ law.WellFormed c ∧
      law.value c = law.value a * law.value b := by
  obtain ⟨g, an, bd, hg, han, hbd, gp, van, vbd⟩ :=
    common_divisor law a.numer b.denom (.inr hb)
  obtain ⟨h, ad, bn, hh, had, hbn, hp, vad, vbn⟩ :=
    common_divisor law a.denom b.numer (.inl ha)
  obtain ⟨n, hn, vn⟩ := law.mul an bn
  obtain ⟨d, hd, vd⟩ := law.mul ad bd
  have adn := quotient_nonzero law _ _ _ ha vad
  have bdn := quotient_nonzero law _ _ _ hb vbd
  have dn : law.integer d ≠ 0 := by rw [vd]; exact mul_ne_zero adn bdn
  obtain ⟨c, hc, cp, vc⟩ := construct_spec law n d dn
  refine ⟨c, ?_, ne_of_gt cp, ?_⟩
  · simp only [Binary.compute, SharedARatio.Insts.CoreOpsArithMulSharedBRatioRatio.mul,
      clone_spec law, bind_tc_ok]
    change (do
      let g ← ops.gcd a.numer b.denom
      let h ← ops.gcd a.denom b.numer
      let gc ← ops.clone g
      let an ← ops.div a.numer gc
      let hc ← ops.clone h
      let bn ← ops.div b.numer hc
      let n ← ops.mul an bn
      let ad ← ops.div a.denom h
      let bd ← ops.div b.denom g
      let d ← ops.mul ad bd
      construct n d) = _
    simp [hg, hh, law.clone, han, hbn, hn, had, hbd, hd, hc]
  · rw [vc, vn, vd]
    change _ = ((law.integer a.numer : ℚ) / law.integer a.denom) *
      ((law.integer b.numer : ℚ) / law.integer b.denom)
    rw [← van, ← vad, ← vbn, ← vbd]
    push_cast
    field_simp


theorem add_spec (law : IntegerLaws) (a b : Value)
    (ha : law.WellFormed a) (hb : law.WellFormed b) :
    ∃ c, Binary.add.compute a b = ok c ∧ law.WellFormed c ∧
      law.value c = law.value a + law.value b := by
  simp only [Binary.compute, SharedARatio.Insts.CoreOpsArithAddSharedBRatioRatio.add,
    clone_spec law, bind_tc_ok]
  change ∃ c, (do
    let same ← ops.eq a.denom b.denom
    if same then
      let n ← ops.add a.numer b.numer
      construct n b.denom
    else
      let l ← ops.lcm a.denom b.denom
      let lc ← ops.clone l
      let x ← ops.div lc a.denom
      let n1 ← ops.mul a.numer x
      let y ← ops.div lc b.denom
      let n2 ← ops.mul b.numer y
      let n ← ops.add n1 n2
      construct n l) = ok c ∧ _
  rw [law.equal]
  by_cases same : law.integer a.denom = law.integer b.denom
  · obtain ⟨n, hn, vn⟩ := law.add a.numer b.numer
    obtain ⟨c, hc, cp, vc⟩ := construct_spec law n b.denom hb
    refine ⟨c, by simp [same, hn, hc], ne_of_gt cp, ?_⟩
    rw [vc, vn]
    simp [IntegerLaws.value, same, add_div]
  · obtain ⟨l, hl, vl⟩ := law.lcm a.denom b.denom
    have ln : law.integer l ≠ 0 := by
      rw [vl]; exact_mod_cast Int.lcm_ne_zero ha hb
    obtain ⟨x, hx, vx⟩ := law.div l a.denom ha (vl ▸ Int.dvd_lcm_left _ _)
    obtain ⟨y, hy, vy⟩ := law.div l b.denom hb (vl ▸ Int.dvd_lcm_right _ _)
    obtain ⟨n1, hn1, vn1⟩ := law.mul a.numer x
    obtain ⟨n2, hn2, vn2⟩ := law.mul b.numer y
    obtain ⟨n, hn, vn⟩ := law.add n1 n2
    obtain ⟨c, hc, cp, vc⟩ := construct_spec law n l ln
    refine ⟨c, by simp [same, hl, law.clone, hx, hy, hn1, hn2, hn, hc], ne_of_gt cp, ?_⟩
    have xq : (law.integer x : ℚ) = (law.integer l : ℚ) / law.integer a.denom := by
      apply (eq_div_iff (by exact_mod_cast ha)).mpr
      exact_mod_cast vx
    have yq : (law.integer y : ℚ) = (law.integer l : ℚ) / law.integer b.denom := by
      apply (eq_div_iff (by exact_mod_cast hb)).mpr
      exact_mod_cast vy
    rw [vc, vn, vn1, vn2]
    push_cast
    rw [xq, yq]
    dsimp [IntegerLaws.value]
    field_simp


theorem sub_spec (law : IntegerLaws) (a b : Value)
    (ha : law.WellFormed a) (hb : law.WellFormed b) :
    ∃ c, Binary.sub.compute a b = ok c ∧ law.WellFormed c ∧
      law.value c = law.value a - law.value b := by
  simp only [Binary.compute, SharedARatio.Insts.CoreOpsArithSubSharedBRatioRatio.sub,
    clone_spec law, bind_tc_ok]
  change ∃ c, (do
    let same ← ops.eq a.denom b.denom
    if same then
      let n ← ops.sub a.numer b.numer
      construct n b.denom
    else
      let l ← ops.lcm a.denom b.denom
      let lc ← ops.clone l
      let x ← ops.div lc a.denom
      let n1 ← ops.mul a.numer x
      let y ← ops.div lc b.denom
      let n2 ← ops.mul b.numer y
      let n ← ops.sub n1 n2
      construct n l) = ok c ∧ _
  rw [law.equal]
  by_cases same : law.integer a.denom = law.integer b.denom
  · obtain ⟨n, hn, vn⟩ := law.sub a.numer b.numer
    obtain ⟨c, hc, cp, vc⟩ := construct_spec law n b.denom hb
    refine ⟨c, by simp [same, hn, hc], ne_of_gt cp, ?_⟩
    rw [vc, vn]
    simp [IntegerLaws.value, same, sub_div]
  · obtain ⟨l, hl, vl⟩ := law.lcm a.denom b.denom
    have ln : law.integer l ≠ 0 := by
      rw [vl]; exact_mod_cast Int.lcm_ne_zero ha hb
    obtain ⟨x, hx, vx⟩ := law.div l a.denom ha (vl ▸ Int.dvd_lcm_left _ _)
    obtain ⟨y, hy, vy⟩ := law.div l b.denom hb (vl ▸ Int.dvd_lcm_right _ _)
    obtain ⟨n1, hn1, vn1⟩ := law.mul a.numer x
    obtain ⟨n2, hn2, vn2⟩ := law.mul b.numer y
    obtain ⟨n, hn, vn⟩ := law.sub n1 n2
    obtain ⟨c, hc, cp, vc⟩ := construct_spec law n l ln
    refine ⟨c, by simp [same, hl, law.clone, hx, hy, hn1, hn2, hn, hc], ne_of_gt cp, ?_⟩
    have xq : (law.integer x : ℚ) = (law.integer l : ℚ) / law.integer a.denom := by
      apply (eq_div_iff (by exact_mod_cast ha)).mpr
      exact_mod_cast vx
    have yq : (law.integer y : ℚ) = (law.integer l : ℚ) / law.integer b.denom := by
      apply (eq_div_iff (by exact_mod_cast hb)).mpr
      exact_mod_cast vy
    rw [vc, vn, vn1, vn2]
    push_cast
    rw [xq, yq]
    dsimp [IntegerLaws.value]
    field_simp


/-- Native division is total here only when the right operand has nonzero value. -/
theorem divide_spec (law : IntegerLaws) (a b : Value)
    (ha : law.WellFormed a) (hb : law.WellFormed b) (nonzero : law.value b ≠ 0) :
    ∃ c, divide a b = ok c ∧ law.WellFormed c ∧ law.value c = law.value a / law.value b := by
  have bn : law.integer b.numer ≠ 0 := by
    intro h
    exact nonzero (by simp [IntegerLaws.value, h])
  obtain ⟨g, an, bnum, hg, han, hbn, gp, van, vbn⟩ :=
    common_divisor law a.numer b.numer (.inr bn)
  obtain ⟨h, ad, bd, hh, had, hbd, hp, vad, vbd⟩ :=
    common_divisor law a.denom b.denom (.inl ha)
  obtain ⟨n, hn, vn⟩ := law.mul an bd
  obtain ⟨d, hd, vd⟩ := law.mul ad bnum
  have adn := quotient_nonzero law _ _ _ ha vad
  have bnn := quotient_nonzero law _ _ _ bn vbn
  have bdn := quotient_nonzero law _ _ _ hb vbd
  have dn : law.integer d ≠ 0 := by rw [vd]; exact mul_ne_zero adn bnn
  obtain ⟨c, hc, cp, vc⟩ := construct_spec law n d dn
  refine ⟨c, ?_, ne_of_gt cp, ?_⟩
  · simp only [divide, SharedARatio.Insts.CoreOpsArithDivSharedBRatioRatio.div,
      clone_spec law, bind_tc_ok]
    change (do
      let g ← ops.gcd a.numer b.numer
      let h ← ops.gcd a.denom b.denom
      let gc ← ops.clone g
      let an ← ops.div a.numer gc
      let hc ← ops.clone h
      let bd ← ops.div b.denom hc
      let n ← ops.mul an bd
      let ad ← ops.div a.denom h
      let bn ← ops.div b.numer g
      let d ← ops.mul ad bn
      construct n d) = _
    simp [hg, hh, law.clone, han, hbd, hn, had, hbn, hd, hc]
  · rw [vc, vn, vd]
    change _ = ((law.integer a.numer : ℚ) / law.integer a.denom) /
      ((law.integer b.numer : ℚ) / law.integer b.denom)
    rw [← van, ← vad, ← vbn, ← vbd]
    push_cast
    field_simp


theorem normalize_zero_denominator (law : IntegerLaws) (a : Value)
    (invalid : law.integer a.denom = 0) : normalize a = fail .assertionFailure := by
  simp [normalize_eq, law.is_zero, invalid, massert]

def Binary.denotation : Binary → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

theorem binary_compute_spec (law : IntegerLaws) (operation : Binary) (a b : Value)
    (ha : law.WellFormed a) (hb : law.WellFormed b) :
    ∃ c, operation.compute a b = ok c ∧ law.WellFormed c ∧
      law.value c = operation.denotation (law.value a) (law.value b) := by
  cases operation with
  | add => exact add_spec law a b ha hb
  | sub => exact sub_spec law a b ha hb
  | mul => exact mul_spec law a b ha hb

theorem binary_value_spec (law : IntegerLaws) (operation : Binary) (budget : barrier.Budget)
    (a b : Value) (ha : law.WellFormed a) (hb : law.WellFormed b)
    (available : 0 < budget.operations.val)
    (reported : ∀ c, operation.compute a b = ok c → Reportable c) :
    ∃ result next, operation.call budget a b = ok (result, next, (fun b => b)) ∧
      next.operations.val + 1 = budget.operations.val ∧ next.boxes = budget.boxes ∧
      Admitted (fun c => law.WellFormed c ∧
        law.value c = operation.denotation (law.value a) (law.value b)) result := by
  obtain ⟨c, hc, wf, meaning⟩ := binary_compute_spec law operation a b ha hb
  exact binary_attempt _ operation budget a b available ⟨c, hc, ⟨wf, meaning⟩, reported c hc⟩

theorem power_value_spec (law : IntegerLaws) (budget : barrier.Budget) (a : Value)
    (exponent : Std.Usize) (ha : law.WellFormed a)
    (reported : ∀ left c, law.WellFormed left → (law.value left = 1 ∨ Widths left) →
      Binary.mul.compute left a = ok c → Reportable c) :
    barrier.arithmetic.Arithmetic.pow budget a exponent ⦃ result =>
      PowerPost (fun c => law.WellFormed c ∧ law.value c = law.value a ^ exponent.val)
        budget exponent.val result ⦄ := by
  obtain ⟨one, initialized, denominator, value⟩ := integer_spec law 1#i64
  have initial : law.WellFormed one ∧ law.value one = law.value a ^ 0 := by
    constructor
    · change law.integer one.denom ≠ 0
      rw [denominator]; decide
    · simpa using value
  obtain ⟨⟨result, state, back⟩, ran, post⟩ := spec_imp_exists
    (power_loop_invariant (fun i c => law.WellFormed c ∧ law.value c = law.value a ^ i)
      budget a one exponent initial (fun i left _ valid prior => by
        obtain ⟨c, hc, wf, vc⟩ := mul_spec law left a valid.1 ha
        have bounded : law.value left = 1 ∨ Widths left := by
          rcases prior with first | widths
          · exact .inl (by simpa [first] using valid.2)
          · exact .inr widths
        exact ⟨c, hc, ⟨wf, by rw [vc, valid.2, pow_succ]⟩, reported left c valid.1 bounded hc⟩))
  simp only [barrier.arithmetic.Arithmetic.pow, initialized, ran, bind_tc_ok]
  exact post

end Navier.SourceProofs.Barrier.Rational

/-- info: 'Navier.SourceProofs.Barrier.Rational.integer_less_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.integer_less_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.normalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.normalize_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.construct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.construct_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.integer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.integer_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.mul_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.add_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.sub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.sub_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.divide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.divide_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.normalize_zero_denominator' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.normalize_zero_denominator

/-- info: 'Navier.SourceProofs.Barrier.Rational.binary_compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.binary_compute_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.binary_value_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.binary_value_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.power_value_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.power_value_spec
