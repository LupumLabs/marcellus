import Max.Field.Quantum

/-! Exact face updates and the reverse sweeps used to validate a restart. -/

namespace Max.Field.Quantum.Lattice

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.FastTwoSum

set_option autoImplicit false

/-- Restart excludes negative zero. Equal physical fluxes then have equal bits. -/
def Canonical (w : U64) := valueUnits w = 0 → isNegative w = false

private theorem canonical_eq {a b : U64} (ha : Canonical a) (hb : Canonical b)
    (eq : valueUnits a = valueUnits b) : a = b := by
  have same := (abs_eq_iff_code_eq a b).mp (congrArg abs eq)
  have sign : isNegative a = isNegative b := by
    rcases lt_trichotomy (valueUnits a) 0 with neg | zero | pos
    · exact ((valueUnits_neg_iff a).mp neg).2.trans
        ((valueUnits_neg_iff b).mp (eq ▸ neg)).2.symm
    · exact (ha zero).trans (hb (eq ▸ zero)).symm
    · exact ((valueUnits_pos_iff a).mp pos).2.trans
        ((valueUnits_pos_iff b).mp (eq ▸ pos)).2.symm
  have side (w : U64) : isNegative w = false ↔ 2 * w.val < 2^64 :=
    BitVec.msb_eq_false_iff_two_mul_lt
  have left := side a
  rw [sign] at left
  have halves := left.symm.trans (side b)
  rw [magnitudeCode_eq, magnitudeCode_eq] at same
  have ma : a.val < 2^64 := a.hmax
  have mb : b.val < 2^64 := b.hmax
  apply UScalar.eq_of_val_eq
  omega

private theorem sign_on_cancellation {a b : U64} (ha : Canonical a)
    (eq : valueUnits a + valueUnits b = 0) : (isNegative a && isNegative b) = false := by
  by_cases zero : valueUnits a = 0
  · simp [ha zero]
  rcases lt_or_gt_of_ne zero with neg | pos
  · have hi : 0 < valueUnits b := by omega
    simp [((valueUnits_pos_iff b).mp hi).2]
  · simp [((valueUnits_pos_iff a).mp pos).2]

variable {q : Lattice}

theorem Whole.add {a b : U64} {i j : ℤ} (ha : q.Whole a i) (hb : q.Whole b j)
    (ca : Canonical a) (small : |i + j| < 2^53) :
    ∃ w, roundedAdd a b = some w ∧ q.Whole w (i+j) ∧ Canonical w := by
  have sum : valueUnits a + valueUnits b = (i+j) * q.unit := by
    rw [ha.value, hb.value, add_mul]
  obtain ⟨w, h, hw⟩ := q.exact_multiple small (isNegative a && isNegative b)
  refine ⟨w, by rw [roundedAdd, sum]; exact h, hw, ?_⟩
  intro zero
  have cancel := sum.trans (hw.value.symm.trans zero)
  rw [← sum, sign_on_cancellation ca cancel, cancel] at h
  have z : roundUnits 0 false = some 0#u64 := by rfl
  rw [← Option.some.inj (z.symm.trans h)]
  rfl

theorem Whole.sub {a b : U64} {i j : ℤ} (ha : q.Whole a i) (hb : q.Whole b j)
    (small : |i - j| < 2^53) :
    ∃ w, roundedSub a b = some w ∧ q.Whole w (i-j) := by
  have diff : valueUnits a + valueUnits (opposite b) = (i-j) * q.unit := by
    rw [valueUnits_opposite, ha.value, hb.value, sub_mul, sub_eq_add_neg]
  obtain ⟨w, h, hw⟩ := q.exact_multiple small (isNegative a && isNegative (opposite b))
  exact ⟨w, by rw [roundedSub, roundedAdd, diff]; exact h, hw⟩

/-- A rounded result strictly between two representable endpoints cannot
have come from outside that interval. -/
private theorem inner {a b w : U64} {bound : ℤ} (small : |bound| < 2^53)
    (add : roundedAdd a b = some w) (ok : |valueUnits w| < bound * q.unit) :
    |valueUnits a + valueUnits b| < bound * q.unit := by
  have near := roundUnits_nearest add
  obtain ⟨l, _, hl⟩ := q.exact_multiple (k := -bound) (by simpa using small) false
  obtain ⟨r, _, hr⟩ := q.exact_multiple small false
  have lo := near.nearest l hl.finite
  have hi := near.nearest r hr.finite
  rw [hl.value, neg_mul] at lo
  rw [hr.value] at hi
  rw [abs_lt] at ok ⊢
  constructor
  · by_contra! bad
    rw [abs_of_nonpos (by omega : valueUnits a + valueUnits b - -(bound * q.unit) ≤ 0), abs_le] at lo
    omega
  · by_contra! bad
    rw [abs_of_nonneg (by omega : 0 ≤ valueUnits a + valueUnits b - bound * q.unit), abs_le] at hi
    omega

/-- Certify an observed result from its range, without presuming that
the addition in the reverse sweep was exact. -/
private theorem undo {a b d e : U64} {i j : ℤ} (ha : q.Whole a i) (ca : Canonical a)
    (small : |i| < 2^53) (hd : q.Whole d j) (he : q.Whole e (-j))
    (back : roundedAdd a d = some b) (range : |valueUnits b| < (2^53 - 1) * q.unit) :
    q.Whole b (i+j) ∧ Canonical b ∧ |i+j| < 2^53 ∧ roundedAdd b e = some a := by
  have exact := inner (by decide : |(2^53 - 1 : ℤ)| < 2^53) back range
  rw [ha.value, hd.value, ← add_mul, abs_mul, abs_of_pos q.positive] at exact
  have fits : |i+j| < 2^53 := lt_trans (lt_of_mul_lt_mul_right exact q.positive.le) (by decide)
  obtain ⟨w, hw, whole, canonical⟩ := ha.add hd ca fits
  have same := Option.some.inj (hw.symm.trans back)
  subst w
  obtain ⟨out, step, ho, co⟩ := whole.add he canonical (by simpa using small)
  have eq : out = a := canonical_eq co ca (by rw [ho.value, ha.value]; simp)
  exact ⟨whole, canonical, fits, eq ▸ step⟩

/-- The signed impulses of two evaluations with opposite time spans.
The zero signs need not agree. -/
structure Opposed (q : Lattice) (forward back : U64) (k : ℤ) : Prop where
  first : q.Whole forward k
  second : q.Whole back (-k)

theorem edge {x y shift : U64} (hs : q.Whole shift center)
    (hx : |valueUnits x| ≤ cap * q.unit) (hy : valueUnits y = -valueUnits x) :
    ∃ a b k, quantize x shift = ok a ∧ quantize y shift = ok b ∧
      q.Opposed a b k ∧ |k| ≤ cap := by
  obtain ⟨a, b, k, ra, rb, ha, hb, bound⟩ := q.reversal hs hx hy
  exact ⟨a, b, k, ra, rb, ⟨ha, hb⟩, bound⟩

theorem Opposed.difference {a b c d : U64} {i j : ℤ}
    (x : q.Opposed a b i) (y : q.Opposed c d j) (small : |i-j| < 2^53) :
    ∃ p r, roundedSub a c = some p ∧ roundedSub b d = some r ∧ q.Opposed p r (i-j) := by
  have neg : -i - -j = -(i-j) := by abel
  obtain ⟨p, hp, vp⟩ := x.first.sub y.first small
  obtain ⟨r, hr, vr⟩ := x.second.sub y.second (by simpa only [neg, abs_neg] using small)
  rw [neg] at vr
  exact ⟨p, r, hp, hr, vp, vr⟩

/-- The cases of Sweep::pass. An absent component has no subtraction. -/
def circulation : Option U64 → Option U64 → Option U64
  | some a, some b => roundedSub a b
  | some a, none => some a
  | none, some b => some (opposite b)
  | none, none => some 0#u64

/-- Each nonempty difference uses two rounded edges. -/
inductive Span (q : Lattice) : Option U64 → Option U64 → ℤ → Prop where
  | absent : Span q none none 0
  | present {a b : U64} {k : ℤ} (h : q.Opposed a b k) (small : |k| ≤ 2 * cap) :
      Span q (some a) (some b) k

theorem span {a b c d : U64} {i j : ℤ}
    (upper : q.Opposed a b i) (lower : q.Opposed c d j)
    (hi : |i| ≤ cap) (hj : |j| ≤ cap) :
    ∃ p r, roundedSub a c = some p ∧ roundedSub b d = some r ∧
      q.Span (some p) (some r) (i-j) := by
  have bound : |i-j| ≤ 2 * cap := (abs_sub ..).trans (by omega)
  obtain ⟨p, r, hp, hr, pair⟩ := upper.difference lower (by unfold cap at bound; omega)
  exact ⟨p, r, hp, hr, .present pair bound⟩

private theorem Whole.negate {w : U64} {i : ℤ} (h : q.Whole w i) :
    q.Whole (opposite w) (-i) :=
  ⟨(finite_opposite w).mpr h.finite, by rw [valueUnits_opposite, h.value, neg_mul]⟩

theorem curl {a b c d : Option U64} {i j : ℤ}
    (first : q.Span a b i) (second : q.Span c d j) :
    ∃ p r, circulation a c = some p ∧ circulation b d = some r ∧
      q.Opposed p r (i-j) ∧ |i-j| ≤ 4 * cap := by
  cases first with
  | absent =>
    cases second with
    | absent =>
      have zero : q.Whole 0#u64 0 := ⟨by unfold FiniteWord; decide, by rw [zero_mul]; rfl⟩
      exact ⟨_, _, rfl, rfl, ⟨by simpa using zero, by simpa using zero⟩, by decide⟩
    | present y hy =>
      rw [zero_sub]
      exact ⟨_, _, rfl, rfl, ⟨y.first.negate, y.second.negate⟩,
        by rw [abs_neg]; unfold cap at *; omega⟩
  | present x hx =>
    cases second with
    | absent =>
      rw [sub_zero]
      exact ⟨_, _, rfl, rfl, x, by unfold cap at *; omega⟩
    | present y hy =>
      have bound : |i-j| ≤ 4 * cap := (abs_sub ..).trans (by omega)
      obtain ⟨p, r, hp, hr, pair⟩ := x.difference y (by unfold cap at bound; omega)
      exact ⟨p, r, hp, hr, pair, bound⟩

/-- Four rounded edges and one old face fit even when all signs reinforce. -/
theorem forward {a p r : U64} {i j : ℤ} (ha : q.Whole a i) (ca : Canonical a)
    (small : |i| < 2^49) (delta : q.Opposed p r j) (bound : |j| ≤ 4 * cap) :
    ∃ b, roundedAdd a p = some b ∧ q.Whole b (i+j) ∧ Canonical b ∧
      roundedAdd b r = some a := by
  have size : |i+j| < 2^53 := (abs_add_le ..).trans_lt (by unfold cap at *; omega)
  obtain ⟨b, step, hb, cb⟩ := ha.add delta.first ca size
  obtain ⟨w, reverse, hw, cw⟩ := hb.add delta.second cb
    (by rw [add_neg_cancel_right]; omega)
  have eq : w = a := canonical_eq cw ca (by rw [hw.value, ha.value]; simp)
  exact ⟨b, step, hb, cb, eq ▸ reverse⟩


/-- The resulting count is the integer update in Flux.advance. Applying
the opposite circulation recovers the original bits, including at zero. -/
theorem face {w : U64} {a b c d : Option U64} {old i j : ℤ}
    (hw : q.Whole w old) (zero : Canonical w) (size : |old| < 2^49)
    (first : q.Span a b i) (second : q.Span c d j) :
    ∃ p r out, circulation a c = some p ∧ circulation b d = some r ∧
      roundedAdd w p = some out ∧ q.Whole out (old + (i-j)) ∧
      Canonical out ∧ roundedAdd out r = some w := by
  obtain ⟨p, r, hp, hr, pair, bound⟩ := curl first second
  obtain ⟨out, step, valid, canonical, undo⟩ := forward hw zero size pair bound
  exact ⟨p, r, out, hp, hr, step, valid, canonical, undo⟩


private theorem measured {w : U64} (check : |valueUnits w| < 2^51 * q.unit) :
    |valueUnits w| < (2^53 - 1) * q.unit := by
  have := q.positive
  omega

/-- After any nonzero step the reader checks a single reversed sweep. -/
theorem restart {saved prior back forward : U64} {i j : ℤ}
    (valid : q.Whole saved i) (zero : Canonical saved) (size : |i| < 2^53)
    (minus : q.Whole back j) (plus : q.Whole forward (-j))
    (reverse : roundedAdd saved back = some prior)
    (check : |valueUnits prior| < 2^51 * q.unit) :
    roundedAdd prior forward = some saved :=
  (undo valid zero size minus plus reverse (measured check)).2.2.2

/-- At step zero, the range check is on the centered face. Bound the
intermediate face from that observation and the half-step impulse. -/
theorem restart_zero {saved prior initial back forward half unhalf : U64} {i j k : ℤ}
    (valid : q.Whole saved i) (zero : Canonical saved) (size : |i| < 2^53)
    (minus : q.Whole back j) (plus : q.Whole forward (-j))
    (h : q.Whole half k) (r : q.Whole unhalf (-k)) (short : |k| ≤ 2^52)
    (reverse : roundedAdd saved back = some prior)
    (centered : roundedAdd prior half = some initial)
    (check : |valueUnits initial| < 2^51 * q.unit) :
    roundedAdd initial unhalf = some prior ∧ roundedAdd prior forward = some saved := by
  have inside := inner (by decide : |(2^51 : ℤ)| < 2^53) centered check
  have pos := q.positive
  have halfBound : |valueUnits half| ≤ 2^52 * q.unit := by
    rw [h.value, abs_mul, abs_of_pos pos]
    exact mul_le_mul_of_nonneg_right short pos.le
  have priorBound : |valueUnits prior| < (2^53 - 1) * q.unit := by
    rw [abs_lt] at inside ⊢
    rw [abs_le] at halfBound
    omega
  obtain ⟨hp, cp, sp, final⟩ := undo valid zero size minus plus reverse priorBound
  exact ⟨restart hp cp sp h r centered check, final⟩

end Max.Field.Quantum.Lattice

/-- info: 'Max.Field.Quantum.Lattice.edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Quantum.Lattice.edge

/-- info: 'Max.Field.Quantum.Lattice.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Quantum.Lattice.span

/-- info: 'Max.Field.Quantum.Lattice.curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Quantum.Lattice.curl

/-- info: 'Max.Field.Quantum.Lattice.face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Quantum.Lattice.face

/-- info: 'Max.Field.Quantum.Lattice.restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Quantum.Lattice.restart

/-- info: 'Max.Field.Quantum.Lattice.restart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Quantum.Lattice.restart_zero
