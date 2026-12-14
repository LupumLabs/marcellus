import Navier.Stokes3NarrowDotFixedPilot.Euclid
import Navier.Stokes3NarrowDotFixedPilot.NarrowParts
import Navier.Stokes3NarrowDotFixedPilot.NarrowTerm

/-! The emitted narrow dot uses all three denominators and folds the prefix
selected by the shorter of the weight slice and the three rational entries. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.Stokes3NarrowDotFixedPilot.NarrowDot

open NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate
open NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate.arithmetic

set_option autoImplicit false
set_option warningAsError true

abbrev Parts := Bool × U128 × U128

private abbrev branch {α : Type} := @_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch α
private abbrev fromResidual {α : Type} := _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual α

private theorem branch_some {α : Type} (value : α) : branch (some value) = ok (.Continue value) := rfl
private theorem branch_none (α : Type) : branch (none : Option α) = ok (.Break none) := rfl
private theorem residual_none (α : Type) : fromResidual (α := α) none = ok none := rfl

private theorem bind_same {α β : Type} (action : Result α) (left right : α → Result β)
    (same : ∀ value, left value = right value) : Bind.bind action left = Bind.bind action right :=
  congrArg (Bind.bind action) (funext same)

/-- Continue with a Rust `Option` payload, propagating the modeled result. -/
private def continueSome {α : Type} (action : Result (Option α))
    (next : α → Result (Option I128)) : Result (Option I128) := do
  let payload ← action
  match payload with
  | none => ok none
  | some word => next word

private theorem continue_some {α : Type} {action : Result (Option α)} (next : α → Result (Option I128))
    {value : α} (called : action = ok (some value)) : continueSome action next = next value := by
  simp only [continueSome, called, bind_tc_ok]

private theorem continue_none {α : Type} {action : Result (Option α)} (next : α → Result (Option I128))
    (called : action = ok none) : continueSome action next = ok none := by
  simp only [continueSome, called, bind_tc_ok]

private def zipStep (w : Slice I128) (i : Usize) (sum : I128) (parts : Parts) (common : U128)
    (next : I128 → Result (Option I128)) : Result (Option I128) :=
  if i.val < w.length then do
    let weight ← Slice.index_usize w i
    continueSome (reference.add_narrow_term sum weight parts common) next
  else ok (some sum)

private def weightedPrefix (w : Slice I128) (a b c : Parts) (common : U128) : Result (Option I128) :=
  zipStep w 0#usize 0#i128 a common fun first =>
    zipStep w 1#usize first b common fun second =>
      zipStep w 2#usize second c common fun third => ok (some third)

private theorem len_one (w : Slice I128) : 1#usize ≤ w.len ↔ 0 < w.length := by
  rw [UScalar.le_equiv, Slice.len_val]
  rfl

private theorem len_two (w : Slice I128) : 2#usize ≤ w.len ↔ 1 < w.length := by
  rw [UScalar.le_equiv, Slice.len_val]
  rfl

private theorem len_three (w : Slice I128) : 3#usize ≤ w.len ↔ 2 < w.length := by
  rw [UScalar.le_equiv, Slice.len_val]
  rfl

private theorem root_prefix (w : Slice I128) (z : Array CertificateRational 3#usize)
    (x y z3 : CertificateRational) (a b c : Parts) (u v common : U128)
    (readX : Array.index_usize z 0#usize = ok x) (readY : Array.index_usize z 1#usize = ok y)
    (readZ : Array.index_usize z 2#usize = ok z3)
    (partsX : x.narrow_parts = ok (some a)) (partsY : y.narrow_parts = ok (some b))
    (partsZ : z3.narrow_parts = ok (some c))
    (lcmX : reference.extend_lcm 1#u128 a.2.2 = ok (some u))
    (lcmY : reference.extend_lcm u b.2.2 = ok (some v))
    (lcmZ : reference.extend_lcm v c.2.2 = ok (some common)) :
    reference.narrow_dot w z = weightedPrefix w a b c common := by
  unfold reference.narrow_dot
  simp only [readX, readY, readZ, partsX, partsY, partsZ, bind_tc_ok, branch_some]
  obtain ⟨an, av, ad⟩ := a
  obtain ⟨bn, bv, bd⟩ := b
  obtain ⟨cn, cv, cd⟩ := c
  simp only [Aeneas.Std.uncurry_apply_pair, lcmX, lcmY, lcmZ, bind_tc_ok, branch_some]
  unfold weightedPrefix zipStep
  have zeroIndex : (0#usize).val = 0 := rfl
  have oneIndex : (1#usize).val = 1 := rfl
  have twoIndex : (2#usize).val = 2 := rfl
  simp only [len_one, len_two, len_three, zeroIndex, oneIndex, twoIndex]
  by_cases use1 : 0 < w.length
  · simp only [if_pos use1, continueSome]
    apply bind_same
    intro firstWeight
    apply bind_same
    intro firstValue
    cases firstValue with
    | none => simp only [branch_none, bind_tc_ok, residual_none]
    | some first =>
        simp only [branch_some, bind_tc_ok]
        by_cases use2 : 1 < w.length
        · simp only [if_pos use2]
          apply bind_same
          intro secondWeight
          apply bind_same
          intro secondValue
          cases secondValue with
          | none => simp only [branch_none, bind_tc_ok, residual_none]
          | some second =>
              simp only [branch_some, bind_tc_ok]
              by_cases use3 : 2 < w.length
              · simp only [if_pos use3]
                apply bind_same
                intro thirdWeight
                apply bind_same
                intro thirdValue
                cases thirdValue with
                | none => simp only [branch_none, bind_tc_ok, residual_none]
                | some _ => simp only [branch_some, bind_tc_ok]
              · simp only [if_neg use3]
        · have use3 : ¬ 2 < w.length := by omega
          simp only [if_neg use2, if_neg use3]
  · have use2 : ¬ 1 < w.length := by omega
    have use3 : ¬ 2 < w.length := by omega
    simp only [if_neg use1, if_neg use2, if_neg use3]

private theorem parts_refused (w : Slice I128) (z : Array CertificateRational 3#usize)
    (x y z3 : CertificateRational)
    (readX : Array.index_usize z 0#usize = ok x) (readY : Array.index_usize z 1#usize = ok y)
    (readZ : Array.index_usize z 2#usize = ok z3)
    (refused : x.narrow_parts = ok none ∨
      (∃ a, x.narrow_parts = ok (some a) ∧ y.narrow_parts = ok none) ∨
      (∃ a b, x.narrow_parts = ok (some a) ∧ y.narrow_parts = ok (some b) ∧ z3.narrow_parts = ok none)) :
    reference.narrow_dot w z = ok none := by
  rcases refused with xNone | ⟨a, xSome, yNone⟩ | ⟨a, b, xSome, ySome, zNone⟩
  · simp only [reference.narrow_dot, readX, readY, readZ, bind_tc_ok, xNone, branch_none, residual_none]
  · simp only [reference.narrow_dot, readX, readY, readZ, bind_tc_ok, xSome, yNone,
      branch_some, branch_none, residual_none]
  · simp only [reference.narrow_dot, readX, readY, readZ, bind_tc_ok, xSome, ySome, zNone,
      branch_some, branch_none, residual_none]

private theorem lcm_refused (w : Slice I128) (z : Array CertificateRational 3#usize)
    (x y z3 : CertificateRational) (a b c : Parts) (u : U128)
    (readX : Array.index_usize z 0#usize = ok x) (readY : Array.index_usize z 1#usize = ok y)
    (readZ : Array.index_usize z 2#usize = ok z3)
    (partsX : x.narrow_parts = ok (some a)) (partsY : y.narrow_parts = ok (some b))
    (partsZ : z3.narrow_parts = ok (some c))
    (lcmX : reference.extend_lcm 1#u128 a.2.2 = ok (some u))
    (refused : reference.extend_lcm u b.2.2 = ok none ∨
      ∃ v, reference.extend_lcm u b.2.2 = ok (some v) ∧ reference.extend_lcm v c.2.2 = ok none) :
    reference.narrow_dot w z = ok none := by
  obtain ⟨an, av, ad⟩ := a
  obtain ⟨bn, bv, bd⟩ := b
  obtain ⟨cn, cv, cd⟩ := c
  rcases refused with yNone | ⟨v, ySome, zNone⟩
  · simp only [reference.narrow_dot, readX, readY, readZ, partsX, partsY, partsZ,
      bind_tc_ok, branch_some, Aeneas.Std.uncurry_apply_pair, lcmX, yNone, branch_none, residual_none]
  · simp only [reference.narrow_dot, readX, readY, readZ, partsX, partsY, partsZ,
      bind_tc_ok, branch_some, Aeneas.Std.uncurry_apply_pair, lcmX, ySome, zNone, branch_none, residual_none]

/-- Register values used by the mathematical dot product. -/
def rationalTerm (common : Nat) (pair : I128 × CertificateRational) : Int :=
  let (weight, rational) := pair
  NarrowTerm.signed rational.negative (weight.val * Int.ofNat (NarrowParts.denote rational.numerator.limbs) *
    Int.ofNat (common / NarrowParts.denote rational.denominator.limbs))

/-- The exact scalar bounds for the terms visited by Rust's zip. The prefix
starts at zero and is advanced in left-to-right evaluation order. -/
def PrefixFits (common : Nat) : Int → List (I128 × CertificateRational) → Prop
  | _, [] => True
  | sum, pair :: rest =>
    let (weight, rational) := pair
    let numerator := Int.ofNat (NarrowParts.denote rational.numerator.limbs)
    let scale := Int.ofNat (common / NarrowParts.denote rational.denominator.limbs)
    let weighted := weight.val * numerator
    let scaled := weighted * scale
    let adjusted := NarrowTerm.signed rational.negative scaled
    NarrowTerm.Fits numerator ∧ NarrowTerm.Fits scale ∧ NarrowTerm.Fits weighted ∧
      NarrowTerm.Fits scaled ∧ NarrowTerm.Fits adjusted ∧ NarrowTerm.Fits (sum + adjusted) ∧
      PrefixFits common (sum + adjusted) rest

private def Represents (parts : Parts) (rational : CertificateRational) : Prop :=
  parts.1 = rational.negative ∧ parts.2.1.val = NarrowParts.denote rational.numerator.limbs ∧
    parts.2.2.val = NarrowParts.denote rational.denominator.limbs ∧ 0 < parts.2.2.val

private def TermFits (common : Nat) (sum : Int) (pair : I128 × CertificateRational) : Prop :=
  let (weight, rational) := pair
  let numerator := Int.ofNat (NarrowParts.denote rational.numerator.limbs)
  let scale := Int.ofNat (common / NarrowParts.denote rational.denominator.limbs)
  let weighted := weight.val * numerator
  let scaled := weighted * scale
  let adjusted := NarrowTerm.signed rational.negative scaled
  NarrowTerm.Fits numerator ∧ NarrowTerm.Fits scale ∧ NarrowTerm.Fits weighted ∧
    NarrowTerm.Fits scaled ∧ NarrowTerm.Fits adjusted ∧ NarrowTerm.Fits (sum + adjusted)

private theorem prefix_cons (common : Nat) (sum : Int) (pair : I128 × CertificateRational)
    (tail : List (I128 × CertificateRational)) :
    PrefixFits common sum (pair :: tail) ↔
      TermFits common sum pair ∧ PrefixFits common (sum + rationalTerm common pair) tail := by
  obtain ⟨weight, rational⟩ := pair
  simp only [PrefixFits, TermFits, rationalTerm]
  tauto

private theorem zipStep_spec (w : Slice I128) (i : Usize) (sum : I128)
    (parts : Parts) (rational : CertificateRational) (common : U128) (tail : List (I128 × CertificateRational))
    (present : i.val < w.length) (represented : Represents parts rational)
    (next : I128 → Result (Option I128)) (expected : Int → Prop)
    (remaining : ∀ updated : I128, updated.val = sum.val + rationalTerm common.val (w.val[i.val], rational) →
      next updated ⦃ result =>
        match result with
        | none => ¬ PrefixFits common.val updated.val tail
        | some value => PrefixFits common.val updated.val tail ∧ expected value.val ⦄) :
    zipStep w i sum parts common next ⦃ result =>
      match result with
      | none => ¬ PrefixFits common.val sum.val ((w.val[i.val], rational) :: tail)
      | some value => PrefixFits common.val sum.val ((w.val[i.val], rational) :: tail) ∧ expected value.val ⦄ := by
  obtain ⟨negative, n, d⟩ := parts
  obtain ⟨sign, numerator, denominator, positive⟩ := represented
  change negative = rational.negative at sign
  subst negative
  let weight := w.val[i.val]
  have read : Slice.index_usize w i = ok weight := by
    obtain ⟨returned, called, value⟩ := spec_imp_exists (Slice.index_usize_spec w i present)
    exact called.trans (congrArg ok value)
  have stageFits : NarrowTerm.AllFit sum weight rational.negative n d common ↔
      TermFits common.val sum.val (weight, rational) := by
    simp only [NarrowTerm.AllFit, NarrowTerm.numeratorValue, NarrowTerm.scaleValue,
      NarrowTerm.weighted, NarrowTerm.scaled, TermFits, numerator, denominator]
  obtain ⟨result, called, meaning⟩ :=
    NarrowTerm.add_narrow_term_positive_spec sum weight rational.negative n d common positive
  cases result with
  | none =>
      simp only [zipStep, if_pos present, read, bind_tc_ok, continue_none next called, spec_ok]
      exact fun fits => meaning (stageFits.mpr ((prefix_cons _ _ _ _).mp fits).1)
  | some updated =>
      have updatedValue : updated.val = sum.val + rationalTerm common.val (weight, rational) := by
        simpa only [rationalTerm, NarrowTerm.numeratorValue, NarrowTerm.scaleValue, NarrowTerm.weighted,
          NarrowTerm.scaled, numerator, denominator] using meaning.2
      simp only [zipStep, if_pos present, read, bind_tc_ok, continue_some next called]
      refine spec_mono (remaining updated updatedValue) ?_
      intro outcome outcomeMeaning
      cases outcome with
      | none =>
          intro fit
          apply outcomeMeaning
          rw [updatedValue]
          exact ((prefix_cons _ _ _ _).mp fit).2
      | some value =>
          refine ⟨(prefix_cons _ _ _ _).mpr ⟨stageFits.mp meaning.1, ?_⟩, outcomeMeaning.2⟩
          rw [← updatedValue]
          exact outcomeMeaning.1

private def foldTerms (common : Nat) (sum : Int) (pairs : List (I128 × CertificateRational)) : Int :=
  pairs.foldl (fun total pair => total + rationalTerm common pair) sum

private theorem foldTerms_eq (common : Nat) (sum : Int) (pairs : List (I128 × CertificateRational)) :
    foldTerms common sum pairs = sum + (pairs.map (rationalTerm common)).sum := by
  induction pairs generalizing sum with
  | nil => simp [foldTerms]
  | cons pair tail ih =>
      change foldTerms common (sum + rationalTerm common pair) tail =
        sum + (rationalTerm common pair + (tail.map (rationalTerm common)).sum)
      rw [ih, Int.add_assoc]

private theorem zip_empty {xs : List I128} {i : Nat} (past : ¬ i < xs.length)
    (rs : List CertificateRational) : (xs.drop i).zip rs = [] := by
  rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt past), List.zip_nil_left]

private theorem zip_next (xs : List I128) (i : Nat) (present : i < xs.length)
    (r : CertificateRational) (rs : List CertificateRational) :
    (xs.drop i).zip (r :: rs) = (xs[i], r) :: (xs.drop (i + 1)).zip rs := by
  rw [List.drop_eq_getElem_cons present, List.zip_cons_cons]

private theorem weightedPrefix_spec (w : Slice I128) (a b c : Parts) (common : U128)
    (x y z : CertificateRational) (aValue : Represents a x) (bValue : Represents b y) (cValue : Represents c z) :
    weightedPrefix w a b c common ⦃ result =>
      match result with
      | none => ¬ PrefixFits common.val 0 (w.val.zip [x, y, z])
      | some value => PrefixFits common.val 0 (w.val.zip [x, y, z]) ∧
          value.val = foldTerms common.val 0 (w.val.zip [x, y, z]) ⦄ := by
  unfold weightedPrefix
  have zeroIndex : (0#usize).val = 0 := rfl
  have oneIndex : (1#usize).val = 1 := rfl
  have twoIndex : (2#usize).val = 2 := rfl
  by_cases use1 : 0 < w.length
  · have zip1 : w.val.zip [x, y, z] = (w.val[0], x) :: (w.val.drop 1).zip [y, z] := zip_next w.val 0 use1 x [y, z]
    rw [zip1]
    refine zipStep_spec w 0#usize 0#i128 a x common ((w.val.drop 1).zip [y, z]) use1 aValue _
      (fun value => value = foldTerms common.val 0 ((w.val[0], x) :: (w.val.drop 1).zip [y, z])) ?_
    intro first val1
    change first.val = 0 + rationalTerm common.val (w.val[0], x) at val1
    change _ ⦃ (result : Option I128) =>
      match result with
      | none => ¬ PrefixFits common.val first.val ((w.val.drop 1).zip [y, z])
      | some value => PrefixFits common.val first.val ((w.val.drop 1).zip [y, z]) ∧
          value.val = foldTerms common.val (0 + rationalTerm common.val (w.val[0], x))
            ((w.val.drop 1).zip [y, z]) ⦄
    rw [← val1]
    by_cases use2 : 1 < w.length
    · have zip2 := zip_next w.val 1 use2 y [z]
      rw [zip2]
      refine zipStep_spec w 1#usize first b y common ((w.val.drop 2).zip [z]) use2 bValue _
        (fun value => value = foldTerms common.val first.val ((w.val[1], y) :: (w.val.drop 2).zip [z])) ?_
      intro second val2
      change second.val = first.val + rationalTerm common.val (w.val[1], y) at val2
      change _ ⦃ (result : Option I128) =>
        match result with
        | none => ¬ PrefixFits common.val second.val ((w.val.drop 2).zip [z])
        | some value => PrefixFits common.val second.val ((w.val.drop 2).zip [z]) ∧
            value.val = foldTerms common.val (first.val + rationalTerm common.val (w.val[1], y))
              ((w.val.drop 2).zip [z]) ⦄
      rw [← val2]
      by_cases use3 : 2 < w.length
      · have zip3 := zip_next w.val 2 use3 z []
        rw [zip3, List.zip_nil_right]
        refine zipStep_spec w 2#usize second c z common [] use3 cValue _
          (fun value => value = foldTerms common.val second.val [(w.val[2], z)]) ?_
        intro third val3
        exact ⟨trivial, val3⟩
      · simp only [zip_empty use3 [z], zipStep, twoIndex, if_neg use3, spec_ok, PrefixFits, foldTerms,
          List.foldl_nil, and_self]
    · simp only [zip_empty use2 [y, z], zipStep, oneIndex, if_neg use2, spec_ok, PrefixFits, foldTerms,
        List.foldl_nil, and_self]
  · have empty := zip_empty use1 [x, y, z]
    rw [List.drop_zero] at empty
    simp only [empty, zipStep, zeroIndex, if_neg use1, spec_ok, PrefixFits, foldTerms, List.foldl_nil]
    exact ⟨trivial, rfl⟩

abbrev Rationals := Array CertificateRational 3#usize

def coordinate (z : Rationals) (i : Fin 3) : CertificateRational :=
  z.val[i.val]'(by
    have length := z.length_eq
    change z.val.length = 3 at length
    rw [length]
    exact i.isLt)

private theorem read_coordinate (z : Rationals) (i : Usize) (j : Fin 3) (same : i.val = j.val) :
    Array.index_usize z i = ok (coordinate z j) := by
  have within : i.val < z.length := by
    change i.val < z.val.length
    rw [z.length_eq, same]
    exact j.isLt
  obtain ⟨result, called, value⟩ := spec_imp_exists (Array.index_usize_spec z i within)
  refine called.trans (congrArg ok ?_)
  unfold coordinate
  rw [value]
  congr

private theorem coordinates (z : Rationals) : z.val = [coordinate z 0, coordinate z 1, coordinate z 2] := by
  have length := z.length_eq
  change z.val.length = 3 at length
  apply List.ext_getElem
  · exact length
  · intro i zi _
    have bounded : i < 3 := by rwa [length] at zi
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · omega

abbrev storedDenominator (r : CertificateRational) : Nat := NarrowParts.denote r.denominator.limbs

/-- The same LCM is used even when the weight slice has fewer than three entries. -/
def commonDenominator (z : Rationals) : Nat :=
  Nat.lcm (Nat.lcm (storedDenominator (coordinate z 0)) (storedDenominator (coordinate z 1)))
    (storedDenominator (coordinate z 2))

private theorem parts_spec (r : CertificateRational) (positive : 0 < storedDenominator r) :
    r.narrow_parts ⦃ result =>
      match result with
      | none => ¬ NarrowParts.Fits r
      | some parts => NarrowParts.Fits r ∧ Represents parts r ⦄ := by
  refine spec_mono (NarrowParts.narrow_parts_spec r) ?_
  rintro (_ | ⟨negative, n, d⟩) meaning
  · exact meaning
  · exact ⟨meaning.1, meaning.2.1, meaning.2.2.1, meaning.2.2.2, meaning.2.2.2 ▸ positive⟩

private theorem first_lcm (a : U128) (positive : 0 < a.val) :
    reference.extend_lcm 1#u128 a = ok (some a) := by
  obtain ⟨result, called, meaning⟩ := spec_imp_exists (Euclid.extend_lcm_spec 1#u128 a positive)
  have one : (1#u128).val = 1 := rfl
  cases result with
  | none =>
      rw [one, Nat.lcm_one_left] at meaning
      exact (Nat.not_lt_of_ge (by scalar_tac : a.val ≤ U128.max) meaning).elim
  | some u =>
      have same : u = a := by
        apply UScalar.eq_of_val_eq
        rw [one, Nat.lcm_one_left] at meaning
        exact meaning
      rw [same] at called
      exact called

private theorem pair_lcm_le_common (a b c : Nat) (positive : 0 < a) (positive' : 0 < b)
    (positive'' : 0 < c) : Nat.lcm a b ≤ Nat.lcm (Nat.lcm a b) c :=
  Nat.le_of_dvd (Nat.lcm_pos (Nat.lcm_pos positive positive') positive'')
    (Nat.dvd_lcm_left _ _)

/-- The complete set of narrow checks, including all coordinates before the zip. -/
def DotFits (w : Slice I128) (z : Rationals) : Prop :=
  (∀ i, NarrowParts.Fits (coordinate z i)) ∧ commonDenominator z ≤ U128.max ∧
    PrefixFits (commonDenominator z) 0 (w.val.zip z.val)

/-- Exact numerator over the common denominator, using only visited pairs. -/
def numerator (w : Slice I128) (z : Rationals) : Int :=
  ((w.val.zip z.val).map (rationalTerm (commonDenominator z))).sum

/-- Positive stored denominators make the emitted narrow dot total. Its
optional result distinguishes any failed check from the exact numerator. -/
theorem narrow_dot_spec (w : Slice I128) (z : Rationals)
    (positive : ∀ i, 0 < storedDenominator (coordinate z i)) :
    reference.narrow_dot w z ⦃ result =>
      match result with
      | none => ¬ DotFits w z
      | some value => DotFits w z ∧ value.val = numerator w z ⦄ := by
  let x := coordinate z 0
  let y := coordinate z 1
  let z3 := coordinate z 2
  have readX := read_coordinate z 0#usize 0 rfl
  have readY := read_coordinate z 1#usize 1 rfl
  have readZ := read_coordinate z 2#usize 2 rfl
  obtain ⟨outX, xCall, xMeaning⟩ := spec_imp_exists (parts_spec x (positive 0))
  cases outX with
  | none =>
      rw [parts_refused w z x y z3 readX readY readZ (.inl xCall), spec_ok]
      exact fun fits => xMeaning (fits.1 0)
  | some a =>
      obtain ⟨outY, yCall, yMeaning⟩ := spec_imp_exists (parts_spec y (positive 1))
      cases outY with
      | none =>
          rw [parts_refused w z x y z3 readX readY readZ (.inr (.inl ⟨a, xCall, yCall⟩)), spec_ok]
          exact fun fits => yMeaning (fits.1 1)
      | some b =>
          obtain ⟨outZ, zCall, zMeaning⟩ := spec_imp_exists (parts_spec z3 (positive 2))
          cases outZ with
          | none =>
              rw [parts_refused w z x y z3 readX readY readZ
                (.inr (.inr ⟨a, b, xCall, yCall, zCall⟩)), spec_ok]
              exact fun fits => zMeaning (fits.1 2)
          | some c =>
              have partsFit : ∀ i, NarrowParts.Fits (coordinate z i) := by
                intro i
                fin_cases i
                · exact xMeaning.1
                · exact yMeaning.1
                · exact zMeaning.1
              have aPos := xMeaning.2.2.2.2
              have bPos := yMeaning.2.2.2.2
              have cPos := zMeaning.2.2.2.2
              have lcmX := first_lcm a.2.2 aPos
              have commonEq : Nat.lcm (Nat.lcm a.2.2.val b.2.2.val) c.2.2.val = commonDenominator z := by
                rw [xMeaning.2.2.2.1, yMeaning.2.2.2.1, zMeaning.2.2.2.1]
                rfl
              obtain ⟨outPair, pairCall, pairMeaning⟩ :=
                spec_imp_exists (Euclid.extend_lcm_spec a.2.2 b.2.2 bPos)
              cases outPair with
              | none =>
                  rw [lcm_refused w z x y z3 a b c a.2.2 readX readY readZ xCall yCall zCall lcmX
                    (.inl pairCall), spec_ok]
                  exact fun fits => Nat.not_lt_of_ge
                    ((pair_lcm_le_common _ _ _ aPos bPos cPos).trans (commonEq ▸ fits.2.1)) pairMeaning
              | some pair =>
                  obtain ⟨outCommon, commonCall, commonMeaning⟩ :=
                    spec_imp_exists (Euclid.extend_lcm_spec pair c.2.2 cPos)
                  have finalEq : Nat.lcm pair.val c.2.2.val = commonDenominator z := by
                    rw [pairMeaning, commonEq]
                  cases outCommon with
                  | none =>
                      rw [lcm_refused w z x y z3 a b c a.2.2 readX readY readZ xCall yCall zCall lcmX
                        (.inr ⟨pair, pairCall, commonCall⟩), spec_ok]
                      exact fun fits => Nat.not_lt_of_ge (finalEq ▸ fits.2.1) commonMeaning
                  | some common =>
                      have commonValue : common.val = commonDenominator z := commonMeaning.trans finalEq
                      have commonFits : commonDenominator z ≤ U128.max := by
                        rw [← commonValue]
                        scalar_tac
                      rw [root_prefix w z x y z3 a b c a.2.2 pair common readX readY readZ
                        xCall yCall zCall lcmX pairCall commonCall]
                      refine spec_mono (weightedPrefix_spec w a b c common x y z3 xMeaning.2 yMeaning.2 zMeaning.2) ?_
                      intro result meaning
                      have coordinateList : [x, y, z3] = z.val := (coordinates z).symm
                      cases result with
                      | none =>
                          rw [commonValue, coordinateList] at meaning
                          exact fun fits => meaning fits.2.2
                      | some value =>
                          rw [commonValue, coordinateList, foldTerms_eq, zero_add] at meaning
                          exact ⟨⟨partsFit, commonFits, meaning.1⟩, meaning.2⟩

theorem narrow_dot_none_iff (w : Slice I128) (z : Rationals)
    (positive : ∀ i, 0 < storedDenominator (coordinate z i)) :
    reference.narrow_dot w z = ok none ↔ ¬ DotFits w z := by
  obtain ⟨result, called, meaning⟩ := spec_imp_exists (narrow_dot_spec w z positive)
  rw [called]
  cases result with
  | none => simp [meaning]
  | some _ => simp [meaning.1]

theorem narrow_dot_some_exact (w : Slice I128) (z : Rationals) (value : I128)
    (positive : ∀ i, 0 < storedDenominator (coordinate z i))
    (called : reference.narrow_dot w z = ok (some value)) :
    DotFits w z ∧ value.val = numerator w z := by
  have meaning := narrow_dot_spec w z positive
  rw [called, spec_ok] at meaning
  exact meaning

theorem narrow_dot_success (w : Slice I128) (z : Rationals)
    (partsFit : ∀ i, NarrowParts.Fits (coordinate z i))
    (positive : ∀ i, 0 < storedDenominator (coordinate z i))
    (lcmFit : commonDenominator z ≤ U128.max)
    (prefixFits : PrefixFits (commonDenominator z) 0 (w.val.zip z.val)) :
    ∃ result, reference.narrow_dot w z = ok (some result) ∧
      result.val = ((w.val.zip z.val).map (rationalTerm (commonDenominator z))).sum := by
  obtain ⟨result, called, meaning⟩ := spec_imp_exists (narrow_dot_spec w z positive)
  cases result with
  | none => exact (meaning ⟨partsFit, lcmFit, prefixFits⟩).elim
  | some value => exact ⟨value, called, meaning.2⟩

end Navier.Stokes3NarrowDotFixedPilot.NarrowDot

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowDot.narrow_dot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowDot.narrow_dot_spec

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowDot.narrow_dot_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowDot.narrow_dot_none_iff

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowDot.narrow_dot_some_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowDot.narrow_dot_some_exact

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowDot.narrow_dot_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowDot.narrow_dot_success
