import Navier.Stokes3ViscosityProducerCapture.LimbBasics

/-! Positional order and the emitted register predicates. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

theorem prefix_bound (words : List U64) (n : Nat) : value words n < radix ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
      have digit := (words[n]!).hBounds
      change (words[n]!).val < radix at digit
      rw [value_succ, pow_succ]
      have positive : 0 < radix ^ n := pow_pos (by decide) _
      nlinarith

theorem prefix_mono (words : List U64) {m n : Nat} (h : m ≤ n) :
    value words m ≤ value words n := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ n ih =>
      by_cases same : m = n + 1
      · rw [same]
      · have smaller : m ≤ n := by omega
        rw [value_succ]
        exact (ih smaller).trans (Nat.le_add_right _ _)

theorem prefix_zero_iff (words : List U64) (n : Nat) :
    value words n = 0 ↔ ∀ i : Nat, i < n → words[i]! = 0#u64 := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
      rw [value_succ, Nat.add_eq_zero_iff, ih]
      have nonzero : radix ^ n ≠ 0 := ne_of_gt (pow_pos (by decide) _)
      have digitZero : (words[n]!).val = 0 ↔ words[n]! = 0#u64 := by
        constructor <;> intro h <;> scalar_tac
      simp only [Nat.mul_eq_zero, nonzero, or_false, digitZero]
      constructor
      · rintro ⟨earlier, last⟩ i inside
        by_cases same : i = n
        · simpa [same] using last
        · exact earlier i (by omega)
      · intro all
        exact ⟨fun i inside => all i (by omega), all n (by omega)⟩

theorem prefix_suffix {N : Usize} (words : Array U64 N) (start finish : Nat)
    (ordered : start ≤ finish) (bounded : finish ≤ N.val) (suffix : ZeroSuffix words start) :
    value words.val finish = value words.val start := by
  induction finish with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero ordered; rfl
  | succ finish ih =>
      by_cases same : start = finish + 1
      · rw [same]
      · have smaller : start ≤ finish := by omega
        let j : Fin N.val := ⟨finish, by omega⟩
        have zero := suffix j smaller
        have split := value_array_succ words j
        change value words.val (finish + 1) = value words.val finish +
          (limb words j).val * radix ^ finish at split
        rw [zero] at split
        change value words.val (finish + 1) = value words.val finish + 0 * radix ^ finish at split
        simp only [zero_mul, add_zero] at split
        exact split.trans (ih smaller (by omega))

theorem wordsValue_zero_iff (words : Words) : wordsValue words = 0 ↔ ZeroSuffix words 0 := by
  rw [wordsValue, prefix_zero_iff]
  constructor
  · intro zero i _
    have same : limb words i = words.val[i.val]! := by
      simp only [limb, getElem!_pos words.val i.val (by rw [words.length_eq]; exact i.isLt)]
    exact same.trans (zero i.val i.isLt)
  · intro zero i inside
    have inside' : i < words.val.length := by simpa only [words.length_eq] using inside
    have same : words.val[i]! = limb words ⟨i, inside⟩ := by
      simp only [limb, getElem!_pos words.val i inside']
    exact same.trans (zero ⟨i, inside⟩ (Nat.zero_le _))

theorem length_zero_iff {words : Words} {n : Usize} (meaning : LengthMeaning words n) :
    n = 0#usize ↔ wordsValue words = 0 := by
  obtain ⟨bounded, suffix, last⟩ := meaning
  constructor
  · intro zero
    rw [wordsValue_zero_iff]
    subst n
    exact suffix
  · intro zero
    have all := (wordsValue_zero_iff words).mp zero
    apply UScalar.eq_of_val_eq
    change n.val = 0
    by_contra different
    have positive : 0 < n.val := by omega
    let j : Fin 160 := ⟨n.val - 1, by omega⟩
    exact last j (by dsimp [j]; omega) (all j (Nat.zero_le _))

theorem is_zero_spec (words : Words) :
    is_zero words ⦃ result => result = decide (wordsValue words = 0) ⦄ := by
  obtain ⟨n, call, meaning⟩ := spec_imp_exists (length_spec words)
  unfold is_zero
  simp only [call, bind_tc_ok, spec_ok]
  simp only [length_zero_iff meaning]

theorem is_zero_successful (words : Words) (out : Bool) (called : is_zero words = ok out) :
    out = decide (wordsValue words = 0) := by
  have meaning := is_zero_spec words
  simpa only [called, spec_ok] using meaning

theorem wordsValue_one_iff (words : Words) :
    wordsValue words = 1 ↔ limb words (0 : Fin 160) = 1#u64 ∧ ZeroSuffix words 1 := by
  constructor
  · intro one
    have suffix : ZeroSuffix words 1 := by
      intro j after
      have split := value_array_succ words j
      have total := prefix_mono words.val (show j.val + 1 ≤ 160 from j.isLt)
      have power : 2 ≤ radix ^ j.val := by
        have increasing := Nat.pow_le_pow_right (by decide : 0 < radix) after
        change radix ^ 1 ≤ radix ^ j.val at increasing
        norm_num only [pow_one] at increasing
        exact (by decide : 2 ≤ radix).trans increasing
      have digitZero : (limb words j).val = 0 := by
        change value words.val 160 = 1 at one
        nlinarith
      exact UScalar.eq_of_val_eq digitZero
    have total := prefix_suffix words 1 160 (by decide) le_rfl suffix
    have first := value_array_succ words (0 : Fin 160)
    change value words.val 1 = value words.val 0 + (limb words (0 : Fin 160)).val * radix ^ 0 at first
    have digitOne : (limb words (0 : Fin 160)).val = 1 := by
      change value words.val 160 = 1 at one
      simp only [value_zero, pow_zero, mul_one, zero_add] at first
      omega
    exact ⟨UScalar.eq_of_val_eq digitOne, suffix⟩
  · rintro ⟨first, suffix⟩
    have total := prefix_suffix words 1 160 (by decide) le_rfl suffix
    have split := value_array_succ words (0 : Fin 160)
    change value words.val 1 = value words.val 0 + (limb words (0 : Fin 160)).val * radix ^ 0 at split
    change value words.val 160 = 1
    rw [total, split, first]
    rfl

theorem length_le_one_iff {words : Words} {n : Usize} (meaning : LengthMeaning words n) :
    n.val ≤ 1 ↔ ZeroSuffix words 1 := by
  obtain ⟨bounded, suffix, last⟩ := meaning
  constructor
  · intro small j after; exact suffix j (small.trans after)
  · intro all
    by_contra! large
    let j : Fin 160 := ⟨n.val - 1, by omega⟩
    exact last j (by dsimp [j]; omega) (all j (by dsimp [j]; omega))

theorem is_one_spec (words : Words) :
    is_one words ⦃ result => result = decide (wordsValue words = 1) ⦄ := by
  obtain ⟨n, call, meaning⟩ := spec_imp_exists (length_spec words)
  have firstRead : Array.index_usize words 0#usize = ok (limb words (0 : Fin 160)) :=
    limb_read words 0#usize (by decide)
  unfold is_one
  rw [firstRead, bind_tc_ok]
  by_cases first : limb words (0 : Fin 160) = 1#u64
  · simp only [if_pos first, call, bind_tc_ok, spec_ok]
    have equivalent : n = 1#usize ↔ wordsValue words = 1 := by
      constructor
      · intro one
        apply (wordsValue_one_iff words).mpr
        refine ⟨first, (length_le_one_iff meaning).mp ?_⟩
        rw [one]
        decide
      · intro one
        have leOne := (length_le_one_iff meaning).mpr ((wordsValue_one_iff words).mp one).2
        have nonzero : n ≠ 0#usize := by
          intro zero
          have bad := (length_zero_iff meaning).mp zero
          omega
        apply UScalar.eq_of_val_eq
        change n.val = 1
        have positive : n.val ≠ 0 := by intro h; exact nonzero (UScalar.eq_of_val_eq h)
        omega
    simp only [equivalent]
  · simp only [if_neg first, spec_ok]
    have notOne : wordsValue words ≠ 1 := fun one => first ((wordsValue_one_iff words).mp one).1
    simp only [notOne, decide_false]

private theorem compare_add_same (a b c : Nat) :
    compare (a + c) (b + c) = compare a b := by
  cases h : compare a b with
  | lt => apply compare_lt_iff_lt.mpr; have := compare_lt_iff_lt.mp h; omega
  | eq => apply compare_eq_iff_eq.mpr; have := compare_eq_iff_eq.mp h; omega
  | gt => apply compare_gt_iff_gt.mpr; have := compare_gt_iff_gt.mp h; omega

theorem prefix_compare_digits (a b : Words) (j : Fin 160) :
    compare (value a.val (j.val + 1)) (value b.val (j.val + 1)) =
      match compare (limb a j).val (limb b j).val with
      | .eq => compare (value a.val j.val) (value b.val j.val)
      | order => order := by
  rw [value_array_succ a j, value_array_succ b j]
  have aSmall := prefix_bound a.val j.val
  have bSmall := prefix_bound b.val j.val
  have power : 0 < radix ^ j.val := pow_pos (by decide) _
  cases h : compare (limb a j).val (limb b j).val with
  | lt =>
      simp only
      apply compare_lt_iff_lt.mpr
      have gap := compare_lt_iff_lt.mp h
      nlinarith
  | eq =>
      simp only
      have same := compare_eq_iff_eq.mp h
      rw [same, compare_add_same]
  | gt =>
      simp only
      apply compare_gt_iff_gt.mpr
      have gap := compare_gt_iff_gt.mp h
      nlinarith

/-- The downward comparison retains the complete positional order. -/
theorem compare_spec (a b : Words) :
    NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.compare a b
      ⦃ out => out = compare (wordsValue a) (wordsValue b) ⦄ := by
  obtain ⟨na, aCall, aMeaning⟩ := spec_imp_exists (length_spec a)
  obtain ⟨nb, bCall, bMeaning⟩ := spec_imp_exists (length_spec b)
  let top := core.cmp.impls.OrdUsize.max na nb
  have maxCall : NavierStokes3ViscosityProducerCapture.core.cmp.Ord.max.default
      core.cmp.OrdUsize na nb = ok top :=
    NavierStokes3ViscosityProducerCapture.max_usize_eq na nb
  have topValue : top.val = max na.val nb.val := core.cmp.impls.OrdUsize.max_val na nb
  have topBound : top.val ≤ 160 := by
    rw [topValue]; exact max_le aMeaning.1 bMeaning.1
  have aTop : wordsValue a = value a.val top.val :=
    prefix_suffix a top.val 160 topBound le_rfl
      (fun j hj => aMeaning.2.1 j (by rw [topValue] at hj; omega))
  have bTop : wordsValue b = value b.val top.val :=
    prefix_suffix b top.val 160 topBound le_rfl
      (fun j hj => bMeaning.2.1 j (by rw [topValue] at hj; omega))
  unfold NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.compare
  rw [aCall, bind_tc_ok, bCall, bind_tc_ok, maxCall, bind_tc_ok]
  unfold compare_loop
  apply loop.spec_decr_nat
    (measure := fun index : Usize => index.val)
    (inv := fun index => index.val ≤ 160 ∧
      compare (value a.val index.val) (value b.val index.val) =
        compare (wordsValue a) (wordsValue b))
    (post := fun out => out = compare (wordsValue a) (wordsValue b))
    (body := fun index => compare_loop.body a b index)
    (x := top)
  · intro index invariant
    obtain ⟨bounded, same⟩ := invariant
    unfold compare_loop.body
    by_cases empty : index = 0#usize
    · subst index
      simp only [bne_self_eq_false, Bool.false_eq_true, reduceIte, spec_ok]
      exact same
    · obtain ⟨previous, decreased, previousValue⟩ :=
        spec_imp_exists (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
      have inside : previous.val < (160#usize).val := by scalar_tac
      have predecessor : previous.val + 1 = index.val := by scalar_tac
      let j : Fin (160#usize).val := ⟨previous.val, inside⟩
      have aRead : Array.index_usize a previous = ok (limb a j) := limb_read a previous inside
      have bRead : Array.index_usize b previous = ok (limb b j) := limb_read b previous inside
      simp only [bne_iff_ne, if_pos empty, decreased, bind_tc_ok, aRead, bRead,
        core.cmp.impls.OrdU64.cmp, lift]
      have step := prefix_compare_digits a b j
      change compare (value a.val (previous.val + 1)) (value b.val (previous.val + 1)) = _ at step
      rw [predecessor] at step
      cases order : compare (limb a j).val (limb b j).val with
      | lt => simp only [spec_ok]; simpa only [order] using step.symm.trans same
      | eq =>
          simp only [spec_ok]
          exact ⟨⟨inside.le, (by simpa only [order] using step.symm.trans same)⟩, by omega⟩
      | gt => simp only [spec_ok]; simpa only [order] using step.symm.trans same
  · exact ⟨topBound, by rw [← aTop, ← bTop]⟩

theorem compare_successful (a b : Words) (out : Ordering)
    (called : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.compare a b = ok out) :
    out = compare (wordsValue a) (wordsValue b) := by
  have meaning := compare_spec a b
  simpa only [called, spec_ok] using meaning

end Navier.Stokes3ViscosityProducerCapture
