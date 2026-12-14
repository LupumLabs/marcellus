import Max.Arithmetic.CheckedRefinementWords
import Max.Whitney.WhitneyChainKernelEval
import Max.Whitney.WhitneyChainKernelSoundness

/-! Evaluation order and verdict stability of the extracted chain kernels.

Hypothesis ledger.
* R3 proved (refusal depends on evaluation order). The same three products summed in two
  orders by the extracted `checked_dot` refuse in one order and return a word in the other
  (`dot_order_refusal`). The carried energy accumulator over the Gram blocks `[1]` and
  `2 [[1, -1], [-1, 1]]` refuses in one block order and not the other
  (`energy_order_refusal`).
* R3 positive proved. Two orders that both return words return the same value: for permuted
  equal-length operands of `checked_dot` at offset `0`, stride `1` (`dot_orders_agree`) and for
  permuted lists of square blocks of the carried energy (`energy_orders_agree`).
* R4 refuted for words outside lowest terms. `balanced_column` accepts and rejects the same
  exact equation depending on the representation of the action (`balance_flip`).
* R4' proved. On lowest-terms words every returned verdict of `same` and `balanced_column` is
  the truth value of its exact equation (`same_decides`, `balanced_decides`); on valid words
  every returned verdict of `strict_point` and `at_most` is the truth value of its exact
  inequality (`strict_point_decides`, `at_most_decides`). A refusal carries no claim, and
  `balanced_column`, `strict_point` and `at_most` can refuse.
* Lowest terms proved for the loop kernels. `checked_dot` on in-bounds valid entries and
  `energy_from` from a lowest-terms subtotal on square valid tables return lowest-terms words
  (`checked_dot_normal`, `energy_from_normal`). With `from_word_spec`, `add_normal`,
  `sub_normal`, `mul_normal` and the table assumption `Registered.normal` this gives R4' for
  the extracted adjoint verdict (`CheckedRefinementVerdict.adjointVerdict_decides`).
* Totality proved on valid words. `compare`, `at_most`, `strict_point`, `balanced_column`
  return `ok` (`compare_total`, `at_most_total`, `strict_point_total`, `balanced_total`);
  `checked_dot` on in-bounds valid entries and `energy_from` from a valid subtotal on square
  valid tables return `ok` (`checked_dot_total`, `energy_from_total`), by `loop_total`.
* Reachability. `balance_flip` is kernel-level and not reachable in the model: under
  `Registered` and `Decoded` every word the model reads or computes is in lowest terms.
  `dot_order_refusal` uses wire-encodable operands (as pairing operands: moments `-2^63` over
  denominator `1` and covector words); `energy_order_refusal` uses wire-encodable field words
  over unit-height Gram tables. Both are kernel-level and their public reachability is open:
  no registration producing these tables or moments is exhibited. -/

namespace Max.CheckedRefinementOrder

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxEllipsoidCurlSource.patch_curl.chain.kernel
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic
open CheckedRefinement CheckedRefinementWords
open WhitneyChainKernelSoundness (entry dotValue energyValue checked_dot_sound energy_from_sound)
open WhitneyChainKernelEval (dotRun energyRun balanceRun)

set_option autoImplicit false

/-- The word abstracts the exact rational. -/
def Abs (w : Rational) (q : ℚ) : Prop := Valid w ∧ value w = q

/-! ### R4: deciding verdicts -/

/-- Two lowest-terms words for one rational are the same word. -/
theorem eq_of_normal {x y : Rational} (hx : Normal x) (hy : Normal y) (h : value x = value y) :
    x = y := by
  obtain ⟨k, kp, kn, kd⟩ := representation hx hy.valid h.symm
  have k1 : k = 1 := by
    have g := hy.2
    rw [kn, kd, Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left, hx.2, Nat.mul_one] at g
    omega
  subst k1
  obtain ⟨xn, xd⟩ := x
  obtain ⟨yn, yd⟩ := y
  simp only [one_mul] at kn kd
  rw [IScalar.eq_of_val_eq kn, IScalar.eq_of_val_eq kd]

theorem same_true {x y : Rational} (h : x = y) : x.same y = ok true := by
  subst h
  simp [Rational.same]

/-- R4'. On lowest-terms words the word comparison decides exact equality. -/
theorem same_decides {x y : Rational} (hx : Normal x) (hy : Normal y) :
    Decides (liftC (x.same y)) (value x = value y) := by
  apply holds_liftC
  intro b run
  constructor
  · intro t
    subst t
    exact EllipsoidCurlVerifiedChecks.same_sound run
  · intro h
    rw [same_true (eq_of_normal hx hy h)] at run
    cases run
    rfl

/-- R4'. On lowest-terms words the stationarity row decides its exact equation. -/
theorem balanced_decides {a w r : Rational} (ha : Normal a) (hw : Normal w) (hr : Normal r) :
    Decides (balanced_column a w r) (value a = value w + value r) := by
  intro b run
  rcases add_spec hw.valid hr.valid with ⟨none, -⟩ | ⟨force, some, -, val, -⟩
  · simp [balanced_column, none] at run
  have nf : Normal force := add_normal hw hr some
  have cmp := same_decides ha nf
  cases hs : a.same force with
  | fail e => simp [balanced_column, some, hs] at run
  | div => simp [balanced_column, some, hs] at run
  | ok c =>
    have : c = b := by simpa [balanced_column, some, hs] using run
    subst this
    rw [← val]
    exact cmp c (by simp [liftC, hs])

/-- R4'. The final exclusion test decides its exact inequality on valid words. -/
theorem strict_point_decides {x t : Rational} (hx : Valid x) (ht : Valid t) :
    Decides (x.strict_point t) (value t < value x ^ 2) := by
  intro b run
  rcases mul_spec hx hx with ⟨none, -⟩ | ⟨sq, some, -, ns, val⟩
  · simp [Rational.strict_point, none] at run
  rw [pow_two, ← val]
  unfold Rational.strict_point at run
  rw [some] at run
  simp only [bind_tc_ok] at run
  unfold strict_less at run
  cases hc : t.compare sq with
  | fail e => simp [hc] at run
  | div => simp [hc] at run
  | ok o =>
    cases o with
    | none => simp [hc] at run
    | some ord =>
      have h := compare_sound ht ns.valid hc
      cases ord with
      | lt =>
        have : b = true := by simpa [hc] using run.symm
        subst this
        exact ⟨fun _ => h, fun _ => rfl⟩
      | eq =>
        have : b = false := by simpa [hc] using run.symm
        subst this
        simp only [ComparisonHolds] at h
        simp [h]
      | gt =>
        have : b = false := by simpa [hc] using run.symm
        subst this
        simp only [ComparisonHolds] at h
        simp [not_lt.mpr h.le]

private def verdict (r : Result (Option Bool)) (b : Bool) : Bool :=
  match r with
  | ok (some c) => c == b
  | _ => false

private theorem verdict_eq {r : Result (Option Bool)} {b : Bool} (h : verdict r b = true) :
    r = ok (some b) := by
  match r, h with
  | ok (some c), h => simp only [verdict, beq_iff_eq] at h; rw [h]

private theorem balance_eval {a w r : Rational} {b : Bool}
    (h : verdict (balanceRun a w r).val b = true) : balanced_column a w r = ok (some b) := by
  rw [← (balanceRun a w r).property]
  exact verdict_eq h

/-- R4 refuted outside lowest terms. The exact equation `1/2 = 1/4 + 1/4` is accepted with
the action word `1/2` and rejected with the action word `2/4`. Kernel-level, and not reachable
in the model: `2/4` is not in lowest terms, which under `Registered` and `Decoded` every model
word is. -/
theorem balance_flip :
    value ⟨2#i128, 4#i128⟩ = value ⟨1#i128, 4#i128⟩ + value ⟨1#i128, 4#i128⟩ ∧
      value ⟨1#i128, 2#i128⟩ = value ⟨2#i128, 4#i128⟩ ∧
      balanced_column ⟨1#i128, 2#i128⟩ ⟨1#i128, 4#i128⟩ ⟨1#i128, 4#i128⟩ = ok (some true) ∧
      balanced_column ⟨2#i128, 4#i128⟩ ⟨1#i128, 4#i128⟩ ⟨1#i128, 4#i128⟩ = ok (some false) :=
  ⟨by decide +kernel, by decide +kernel, balance_eval (by decide +kernel),
    balance_eval (by decide +kernel)⟩

/-! ### Lowest-terms outputs of the loop kernels -/

private theorem fold_holds {S : Type} (body : S → Result (ControlFlow S (Option Rational)))
    (remaining : S → Nat) (inv : S → Prop) (post : Rational → Prop)
    (step : ∀ s f, inv s → body s = ok f →
      match f with
      | .done none => True
      | .done (some out) => post out
      | .cont next => remaining next < remaining s ∧ inv next)
    (s : S) {out : Rational} (valid : inv s) (accepted : loop body s = ok (some out)) :
    post out := by
  rw [loop.eq_1] at accepted
  cases transition : body s with
  | fail | div => simp [transition] at accepted
  | ok f =>
    have reached := step s f valid transition
    cases f with
    | done ans =>
      have same : ans = some out := by simpa [transition] using accepted
      subst ans
      exact reached
    | cont next =>
      obtain ⟨decrease, good⟩ := reached
      exact fold_holds body remaining inv post step next good (by simpa [transition] using accepted)
termination_by remaining s

private abbrev SumStep := ControlFlow (Rational × Usize) (Option Rational)

private def addProduct (total x y : Rational) (j : Usize) : Result SumStep := do
  let product ← x.mul y
  match product with
  | none => ok (.done none)
  | some term =>
    let sum ← total.add term
    match sum with
    | none => ok (.done none)
    | some next => ok (.cont (next, j))

/-- A product step keeps the running word in lowest terms. -/
private theorem addProduct_normal {total x y : Rational} {j : Usize} {f : SumStep}
    (ht : Normal total) (hx : Valid x) (hy : Valid y) (run : addProduct total x y j = ok f) :
    f = .done none ∨ ∃ next, f = .cont (next, j) ∧ Normal next := by
  rcases mul_spec hx hy with ⟨hm, -⟩ | ⟨term, hm, -, nt, -⟩
  · left; simpa [addProduct, hm] using run.symm
  rcases add_spec ht.valid nt.valid with ⟨ha, -⟩ | ⟨next, ha, -, -, -⟩
  · left; simpa [addProduct, hm, ha] using run.symm
  · right
    exact ⟨next, by simpa [addProduct, hm, ha] using run.symm, add_normal ht nt ha⟩

private theorem read_word {α : Type} (xs : Slice α) (i : Usize) (fallback : α)
    (h : i.val < xs.length) : xs.index_usize i = ok (xs.val[i.val]?.getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private theorem advance_index (i : Usize) {limit : Nat} (within : i.val < limit)
    (fits : limit ≤ Usize.max) : ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply WP.spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

private theorem getD_valid {xs : List Rational} (h : ∀ w ∈ xs, Valid w) (i : ℕ) :
    Valid (xs[i]?.getD Rational.ZERO) := by
  cases hi : xs[i]? with
  | none => exact zero_normal.valid
  | some w => exact h w (List.mem_of_getElem? hi)

/-- Every word returned by the extracted `checked_dot` on in-bounds valid entries is in lowest
terms. -/
theorem checked_dot_normal (left : Slice Rational) (offset stride : Usize) (right : Slice Rational)
    (addresses : ∀ i < right.length, offset.val + i * stride.val < left.length)
    (vl : ∀ w ∈ left.val, Valid w) (vr : ∀ w ∈ right.val, Valid w) {out : Rational}
    (ran : checked_dot left offset stride right = ok (some out)) : Normal out := by
  let body := fun (s : Rational × Usize) => checked_dot_loop.body left offset stride right s.1 s.2
  refine fold_holds body (fun s => right.length - s.2.val) (fun s => Normal s.1 ∧ s.2.val ≤ right.length)
    Normal ?_ (Rational.ZERO, 0#usize) ⟨zero_normal, by simp⟩ ran
  rintro ⟨total, i⟩ f ⟨nt, bounded⟩ executed
  change i.val ≤ right.length at bounded
  by_cases inside : i.val < right.length
  · have bound := addresses i.val inside
    have fits : left.length ≤ Usize.max := left.length_ineq
    obtain ⟨shift, mulRun, shiftVal⟩ :=
      WP.spec_imp_exists (Usize.mul_spec (x := i) (y := stride) (by omega))
    obtain ⟨pos, addRun, posVal⟩ :=
      WP.spec_imp_exists (Usize.add_spec (x := offset) (y := shift) (by omega))
    obtain ⟨j, incRun, inc⟩ := advance_index i inside right.length_ineq
    have readX : left.index_usize pos = ok (left.val[pos.val]?.getD Rational.ZERO) :=
      read_word left pos Rational.ZERO (by omega)
    have readY : right.index_usize i = ok (right.val[i.val]?.getD Rational.ZERO) :=
      read_word right i Rational.ZERO inside
    have pair : addProduct total (left.val[pos.val]?.getD Rational.ZERO)
        (right.val[i.val]?.getD Rational.ZERO) j = ok f := by
      simp only [body, checked_dot_loop.body, UScalar.lt_equiv, Slice.len_val, inside,
        if_true, mulRun, addRun, readX, readY, incRun, bind_tc_ok] at executed
      unfold addProduct
      exact executed
    rcases addProduct_normal nt (getD_valid vl _) (getD_valid vr _) pair with h | ⟨next, h, nn⟩
    · subst h; trivial
    · subst h
      exact ⟨by simp only; omega, nn, by simp only; omega⟩
  · have endAt : i.val = right.length := by omega
    have : f = .done (some total) := by
      simp [body, checked_dot_loop.body, UScalar.lt_equiv, endAt] at executed
      exact executed.symm
    subst this
    exact nt

/-- Every word returned by the extracted `energy_from` from a lowest-terms subtotal on a square
valid Gram and valid field is in lowest terms. -/
theorem energy_from_normal (initial : Rational) (gram field : Slice Rational)
    (ni : Normal initial) (shape : gram.length = field.length * field.length)
    (vg : ∀ w ∈ gram.val, Valid w) (vf : ∀ w ∈ field.val, Valid w) {out : Rational}
    (ran : energy_from initial gram field = ok (some out)) : Normal out := by
  let body := fun (s : Rational × Usize) => energy_from_loop.body gram field field.len s.1 s.2
  refine fold_holds body (fun s => field.length - s.2.val)
    (fun s => Normal s.1 ∧ s.2.val ≤ field.length) Normal ?_ (initial, 0#usize) ⟨ni, by simp⟩ ran
  rintro ⟨total, i⟩ f ⟨nt, bounded⟩ executed
  change i.val ≤ field.length at bounded
  by_cases inside : i.val < field.length
  · have rowBound : i.val * field.len.val ≤ Usize.max :=
      ((Nat.mul_le_mul_right field.length inside.le).trans_eq shape.symm).trans gram.length_ineq
    obtain ⟨offset, offsetRun, offsetVal⟩ := WP.spec_imp_exists (Usize.mul_spec rowBound)
    have addresses (k : Nat) (hk : k < field.length) :
        offset.val + k * (1#usize : Usize).val < gram.length := by
      have bound := Nat.mul_le_mul_right field.length (Nat.succ_le_of_lt inside)
      rw [Nat.succ_mul, ← shape] at bound
      rw [offsetVal, Slice.len_val, show (1#usize : Usize).val = 1 by rfl, Nat.mul_one]
      omega
    obtain ⟨j, incRun, inc⟩ := advance_index i inside field.length_ineq
    have read : field.index_usize i = ok (field.val[i.val]?.getD Rational.ZERO) :=
      read_word field i Rational.ZERO inside
    simp only [body, energy_from_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
      offsetRun, bind_tc_ok] at executed
    cases dot : checked_dot gram offset 1#usize field with
    | fail | div => simp [dot] at executed
    | ok answer =>
      cases answer with
      | none =>
        have : f = .done none := by simpa [dot] using executed.symm
        subst this; trivial
      | some action =>
        have na := checked_dot_normal gram offset 1#usize field addresses vg vf dot
        have pair : addProduct total (field.val[i.val]?.getD Rational.ZERO) action j = ok f := by
          simp only [dot, bind_tc_ok, read, incRun] at executed
          unfold addProduct
          exact executed
        rcases addProduct_normal nt (getD_valid vf _) na.valid pair with h | ⟨next, h, nn⟩
        · subst h; trivial
        · subst h
          exact ⟨by simp only; omega, nn, by simp only; omega⟩
  · have endAt : i.val = field.length := by omega
    have : f = .done (some total) := by
      simp [body, energy_from_loop.body, UScalar.lt_equiv, endAt] at executed
      exact executed.symm
    subst this
    exact nt

/-! ### Totality of the kernels on valid words -/

theorem compare_total {x y : Rational} (hx : Valid x) (hy : Valid y) :
    ∃ o, x.compare y = ok o := by
  rcases align_spec hx hy with ⟨ha, -⟩ | ⟨l, r, ha, -⟩
  · exact ⟨none, by simp [Rational.compare, ha]⟩
  · have : ∃ o, compare_words l r = ok o := by
      unfold compare_words
      split_ifs <;> exact ⟨_, rfl⟩
    obtain ⟨o, ho⟩ := this
    exact ⟨o, by simp [Rational.compare, ha, ho]⟩

theorem at_most_total {x y : Rational} (hx : Valid x) (hy : Valid y) :
    ∃ o, x.at_most y = ok o := by
  obtain ⟨o, ho⟩ := compare_total hx hy
  rcases o with _ | ⟨_ | _ | _⟩ <;> exact ⟨_, by simp [Rational.at_most, ho]; rfl⟩

theorem strict_point_total {x t : Rational} (hx : Valid x) (ht : Valid t) :
    ∃ o, x.strict_point t = ok o := by
  rcases mul_spec hx hx with ⟨h, -⟩ | ⟨sq, h, -, ns, -⟩
  · exact ⟨none, by simp [Rational.strict_point, h]⟩
  obtain ⟨o, ho⟩ := compare_total ht ns.valid
  rcases o with _ | ⟨_ | _ | _⟩ <;>
    exact ⟨_, by simp [Rational.strict_point, h, strict_less, ho]; rfl⟩

theorem balanced_total (a : Rational) {w r : Rational} (hw : Valid w) (hr : Valid r) :
    ∃ o, balanced_column a w r = ok o := by
  rcases add_spec hw hr with ⟨h, -⟩ | ⟨force, h, -⟩
  · exact ⟨none, by simp [balanced_column, h]⟩
  obtain ⟨b, hb⟩ := same_total a force
  exact ⟨some b, by simp [balanced_column, h, hb]⟩

/-- `at_most` decides its exact inequality on valid words. -/
theorem at_most_decides {x y : Rational} (hx : Valid x) (hy : Valid y) :
    Decides (x.at_most y) (value x ≤ value y) := by
  intro b run
  cases hc : x.compare y with
  | fail e => simp [Rational.at_most, hc] at run
  | div => simp [Rational.at_most, hc] at run
  | ok o =>
    cases o with
    | none => simp [Rational.at_most, hc] at run
    | some ord =>
      have h := compare_sound hx hy hc
      cases ord with
      | lt =>
        have : b = true := by simpa [Rational.at_most, hc] using run.symm
        subst this
        exact ⟨fun _ => h.le, fun _ => rfl⟩
      | eq =>
        have : b = true := by simpa [Rational.at_most, hc] using run.symm
        subst this
        exact ⟨fun _ => h.le, fun _ => rfl⟩
      | gt =>
        have : b = false := by simpa [Rational.at_most, hc] using run.symm
        subst this
        simp only [ComparisonHolds] at h
        simp [not_le.mpr h]

/-- A loop whose every step under an invariant finishes or continues to a smaller measure
returns a value: no failure and no divergence. -/
theorem loop_total {S R : Type} (body : S → Result (ControlFlow S R)) (m : S → ℕ)
    (inv : S → Prop)
    (step : ∀ s, inv s → (∃ r, body s = ok (.done r)) ∨
      ∃ t, body s = ok (.cont t) ∧ inv t ∧ m t < m s) :
    ∀ s, inv s → ∃ r, loop body s = ok r := by
  intro s
  induction h : m s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hs
    rw [loop.eq_1]
    rcases step s hs with ⟨r, hr⟩ | ⟨t, ht, it, lt⟩
    · exact ⟨r, by rw [hr]⟩
    · obtain ⟨r, hr⟩ := ih (m t) (h ▸ lt) t rfl it
      exact ⟨r, by rw [ht]; exact hr⟩

private theorem addProduct_total {total x y : Rational} (j : Usize) (ht : Valid total)
    (hx : Valid x) (hy : Valid y) :
    addProduct total x y j = ok (.done none) ∨
      ∃ next, addProduct total x y j = ok (.cont (next, j)) ∧ Valid next := by
  rcases mul_spec hx hy with ⟨hm, -⟩ | ⟨term, hm, -, nt, -⟩
  · left; simp [addProduct, hm]
  rcases add_spec ht nt.valid with ⟨ha, -⟩ | ⟨next, ha, -, -, -⟩
  · left; simp [addProduct, hm, ha]
  · right
    exact ⟨next, by simp [addProduct, hm, ha], (add_sound ht nt.valid ha).1⟩

private theorem zero_valid : Valid Rational.ZERO := zero_normal.valid

/-- The extracted `checked_dot` never fails or diverges on in-bounds valid entries. -/
theorem checked_dot_total (left : Slice Rational) (offset stride : Usize) (right : Slice Rational)
    (addresses : ∀ i < right.length, offset.val + i * stride.val < left.length)
    (vl : ∀ w ∈ left.val, Valid w) (vr : ∀ w ∈ right.val, Valid w) :
    ∃ o, checked_dot left offset stride right = ok o := by
  refine loop_total (fun s => checked_dot_loop.body left offset stride right s.1 s.2)
    (fun s => right.length - s.2.val) (fun s => Valid s.1 ∧ s.2.val ≤ right.length) ?_
    (Rational.ZERO, 0#usize) ⟨zero_valid, by simp⟩
  rintro ⟨total, i⟩ ⟨vt, bounded⟩
  change i.val ≤ right.length at bounded
  by_cases inside : i.val < right.length
  · have bound := addresses i.val inside
    have fits : left.length ≤ Usize.max := left.length_ineq
    obtain ⟨shift, mulRun, shiftVal⟩ :=
      WP.spec_imp_exists (Usize.mul_spec (x := i) (y := stride) (by omega))
    obtain ⟨pos, addRun, posVal⟩ :=
      WP.spec_imp_exists (Usize.add_spec (x := offset) (y := shift) (by omega))
    obtain ⟨j, incRun, inc⟩ := advance_index i inside right.length_ineq
    have readX : left.index_usize pos = ok (left.val[pos.val]?.getD Rational.ZERO) :=
      read_word left pos Rational.ZERO (by omega)
    have readY : right.index_usize i = ok (right.val[i.val]?.getD Rational.ZERO) :=
      read_word right i Rational.ZERO inside
    have eqn : checked_dot_loop.body left offset stride right total i =
        addProduct total (left.val[pos.val]?.getD Rational.ZERO)
          (right.val[i.val]?.getD Rational.ZERO) j := by
      simp only [checked_dot_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
        mulRun, addRun, readX, readY, incRun, bind_tc_ok, addProduct]
      rfl
    rcases addProduct_total j vt (getD_valid vl _) (getD_valid vr _) with h | ⟨next, h, vn⟩
    · exact Or.inl ⟨none, by simp only; rw [eqn, h]⟩
    · exact Or.inr ⟨(next, j), by simp only; rw [eqn, h], ⟨vn, by simp only; omega⟩,
        by simp only; omega⟩
  · have endAt : i.val = right.length := by omega
    exact Or.inl ⟨some total, by simp [checked_dot_loop.body, UScalar.lt_equiv, endAt]⟩

/-- The extracted `energy_from` never fails or diverges on a valid subtotal and square valid
tables. -/
theorem energy_from_total (initial : Rational) (gram field : Slice Rational) (vi : Valid initial)
    (shape : gram.length = field.length * field.length)
    (vg : ∀ w ∈ gram.val, Valid w) (vf : ∀ w ∈ field.val, Valid w) :
    ∃ o, energy_from initial gram field = ok o := by
  refine loop_total (fun s => energy_from_loop.body gram field field.len s.1 s.2)
    (fun s => field.length - s.2.val) (fun s => Valid s.1 ∧ s.2.val ≤ field.length) ?_
    (initial, 0#usize) ⟨vi, by simp⟩
  rintro ⟨total, i⟩ ⟨vt, bounded⟩
  change i.val ≤ field.length at bounded
  by_cases inside : i.val < field.length
  · have rowBound : i.val * field.len.val ≤ Usize.max :=
      ((Nat.mul_le_mul_right field.length inside.le).trans_eq shape.symm).trans gram.length_ineq
    obtain ⟨offset, offsetRun, offsetVal⟩ := WP.spec_imp_exists (Usize.mul_spec rowBound)
    have addresses (k : Nat) (hk : k < field.length) :
        offset.val + k * (1#usize : Usize).val < gram.length := by
      have bound := Nat.mul_le_mul_right field.length (Nat.succ_le_of_lt inside)
      rw [Nat.succ_mul, ← shape] at bound
      rw [offsetVal, Slice.len_val, show (1#usize : Usize).val = 1 by rfl, Nat.mul_one]
      omega
    obtain ⟨j, incRun, inc⟩ := advance_index i inside field.length_ineq
    have read : field.index_usize i = ok (field.val[i.val]?.getD Rational.ZERO) :=
      read_word field i Rational.ZERO inside
    obtain ⟨o, ho⟩ := checked_dot_total gram offset 1#usize field addresses vg vf
    cases o with
    | none =>
      exact Or.inl ⟨none, by
        simp only [energy_from_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
          offsetRun, bind_tc_ok, ho]⟩
    | some action =>
      have va := (checked_dot_sound gram offset 1#usize field addresses ho).1
      have eqn : energy_from_loop.body gram field field.len total i =
          addProduct total (field.val[i.val]?.getD Rational.ZERO) action j := by
        simp only [energy_from_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
          offsetRun, bind_tc_ok, ho, read, incRun, addProduct]
        rfl
      rcases addProduct_total j vt (getD_valid vf _) va with h | ⟨next, h, vn⟩
      · exact Or.inl ⟨none, by simp only; rw [eqn, h]⟩
      · exact Or.inr ⟨(next, j), by simp only; rw [eqn, h], ⟨vn, by simp only; omega⟩,
          by simp only; omega⟩
  · have endAt : i.val = field.length := by omega
    exact Or.inl ⟨some total, by simp [energy_from_loop.body, UScalar.lt_equiv, endAt]⟩

/-! ### R3: order dependence of refusal -/

/-- The wire word `-2^63`, the most negative `i64` numerator. -/
private abbrev neg63 : Rational := ⟨(-9223372036854775808)#i128, 1#i128⟩
/-- The wire word `2^63 - 1`, the largest `i64` numerator. -/
private abbrev pos63 : Rational := ⟨9223372036854775807#i128, 1#i128⟩
/-- The wire word `-2^62`. -/
private abbrev neg62 : Rational := ⟨(-4611686018427387904)#i128, 1#i128⟩

private def slice (xs : List Rational) (h : xs.length ≤ 3) : Slice Rational :=
  ⟨xs, by simp only [Usize.max]; scalar_tac⟩

/-- Left operand of both orders. -/
def dotLeft : Slice Rational := slice [neg63, neg63, neg63] (by simp)
/-- Products in the order `t, t, u` with `t = 2^126` and `u = -2^126 + 2^63`. -/
def dotRightA : Slice Rational := slice [neg63, neg63, pos63] (by simp)
/-- The same terms in the order `t, u, t`. -/
def dotRightB : Slice Rational := slice [neg63, pos63, neg63] (by simp)

private theorem dot_eval {l r : Slice Rational} {res : Result (Option Rational)}
    (h : (dotRun l 0#usize 1#usize r).val = res) : checked_dot l 0#usize 1#usize r = res := by
  rw [← (dotRun l 0#usize 1#usize r).property]
  exact h

/-- R3 proved for `checked_dot`. The prefix `2^126 + 2^126` overflows in one order; the
other order returns the word `2^126 + 2^63`. Every operand is an `i64` wire word.
Kernel-level: reachability of these operands through registration is not established. -/
theorem dot_order_refusal :
    checked_dot dotLeft 0#usize 1#usize dotRightA = ok none ∧
      returns (checked_dot dotLeft 0#usize 1#usize dotRightB)
        85070591730234615875067023894796828672 1 = true := by
  constructor
  · exact dot_eval (refused_eq (by decide +kernel))
  · rw [← (dotRun dotLeft 0#usize 1#usize dotRightB).property]
    decide +kernel

/-- The block with Gram `[1]` and field `[-2^63]`. -/
def blockA : Slice Rational × Slice Rational :=
  (slice [⟨1#i128, 1#i128⟩] (by simp), slice [neg63] (by simp))

/-- The block with Gram `2 [[1, -1], [-1, 1]]` and field `[-2^63, -2^62]`. By direct
computation (not a theorem here) its rows contribute `2^126` and `-2^125`. -/
def blockB : Slice Rational × Slice Rational :=
  (⟨[⟨2#i128, 1#i128⟩, ⟨(-2)#i128, 1#i128⟩, ⟨(-2)#i128, 1#i128⟩, ⟨2#i128, 1#i128⟩],
    by simp only [Usize.max]; scalar_tac⟩, slice [neg63, neg62] (by simp))

/-- The `total_energy` loop: one accumulator carried through the blocks in order. -/
def carriedEnergy (blocks : List (Slice Rational × Slice Rational)) : Result (Option Rational) :=
  carryC (fun total b => energy_from total b.1 b.2) Rational.ZERO blocks

private theorem energy_replay (t : Rational) (g f : Slice Rational) :
    energy_from t g f = (energyRun t g f).val := (energyRun t g f).property.symm

/-- R3 proved for the carried energy. Block order `A, B` overflows at `2^126 + 2^126`; order
`B, A` returns the word `3 * 2^125`. Field words are wire words; kernel-level, since
no registration producing these Gram tables is exhibited. -/
theorem energy_order_refusal :
    carriedEnergy [blockA, blockB] = ok none ∧
      returns (carriedEnergy [blockB, blockA]) 127605887595351923798765477786913079296 1 = true := by
  simp only [carriedEnergy, carryC, energy_replay]
  constructor
  · apply refused_eq
    decide +kernel
  · decide +kernel

/-- The exact strided dot product of two equal-length slices. -/
private theorem dot_value {l r : Slice Rational} {a : Rational} (hl : l.length = r.length)
    (run : checked_dot l 0#usize 1#usize r = ok (some a)) :
    value a = ∑ i ∈ Finset.range r.length, entry l i * entry r i := by
  have addresses : ∀ i < r.length,
      (0#usize : Usize).val + i * (1#usize : Usize).val < l.length := by
    intro i hi
    rw [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl]
    omega
  rw [(checked_dot_sound l 0#usize 1#usize r addresses run).2, dotValue]
  simp

/-- R3 positive. Two permuted orders of equal-length operands that both return words return
the same value. -/
theorem dot_orders_agree {n : ℕ} (σ : Equiv.Perm (Fin n)) {l r l' r' : Slice Rational}
    (hl : l.length = n) (hr : r.length = n) (hl' : l'.length = n) (hr' : r'.length = n)
    (pl : ∀ i : Fin n, entry l' i = entry l (σ i)) (pr : ∀ i : Fin n, entry r' i = entry r (σ i))
    {a b : Rational} (ra : checked_dot l 0#usize 1#usize r = ok (some a))
    (rb : checked_dot l' 0#usize 1#usize r' = ok (some b)) : value a = value b := by
  rw [dot_value (hl.trans hr.symm) ra, dot_value (hl'.trans hr'.symm) rb, hr, hr',
    Finset.sum_range, Finset.sum_range, ← Equiv.sum_comp σ (fun i : Fin n => entry l i * entry r i)]
  exact Finset.sum_congr rfl fun i _ => by rw [pl, pr]

private theorem zero_abs : Abs Rational.ZERO 0 :=
  ⟨by norm_num [Valid, Rational.ZERO], by norm_num [value, Rational.ZERO]⟩

/-- R1 applied to `total_energy`: on square blocks the carried accumulator refines the sum of
block energies. -/
theorem carriedEnergy_refines (blocks : List (Slice Rational × Slice Rational))
    (shapes : ∀ b ∈ blocks, b.1.length = b.2.length * b.2.length) :
    Refines Abs (carriedEnergy blocks) ((blocks.map fun b => energyValue b.1 b.2).sum) := by
  have h := refines_carryC_sum (R := Abs) (h := fun b => energyValue b.1 b.2) blocks
    (fun b hb s v hs out run => by
      obtain ⟨vo, eo⟩ := energy_from_sound s b.1 b.2 hs.1 (shapes b hb) run
      exact ⟨vo, by rw [eo, hs.2]⟩) zero_abs
  unfold carriedEnergy
  simpa only [zero_add] using h

/-- R3 positive. Two orders of square blocks, one a permutation of the other, that both return
words return the same value. -/
theorem energy_orders_agree {blocks blocks' : List (Slice Rational × Slice Rational)}
    (perm : blocks.Perm blocks') (shapes : ∀ b ∈ blocks, b.1.length = b.2.length * b.2.length)
    {a b : Rational} (ra : carriedEnergy blocks = ok (some a))
    (rb : carriedEnergy blocks' = ok (some b)) : value a = value b := by
  rw [(carriedEnergy_refines blocks shapes a ra).2,
    (carriedEnergy_refines blocks' (fun c hc => shapes c (perm.mem_iff.mpr hc)) b rb).2]
  exact (perm.map _).sum_eq

/-- The two blocks of `energy_order_refusal` are square, so `energy_orders_agree` applies to
them. -/
theorem energy_blocks_square : ∀ b ∈ [blockA, blockB], b.1.length = b.2.length * b.2.length := by
  decide +kernel

end Max.CheckedRefinementOrder

/-- info: 'Max.CheckedRefinementOrder.eq_of_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.eq_of_normal

/-- info: 'Max.CheckedRefinementOrder.same_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.same_decides

/-- info: 'Max.CheckedRefinementOrder.balanced_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.balanced_decides

/-- info: 'Max.CheckedRefinementOrder.strict_point_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.strict_point_decides

/-- info: 'Max.CheckedRefinementOrder.balance_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.balance_flip

/-- info: 'Max.CheckedRefinementOrder.dot_order_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.dot_order_refusal

/-- info: 'Max.CheckedRefinementOrder.energy_order_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.energy_order_refusal

/-- info: 'Max.CheckedRefinementOrder.dot_orders_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.dot_orders_agree

/-- info: 'Max.CheckedRefinementOrder.carriedEnergy_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.carriedEnergy_refines

/-- info: 'Max.CheckedRefinementOrder.energy_orders_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.energy_orders_agree

/-- info: 'Max.CheckedRefinementOrder.energy_blocks_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.energy_blocks_square

/-- info: 'Max.CheckedRefinementOrder.checked_dot_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.checked_dot_normal

/-- info: 'Max.CheckedRefinementOrder.energy_from_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.energy_from_normal

/-- info: 'Max.CheckedRefinementOrder.compare_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.compare_total

/-- info: 'Max.CheckedRefinementOrder.at_most_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.at_most_total

/-- info: 'Max.CheckedRefinementOrder.strict_point_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.strict_point_total

/-- info: 'Max.CheckedRefinementOrder.balanced_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.balanced_total

/-- info: 'Max.CheckedRefinementOrder.at_most_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.at_most_decides

/-- info: 'Max.CheckedRefinementOrder.loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.loop_total

/-- info: 'Max.CheckedRefinementOrder.checked_dot_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.checked_dot_total

/-- info: 'Max.CheckedRefinementOrder.energy_from_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementOrder.energy_from_total
