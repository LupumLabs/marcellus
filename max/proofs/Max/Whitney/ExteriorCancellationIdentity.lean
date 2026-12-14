import Max.Whitney.ExteriorCancellationAdmission
import Max.Frontiers.CertificateReplayArithmetic

/-! Refinement of the sparse original-column replay and its integer dot products. -/

namespace Max.ExteriorCancellationIdentity

open Aeneas Aeneas.Std Result ControlFlow
open MaxExteriorCancellationSource.exterior_cancellation
open ExteriorCancellationAdmission

set_option autoImplicit false

/-- A complete original row is extended by zero at every absent physical column. -/
def coefficientWord : List ExteriorStencilTerm → ℕ → I32
  | [], _ => 0#i32
  | head :: tail, j =>
    if head.column.val = j then head.numerator else coefficientWord tail j

theorem coefficientWord_outside (stencil : List ExteriorStencilTerm) (j : ℕ)
    (missing : ∀ t ∈ stencil, t.column.val ≠ j) : coefficientWord stencil j = 0#i32 := by
  induction stencil with
  | nil => rfl
  | cons t ts ih =>
    simp [coefficientWord, missing t (by simp), ih (fun a ha => missing a (by simp [ha]))]

private theorem coefficientWord_unique {terms : List ExteriorStencilTerm} {term : ExteriorStencilTerm}
    (here : term ∈ terms)
    (unique : ∀ x ∈ terms, x.column.val = term.column.val → x = term) :
    coefficientWord terms term.column.val = term.numerator := by
  induction terms with
  | nil => simp at here
  | cons a tail ih =>
    by_cases same : a.column.val = term.column.val
    · simp [coefficientWord, unique a (by simp) same]
    · have later : term ∈ tail := (List.mem_cons.mp here).resolve_left (fun h => same (h ▸ rfl))
      simp [coefficientWord, same, ih later (fun x hx => unique x (by simp [hx]))]

/-- On an admitted stencil, every listed original coefficient is the word at its physical ID. -/
theorem coefficientWord_inside {terms : List ExteriorStencilTerm} {columns : Usize}
    (admitted : StencilAdmitted columns terms) (term : ExteriorStencilTerm) (here : term ∈ terms) :
    coefficientWord terms term.column.val = term.numerator := by
  apply coefficientWord_unique here
  intro x hx same
  obtain ⟨i, rfl⟩ := List.get_of_mem here
  obtain ⟨j, rfl⟩ := List.get_of_mem hx
  have eq : j = i := admitted.ordered.injective same
  rw [eq]

/-- The unscaled coefficient at an original row and column ID. -/
def originalWord (m : ExteriorCancellationModel) (row column : ℕ) : ℤ :=
  (coefficientWord (originalRow m row) column).val

/-- One integer term in the original-column dot product. -/
def productWord (m : ExteriorCancellationModel) (factor : Slice ExteriorFactorTerm)
    (j i : ℕ) : ℤ :=
  match factor.val[i]? with
  | none => 0
  | some w => w.numerator.val * originalWord m w.row.val j

def ColumnIdentity (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness)
    (j : ℕ) : Prop :=
  ∑ i ∈ Finset.range w.factor.length, productWord m w.factor j i =
    (w.denominator.val : ℤ) * (coefficientWord m.target.val j).val

private theorem read_slot {α : Type} (xs : Slice α) (i : Usize) (bound : i.val < xs.length) :
    xs.index_usize i = ok (xs.val[i.val]'bound) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem read_value {α : Type} {xs : Slice α} {i : Usize} {a : α}
    (ran : xs.index_usize i = ok a) : xs.val[i.val]? = some a := by
  change (match xs.val[i.val]? with | none => .fail _ | some x => ok x) = ok a at ran
  cases h : xs.val[i.val]? <;> simp_all

private theorem loop_sound {S R : Type} (body : S → Result (ControlFlow S R))
    (inv : S → Prop) (post : R → Prop)
    (step : ∀ s, inv s → ∀ t, body s = ok t →
      match t with | .cont next => inv next | .done y => post y) :
    ∀ s, inv s → ∀ y, loop body s = ok y → post y := by
  delta loop
  apply Lean.Order.fix_induct _ (fun (f : S → Result R) => ∀ s, inv s → ∀ y, f s = ok y → post y)
  · apply Lean.Order.admissible_pi_apply (fun s r => inv s → ∀ y, r = ok y → post y)
    intro x
    apply Lean.Order.admissible_flatOrder
    simp
  · intro f ih s hs y run
    cases h : body s with
    | fail | div => simp [h] at run
    | ok t =>
      cases t with
      | cont next => exact ih next (step s hs _ h) y (by simpa [h] using run)
      | done out =>
        have same : out = y := by simpa [h] using run
        exact same ▸ step s hs _ h

private theorem scan_sound {R : Type} (body : Usize → Result (ControlFlow Usize R))
    (start : Usize) (limit : ℕ) (p : ℕ → Prop) (accept : R)
    (advance : ∀ i next, body i = ok (.cont next) → next.val = i.val + 1 ∧ p i.val)
    (stop : ∀ i, body i = ok (.done accept) → limit ≤ i.val)
    (run : loop body start = ok accept) : ∀ k, start.val ≤ k → k < limit → p k := by
  let inv (i : Usize) := ∀ k, start.val ≤ k → k < i.val → p k
  let post (r : R) := r = accept → ∀ k, start.val ≤ k → k < limit → p k
  apply loop_sound body inv post _ start (by intro k hk hk'; omega) accept run rfl
  intro i past t transition
  cases t with
  | done r =>
    intro same k lo hk
    subst r
    exact past k lo (hk.trans_le (stop i transition))
  | cont next =>
    obtain ⟨value, here⟩ := advance i next transition
    intro k lo hk
    by_cases eq : k = i.val
    · exact eq ▸ here
    · exact past k lo (by omega)

private theorem bind_success {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

private theorem next_index (i bound : Usize) (inside : i.val < bound.val) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply WP.spec_imp_exists
  apply Usize.add_spec
  have fits : bound.val ≤ Usize.max := by scalar_tac
  change i.val + 1 ≤ Usize.max
  omega

private theorem coefficient_from (terms : Slice ExteriorStencilTerm) (finish col i : Usize)
    (bound : finish.val ≤ terms.length) :
    coefficient_loop terms finish col i =
      ok (coefficientWord ((terms.val.take finish.val).drop i.val) col.val) := by
  change loop _ i = _
  rw [loop.eq_1]
  by_cases inside : i.val < finish.val
  · have hit := inside.trans_le bound
    have within : i.val < (terms.val.take finish.val).length := by
      simp [List.length_take, inside, hit]
    rw [List.drop_eq_getElem_cons within, List.getElem_take, coefficientWord]
    by_cases same : (terms.val[i.val]'hit).column.val = col.val
    · simp [coefficient_loop.body, UScalar.lt_equiv, inside, read_slot terms i hit,
        UScalar.eq_equiv, same]
    · obtain ⟨next, increment, value⟩ := next_index i finish inside
      have tail := coefficient_from terms finish col next bound
      simp only [value] at tail
      simpa [coefficient_loop.body, UScalar.lt_equiv, inside, read_slot terms i hit,
        UScalar.eq_equiv, same, increment, value, coefficient_loop] using tail
  · have empty : (terms.val.take finish.val).length ≤ i.val := by simp; omega
    simp [coefficient_loop.body, UScalar.lt_equiv, inside, List.drop_eq_nil_of_le empty,
      coefficientWord]
termination_by finish.val - i.val
decreasing_by omega

theorem coefficient_spec (terms : Slice ExteriorStencilTerm) (start finish col : Usize)
    (bound : finish.val ≤ terms.length) :
    coefficient terms start finish col =
      ok (coefficientWord ((terms.val.take finish.val).drop start.val) col.val) :=
  coefficient_from terms finish col start bound

open CertificateReplayArithmetic (i32_abs u32_abs fits_i128 widen_i32 widen_u32)

private theorem word_product_abs (a b : I32) :
    (a.val * b.val).natAbs ≤ 2 ^ 62 := by
  rw [Int.natAbs_mul]
  exact (Nat.mul_le_mul (i32_abs a) (i32_abs b)).trans_eq (by decide)

private theorem term_abs (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness)
    (j i : ℕ) : (productWord m w.factor j i).natAbs ≤ 2 ^ 62 := by
  unfold productWord
  split
  · decide
  · exact word_product_abs _ _

theorem prefix_abs (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness)
    (j n : ℕ) :
    (∑ i ∈ Finset.range n, productWord m w.factor j i).natAbs ≤ n * 2 ^ 62 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih (term_abs m w j n))

private def RowRanges (m : ExteriorCancellationModel) : Prop :=
  ∀ row : Usize, row.val < m.defect.length → ∃ start finish : Usize,
    m.defect_bounds row = ok (start, finish) ∧ finish.val ≤ m.entries.length ∧
    (m.entries.val.take finish.val).drop start.val = originalRow m row.val

private abbrev columnLoop (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness)
    (col : Usize) (total : I128) (i : Usize) :=
  ExteriorCancellationModel.column_matches_loop m.state_columns m.denominator m.retained_vertices
    m.defect m.entries m.target w.factor col total i

private theorem dot_from (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness)
    (ranges : RowRanges m) (support : FactorAdmitted m w) (col i : Usize) (total : I128)
    (past : i.val ≤ w.factor.length)
    (counted : total.val = ∑ k ∈ Finset.range i.val, productWord m w.factor col.val k) :
    ∃ out : I128, columnLoop m w col total i = ok out ∧
      out.val = ∑ k ∈ Finset.range w.factor.length, productWord m w.factor col.val k := by
  by_cases inside : i.val < w.factor.length
  · let term := w.factor.val[i.val]'inside
    have legal : term.row.val < m.defect.length := support.row_bound ⟨i.val, inside⟩
    obtain ⟨start, finish, found, endBound, words⟩ := ranges term.row legal
    let coeff := coefficientWord (originalRow m term.row.val) col.val
    have read : coefficient m.entries start finish col = ok coeff := by
      rw [coefficient_spec _ _ _ _ endBound, words]
    let a := IScalar.cast .I128 term.numerator
    let b := IScalar.cast .I128 coeff
    have av : a.val = term.numerator.val := widen_i32 _
    have bv : b.val = coeff.val := widen_i32 _
    have productFits := fits_i128 (a.val * b.val) (by
      rw [av, bv]
      exact (word_product_abs _ _).trans (by decide))
    obtain ⟨p, multiply, pVal⟩ := WP.spec_imp_exists (I128.mul_spec productFits.1 productFits.2)
    have termVal : p.val = productWord m w.factor col.val i.val := by
      simpa only [productWord, List.getElem?_eq_getElem inside, originalWord, av, bv] using pVal
    have nextPrefix : total.val + p.val =
        ∑ k ∈ Finset.range (i.val + 1), productWord m w.factor col.val k := by
      rw [Finset.sum_range_succ, counted, termVal]
    have small : i.val + 1 ≤ 64 := inside.trans_le support.capacity
    have sumFits := fits_i128 (total.val + p.val) (by
      rw [nextPrefix]
      exact (prefix_abs m w col.val (i.val + 1)).trans
        ((Nat.mul_le_mul_right _ small).trans (by decide)))
    obtain ⟨sum, add, sumVal⟩ := WP.spec_imp_exists (I128.add_spec sumFits.1 sumFits.2)
    obtain ⟨next, increment, value⟩ := next_index i w.factor.len inside
    obtain ⟨out, run, finalValue⟩ := dot_from m w ranges support col next sum (by omega)
      (by rw [value]; exact sumVal.trans nextPrefix)
    refine ⟨out, ?_, finalValue⟩
    change loop _ (total, i) = ok out
    rw [loop.eq_1]
    have step : ExteriorCancellationModel.column_matches_loop.body m.state_columns m.denominator
        m.retained_vertices m.defect m.entries m.target w.factor col total i =
          ok (.cont (sum, next)) := by
      simp only [ExteriorCancellationModel.column_matches_loop.body, UScalar.lt_equiv, Slice.len_val, inside,
        if_true, read_slot w.factor i inside, bind_tc_ok, lift]
      change (do
        let (lo, hi) ← m.defect_bounds term.row
        let c ← coefficient m.entries lo hi col
        let p ← a * IScalar.cast .I128 c
        let t ← total + p
        let k ← i + 1#usize
        ok (cont (β := I128) (t, k))) = _
      change a * IScalar.cast .I128 coeff = ok p at multiply
      simp only [found, read, multiply, add, increment, bind_tc_ok]
    simpa only [columnLoop, ExteriorCancellationModel.column_matches_loop, step] using run
  · have finished : i.val = w.factor.length := by omega
    refine ⟨total, ?_, by rwa [finished] at counted⟩
    change loop _ (total, i) = _
    rw [loop.eq_1]
    simp [ExteriorCancellationModel.column_matches_loop.body, UScalar.lt_equiv, inside]
termination_by w.factor.length - i.val
decreasing_by omega

private theorem admitted_ranges {m : ExteriorCancellationModel} (valid : ModelAdmitted m) :
    RowRanges m := by
  intro row inside
  obtain ⟨start, finish, read, _, endValue, same⟩ := defect_bounds_spec m row inside
  exact ⟨start, finish, read, endValue ▸ (valid.row_range ⟨row.val, inside⟩).2, same⟩

/-- Every admitted factor returns its exact word comparison, including at the arithmetic caps. -/
theorem column_matches_spec (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness)
    (valid : ModelAdmitted m) (support : FactorAdmitted m w) (col : Usize) :
    ∃ result, m.column_matches w col = ok result ∧ (result = true ↔ ColumnIdentity m w col.val) := by
  obtain ⟨total, dot, value⟩ := dot_from m w (admitted_ranges valid) support col 0#usize 0#i128
    (by simp) (by simp)
  let target := coefficientWord m.target.val col.val
  have read : coefficient m.target 0#usize m.target.len col = ok target := by
    simpa [target] using coefficient_spec m.target 0#usize m.target.len col le_rfl
  let a := UScalar.hcast .I128 w.denominator
  let b := IScalar.cast .I128 target
  have av : a.val = (w.denominator.val : ℤ) := widen_u32 _
  have bv : b.val = target.val := widen_i32 _
  have fits := fits_i128 (a.val * b.val) (by
    rw [av, bv, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul (u32_abs _) (i32_abs _)).trans (by decide))
  obtain ⟨rhs, multiply, rhsValue⟩ := WP.spec_imp_exists (I128.mul_spec fits.1 fits.2)
  refine ⟨decide (total = rhs), ?_, ?_⟩
  · change (do
      let lhs ← columnLoop m w col 0#i128 0#usize
      let c ← coefficient m.target 0#usize m.target.len col
      let r ← a * IScalar.cast .I128 c
      ok (decide (lhs = r))) = _
    change a * IScalar.cast .I128 target = ok rhs at multiply
    simp only [dot, read, multiply, bind_tc_ok]
  · simp only [decide_eq_true_eq, IScalar.eq_equiv, value, rhsValue, av, bv, ColumnIdentity, target]

private theorem in_stencil {P : ExteriorStencilTerm → Prop} (terms : Slice ExteriorStencilTerm)
    (start finish : Usize)
    (atIndex : ∀ k, start.val ≤ k → k < finish.val → ∀ t, terms.val[k]? = some t → P t) :
    ∀ t ∈ stencilWords terms start finish, P t := by
  intro t ht
  obtain ⟨k, bound, hx⟩ := List.getElem_of_mem ht
  have len : k < min finish.val terms.length - start.val := by simpa [stencilWords] using bound
  apply atIndex (start.val + k) (by omega) (by omega) t
  have read := (List.getElem?_eq_some_iff).mpr ⟨bound, hx⟩
  change ((terms.val.take finish.val).drop start.val)[k]? = some t at read
  simpa [List.getElem?_drop, List.getElem?_take_of_lt (show start.val + k < finish.val by omega)] using read

private theorem stencil_sound (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness)
    (valid : ModelAdmitted m) (support : FactorAdmitted m w)
    (terms : Slice ExteriorStencilTerm) (start finish : Usize)
    (run : m.stencil_matches w terms start finish = ok true) :
    ∀ t ∈ stencilWords terms start finish, ColumnIdentity m w t.column.val := by
  let body := ExteriorCancellationModel.stencil_matches_loop.body m.state_columns m.denominator
    m.retained_vertices m.defect m.entries m.target w.denominator w.factor terms finish
  let p (k : ℕ) := ∀ t, terms.val[k]? = some t → ColumnIdentity m w t.column.val
  have transition (i : Usize) (t : ControlFlow Usize Bool) (move : body i = ok t) :
      match t with
      | .cont next => next.val = i.val + 1 ∧ p i.val
      | .done b => b = true → finish.val ≤ i.val := by
    simp only [body, ExteriorCancellationModel.stencil_matches_loop.body, UScalar.lt_equiv] at move
    by_cases inside : i.val < finish.val
    · simp only [inside, if_true] at move
      obtain ⟨term, read, rest⟩ := bind_success move
      obtain ⟨flag, check, result⟩ := column_matches_spec m w valid support term.column
      cases flag with
      | false =>
        simp only [check, bind_tc_ok, Bool.false_eq_true, if_false, ok.injEq] at rest
        subst t
        simp
      | true =>
        obtain ⟨next, increment, value⟩ := next_index i finish inside
        simp only [check, bind_tc_ok, if_true, increment, ok.injEq] at rest
        subst t
        refine ⟨value, fun a ha => ?_⟩
        have eq : a = term := Option.some.inj (ha.symm.trans (read_value read))
        exact eq ▸ result.mp rfl
    · simp only [inside, if_false, ok.injEq] at move
      subst t
      exact fun _ => by omega
  refine in_stencil (P := fun t => ColumnIdentity m w t.column.val) terms start finish ?_
  exact scan_sound body start finish.val p true
    (fun i next h => transition i (.cont next) h) (fun i h => transition i (.done true) h rfl) run

private theorem all_columns (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness)
    (target : ∀ t ∈ m.target.val, ColumnIdentity m w t.column.val)
    (selected : ∀ i : Fin w.factor.length, ∀ t ∈ originalRow m (factorRow w.factor i),
      ColumnIdentity m w t.column.val) : ∀ j, ColumnIdentity m w j := by
  intro j
  by_contra bad
  have zeroTarget := coefficientWord_outside m.target.val j (fun t ht eq => bad (eq ▸ target t ht))
  have zeroTerm (i : ℕ) (hi : i ∈ Finset.range w.factor.length) :
      productWord m w.factor j i = 0 := by
    have bound := Finset.mem_range.mp hi
    let k : Fin w.factor.length := ⟨i, bound⟩
    have zeroRow := coefficientWord_outside (originalRow m (factorRow w.factor k)) j
      (fun t ht eq => bad (eq ▸ selected k t ht))
    simp only [productWord, List.getElem?_eq_getElem bound, originalWord]
    change _ * (coefficientWord (originalRow m (factorRow w.factor k)) j).val = 0
    simp [zeroRow]
  exact bad (by simp [ColumnIdentity, Finset.sum_eq_zero zeroTerm, zeroTarget])

private abbrev verifyLoop (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness) :=
  ExteriorCancellationModel.verify_words_loop m.state_columns m.denominator m.retained_vertices
    m.defect m.entries m.target w.denominator w.factor

private theorem verify_steps {m : ExteriorCancellationModel} {w : ExteriorCancellationWitness}
    (accepted : m.verify_cancellation w = ok (.Ok ())) :
    m.check_factor w = ok (.Ok ()) ∧ m.stencil_matches w m.target 0#usize m.target.len = ok true ∧
      verifyLoop m w 0#usize = ok (.Ok ()) := by
  unfold ExteriorCancellationModel.verify_cancellation ExteriorCancellationModel.verify_words at accepted
  obtain ⟨verdict, tested, rest⟩ := bind_success accepted
  cases verdict with
  | Err error => cases rest
  | Ok u =>
    obtain ⟨flag, target, loopRun⟩ := bind_success rest
    cases flag with
    | false => cases loopRun
    | true => exact ⟨tested, target, loopRun⟩

theorem verify_checks_factor {m : ExteriorCancellationModel} {w : ExteriorCancellationWitness}
    (accepted : m.verify_cancellation w = ok (.Ok ())) : m.check_factor w = ok (.Ok ()) :=
  (verify_steps accepted).1

/-- A successful public call checks every column in the actual target and every selected
original row. Outside their union all coefficients in the dot product and target vanish. -/
theorem verify_columns {m : ExteriorCancellationModel} {w : ExteriorCancellationWitness}
    (valid : ModelAdmitted m) (support : FactorAdmitted m w)
    (accepted : m.verify_cancellation w = ok (.Ok ())) : ∀ j, ColumnIdentity m w j := by
  obtain ⟨_, target, run⟩ := verify_steps accepted
  apply all_columns
  · simpa [stencilWords] using stencil_sound m w valid support m.target 0#usize m.target.len target
  let body := ExteriorCancellationModel.verify_words_loop.body m.state_columns m.denominator
    m.retained_vertices m.defect m.entries m.target w.denominator w.factor
  let p (k : ℕ) := ∀ h : k < w.factor.length, ∀ t ∈ originalRow m (factorRow w.factor ⟨k, h⟩),
    ColumnIdentity m w t.column.val
  have transition (i : Usize)
      (t : ControlFlow Usize (core.result.Result Unit ExteriorCancellationError))
      (move : body i = ok t) :
      match t with
      | .cont next => next.val = i.val + 1 ∧ p i.val
      | .done v => v = .Ok () → w.factor.length ≤ i.val := by
    simp only [body, ExteriorCancellationModel.verify_words_loop.body, UScalar.lt_equiv,
      Slice.len_val] at move
    by_cases inside : i.val < w.factor.length
    · let term := w.factor.val[i.val]'inside
      have legal : term.row.val < m.defect.length := support.row_bound ⟨i.val, inside⟩
      obtain ⟨lo, hi, bounds, _, same⟩ := admitted_ranges valid term.row legal
      simp only [inside, if_true, read_slot w.factor i inside, bind_tc_ok] at move
      change (do
        let (lo, hi) ← m.defect_bounds term.row
        let okCol ← m.stencil_matches w m.entries lo hi
        if okCol then do
          let j ← i + 1#usize
          ok (cont j)
        else ok (done (.Err .IdentityMismatch))) = ok t at move
      simp only [bounds, bind_tc_ok] at move
      obtain ⟨flag, checked, rest⟩ := bind_success move
      cases flag with
      | false =>
        simp only [Bool.false_eq_true, if_false, ok.injEq] at rest
        subst t
        simp
      | true =>
        obtain ⟨next, increment, value⟩ := next_index i w.factor.len inside
        simp only [if_true, increment, bind_tc_ok, ok.injEq] at rest
        subst t
        refine ⟨value, fun _ => ?_⟩
        have covered := stencil_sound m w valid support m.entries lo hi checked
        change stencilWords m.entries lo hi = originalRow m term.row.val at same
        rwa [same] at covered
    · simp only [inside, if_false, ok.injEq] at move
      subst t
      exact fun _ => by omega
  have every := scan_sound body 0#usize w.factor.length p (.Ok ())
    (fun i next h => transition i (.cont next) h) (fun i h => transition i (.done (.Ok ())) h rfl) run
  exact fun i => every i.val (Nat.zero_le _) i.isLt i.isLt

end Max.ExteriorCancellationIdentity

/-- info: 'Max.ExteriorCancellationIdentity.column_matches_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorCancellationIdentity.column_matches_spec

/-- info: 'Max.ExteriorCancellationIdentity.verify_columns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorCancellationIdentity.verify_columns
