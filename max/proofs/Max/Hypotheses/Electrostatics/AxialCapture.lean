import Max.Generated.AxialSource

/-! # The extracted axial bracket decision -/

namespace Max.Hypotheses.Electrostatics.AxialCapture

open Aeneas Aeneas.Std Result WP MaxAxialSource.axial

set_option autoImplicit false

def Signed (r : AxialRange) (pos : Bool) : Prop :=
  r.lo.val ≤ r.hi.val ∧ if pos then 0 < r.lo.val else r.hi.val < 0

def Signs (c : AxialCell) (rise : Bool) : Prop :=
  Signed c.x (!rise) ∧ Signed c.y true ∧ Signed c.z rise

/-- The cursor advances strictly, with shared endpoints and exact closure. -/
def Cover (rise : Bool) (last : ℤ) : ℤ → List AxialCell → Prop
  | start, [] => start = last
  | start, c :: cs => c.span.lo.val = start ∧ start < c.span.hi.val ∧
      c.span.hi.val ≤ last ∧ Signs c rise ∧ Cover rise last c.span.hi.val cs

def rising (b : AxialBracket) : Bool := decide (b.left.hi.val < 0)

def Valid (b : AxialBracket) (cs : List AxialCell) : Prop :=
  b.span.lo.val < b.span.hi.val ∧ Signed b.left (!(rising b)) ∧ Signed b.right (rising b) ∧
    Cover (rising b) b.span.hi.val b.span.lo.val cs

open scoped Classical in
private theorem sign (r : AxialRange) (pos : Bool) :
    r.has_sign pos = ok (decide (Signed r pos)) := by
  cases pos <;> by_cases h : r.lo.val ≤ r.hi.val <;>
    simp [AxialRange.has_sign, Signed, IScalar.le_equiv, IScalar.lt_equiv, h,
      show (0#i64).val = 0 from rfl]

private theorem unroll (last : I64) (cs : Slice AxialCell) (rise : Bool)
    (cursor : I64) (i : Usize) :
    AxialBracket.verify_loop last cs rise cursor i = (do
      let v ← AxialBracket.verify_loop.body last cs rise cursor i
      match v with
      | .done r => ok r
      | .cont (x, j) => AxialBracket.verify_loop last cs rise x j) := by
  rw [AxialBracket.verify_loop, loop.eq_1]
  dsimp only
  cases AxialBracket.verify_loop.body last cs rise cursor i with
  | ok flow => cases flow <;> rfl
  | _ => rfl

private theorem scan (last : I64) (cs : Slice AxialCell) (rise : Bool)
    (cursor : I64) (i : Usize) (bound : i.val ≤ cs.length) :
    ∃ r, AxialBracket.verify_loop last cs rise cursor i = ok r ∧
      (r = core.result.Result.Ok () ↔ Cover rise last.val cursor.val (cs.val.drop i.val)) := by
  rw [unroll]
  rcases bound.eq_or_lt with stop | more
  · simp only [AxialBracket.verify_loop.body, UScalar.eq_equiv, Slice.len_val, stop, ↓reduceIte,
      IScalar.eq_equiv, List.drop_length, Cover]
    split <;> exact ⟨_, rfl, by simp_all⟩
  obtain ⟨c, read, cv⟩ := spec_imp_exists (Slice.index_usize_spec cs i more)
  have room : i.val + (1#usize).val ≤ Usize.max := more.trans_le cs.property
  obtain ⟨j, add, jv⟩ := spec_imp_exists (Usize.add_spec room)
  change j.val = i.val + 1 at jv
  have next := scan last cs rise c.span.hi j (by omega)
  rw [jv] at next
  rw [List.drop_eq_getElem_cons more, ← cv]
  simp only [AxialBracket.verify_loop.body, UScalar.eq_equiv, Slice.len_val, more.ne, ↓reduceIte,
    read, bind_tc_ok, bne_iff_ne, ne_eq, IScalar.eq_equiv, IScalar.le_equiv, gt_iff_lt,
    IScalar.lt_equiv, sign, decide_eq_true_eq, decide_not, Bool.decide_eq_true, add, Cover, Signs]
  split
  · next h => exact ⟨_, rfl, by simp [h]⟩
  next h =>
    split
    · next h => exact ⟨_, rfl, by simp [not_lt.mpr h]⟩
    next lo =>
      split
      · next h => exact ⟨_, rfl, by simp [not_le.mpr h]⟩
      next hi =>
        simp only [not_not.mp h, lt_of_not_ge lo, le_of_not_gt hi, true_and]
        split
        · next x =>
          split
          · next y =>
            split
            · next z => simp at x y z; simpa [x, y, z] using next
            · next z => exact ⟨_, rfl, by simp at z; simp [z]⟩
          · next y => exact ⟨_, rfl, by simp at y; simp [y]⟩
        · next x => exact ⟨_, rfl, by simp at x; simp [x]⟩
termination_by cs.length - i.val
decreasing_by omega

/-- The extracted Rust code terminates normally and decides the entire cover. -/
theorem verify (b : AxialBracket) (cs : Slice AxialCell) :
    ∃ r, b.verify cs = ok r ∧ (r = core.result.Result.Ok () ↔ Valid b cs.val) := by
  simp only [AxialBracket.verify, ge_iff_le, IScalar.le_equiv, IScalar.lt_equiv,
    show (0#i64).val = 0 from rfl, sign, bind_tc_ok, decide_eq_true_eq, decide_not, Valid, rising]
  split
  · next h => exact ⟨_, rfl, by simp [not_lt.mpr h]⟩
  next span =>
    split
    · next l =>
      split
      · next r =>
        simp at l r
        simpa [lt_of_not_ge span, rising, l, r, show (0#usize).val = 0 from rfl] using
          scan b.span.hi cs (rising b) b.span.lo 0#usize (Nat.zero_le _)
      · next r => exact ⟨_, rfl, by simp at r; simp [r]⟩
    · next l => exact ⟨_, rfl, by simp at l; simp [l]⟩

end Max.Hypotheses.Electrostatics.AxialCapture
