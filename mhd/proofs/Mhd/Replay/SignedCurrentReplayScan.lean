import Mhd.Generated.SignedCurrentReplay

/-! Totality and first-rejection specifications for the extracted replay scans. -/

namespace Mhd.SignedCurrentReplayScan

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.SignedCurrent.signed_current_replay

set_option autoImplicit false

private theorem read_at {α : Type} (xs : Slice α) (i : Usize) (inside : i.val < xs.length) :
    xs.index_usize i = ok (xs.val[i.val]'inside) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem inside]

private theorem next_index {n : Nat} (i : Usize) (inside : i.val < n) (fits : n ≤ Usize.max) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

private theorem scan_spec {n : Nat} (body : Usize → Result (ControlFlow Usize (Option Usize)))
    (valid : Fin n → Prop)
    (finish : ∀ i, n ≤ i.val → body i = ok (.done none))
    (visit : ∀ i (inside : i.val < n),
      (valid ⟨i.val, inside⟩ →
        ∃ next : Usize, body i = ok (.cont next) ∧ next.val = i.val + 1) ∧
      (¬ valid ⟨i.val, inside⟩ → body i = ok (.done (some i)))) :
    (∃ out, loop body 0#usize = ok out) ∧
    (loop body 0#usize = ok none ↔ ∀ j, valid j) ∧
    ∀ i : Usize, loop body 0#usize = ok (some i) →
      (∃ inside : i.val < n, ¬ valid ⟨i.val, inside⟩) ∧
        ∀ j : Fin n, j.val < i.val → valid j := by
  classical
  let passed (i : Usize) := ∀ j : Fin n, j.val < i.val → valid j
  let post : Option Usize → Prop
    | none => ∀ j, valid j
    | some i => (∃ inside : i.val < n, ¬ valid ⟨i.val, inside⟩) ∧ passed i
  have scan : loop body 0#usize ⦃ out => post out ⦄ := by
    apply loop.spec_decr_nat (fun i => n - i.val) passed post
    · intro i checked
      by_cases inside : i.val < n
      · obtain ⟨accept, reject⟩ := visit i inside
        by_cases here : valid ⟨i.val, inside⟩
        · obtain ⟨next, step, value⟩ := accept here
          rw [step, WP.spec_ok]
          refine ⟨?_, by omega⟩
          intro j hj
          by_cases same : j.val = i.val
          · have sameIndex : j = ⟨i.val, inside⟩ := Fin.ext same
            exact sameIndex.symm ▸ here
          · exact checked j (by omega)
        · rw [reject here, WP.spec_ok]
          exact ⟨⟨inside, here⟩, checked⟩
      · have atEnd := Nat.le_of_not_gt inside
        rw [finish i atEnd, WP.spec_ok]
        exact fun j => checked j (j.isLt.trans_le atEnd)
    · intro j hj
      simp at hj
  obtain ⟨out, run, verified⟩ := spec_imp_exists scan
  have report (r : Option Usize) (ran : loop body 0#usize = ok r) : post r :=
    (Result.ok.inj (run.symm.trans ran)) ▸ verified
  refine ⟨⟨out, run⟩, ⟨report none, ?_⟩, fun i => report (some i)⟩
  intro all
  cases out with
  | none => exact run
  | some i =>
    obtain ⟨⟨inside, bad⟩, _⟩ := verified
    exact (bad (all ⟨i.val, inside⟩)).elim

/-- The charge scan returns the first nonzero row, or `none` exactly when all rows are zero. -/
theorem first_unbalanced_spec (rows : Slice I128) :
    (∃ out, kernel.first_unbalanced rows = ok out) ∧
    (kernel.first_unbalanced rows = ok none ↔
      ∀ i : Fin rows.length, (rows.val[i.val]).val = 0) ∧
    ∀ i : Usize, kernel.first_unbalanced rows = ok (some i) →
      (∃ inside : i.val < rows.length, (rows.val[i.val]'inside).val ≠ 0) ∧
        ∀ j : Fin rows.length, j.val < i.val → (rows.val[j.val]).val = 0 := by
  apply scan_spec (body := kernel.first_unbalanced_loop.body rows)
    (valid := fun i : Fin rows.length => (rows.val[i.val]).val = 0)
  · intro i atEnd
    simp [kernel.first_unbalanced_loop.body, Nat.not_lt_of_ge atEnd]
  · intro i inside
    have read := read_at rows i inside
    constructor
    · intro zero
      obtain ⟨next, added, value⟩ := next_index i inside rows.length_ineq
      exact ⟨next, by simp [kernel.first_unbalanced_loop.body, inside, read,
        bne_iff_ne, IScalar.eq_equiv, zero, added], value⟩
    · intro nonzero
      simp [kernel.first_unbalanced_loop.body, inside, read,
        bne_iff_ne, IScalar.eq_equiv, nonzero]

/-- The stored owner interval contains its heat, with both endpoints included. -/
def HeatInBounds (heats : Slice U128) (bounds : Slice kernel.HeatInterval)
    (shape : bounds.length = heats.length) (i : Fin heats.length) : Prop :=
  let heat := (heats.val[i.val]).val
  let interval := bounds.val[i.val]'(by simpa only [shape] using i.isLt)
  interval.lower.val ≤ heat ∧ heat ≤ interval.upper.val

/-- The heat scan returns the first owner outside its stored interval, or `none` when every
heat is within its interval. Equal slice lengths ensure every interval read is valid. -/
theorem first_outside_spec (heats : Slice U128) (bounds : Slice kernel.HeatInterval)
    (shape : bounds.length = heats.length) :
    (∃ out, kernel.first_outside heats bounds = ok out) ∧
    (kernel.first_outside heats bounds = ok none ↔
      ∀ i : Fin heats.length, HeatInBounds heats bounds shape i) ∧
    ∀ i : Usize, kernel.first_outside heats bounds = ok (some i) →
      (∃ inside : i.val < heats.length, ¬ HeatInBounds heats bounds shape ⟨i.val, inside⟩) ∧
        ∀ j : Fin heats.length, j.val < i.val → HeatInBounds heats bounds shape j := by
  apply scan_spec (body := kernel.first_outside_loop.body heats bounds)
    (valid := HeatInBounds heats bounds shape)
  · intro i atEnd
    simp [kernel.first_outside_loop.body, Nat.not_lt_of_ge atEnd]
  · intro i inside
    have boundsInside : i.val < bounds.length := by simpa only [shape] using inside
    have heatRead := read_at heats i inside
    have intervalRead := read_at bounds i boundsInside
    constructor
    · intro within
      obtain ⟨lower, upper⟩ := within
      obtain ⟨next, added, value⟩ := next_index i inside heats.length_ineq
      exact ⟨next, by simp [kernel.first_outside_loop.body, inside, heatRead, intervalRead,
        Nat.not_lt_of_ge lower, Nat.not_lt_of_ge upper, added], value⟩
    · intro outside
      have mismatch : (heats.val[i.val]'inside).val < (bounds.val[i.val]'boundsInside).lower.val ∨
          (bounds.val[i.val]'boundsInside).upper.val < (heats.val[i.val]'inside).val := by
        simp only [HeatInBounds] at outside
        omega
      rcases mismatch with below | above
      · simp [kernel.first_outside_loop.body, inside, heatRead, intervalRead, below]
      · simp [kernel.first_outside_loop.body, inside, heatRead, intervalRead, above]

/-- info: 'Mhd.SignedCurrentReplayScan.first_unbalanced_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_unbalanced_spec

/-- info: 'Mhd.SignedCurrentReplayScan.first_outside_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_outside_spec

end Mhd.SignedCurrentReplayScan
