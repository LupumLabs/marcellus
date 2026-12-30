import Max.Whitney.WorkCurlArithmetic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Exact joint work and curl equations for the bounded signed certificate kernel. -/

namespace Max.WorkCurlCertificate

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxWorkCurlSource.work_curl

/-- Each right-hand side has one entry per original row. Coefficients are row-major. -/
structure RowsValid (columns : Usize) (rows : WorkCurlRows) : Prop where
  rowBound : rows.rhs.length ≤ 64
  layout : rows.coefficients.length = rows.rhs.length * columns.val

/-- Signed value at a coefficient or right-hand-side index. -/
def entry (s : Slice I32) (i : Nat) : ℤ := (s.val[i]?.getD 0#i32).val

/-- Signed value at a witness index. -/
def weight (s : Slice I64) (i : Nat) : ℤ := (s.val[i]?.getD 0#i64).val

/-- The scan terminates at a rejected index or at the end of the block. -/
private theorem scan (body : Usize → Result (ControlFlow Usize (Option Usize)))
    (limit : Nat) (pass : Nat → Prop) [DecidablePred pass]
    (step : ∀ i : Usize, i.val < limit → ∃ next : Usize, next.val = i.val + 1 ∧
      body i = ok (if pass i.val then cont next else done (some i)))
    (stop : ∀ i : Usize, limit ≤ i.val → body i = ok (done none)) (i : Usize) :
    ∃ b, loop body i = ok b ∧ (b = none ↔ ∀ j, i.val ≤ j → j < limit → pass j) := by
  by_cases within : i.val < limit
  · obtain ⟨next, val, run⟩ := step i within
    by_cases hi : pass i.val
    · obtain ⟨b, ran, eqv⟩ := scan body limit pass step stop next
      refine ⟨b, ?_, ?_⟩
      · rw [loop.eq_1, run, if_pos hi]
        exact ran
      · rw [eqv]
        constructor
        · intro rest j hj endj
          rcases hj.eq_or_lt with h | h
          · rwa [← h]
          · exact rest j (by omega) endj
        · intro all j hj
          exact all j (by omega)
    · refine ⟨some i, ?_, ?_⟩
      · rw [loop.eq_1, run, if_neg hi]
      · exact iff_of_false (by simp) (fun h => hi (h i.val (by omega) within))
  · refine ⟨none, ?_, ?_⟩
    · rw [loop.eq_1, stop i (by omega)]
    · simp only [true_iff]
      intro j _ _
      omega
termination_by limit - i.val
decreasing_by omega

private theorem row_address (columns : Usize) (rows : WorkCurlRows) (valid : RowsValid columns rows)
    {r j : Nat} (hr : r < rows.rhs.length) (hj : j < columns.val) :
    r * columns.val + j < rows.coefficients.length := by
  have last := Nat.mul_le_mul_right columns.val (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul, ← valid.layout] at last
  omega

private theorem row_offset (columns : Usize) (rows : WorkCurlRows) (valid : RowsValid columns rows)
    (i : Usize) (hi : i.val < rows.rhs.length) :
    ∃ start : Usize, i * columns = ok start ∧ start.val = i.val * columns.val := by
  have bound := Nat.mul_le_mul_right columns.val hi.le
  rw [← valid.layout] at bound
  exact spec_imp_exists (Usize.mul_spec (bound.trans rows.coefficients.length_ineq))

private theorem advance (i : Usize) {limit : Nat} (hi : i.val < limit) (fits : limit ≤ Usize.max) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

private theorem index_rhs (rows : WorkCurlRows) (r : Usize) (hr : r.val < rows.rhs.length) :
    rows.rhs.index_usize r = ok (rows.rhs.val[r.val]?.getD 0#i32) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hr]

/-- The exact coefficient of an original row and column. -/
def coefficient (columns : Usize) (rows : WorkCurlRows) (r j : Nat) : ℚ :=
  entry rows.coefficients (r * columns.val + j)

/-- The exact signed right-hand side of an original row. -/
def rhs (rows : WorkCurlRows) (r : Nat) : ℚ := entry rows.rhs r

/-- The rational coordinates represented by a shared positive denominator. -/
def representedTarget (numerators : Slice I64) (denominator : U64) (j : Nat) : ℚ :=
  (weight numerators j : ℚ) / (denominator.val : ℚ)

/-- A target realizes every original row in this block. -/
def SolvesRows (columns : Usize) (rows : WorkCurlRows) (x : Nat → ℚ) : Prop :=
  ∀ r < rows.rhs.length, ∑ j ∈ Finset.range columns.val, coefficient columns rows r j * x j =
    rhs rows r

/-- One target realizes every original work row and every original curl row. -/
def JointSolution (columns : Usize) (work curl : WorkCurlRows) (x : Nat → ℚ) : Prop :=
  SolvesRows columns work x ∧ SolvesRows columns curl x

/-- A signed combination of the entries of a column of the original block. -/
def columnPairing (columns : Usize) (rows : WorkCurlRows) (w : Slice I64) (j : Nat) : ℚ :=
  ∑ r ∈ Finset.range rows.rhs.length, coefficient columns rows r j * (weight w r : ℚ)

/-- A signed combination of the original right-hand sides. -/
def rhsPairing (rows : WorkCurlRows) (w : Slice I64) : ℚ :=
  ∑ r ∈ Finset.range rows.rhs.length, rhs rows r * (weight w r : ℚ)

/-- The combined signed row cancels in every column and has nonzero right-hand side. -/
def SignedDual (columns : Usize) (work curl : WorkCurlRows) (y z : Slice I64) : Prop :=
  (∀ j < columns.val, columnPairing columns work y j + columnPairing columns curl z j = 0) ∧
    rhsPairing work y + rhsPairing curl z ≠ 0

private theorem pairing_of_solution (columns : Usize) (rows : WorkCurlRows) (w : Slice I64)
    (x : Nat → ℚ) (h : SolvesRows columns rows x) :
    rhsPairing rows w =
      ∑ j ∈ Finset.range columns.val, columnPairing columns rows w j * x j := by
  unfold rhsPairing columnPairing
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← h r (Finset.mem_range.mp hr), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every represented signed dual excludes every joint rational target. -/
theorem signedDual_excludes (columns : Usize) (work curl : WorkCurlRows) (y z : Slice I64)
    (h : SignedDual columns work curl y z) : ¬ ∃ x, JointSolution columns work curl x := by
  rintro ⟨x, hw, hc⟩
  apply h.2
  rw [pairing_of_solution columns work y x hw, pairing_of_solution columns curl z x hc,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  rw [← add_mul, h.1 j (Finset.mem_range.mp hj), zero_mul]

private def rowInt (columns : Usize) (rows : WorkCurlRows) (v : Slice I64) (r : Nat) : ℤ :=
  ∑ j ∈ Finset.range columns.val, entry rows.coefficients (r * columns.val + j) * weight v j

private theorem rowInt_iff (columns : Usize) (rows : WorkCurlRows) (v : Slice I64) (d : U64)
    (hd : 0 < d.val) (r : Nat) :
    rowInt columns rows v r = entry rows.rhs r * (d.val : ℤ) ↔
      ∑ j ∈ Finset.range columns.val, coefficient columns rows r j * representedTarget v d j =
        rhs rows r := by
  have hd' : (d.val : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  unfold rowInt coefficient representedTarget rhs
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, div_eq_iff hd']
  norm_cast

private def colInt (columns : Usize) (rows : WorkCurlRows) (w : Slice I64) (j : Nat) : ℤ :=
  ∑ r ∈ Finset.range rows.rhs.length, entry rows.coefficients (r * columns.val + j) * weight w r

private def rhsInt (rows : WorkCurlRows) (w : Slice I64) : ℤ :=
  ∑ r ∈ Finset.range rows.rhs.length, entry rows.rhs r * weight w r

private theorem cast_colInt (columns : Usize) (rows : WorkCurlRows) (w : Slice I64) (j : Nat) :
    (colInt columns rows w j : ℚ) = columnPairing columns rows w j := by
  simp [colInt, columnPairing, coefficient]

private theorem cast_rhsInt (rows : WorkCurlRows) (w : Slice I64) :
    (rhsInt rows w : ℚ) = rhsPairing rows w := by simp [rhsInt, rhsPairing, rhs]

private theorem primal_block (columns : Usize) (rows : WorkCurlRows) (v : Slice I64) (d : U64)
    (width : columns.val ≤ 64) (valid : RowsValid columns rows) (size : v.length = columns.val)
    (positive : 0 < d.val) :
    ∃ b, kernel.first_primal_mismatch columns rows.coefficients rows.rhs v d = ok b ∧
      (b = none ↔ SolvesRows columns rows (representedTarget v d)) := by
  let pass (r : Nat) := rowInt columns rows v r = entry rows.rhs r * (d.val : ℤ)
  let body := kernel.first_primal_mismatch_loop.body columns rows.coefficients rows.rhs v d
  have step (r : Usize) (hr : r.val < rows.rhs.length) :
      ∃ next : Usize, next.val = r.val + 1 ∧
        body r = ok (if pass r.val then cont next else done (some r)) := by
    obtain ⟨start, off, startVal⟩ := row_offset columns rows valid r hr
    have addresses (j : Nat) (hj : j < v.length) :
        start.val + j * (1#usize : Usize).val < rows.coefficients.length := by
      simpa only [startVal, show (1#usize : Usize).val = 1 by rfl, Nat.mul_one] using
        row_address columns rows valid hr (size ▸ hj)
    obtain ⟨lhs, lhsRun, lhsVal⟩ := WorkCurlArithmetic.dot_spec rows.coefficients start 1#usize v
      (size ▸ width) addresses
    have lhsExact : lhs.val = rowInt columns rows v r.val := by
      simpa only [rowInt, entry, weight, startVal, size, show (1#usize : Usize).val = 1 by rfl,
        Nat.mul_one] using lhsVal
    obtain ⟨rhsWord, scaled, rhsVal⟩ := WorkCurlArithmetic.scale_rhs
      (rows.rhs.val[r.val]?.getD 0#i32) d
    obtain ⟨next, added, nextVal⟩ := advance r hr rows.rhs.length_ineq
    refine ⟨next, nextVal, ?_⟩
    have cmp : lhs = rhsWord ↔ pass r.val := by
      rw [IScalar.eq_equiv, lhsExact, rhsVal]
      rfl
    simp only [body, kernel.first_primal_mismatch_loop.body, UScalar.lt_equiv, Slice.len_val, hr,
      if_true, off, bind_tc_ok, lhsRun, index_rhs rows r hr, lift, scaled, bne_iff_ne, ne_eq,
      cmp, added, ite_not]
    split <;> rfl
  have stop (r : Usize) (hr : rows.rhs.length ≤ r.val) : body r = ok (done none) := by
    simp [body, kernel.first_primal_mismatch_loop.body, UScalar.lt_equiv,
      Nat.not_lt.mpr hr]
  obtain ⟨b, ran, eqv⟩ := scan body rows.rhs.length pass step stop 0#usize
  refine ⟨b, ran, eqv.trans ?_⟩
  change (∀ j, 0 ≤ j → j < rows.rhs.length → pass j) ↔ _
  simp only [Nat.zero_le, true_implies]
  exact forall_congr' fun r => forall_congr' fun _ => rowInt_iff columns rows v d positive r

/-- On validated dimensions the extracted primal verdict terminates and accepts exactly the
shared-denominator targets satisfying all original work and curl rows. -/
theorem primal_checked (columns : Usize) (work curl : WorkCurlRows) (v : Slice I64) (d : U64)
    (width : columns.val ≤ 64) (hw : RowsValid columns work) (hc : RowsValid columns curl)
    (size : v.length = columns.val) (positive : 0 < d.val) :
    ∃ b, kernel.primal_failure columns work curl v d = ok b ∧
      (b = none ↔ JointSolution columns work curl (representedTarget v d)) := by
  obtain ⟨w, wr, wh⟩ := primal_block columns work v d width hw size positive
  obtain ⟨c, cr, ch⟩ := primal_block columns curl v d width hc size positive
  cases w <;> cases c <;> simp_all [kernel.primal_failure, JointSolution]

/-- Acceptance of the extracted primal entrypoint is equivalent to all joint rational equations. -/
theorem primal_accepts_iff (columns : Usize) (work curl : WorkCurlRows) (v : Slice I64) (d : U64)
    (width : columns.val ≤ 64) (hw : RowsValid columns work) (hc : RowsValid columns curl)
    (size : v.length = columns.val) (positive : 0 < d.val) :
    kernel.primal_failure columns work curl v d = ok none ↔
      JointSolution columns work curl (representedTarget v d) := by
  obtain ⟨_, run, eqv⟩ := primal_checked columns work curl v d width hw hc size positive
  simpa only [run, Result.ok.injEq] using eqv

private theorem column_dot (columns : Usize) (rows : WorkCurlRows) (w : Slice I64) (j : Usize)
    (valid : RowsValid columns rows) (size : w.length = rows.rhs.length) (hj : j.val < columns.val) :
    ∃ a, MaxWorkCurlSource.strided.dot rows.coefficients j columns w = ok a ∧
      a.val = colInt columns rows w j.val ∧ a.val.natAbs ≤ 2 ^ 100 := by
  have addresses (r : Nat) (hr : r < w.length) :
      j.val + r * columns.val < rows.coefficients.length := by
    rw [Nat.add_comm]
    exact row_address columns rows valid (size ▸ hr) hj
  have width : w.length ≤ 64 := size ▸ valid.rowBound
  obtain ⟨a, run, val⟩ := WorkCurlArithmetic.dot_spec rows.coefficients j columns w width addresses
  refine ⟨a, run, ?_, WorkCurlArithmetic.dot_bound _ _ _ _ width addresses run⟩
  simpa only [colInt, size, entry, weight, Nat.add_comm j.val] using val

private theorem rhs_dot (columns : Usize) (rows : WorkCurlRows) (w : Slice I64)
    (valid : RowsValid columns rows) (size : w.length = rows.rhs.length) :
    ∃ a, MaxWorkCurlSource.strided.dot rows.rhs 0#usize 1#usize w = ok a ∧
      a.val = rhsInt rows w ∧ a.val.natAbs ≤ 2 ^ 100 := by
  have addresses (r : Nat) (hr : r < w.length) :
      (0#usize : Usize).val + r * (1#usize : Usize).val < rows.rhs.length := by
    simpa only [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl,
      Nat.mul_one, Nat.zero_add, ← size] using hr
  have width : w.length ≤ 64 := size ▸ valid.rowBound
  obtain ⟨a, run, val⟩ := WorkCurlArithmetic.dot_spec rows.rhs 0#usize 1#usize w width addresses
  refine ⟨a, run, ?_, WorkCurlArithmetic.dot_bound _ _ _ _ width addresses run⟩
  simpa only [rhsInt, size, entry, weight, show (0#usize : Usize).val = 0 by rfl,
    show (1#usize : Usize).val = 1 by rfl, Nat.mul_one, Nat.zero_add] using val

private theorem dual_columns (columns : Usize) (work curl : WorkCurlRows) (y z : Slice I64)
    (hw : RowsValid columns work) (hc : RowsValid columns curl)
    (wy : y.length = work.rhs.length) (cz : z.length = curl.rhs.length) :
    ∃ b, kernel.first_dual_nonzero_column columns work.coefficients curl.coefficients y z = ok b ∧
      (b = none ↔ ∀ j < columns.val, columnPairing columns work y j +
        columnPairing columns curl z j = 0) := by
  let pass (j : Nat) := colInt columns work y j + colInt columns curl z j = 0
  let body := kernel.first_dual_nonzero_column_loop.body columns
    work.coefficients curl.coefficients y z
  have step (j : Usize) (hj : j.val < columns.val) : ∃ next : Usize, next.val = j.val + 1 ∧
      body j = ok (if pass j.val then cont next else done (some j)) := by
    obtain ⟨w, wr, wv, wb⟩ := column_dot columns work y j hw wy hj
    obtain ⟨c, cr, cv, cb⟩ := column_dot columns curl z j hc cz hj
    obtain ⟨sum, added, val⟩ := WorkCurlArithmetic.add_small w c wb cb
    obtain ⟨next, advanced, nextVal⟩ := advance j hj (by scalar_tac)
    refine ⟨next, nextVal, ?_⟩
    have cmp : sum = 0#i128 ↔ pass j.val := by
      rw [IScalar.eq_equiv, val, wv, cv]
      rfl
    simp only [body, kernel.first_dual_nonzero_column_loop.body, UScalar.lt_equiv, hj, if_true,
      wr, cr, added, bind_tc_ok, bne_iff_ne, ne_eq, cmp, advanced, ite_not]
    split <;> rfl
  have stop (j : Usize) (hj : columns.val ≤ j.val) : body j = ok (done none) := by
    simp [body, kernel.first_dual_nonzero_column_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr hj]
  obtain ⟨b, ran, eqv⟩ := scan body columns.val pass step stop 0#usize
  refine ⟨b, ran, eqv.trans ?_⟩
  change (∀ j, 0 ≤ j → j < columns.val → pass j) ↔ _
  simp only [Nat.zero_le, true_implies]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [← cast_colInt, ← cast_colInt]
  unfold pass
  norm_cast

/-- On validated dimensions the extracted dual verdict terminates and accepts exactly the signed
dual witnesses that cancel every column and have nonzero pairing with the right-hand sides. -/
theorem dual_checked (columns : Usize) (work curl : WorkCurlRows) (y z : Slice I64)
    (hw : RowsValid columns work) (hc : RowsValid columns curl)
    (wy : y.length = work.rhs.length) (cz : z.length = curl.rhs.length) :
    ∃ b, kernel.dual_failure columns work curl y z = ok b ∧
      (b = none ↔ SignedDual columns work curl y z) := by
  obtain ⟨bad, ran, accepted⟩ := dual_columns columns work curl y z hw hc wy cz
  cases bad with
  | some j =>
    refine ⟨some (.NonzeroColumn j), ?_, ?_⟩
    · simp [kernel.dual_failure, ran]
    · exact iff_of_false (by simp) (fun h => Option.some_ne_none _ (accepted.mpr h.1))
  | none =>
    obtain ⟨w, wr, wv, wb⟩ := rhs_dot columns work y hw wy
    obtain ⟨c, cr, cv, cb⟩ := rhs_dot columns curl z hc cz
    obtain ⟨sum, added, val⟩ := WorkCurlArithmetic.add_small w c wb cb
    have cmp : sum = 0#i128 ↔ rhsPairing work y + rhsPairing curl z = 0 := by
      rw [IScalar.eq_equiv, val, wv, cv, ← cast_rhsInt, ← cast_rhsInt]
      change _ = (0 : ℤ) ↔ _
      norm_cast
    have all := accepted.mp rfl
    unfold kernel.dual_failure
    simp only [ran, bind_tc_ok, wr, cr, added, cmp]
    split
    · rename_i zero
      exact ⟨_, rfl, iff_of_false (by simp) (fun h => h.2 zero)⟩
    · rename_i nonzero
      exact ⟨_, rfl, iff_of_true rfl ⟨all, nonzero⟩⟩

/-- Acceptance of the extracted dual entrypoint is equivalent to the signed cancellation test. -/
theorem dual_accepts_iff (columns : Usize) (work curl : WorkCurlRows) (y z : Slice I64)
    (hw : RowsValid columns work) (hc : RowsValid columns curl)
    (wy : y.length = work.rhs.length) (cz : z.length = curl.rhs.length) :
    kernel.dual_failure columns work curl y z = ok none ↔ SignedDual columns work curl y z := by
  obtain ⟨_, run, eqv⟩ := dual_checked columns work curl y z hw hc wy cz
  simpa only [run, Result.ok.injEq] using eqv

/-- An accepted signed dual from the extracted kernel excludes every rational target satisfying
the two blocks, including targets whose coordinates exceed the witness word sizes. -/
theorem dual_excludes (columns : Usize) (work curl : WorkCurlRows) (y z : Slice I64)
    (hw : RowsValid columns work) (hc : RowsValid columns curl)
    (wy : y.length = work.rhs.length) (cz : z.length = curl.rhs.length)
    (accept : kernel.dual_failure columns work curl y z = ok none) :
    ¬ ∃ x, JointSolution columns work curl x :=
  signedDual_excludes columns work curl y z
    ((dual_accepts_iff columns work curl y z hw hc wy cz).mp accept)

/-- Over a field, infeasibility of two simultaneous linear equations is equivalent to
a pair of signed linear functionals cancelling on all inputs and separating the data. -/
theorem work_or_certificate {k V W Z : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (T : V →ₗ[k] W) (C : V →ₗ[k] Z) (b : W) (c : Z) :
    (¬ ∃ v, T v = b ∧ C v = c) ↔
    ∃ (y : W →ₗ[k] k) (z : Z →ₗ[k] k),
      (∀ v, y (T v) + z (C v) = 0) ∧ y b + z c ≠ 0 := by
  constructor
  · intro h
    let P := T.prod C
    have hn : (b, c) ∉ LinearMap.range P := by
      rintro ⟨v, hv⟩
      exact h ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
    obtain ⟨f, hf, hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    refine ⟨f.comp (LinearMap.inl k W Z), f.comp (LinearMap.inr k W Z), ?_, ?_⟩
    · intro v
      have hm : f (P v) ∈ (LinearMap.range P).map f := ⟨P v, ⟨v, rfl⟩, rfl⟩
      rw [hp, Submodule.mem_bot] at hm
      change f (T v, 0) + f (0, C v) = 0
      simpa [← f.map_add, P] using hm
    · change f (b, 0) + f (0, c) ≠ 0
      simpa [← f.map_add] using hf
  · rintro ⟨y, z, hcheck, hne⟩ ⟨v, rfl, rfl⟩
    exact hne (hcheck v)

end Max.WorkCurlCertificate

/-- info: 'Max.WorkCurlCertificate.primal_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WorkCurlCertificate.primal_checked

/-- info: 'Max.WorkCurlCertificate.dual_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WorkCurlCertificate.dual_checked

/-- info: 'Max.WorkCurlCertificate.dual_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WorkCurlCertificate.dual_excludes

/-- info: 'Max.WorkCurlCertificate.work_or_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WorkCurlCertificate.work_or_certificate
