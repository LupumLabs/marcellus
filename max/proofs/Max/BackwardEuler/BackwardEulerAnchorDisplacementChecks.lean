import Max.BackwardEuler.BackwardEulerAnchorPowerChecks

/-! # Directed native enclosures bound the displacement at the original powers -/

namespace Max.BackwardEulerAnchorChecks

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.BackwardEulerWindowGrouped (ratioAt_read below_slice next_value scalar_add_value)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open scoped BigOperators

set_option autoImplicit false

private abbrev Totals := Std.Array Fraction 33#usize

variable {c : anchors.AnchorCertificate}

private def errorSquare (c : anchors.AnchorCertificate) (anchor i : ℕ) : ℚ :=
  (fittedAt c (i + 1) anchor - mixedMoment c anchor (degreeAt c i) (nodeCount c)) ^ 2

private def totalBound (square : ℕ → ℕ → ℚ) (rel : ℚ → ℚ → Prop) (i j : ℕ) (f : Fraction) : Prop :=
  fractionValid f ∧ rel (∑ a ∈ Finset.range i, square j a) (fractionValue f)

private def totalsBound (c : anchors.AnchorCertificate) (square : ℕ → ℕ → ℚ)
    (rel : ℚ → ℚ → Prop) (i : ℕ) (a : Totals) : Prop :=
  ∀ j < width c, ∀ f, a.val[j]? = some f → totalBound square rel i j f

/-- After processing the first columns, their totals include the current coordinate. -/
private def partialTotals (c : anchors.AnchorCertificate) (square : ℕ → ℕ → ℚ)
    (rel : ℚ → ℚ → Prop) (i k : ℕ) (a : Totals) : Prop :=
  ∀ j < width c, ∀ f, a.val[j]? = some f → totalBound square rel (if j < k then i + 1 else i) j f

private theorem partial_update {square : ℕ → ℕ → ℚ} {rel : ℚ → ℚ → Prop}
    {i : ℕ} {k : Usize} {a a' : Totals} {v : Fraction}
    (prior : partialTotals c square rel i k.val a) (write : a.update k v = ok a')
    (cur : totalBound square rel (i + 1) k.val v) : partialTotals c square rel i (k.val + 1) a' := by
  obtain ⟨rfl, inside⟩ := array_updated write
  intro j hj f slot
  by_cases equal : j = k.val
  · subst j
    rw [Std.Array.set_val_eq, List.getElem?_set_self inside, Option.some.injEq] at slot
    subst f
    simpa only [if_pos (Nat.lt_succ_self _)] using cur
  · have old : a.val[j]? = some f := by
      simpa only [Std.Array.set_val_eq, List.getElem?_set_ne (Ne.symm equal)] using slot
    have eq : (j < k.val + 1) ↔ j < k.val := by omega
    simpa only [eq] using prior j hj f old

/-- A rational model of a single coordinate's contribution to each native column total. -/
def CoordinateErrorRelation (c : anchors.AnchorCertificate) (square : ℕ → ℕ → ℚ)
    (rel : ℚ → ℚ → Prop) (coordinate : Usize) (bounds : Bounds) : Prop :=
  ∀ k : Usize, k.val < width c → ∀ {lo hi : Fraction} {fit : SignedFraction} {sq : Fraction},
    anchors.mixed_bounds c k bounds = ok (.Ok (lo, hi)) →
    signedValid fit →
    signedValue fit = fittedAt c (coordinate.val + 1) k.val →
    anchors.coordinate_error_squared fit lo hi = ok (some sq) →
    fractionValid sq ∧ rel (square k.val coordinate.val) (fractionValue sq)

private theorem accumulate_coordinate_errors_fold {square : ℕ → ℕ → ℚ} {rel : ℚ → ℚ → Prop}
    {coordinate : Usize} {bounds : Bounds} {before after : Totals}
    (add_rel : ∀ {a b x y}, rel a x → rel b y → rel (a + b) (x + y))
    (model : CoordinateErrorRelation c square rel coordinate bounds)
    (prev : totalsBound c square rel coordinate.val before)
    (run : anchors.accumulate_coordinate_errors c coordinate bounds before = ok (.Ok after)) :
    totalsBound c square rel (coordinate.val + 1) after := by
  unfold anchors.accumulate_coordinate_errors at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨row, rowRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨offset, offRun, run⟩ := bind_ok_iff.mp run
  have hw := width_value widthRun
  unfold anchors.accumulate_coordinate_errors_loop at run
  suffices partialTotals c square rel coordinate.val (width c) after by
    intro j hj f slot
    simpa only [if_pos hj] using this j hj f slot
  refine scan_values _ (fun q : Totals × Usize => q.2.val) Prod.fst (width c)
    (partialTotals c square rel coordinate.val) ?_ ?_ (by simp) ?_ run
  · rintro ⟨data, k⟩ flow inside ih step passed
    have hk : k < w := show k.val < w.val from hw ▸ inside
    simp only [anchors.accumulate_coordinate_errors_loop.body, if_pos hk] at step
    anchor_ok step pair boundRun passed
    obtain ⟨lo, hi⟩ := pair
    obtain ⟨slot, add, step⟩ := bind_ok_iff.mp step
    obtain ⟨r, fitRead, step⟩ := bind_ok_iff.mp step
    anchor_some step fit fitRun passed
    anchor_some step sq sqRun passed
    obtain ⟨f, totalRead, step⟩ := bind_ok_iff.mp step
    anchor_some step sum sr passed
    obtain ⟨updated, write, step⟩ := bind_ok_iff.mp step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨vf, ef⟩ := signed_slot fitRead fitRun
    have fitEq : signedValue fit = fittedAt c (coordinate.val + 1) k.val := by
      rw [ef, slot_value hw offRun add, next_value rowRun]
      rfl
    obtain ⟨vsq, esq⟩ := model k inside boundRun vf fitEq sqRun
    have old := ih k.val inside f (array_read totalRead)
    simp only [lt_irrefl, if_false] at old
    obtain ⟨vs, es⟩ := add_spec old.1 vsq sr
    have newBound : totalBound square rel (coordinate.val + 1) k.val sum := by
      refine ⟨vs, ?_⟩
      rw [Finset.sum_range_succ, es]
      exact add_rel old.2 esq
    refine ⟨_, rfl, next_value inc, ?_⟩
    change partialTotals c square rel coordinate.val next.val updated
    rw [next_value inc]
    exact partial_update ih write newBound
  · rintro ⟨data, k⟩ outside
    have hk : ¬ k < w := show ¬ k.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.accumulate_coordinate_errors_loop.body, if_neg hk]
  · intro j hj f slot
    simpa using prev j hj f slot

/-- Any coordinate relation preserved by addition lifts to the successful displacement totals. -/
theorem displacement_totals_fold {square : ℕ → ℕ → ℚ} {rel : ℚ → ℚ → Prop}
    (zero_rel : rel 0 0) (add_rel : ∀ {a b x y}, rel a x → rel b y → rel (a + b) (x + y))
    (model : ∀ coordinate : Usize, coordinate.val < degreeCount c → ∀ {d : U64} {bounds : Bounds},
      c.degrees.index_usize coordinate = ok d →
      anchors.node_bounds c d = ok (.Ok bounds) →
      CoordinateErrorRelation c square rel coordinate bounds)
    {out : Totals} (run : anchors.displacement_totals c = ok (.Ok out)) :
    ∀ k < width c, ∀ f, out.val[k]? = some f →
      fractionValid f ∧ rel (∑ i ∈ Finset.range (degreeCount c), square k i) (fractionValue f) := by
  unfold anchors.displacement_totals at run
  obtain ⟨zero, zr, run⟩ := bind_ok_iff.mp run
  unfold anchors.displacement_totals_loop at run
  refine scan_values _ (fun q : Totals × Usize => q.2.val) Prod.fst (degreeCount c)
    (totalsBound c square rel) ?_ ?_ (by simp) ?_ run
  · rintro ⟨data, i⟩ flow inside ih step passed
    simp only [anchors.displacement_totals_loop.body, if_pos ((below_slice c.degrees i).mpr inside)] at step
    anchor_ok step data' updated passed
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    refine ⟨_, rfl, next_value inc, ?_⟩
    change totalsBound c square rel next.val data'
    rw [next_value inc]
    unfold anchors.accumulate_displacement at updated
    obtain ⟨d, read, updated⟩ := bind_ok_iff.mp updated
    obtain ⟨bounds | _, boundRun, updated⟩ := bind_ok_iff.mp updated
    swap
    · cases updated
    exact accumulate_coordinate_errors_fold add_rel (model i inside read boundRun) ih updated
  · rintro ⟨data, i⟩ outside
    simp only [anchors.displacement_totals_loop.body, if_neg ((below_slice c.degrees i).not.mpr (Nat.not_lt.mpr outside))]
  · intro j _ f slot
    simp only [Std.Array.repeat_val, List.getElem?_replicate] at slot
    split at slot
    · cases slot
      obtain ⟨valid, valEq⟩ := whole_spec zr
      simp [totalBound, valid, valEq, zero_rel]
    · cases slot

private theorem displacement_totals_spec {out : Totals} (run : anchors.displacement_totals c = ok (.Ok out)) :
    totalsBound c (errorSquare c) (· ≤ ·) (degreeCount c) out := by
  refine displacement_totals_fold le_rfl (fun l h => add_le_add l h) ?_ run
  intro coordinate _ d bounds degreeRead nodeRun k _ lo hi fit sq mixedRun vf fitEq sqRun
  have bound := node_bounds_spec nodeRun
  rw [← degreeAt_read degreeRead] at bound
  obtain ⟨valid, le⟩ := coordinate_error_squared_spec vf (mixed_bounds_spec bound mixedRun) sqRun
  exact ⟨valid, by simpa only [fitEq, errorSquare] using le⟩

private theorem check_displacement_totals_spec {out : Totals} {tol : Fraction}
    (vt : fractionValid tol) (totals : totalsBound c (errorSquare c) (· ≤ ·) (degreeCount c) out)
    (run : anchors.check_displacement_totals c tol out = ok (.Ok ())) :
    ∀ k < width c, (∑ i ∈ Finset.range (degreeCount c), errorSquare c k i) ≤ fractionValue tol := by
  unfold anchors.check_displacement_totals at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  have hw := width_value widthRun
  unfold anchors.check_displacement_totals_loop at run
  refine scan_all _ (width c) _ ?_ ?_ run
  · intro k flow inside step passed
    have hk : k < w := show k.val < w.val from hw ▸ inside
    simp only [anchors.check_displacement_totals_loop.body, if_pos hk] at step
    obtain ⟨f, read, step⟩ := bind_ok_iff.mp step
    obtain ⟨b, br, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨vf, le⟩ := totals k.val inside f (array_read read)
    exact ⟨_, rfl, next_value inc, le.trans ((le_spec vf vt br).mp rfl)⟩
  · intro k outside
    have hk : ¬ k < w := show ¬ k.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.check_displacement_totals_loop.body, if_neg hk]

/-- Every fitted column is within the checked radius bound at the submitted nodes' exact powers. -/
theorem check_displacements_spec {radiusSquared : Fraction} (valid : fractionValid radiusSquared)
    (run : anchors.check_displacements radiusSquared c = ok (.Ok ())) :
    ∀ k, (∑ i : Fin (degreeCount c),
      ((decoded c).fitted i.succ k - ∑ j, (decoded c).mix j k * node c j ^ degree c i) ^ 2) ≤
        fractionValue radiusSquared / 4 := by
  unfold anchors.check_displacements at run
  obtain ⟨four, fr, run⟩ := bind_ok_iff.mp run
  obtain ⟨_ | tol, tr, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨totals | _, totalsRun, finalRun⟩ := bind_ok_iff.mp run
  swap
  · cases finalRun
  obtain ⟨vf, ef⟩ := whole_spec fr
  obtain ⟨vt, et⟩ := div_spec valid vf tr
  have valEq : fractionValue tol = fractionValue radiusSquared / 4 := by simp [et, ef]
  intro k
  have le := check_displacement_totals_spec vt (displacement_totals_spec totalsRun) finalRun k.val k.isLt
  rw [← valEq]
  apply le_trans _ le
  apply le_of_eq
  calc
    _ = ∑ i : Fin (degreeCount c), errorSquare c k.val i.val := by
      apply Finset.sum_congr rfl
      intro i _
      have moment := Fin.sum_univ_eq_sum_range (fun j => mixAt c j k.val * nodeAt c j ^ degreeAt c i.val)
        (nodeCount c)
      change (fittedAt c (i.val + 1) k.val - ∑ j : Fin (nodeCount c), mixAt c j.val k.val * nodeAt c j.val ^ degreeAt c i.val) ^ 2 = _
      rw [moment]
      rfl
    _ = _ := Fin.sum_univ_eq_sum_range (errorSquare c k.val) (degreeCount c)

private theorem check_linear_displacement_bounds_spec {tolerance : Fraction} {bounds : Bounds}
    {d : ℕ} (valid : fractionValid tolerance) (nodes : nodeEnclosures c d bounds)
    (run : anchors.check_linear_displacement_bounds c tolerance bounds = ok (.Ok ())) :
    ∀ k < 2, |signedAt c.fitted (2 + k) - mixedMoment c k d (nodeCount c)| ≤ fractionValue tolerance := by
  unfold anchors.check_linear_displacement_bounds anchors.check_linear_displacement_bounds_loop at run
  refine scan_all _ 2 _ ?_ ?_ run
  · intro anchor flow inside step passed
    have slotInside : anchor < 2#usize := inside
    simp only [anchors.check_linear_displacement_bounds_loop.body, if_pos slotInside] at step
    anchor_ok step pair mixedRun passed
    obtain ⟨lower, upper⟩ := pair
    obtain ⟨slot, slotRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨raw, read, step⟩ := bind_ok_iff.mp step
    anchor_some step fitted fitRun passed
    obtain ⟨lo, unsignedLo, step⟩ := bind_ok_iff.mp step
    anchor_some step fromLo fromLoRun passed
    obtain ⟨hi, unsignedHi, step⟩ := bind_ok_iff.mp step
    anchor_some step fromHi fromHiRun passed
    obtain ⟨distLo, absLo, step⟩ := bind_ok_iff.mp step
    obtain ⟨_, compareLo, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨distHi, absHi, step⟩ := bind_ok_iff.mp step
    obtain ⟨_, compareHi, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨loValid, hiValid, lowerBound, upperBound⟩ := mixed_bounds_spec nodes mixedRun
    obtain ⟨fitValid, fitValue⟩ := signed_slot read fitRun
    obtain ⟨unsignedLoValid, unsignedLoValue⟩ := signed_from_unsigned_spec loValid unsignedLo
    obtain ⟨unsignedHiValid, unsignedHiValue⟩ := signed_from_unsigned_spec hiValid unsignedHi
    obtain ⟨fromLoValid, fromLoValue⟩ := signed_sub_spec fitValid unsignedLoValid fromLoRun
    obtain ⟨fromHiValid, fromHiValue⟩ := signed_sub_spec unsignedHiValid fitValid fromHiRun
    obtain ⟨distLoValid, distLoValue⟩ := signed_abs_spec fromLoValid absLo
    obtain ⟨distHiValid, distHiValue⟩ := signed_abs_spec fromHiValid absHi
    have loBound := (le_spec distLoValid valid compareLo).mp rfl
    have hiBound := (le_spec distHiValid valid compareHi).mp rfl
    rw [distLoValue, fromLoValue, unsignedLoValue] at loBound
    rw [distHiValue, fromHiValue, unsignedHiValue] at hiBound
    have slotEq : slot.val = 2 + anchor.val := scalar_add_value slotRun
    refine ⟨next, rfl, next_value inc, ?_⟩
    rw [← slotEq, ← fitValue]
    refine abs_le.mpr ⟨?_, (sub_le_sub_left lowerBound _).trans ((le_abs_self _).trans loBound)⟩
    have fromUpper := (sub_le_sub_right upperBound (signedValue fitted)).trans ((le_abs_self _).trans hiBound)
    linarith only [fromUpper]
  · intro anchor outside
    have stop : ¬ anchor < 2#usize := Nat.not_lt.mpr outside
    simp only [anchors.check_linear_displacement_bounds_loop.body, if_neg stop]

/-- Checking both endpoint distances against half the radius gives the
ordinary squared displacement bound for a single moment. -/
theorem check_linear_displacements_spec {radius : Fraction} (valid : fractionValid radius)
    (one : degreeCount c = 1) (run : anchors.check_linear_displacements radius c = ok (.Ok ())) :
    ∀ k, (∑ i : Fin (degreeCount c),
      ((decoded c).fitted i.succ k - ∑ j, (decoded c).mix j k * node c j ^ degree c i) ^ 2) ≤
        fractionValue radius ^ 2 / 4 := by
  unfold anchors.check_linear_displacements at run
  obtain ⟨two, twoRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨_ | tolerance, toleranceRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨d, degreeRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨bounds | _, boundsRun, run⟩ := bind_ok_iff.mp run
  swap
  · cases run
  obtain ⟨twoValid, twoValue⟩ := whole_spec twoRun
  obtain ⟨toleranceValid, toleranceValue⟩ := div_spec valid twoValid toleranceRun
  have checked := check_linear_displacement_bounds_spec toleranceValid (node_bounds_spec boundsRun) run
  have widthEq : width c = 2 := by change degreeCount c + 1 = 2; omega
  intro k
  rw [single_degree_sum one]
  let i : Fin (degreeCount c) := ⟨0, by omega⟩
  let diff := (decoded c).fitted i.succ k - ∑ j, (decoded c).mix j k * node c j ^ degree c i
  have bound : |diff| ≤ fractionValue tolerance := by
    change |signedAt c.fitted (1 * width c + k.val) -
      ∑ j : Fin (nodeCount c), mixAt c j.val k.val * nodeAt c j.val ^ degreeAt c 0| ≤ _
    have atZero : degreeAt c 0 = d.val := degreeAt_read degreeRun
    rw [widthEq, one_mul, atZero,
      Fin.sum_univ_eq_sum_range (fun j => mixAt c j k.val * nodeAt c j ^ d.val)]
    exact checked k.val (widthEq ▸ k.isLt)
  change diff ^ 2 ≤ _
  calc
    _ = |diff| ^ 2 := (sq_abs _).symm
    _ ≤ fractionValue tolerance ^ 2 := pow_le_pow_left₀ (abs_nonneg _) bound 2
    _ = _ := by
      rw [toleranceValue, twoValue]
      change (fractionValue radius / 2) ^ 2 = _
      ring

end Max.BackwardEulerAnchorChecks
