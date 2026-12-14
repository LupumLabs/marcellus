import Navier.UnitSignCapture.Correctness

/-! Soundness of the emitted weighted-square verifier for the three unit-interval sign claims.

A weighted certificate is `K p = u^α (1 − u)^β S² R` with `R = E + Σ weight · multiplier · F²`,
`K > 0`, `S ≠ 0`, `E ≥ 0`, nonnegative weights and multipliers among `1`, `u`, `1 − u`,
`u (1 − u)`. On `[0, 1]` every term is nonnegative, so `R ≥ E` there; that bound and the
identity are all the soundness theorems use. Degree caps and the term cap bound work only.
`S ≠ 0` is required on every claim, as in both Lean weighted languages
(`verify_weighted_root_nonzero`). -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial

set_option autoImplicit false

/-- The real value of stored words. -/
noncomputable def wordsValue (a : Words) (u : ℝ) : ℝ := (toPoly a).eval₂ (Int.castRingHom ℝ) u

/-- The offset each claim requires: `E ≥ 0`, and `E > 0` for the strict claims. -/
def OffsetOk : kernel.UnitSignClaim → ℤ → Prop
  | .Nonnegative, offset => 0 ≤ offset
  | .Positive, offset => 0 < offset
  | .FirstContact, offset => 0 < offset

theorem orders_spec (multiplier : kernel.UnitMultiplier) :
    ∃ left right : Usize, kernel.left_order_of multiplier = ok left ∧
      kernel.right_order_of multiplier = ok right ∧ left.val ≤ 1 ∧ right.val ≤ 1 := by
  cases multiplier <;> exact ⟨_, _, rfl, rfl, by simp, by simp⟩

private theorem constant_root (root : Slice I128) : ∃ b : Bool,
    (if Slice.len root = 1#usize then
        (do let i1 ← Slice.index_usize root 0#usize; ok (i1 != 0#i128))
      else ok false) = ok b ∧ (b = true → ∃ c : I128, root.val = [c] ∧ c.val ≠ 0) := by
  by_cases one : Slice.len root = 1#usize
  · rw [if_pos one]
    have length : root.val.length = 1 := by
      have := congrArg UScalar.val one
      rwa [Slice.len_val] at this
    obtain ⟨c, listIs⟩ := List.length_eq_one_iff.mp length
    obtain ⟨x, read, xIs⟩ := spec_imp_exists
      (Slice.index_usize_spec root 0#usize (by simp [Slice.length, length]))
    refine ⟨x != 0#i128, by simp [read], ?_⟩
    intro nonzero
    refine ⟨c, listIs, ?_⟩
    have xc : x = c := by simp [xIs, listIs]
    intro zero
    apply (bne_iff_ne.mp nonzero)
    exact IScalar.val_eq_imp _ _ (by rw [xc, zero, val_zero])
  · exact ⟨false, by simp [one], by simp⟩

private theorem usize_zero {x : Usize} (zero : ¬(x != 0#usize) = true) : x.val = 0 := by
  have := not_not.mp (mt bne_iff_ne.mpr zero)
  rw [this]
  rfl

/-- Some coefficient of the slice is nonzero, so its polynomial is not zero. -/
def RootNonzero (root : Slice I128) : Prop := ∃ i : Fin root.val.length, (root.val[i]).val ≠ 0

private theorem rootNonzero_of_constant {root : Slice I128}
    (rooted : ∃ c : I128, root.val = [c] ∧ c.val ≠ 0) : RootNonzero root := by
  obtain ⟨c, listIs, nonzero⟩ := rooted
  have length : 0 < root.val.length := by rw [listIs]; simp
  refine ⟨⟨0, length⟩, ?_⟩
  simpa [listIs] using nonzero

/-- A `false` answer of the zero test names a nonzero coefficient. -/
theorem is_zero_slice_spec (s : Slice I128) :
    kernel.is_zero_slice s ⦃ b => b = false → RootNonzero s ⦄ := by
  unfold kernel.is_zero_slice kernel.is_zero_slice_loop
  apply loop.spec_decr_nat
    (measure := fun k : Usize => s.length - k.val)
    (inv := fun k : Usize => k.val ≤ s.length)
  · intro k bounded
    simp only [kernel.is_zero_slice_loop.body]
    by_cases running : k < Slice.len s
    · rw [if_pos running]
      have below : k.val < s.length := by
        have := (UScalar.lt_equiv k (Slice.len s)).1 running
        rwa [Slice.len_val] at this
      obtain ⟨x, read, xIs⟩ := spec_imp_exists (Slice.index_usize_spec s k below)
      simp only [read, bind_tc_ok]
      by_cases nonzero : x != 0#i128
      · simp only [nonzero, if_true, spec_ok]
        intro _
        refine ⟨⟨k.val, below⟩, ?_⟩
        intro zero
        apply bne_iff_ne.mp nonzero
        apply IScalar.val_eq_imp
        rw [val_zero, xIs]
        exact zero
      · rw [if_neg nonzero]
        obtain ⟨next, nextCall, _⟩ := spec_imp_exists
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have nextIs : next.val = k.val + 1 := by scalar_tac
        simp only [nextCall, bind_tc_ok, spec_ok]
        exact ⟨by omega, by omega⟩
    · rw [if_neg running]
      simp
  · simp

/-- Acceptance of the shape gives the claim's shape and offset, and a nonzero root unless the
root exceeds the coefficient cap, which loading refuses later. -/
theorem check_weighted_shape_spec (claim : kernel.UnitSignClaim) (left right : Usize)
    (root : Slice I128) (offset : I128) :
    kernel.check_weighted_shape claim left right root offset ⦃ r => r = .Ok () →
      ShapeOk claim left.val right.val root ∧ OffsetOk claim offset.val ∧
        (root.length ≤ 33 → RootNonzero root) ⦄ := by
  obtain ⟨b, call, rooted⟩ := constant_root root
  unfold kernel.check_weighted_shape
  dsimp only
  rw [call, bind_tc_ok]
  match claim with
  | .Nonnegative =>
    have offsetOf (below : ¬ offset.val < 0) : OffsetOk .Nonnegative offset.val := by
      simp only [OffsetOk]
      omega
    have shapeOk : ShapeOk .Nonnegative left.val right.val root := trivial
    by_cases capped : Slice.len root ≤ kernel.N
    · rw [if_pos capped]
      obtain ⟨zero, zeroCall, zeroPost⟩ := spec_imp_exists (is_zero_slice_spec root)
      simp only [zeroCall, bind_tc_ok]
      cases zero with
      | true => simp
      | false =>
      have nonzero := zeroPost rfl
      by_cases below : offset.val < 0
      · simp [below]
      · simp [below, shapeOk, offsetOf below, nonzero]
    · rw [if_neg capped]
      have long : 33 < root.length := by
        have := (UScalar.le_equiv (Slice.len root) kernel.N).not.1 capped
        rw [Slice.len_val, N_eq] at this
        simp at this
        exact this
      have notFits : ¬ root.val.length ≤ 33 := by
        have : 33 < root.val.length := long
        omega
      by_cases below : offset.val < 0
      · simp [below]
      · simp [below, shapeOk, offsetOf below, notFits]
  | .Positive =>
    by_cases leftZero : left != 0#usize
    · simp [leftZero]
    by_cases rightZero : right != 0#usize
    · simp [leftZero, rightZero]
    by_cases rootOk : b = true
    · simp only [leftZero, rightZero, rootOk, if_true]
      by_cases below : offset.val < 1
      · simp [below]
      · have offsetOk : OffsetOk .Positive offset.val := by
          simp only [OffsetOk]
          omega
        have shapeOk : ShapeOk .Positive left.val right.val root :=
          ⟨usize_zero leftZero, usize_zero rightZero, rooted rootOk⟩
        have nonzero := rootNonzero_of_constant (rooted rootOk)
        simp [below, shapeOk, offsetOk, nonzero]
    · simp [leftZero, rightZero, rootOk]
  | .FirstContact =>
    by_cases leftZero : left != 0#usize
    · simp [leftZero]
    by_cases rightZero : right = 0#usize
    · simp [leftZero, rightZero]
    by_cases rootOk : b = true
    · simp only [leftZero, rightZero, rootOk, if_false, if_true]
      by_cases below : offset.val < 1
      · simp [below]
      · have offsetOk : OffsetOk .FirstContact offset.val := by
          simp only [OffsetOk]
          omega
        have rightPos : 0 < right.val := by
          have := (UScalar.eq_equiv right 0#usize).not.1 rightZero
          simp at this
          omega
        have shapeOk : ShapeOk .FirstContact left.val right.val root :=
          ⟨usize_zero leftZero, rightPos, rooted rootOk⟩
        have nonzero := rootNonzero_of_constant (rooted rootOk)
        simp [below, shapeOk, offsetOk, nonzero]
    · simp [leftZero, rightZero, rootOk]

theorem larger_spec (left right : Usize) :
    ∃ m : Usize, kernel.larger left right = ok m ∧ left.val ≤ m.val ∧ right.val ≤ m.val ∧
      (m.val = left.val ∨ m.val = right.val) := by
  unfold kernel.larger
  by_cases less : left < right
  · exact ⟨right, if_pos less, by scalar_tac, le_rfl, Or.inr rfl⟩
  · exact ⟨left, if_neg less, le_rfl, by scalar_tac, Or.inl rfl⟩

theorem degree_of_spec (poly : Array I128 33#usize) :
    kernel.degree_of poly ⦃ d => d.val ≤ 32 ⦄ := by
  unfold kernel.degree_of kernel.degree_of_loop
  apply loop.spec_decr_nat
    (measure := fun state : Usize × Usize => 33 - state.2.val)
    (inv := fun state : Usize × Usize => state.2.val ≤ 33 ∧ state.1.val ≤ 32)
  · rintro ⟨degree, k⟩ ⟨bounded, small⟩
    dsimp only at bounded small
    simp only [kernel.degree_of_loop.body, N_eq]
    by_cases running : k < 33#usize
    · rw [if_pos running]
      have inside : k.val < 33 := by scalar_tac
      obtain ⟨x, read, _⟩ := spec_imp_exists
        (Array.index_usize_spec poly k (by simp; exact inside))
      simp only [read, bind_tc_ok]
      obtain ⟨nonzero, nonzeroCall, nonzeroLe⟩ : ∃ n : Usize,
          (if x != 0#i128 then ok k else ok 0#usize) = ok n ∧ n.val ≤ 32 := by
        by_cases zero : x != 0#i128
        · exact ⟨k, if_pos zero, by omega⟩
        · exact ⟨0#usize, if_neg zero, by simp⟩
      rw [nonzeroCall, bind_tc_ok]
      obtain ⟨m, mCall, _, _, mIs⟩ := larger_spec degree nonzero
      obtain ⟨next, nextCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = k.val + 1 := by scalar_tac
      simp only [mCall, nextCall, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · rw [if_neg running]
      simp only [spec_ok]
      exact small
  · exact ⟨by simp, by simp⟩

/-- The term loop accepts only nonnegative weights, and its degree bound fits `2 · 32 + 2`. -/
theorem check_terms_spec (terms : Slice kernel.UnitSquareTerm) :
    kernel.check_terms terms ⦃ r => ∀ d, r = .Ok d → d.val ≤ 66 ∧
      ∀ i (inside : i < terms.val.length), 0 ≤ (terms.val[i]'inside).weight.val ⦄ := by
  unfold kernel.check_terms
  by_cases many : Slice.len terms > kernel.UNIT_SIGN_MAX_TERMS
  · simp [many]
  rw [if_neg many]
  unfold kernel.check_terms_loop
  apply loop.spec_decr_nat
    (measure := fun state : Usize × Usize => terms.length - state.2.val)
    (inv := fun state : Usize × Usize => state.2.val ≤ terms.length ∧ state.1.val ≤ 66 ∧
      ∀ i (inside : i < terms.val.length), i < state.2.val →
        0 ≤ (terms.val[i]'inside).weight.val)
  · rintro ⟨degree, i⟩ ⟨bounded, small, weights⟩
    dsimp only at bounded small weights
    simp only [kernel.check_terms_loop.body]
    by_cases running : i < Slice.len terms
    · rw [if_pos running]
      have below : i.val < terms.length := by
        have := (UScalar.lt_equiv i (Slice.len terms)).1 running
        rwa [Slice.len_val] at this
      obtain ⟨term, read, termIs⟩ := spec_imp_exists (Slice.index_usize_spec terms i below)
      simp only [read, bind_tc_ok]
      by_cases negative : term.weight < 0#i128
      · simp [negative]
      rw [if_neg negative]
      have nonneg : 0 ≤ term.weight.val := by
        have := (IScalar.lt_equiv term.weight 0#i128).not.1 negative
        rw [val_zero] at this
        omega
      obtain ⟨left, right, leftCall, rightCall, leftLe, rightLe⟩ := orders_spec term.multiplier
      simp only [leftCall, rightCall, bind_tc_ok]
      obtain ⟨d, degreeCall, degreeLe⟩ := spec_imp_exists (degree_of_spec term.square)
      obtain ⟨twice, twiceCall, _⟩ := spec_imp_exists
        (Usize.mul_spec (x := 2#usize) (y := d) (by scalar_tac))
      obtain ⟨plusLeft, plusLeftCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := twice) (y := left) (by scalar_tac))
      obtain ⟨plusRight, plusRightCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := plusLeft) (y := right) (by scalar_tac))
      have termLe : plusRight.val ≤ 66 := by scalar_tac
      obtain ⟨m, mCall, _, _, mIs⟩ := larger_spec degree plusRight
      obtain ⟨next, nextCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = i.val + 1 := by scalar_tac
      simp only [degreeCall, twiceCall, plusLeftCall, plusRightCall, mCall, nextCall, bind_tc_ok,
        spec_ok]
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      intro j inside before
      by_cases last : j = i.val
      · subst last
        have same : terms.val[i.val]'inside = term := termIs.symm
        rw [same]
        exact nonneg
      · exact weights j inside (by omega)
    · rw [if_neg running]
      simp only [spec_ok]
      intro d same
      cases same
      have finished : terms.length ≤ i.val := by
        have := (UScalar.lt_equiv i (Slice.len terms)).not.1 running
        rw [Slice.len_val] at this
        omega
      exact ⟨small, fun j inside => weights j inside (by
        have : terms.length = terms.val.length := rfl
        omega)⟩
  · exact ⟨by simp, by simp, by simp⟩

/-- The coefficient `k` of a padded input array, zero beyond it. -/
def arrayCoef (a : Array I128 33#usize) (k : ℕ) : ℤ := ((a.val[k]?).getD 0#i128).val

/-- `widen` converts every coefficient to its canonical word. -/
theorem widen_spec (a : Array I128 33#usize) :
    kernel.widen a ⦃ r => (∀ k, coef r k = arrayCoef a k) ∧ Canon r ⦄ := by
  unfold kernel.widen kernel.widen_loop
  apply loop.spec_decr_nat
    (measure := fun state : Words × Usize => 33 - state.2.val)
    (inv := fun state : Words × Usize => state.2.val ≤ 33 ∧
      (∀ k, coef state.1 k = if k < state.2.val then arrayCoef a k else 0) ∧ Canon state.1)
  · rintro ⟨out, k⟩ ⟨bounded, filled, canon⟩
    dsimp only at bounded filled canon
    simp only [kernel.widen_loop.body, N_eq]
    by_cases running : k < 33#usize
    · rw [if_pos running]
      have inside : k.val < 33 := by scalar_tac
      obtain ⟨x, read, value⟩ := spec_imp_exists
        (Array.index_usize_spec a k (by simp; exact inside))
      obtain ⟨next, nextCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = k.val + 1 := by scalar_tac
      simp only [read, word_from_i128_eq, update_words out k (ofI128 x) inside, nextCall,
        bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_, canon_set canon k (canonical_ofI128 x) inside⟩, by omega⟩
      intro i
      rw [coef_set out k (ofI128 x) i inside, nextIs]
      split_ifs with same before before
      · have bound : k.val < a.val.length := by rw [a.length_eq]; exact inside
        rw [← same, wval_ofI128, value, arrayCoef, List.getElem?_eq_getElem bound]
        rfl
      · omega
      · rw [filled i, if_pos (by omega)]
      · rw [filled i, if_neg (by omega)]
    · rw [if_neg running]
      simp only [spec_ok]
      have finished : k.val = 33 := by scalar_tac
      refine ⟨fun i => ?_, canon⟩
      rw [filled i]
      split_ifs with before
      · rfl
      · have bound : a.val.length ≤ i := by rw [a.length_eq]; simp; omega
        rw [arrayCoef, List.getElem?_eq_none bound]
        rfl
  · refine ⟨by simp, ?_, canon_repeat⟩
    intro k
    simp [coef_repeat]

/-- One term `weight · u^l (1 − u)^r · F²` is nonnegative on `[0, 1]`. -/
private theorem term_nonneg (square weight value : Words) (w : ℤ) (left right : ℕ)
    (weightIs : toPoly weight = C w) (nonneg : 0 ≤ w)
    (valueIs : toPoly value = toPoly square ^ 2 * toPoly weight * (1 - X) ^ right * X ^ left)
    (u : ℝ) (member : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ wordsValue value u := by
  have one : 0 ≤ 1 - u := by linarith [member.2]
  have zero : 0 ≤ u := member.1
  have w' : (0 : ℝ) ≤ w := by exact_mod_cast nonneg
  rw [wordsValue, valueIs, weightIs]
  simp only [eval₂_mul, eval₂_pow, eval₂_C, eval₂_sub, eval₂_one, eval₂_X]
  simp only [eq_intCast]
  positivity

/-- The emitted term loop computes a core with `R ≥ E` on `[0, 1]`, given the weights that
`check_terms` accepted. -/
theorem weighted_core_spec (offset : I128) (terms : Slice kernel.UnitSquareTerm)
    (weights : ∀ i (inside : i < terms.val.length), 0 ≤ (terms.val[i]'inside).weight.val) :
    kernel.weighted_core offset terms ⦃ r => ∀ sum, r = .Ok sum →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, (offset.val : ℝ) ≤ wordsValue sum u ⦄ := by
  unfold kernel.weighted_core
  simp only [word_from_i128_eq, update_words _ 0#usize _ (by simp), bind_tc_ok]
  unfold kernel.weighted_core_loop
  apply loop.spec_decr_nat
    (measure := fun state : Words × Usize => terms.length - state.2.val)
    (inv := fun state : Words × Usize => state.2.val ≤ terms.length ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, (offset.val : ℝ) ≤ wordsValue state.1 u)
  · rintro ⟨sum, i⟩ ⟨bounded, lower⟩
    dsimp only at bounded lower
    simp only [kernel.weighted_core_loop.body]
    by_cases running : i < Slice.len terms
    · rw [if_pos running]
      have below : i.val < terms.length := by
        have := (UScalar.lt_equiv i (Slice.len terms)).1 running
        rwa [Slice.len_val] at this
      obtain ⟨term, read, termIs⟩ := spec_imp_exists (Slice.index_usize_spec terms i below)
      have nonneg : 0 ≤ term.weight.val := by
        have := weights i.val below
        have same : terms.val[i.val]'below = term := termIs.symm
        rwa [same] at this
      simp only [read, word_from_i128_eq, update_words _ 0#usize _ (by simp), bind_tc_ok]
      obtain ⟨left, right, leftCall, rightCall, _, _⟩ := orders_spec term.multiplier
      simp only [leftCall, rightCall, bind_tc_ok]
      obtain ⟨square, widenCall, _⟩ := spec_imp_exists (widen_spec term.square)
      simp only [widenCall, bind_tc_ok]
      obtain ⟨o, productCall, productPost⟩ := spec_imp_exists
        (product_spec square ((Array.repeat 33#usize kernel.ZERO).set 0#usize
          (ofI128 term.weight)) left right)
      rw [productCall, bind_tc_ok]
      cases o with
      | none => simp
      | some value =>
      obtain ⟨o, stepCall, stepPost⟩ := spec_imp_exists
        (step_spec sum kernel.ONE kernel.ZERO kernel.ONE value)
      simp only [stepCall, bind_tc_ok]
      cases o with
      | none => simp
      | some next =>
      obtain ⟨nextI, nextCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have nextIs : nextI.val = i.val + 1 := by scalar_tac
      simp only [nextCall, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro u member
      have added : wordsValue next u = wordsValue sum u + wordsValue value u := by
        rw [wordsValue, wordsValue, wordsValue, stepPost next rfl]
        simp only [wval_ZERO, wval_ONE, map_zero, map_one, zero_mul, add_zero, mul_one, one_mul,
          eval₂_add]
      have term := term_nonneg square _ value term.weight.val left.val right.val
        (by rw [toPoly_single, wval_ofI128]) nonneg (productPost value rfl) u member
      rw [added]
      linarith [lower u member]
    · rw [if_neg running]
      simp only [spec_ok]
      intro c same
      cases same
      exact lower
  · refine ⟨by simp, ?_⟩
    intro u _
    rw [wordsValue, toPoly_single, eval₂_C, wval_ofI128]
    simp

/-- What an accepted weighted certificate establishes about the slices it read. -/
structure WeightedAccepted (claim : kernel.UnitSignClaim) (p : Slice I128)
    (cert : kernel.UnitWeightedCertificate) : Prop where
  scale : 0 < cert.scale.val
  core : ∃ R : ℝ → ℝ, (∀ u ∈ Set.Icc (0 : ℝ) 1, (cert.offset.val : ℝ) ≤ R u) ∧
    ∀ u : ℝ, (cert.scale.val : ℝ) * sliceValue p u =
      sliceValue cert.root u ^ 2 * R u * (1 - u) ^ cert.right_order.val * u ^ cert.left_order.val
  shape : ShapeOk claim cert.left_order.val cert.right_order.val cert.root
  offset : OffsetOk claim cert.offset.val
  root : RootNonzero cert.root

/-- The emitted weighted verifier accepts only certificates whose identity, core bound, shape,
offset and nonzero root hold, and its proof token records the claim. -/
theorem verify_weighted_spec (claim : kernel.UnitSignClaim) (p : Slice I128)
    (cert : kernel.UnitWeightedCertificate) :
    kernel.verify_weighted_unit_sign claim p cert ⦃ r => ∀ proof, r = .Ok proof →
      proof.claim = claim ∧ proof.polynomial = p ∧ WeightedAccepted claim p cert ⦄ := by
  unfold kernel.verify_weighted_unit_sign
  obtain ⟨r, shapeCall, shapePost⟩ := spec_imp_exists
    (check_weighted_shape_spec claim cert.left_order cert.right_order cert.root cert.offset)
  rw [shapeCall, bind_tc_ok]
  cases r with
  | Err e => simp
  | Ok accepted =>
  obtain ⟨shape, offset, rootNonzeroOf⟩ := shapePost rfl
  simp only
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec p)
  rw [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some pw =>
  obtain ⟨fitsP, sameP, _⟩ := loadPost
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec cert.root)
  simp only [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some rootw =>
  obtain ⟨fitsR, sameR, _⟩ := loadPost
  obtain ⟨r, termsCall, termsPost⟩ := spec_imp_exists (check_terms_spec cert.terms)
  simp only [termsCall, bind_tc_ok]
  cases r with
  | Err e => simp
  | Ok degree =>
  obtain ⟨degreeLe, weights⟩ := termsPost degree rfl
  simp only
  by_cases nonpositive : cert.scale <= 0#i128
  · simp [nonpositive]
  rw [if_neg nonpositive]
  have scalePos : 0 < cert.scale.val := by scalar_tac
  obtain ⟨rootDeg, rootDegCall, rootDegVal⟩ := spec_imp_exists
    (formal_degree_spec (Slice.len cert.root))
  rw [Slice.len_val] at rootDegVal
  simp only [rootDegCall, bind_tc_ok]
  by_cases leftBig : cert.left_order > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [leftBig]
  rw [if_neg leftBig]
  by_cases rightBig : cert.right_order > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [rightBig]
  rw [if_neg rightBig]
  have leftLe : cert.left_order.val ≤ 32 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE cert.left_order).not.1 leftBig
    rw [max_degree_val] at this
    omega
  have rightLe : cert.right_order.val ≤ 32 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE cert.right_order).not.1 rightBig
    rw [max_degree_val] at this
    omega
  have rootDegLe : rootDeg.val ≤ 32 := by
    have : cert.root.val.length ≤ 33 := fitsR
    omega
  obtain ⟨i1, c1, _⟩ := spec_imp_exists
    (Usize.add_spec (x := cert.left_order) (y := cert.right_order) (by scalar_tac))
  obtain ⟨i2, c2, _⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := rootDeg) (by scalar_tac))
  obtain ⟨i3, c3, _⟩ := spec_imp_exists (Usize.add_spec (x := i1) (y := i2) (by scalar_tac))
  obtain ⟨i4, c4, _⟩ := spec_imp_exists (Usize.add_spec (x := i3) (y := degree) (by scalar_tac))
  simp only [c1, c2, c3, c4, bind_tc_ok]
  by_cases total : i4 > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [total]
  rw [if_neg total]
  simp only [word_from_i128_eq, bind_tc_ok]
  obtain ⟨o, scaledCall, scaledPost⟩ := spec_imp_exists
    (step_spec pw (ofI128 cert.scale) kernel.ZERO kernel.ZERO (Array.repeat 33#usize kernel.ZERO))
  rw [scaledCall, bind_tc_ok]
  cases o with
  | none => simp
  | some scaled =>
  obtain ⟨r, coreCall, corePost⟩ := spec_imp_exists
    (weighted_core_spec cert.offset cert.terms weights)
  simp only [coreCall, bind_tc_ok]
  cases r with
  | Err term => simp
  | Ok sum =>
  obtain ⟨o, productCall, productPost⟩ := spec_imp_exists
    (product_spec rootw sum cert.left_order cert.right_order)
  simp only [productCall, bind_tc_ok]
  cases o with
  | none => simp
  | some certified =>
  obtain ⟨o, differenceCall, differencePost⟩ := spec_imp_exists
    (first_difference_spec scaled certified)
  simp only [differenceCall, bind_tc_ok]
  cases o with
  | some coefficient => simp
  | none =>
  simp only [spec_ok]
  intro proof same
  cases same
  refine ⟨rfl, rfl, scalePos, ⟨wordsValue sum, corePost sum rfl, ?_⟩, shape, offset,
    rootNonzeroOf fitsR⟩
  -- `K p = u^α (1 − u)^β S² R` as polynomials, then evaluated.
  have identity : C cert.scale.val * toPoly pw =
      toPoly rootw ^ 2 * toPoly sum * (1 - X) ^ cert.right_order.val *
        X ^ cert.left_order.val := by
    rw [← productPost certified rfl, ← toPoly_congr (differencePost rfl),
      scaledPost scaled rfl, toPoly_repeat, wval_ofI128]
    simp only [wval_ZERO, map_zero, zero_mul, add_zero, mul_zero]
    ring
  intro u
  have evaluated := congrArg (fun q : ℤ[X] => q.eval₂ (Int.castRingHom ℝ) u) identity
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_one, eval₂_X] at evaluated
  simp only [eq_intCast] at evaluated
  rw [eval_loaded p pw fitsP sameP, eval_loaded cert.root rootw fitsR sameR] at evaluated
  rw [wordsValue]
  simpa using evaluated

theorem weighted_of_ok {claim : kernel.UnitSignClaim} {p : Slice I128}
    {cert : kernel.UnitWeightedCertificate} {proof : kernel.UnitSignProof}
    (call : kernel.verify_weighted_unit_sign claim p cert = ok (.Ok proof)) :
    proof.claim = claim ∧ proof.polynomial = p ∧ WeightedAccepted claim p cert := by
  have spec := verify_weighted_spec claim p cert
  rw [call, spec_ok] at spec
  exact spec proof rfl

/-- An accepted weighted `Nonnegative` certificate proves `0 ≤ p` on `[0, 1]`. -/
theorem verify_weighted_nonnegative {p : Slice I128} {cert : kernel.UnitWeightedCertificate}
    {proof : kernel.UnitSignProof}
    (accepted : kernel.verify_weighted_unit_sign .Nonnegative p cert = ok (.Ok proof)) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ) := by
  obtain ⟨_, _, facts⟩ := weighted_of_ok accepted
  obtain ⟨R, lower, identity⟩ := facts.core
  have offset : (0 : ℝ) ≤ cert.offset.val := by exact_mod_cast facts.offset
  intro u member
  change 0 ≤ sliceValue p u
  have scale : (0 : ℝ) < cert.scale.val := by exact_mod_cast facts.scale
  have core : 0 ≤ R u := offset.trans (lower u member)
  have right : 0 ≤ 1 - u := by linarith [member.2]
  have left : 0 ≤ u := member.1
  have product : 0 ≤ (cert.scale.val : ℝ) * sliceValue p u := by
    rw [identity u]
    positivity
  exact (mul_nonneg_iff_of_pos_left scale).mp product

/-- An accepted weighted `Positive` certificate proves `0 < p` on `[0, 1]`. -/
theorem verify_weighted_positive {p : Slice I128} {cert : kernel.UnitWeightedCertificate}
    {proof : kernel.UnitSignProof}
    (accepted : kernel.verify_weighted_unit_sign .Positive p cert = ok (.Ok proof)) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ) := by
  obtain ⟨_, _, facts⟩ := weighted_of_ok accepted
  obtain ⟨R, lower, identity⟩ := facts.core
  obtain ⟨leftZero, rightZero, c, rootIs, nonzero⟩ := facts.shape
  have offset : (0 : ℝ) < cert.offset.val := by exact_mod_cast facts.offset
  intro u member
  change 0 < sliceValue p u
  have scale : (0 : ℝ) < cert.scale.val := by exact_mod_cast facts.scale
  have core : 0 < R u := offset.trans_le (lower u member)
  have square : (0 : ℝ) < (c.val : ℝ) ^ 2 := by
    have : (c.val : ℝ) ≠ 0 := by exact_mod_cast nonzero
    positivity
  have product : 0 < (cert.scale.val : ℝ) * sliceValue p u := by
    rw [identity u, sliceValue_constant cert.root c rootIs, leftZero, rightZero]
    simp only [pow_zero, mul_one]
    exact mul_pos square core
  exact (mul_pos_iff_of_pos_left scale).mp product

/-- An accepted weighted `FirstContact` certificate proves `0 < p` on `[0, 1)` and `p(1) = 0`. -/
theorem verify_weighted_first_contact {p : Slice I128} {cert : kernel.UnitWeightedCertificate}
    {proof : kernel.UnitSignProof}
    (accepted : kernel.verify_weighted_unit_sign .FirstContact p cert = ok (.Ok proof)) :
    (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ)) ∧
      ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * (1 : ℝ) ^ (i : ℕ) = 0 := by
  obtain ⟨_, _, facts⟩ := weighted_of_ok accepted
  obtain ⟨R, lower, identity⟩ := facts.core
  obtain ⟨leftZero, rightPos, c, rootIs, nonzero⟩ := facts.shape
  have offset : (0 : ℝ) < cert.offset.val := by exact_mod_cast facts.offset
  have scale : (0 : ℝ) < cert.scale.val := by exact_mod_cast facts.scale
  have square : (0 : ℝ) < (c.val : ℝ) ^ 2 := by
    have : (c.val : ℝ) ≠ 0 := by exact_mod_cast nonzero
    positivity
  refine ⟨?_, ?_⟩
  · intro u member
    change 0 < sliceValue p u
    have core : 0 < R u := offset.trans_le (lower u ⟨member.1, member.2.le⟩)
    have right : 0 < 1 - u := by linarith [member.2]
    have product : 0 < (cert.scale.val : ℝ) * sliceValue p u := by
      rw [identity u, sliceValue_constant cert.root c rootIs, leftZero]
      simp only [pow_zero, mul_one]
      positivity
    exact (mul_pos_iff_of_pos_left scale).mp product
  · change sliceValue p 1 = 0
    have product := identity 1
    rw [sub_self, zero_pow (by omega), mul_zero, zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_left scale.ne'

/-- An accepted weighted certificate has a nonzero outer square root `S` on every claim: some
coefficient of the root slice is nonzero, as `S ≠ 0` in both Lean weighted languages. -/
theorem verify_weighted_root_nonzero {claim : kernel.UnitSignClaim} {p : Slice I128}
    {cert : kernel.UnitWeightedCertificate} {proof : kernel.UnitSignProof}
    (accepted : kernel.verify_weighted_unit_sign claim p cert = ok (.Ok proof)) :
    ∃ i : Fin cert.root.val.length, (cert.root.val[i]).val ≠ 0 :=
  (weighted_of_ok accepted).2.2.root

/-- The proof token of an accepted weighted certificate names the claim and the exact slice
checked, as for `verify_claim`. -/
theorem verify_weighted_claim {claim : kernel.UnitSignClaim} {p : Slice I128}
    {cert : kernel.UnitWeightedCertificate} {proof : kernel.UnitSignProof}
    (accepted : kernel.verify_weighted_unit_sign claim p cert = ok (.Ok proof)) :
    proof.claim = claim ∧ proof.polynomial = p :=
  ⟨(weighted_of_ok accepted).1, (weighted_of_ok accepted).2.1⟩

end Navier.UnitSignCapture

/-- info: 'Navier.UnitSignCapture.verify_weighted_nonnegative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.verify_weighted_nonnegative

/-- info: 'Navier.UnitSignCapture.verify_weighted_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.verify_weighted_positive

/-- info: 'Navier.UnitSignCapture.verify_weighted_first_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.verify_weighted_first_contact

/-- info: 'Navier.UnitSignCapture.verify_weighted_claim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.verify_weighted_claim

/-- info: 'Navier.UnitSignCapture.verify_weighted_root_nonzero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.verify_weighted_root_nonzero
