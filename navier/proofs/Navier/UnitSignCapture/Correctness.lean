import Navier.UnitSignCapture.Product
import Navier.UnitSignCapture.Leaf

/-! Soundness of the emitted verifier and refuter for the three unit-interval sign claims.

The headline theorems state their conclusions for `Σ_i p_i u^i` over the reals, with `p` the
coefficient slice passed to the emitted function. -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial

set_option autoImplicit false

/-- The real polynomial of a coefficient slice. -/
noncomputable def sliceValue (s : Slice I128) (u : ℝ) : ℝ :=
  ∑ i : Fin s.val.length, ((s.val[i]).val : ℝ) * u ^ (i : ℕ)

theorem eval_toPoly (a : Words) (u : ℝ) :
    (toPoly a).eval₂ (Int.castRingHom ℝ) u = ∑ k ∈ Finset.range 33, (coef a k : ℝ) * u ^ k := by
  simp only [toPoly, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  simp only [eq_intCast]

theorem sliceValue_eq_range (s : Slice I128) (u : ℝ) :
    sliceValue s u = ∑ k ∈ Finset.range s.val.length, (sliceCoef s k : ℝ) * u ^ k := by
  rw [sliceValue, ← Fin.sum_univ_eq_sum_range (fun k => (sliceCoef s k : ℝ) * u ^ k)]
  apply Finset.sum_congr rfl
  intro i _
  rw [sliceCoef_lt s i.isLt]
  rfl

theorem eval_loaded (s : Slice I128) (r : Words) (fits : s.length ≤ 33)
    (same : ∀ k, coef r k = sliceCoef s k) (u : ℝ) :
    (toPoly r).eval₂ (Int.castRingHom ℝ) u = sliceValue s u := by
  have fits' : s.val.length ≤ 33 := fits
  rw [eval_toPoly, sliceValue_eq_range]
  simp only [same]
  symm
  apply Finset.sum_subset (Finset.range_mono fits')
  intro k _ outside
  simp only [Finset.mem_range, not_lt] at outside
  rw [sliceCoef_ge s outside]
  simp

theorem formal_degree_spec (len : Usize) :
    kernel.formal_degree len ⦃ d => d.val = len.val - 1 ⦄ := by
  unfold kernel.formal_degree
  by_cases zero : len = 0#usize
  · simp only [zero, if_true, spec_ok]
    rfl
  · rw [if_neg zero]
    have positive : 1 ≤ len.val := by
      have := (UScalar.eq_equiv len 0#usize).not.1 zero
      simp at this
      omega
    apply spec_mono (Usize.sub_spec (x := len) (y := 1#usize) (by simpa using positive))
    intro d post
    simpa using post.1

theorem factorValue_eq_eval (factor : Words) (n : ℕ) (bounded : n < 33)
    (high : ∀ k, n < k → coef factor k = 0) (x : ℝ) :
    factorValue factor n x = (toPoly factor).eval₂ (Int.castRingHom ℝ) x := by
  rw [eval_toPoly, factorValue]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ outside
  simp only [Finset.mem_range, not_lt] at outside
  rw [high k (by omega)]
  simp

/-- The certificate shape each claim requires. -/
def ShapeOk : kernel.UnitSignClaim → ℕ → ℕ → Slice I128 → Prop
  | .Nonnegative, _, _, _ => True
  | .Positive, left, right, root =>
      left = 0 ∧ right = 0 ∧ ∃ c : I128, root.val = [c] ∧ c.val ≠ 0
  | .FirstContact, left, right, root =>
      left = 0 ∧ 0 < right ∧ ∃ c : I128, root.val = [c] ∧ c.val ≠ 0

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

theorem check_shape_spec (claim : kernel.UnitSignClaim) (left right : Usize)
    (root : Slice I128) :
    kernel.check_shape claim left right root ⦃ r => r = .Ok () →
      ShapeOk claim left.val right.val root ⦄ := by
  obtain ⟨b, call, rooted⟩ := constant_root root
  match claim with
  | .Nonnegative =>
    unfold kernel.check_shape
    dsimp only
    rw [call, bind_tc_ok]
    simp [ShapeOk]
  | .Positive =>
    unfold kernel.check_shape
    dsimp only
    rw [call, bind_tc_ok]
    by_cases leftZero : left != 0#usize
    · simp [leftZero]
    rw [if_neg leftZero]
    by_cases rightZero : right != 0#usize
    · simp [rightZero]
    rw [if_neg rightZero]
    by_cases rootOk : b = true
    · simp only [rootOk, if_true, spec_ok]
      intro _
      exact ⟨usize_zero leftZero, usize_zero rightZero, rooted rootOk⟩
    · simp [rootOk]
  | .FirstContact =>
    unfold kernel.check_shape
    dsimp only
    rw [call, bind_tc_ok]
    by_cases leftZero : left != 0#usize
    · simp [leftZero]
    rw [if_neg leftZero]
    by_cases rightZero : right = 0#usize
    · simp [rightZero]
    rw [if_neg rightZero]
    by_cases rootOk : b = true
    · simp only [rootOk, if_true, spec_ok]
      intro _
      refine ⟨usize_zero leftZero, ?_, rooted rootOk⟩
      have := (UScalar.eq_equiv right 0#usize).not.1 rightZero
      simp at this
      omega
    · simp [rootOk]

/-- What an accepted certificate establishes about the slices it read. -/
structure Accepted (claim : kernel.UnitSignClaim) (p : Slice I128)
    (cert : kernel.UnitSignCertificate) : Prop where
  scale : 0 < cert.scale.val
  identity : ∀ u : ℝ, (cert.scale.val : ℝ) * sliceValue p u =
    sliceValue cert.root u ^ 2 * sliceValue cert.factor u * (1 - u) ^ cert.right_order.val *
      u ^ cert.left_order.val
  factor : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < sliceValue cert.factor u
  shape : ShapeOk claim cert.left_order.val cert.right_order.val cert.root

theorem max_degree_val : kernel.UNIT_SIGN_MAX_DEGREE.val = 32 := by
  unfold kernel.UNIT_SIGN_MAX_DEGREE
  rfl

/-- The emitted verifier accepts only certificates whose identity, factor positivity and
shape hold, and its proof token records the claim. -/
theorem verify_spec (claim : kernel.UnitSignClaim) (p : Slice I128)
    (cert : kernel.UnitSignCertificate) :
    kernel.verify_unit_sign claim p cert ⦃ r => ∀ proof, r = .Ok proof →
      proof.claim = claim ∧ proof.polynomial = p ∧ Accepted claim p cert ⦄ := by
  unfold kernel.verify_unit_sign
  obtain ⟨r, shapeCall, shapePost⟩ := spec_imp_exists
    (check_shape_spec claim cert.left_order cert.right_order cert.root)
  rw [shapeCall, bind_tc_ok]
  cases r with
  | Err e => simp
  | Ok accepted =>
  have shape := shapePost rfl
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
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec cert.factor)
  simp only [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some factorw =>
  obtain ⟨fitsF, sameF, _⟩ := loadPost
  simp only
  by_cases zeroScale : cert.scale = 0#u64
  · simp [zeroScale]
  rw [if_neg zeroScale]
  have scalePos : 0 < cert.scale.val := by
    have := (UScalar.eq_equiv cert.scale 0#u64).not.1 zeroScale
    simp at this
    omega
  obtain ⟨rootDeg, rootDegCall, rootDegVal⟩ := spec_imp_exists
    (formal_degree_spec (Slice.len cert.root))
  obtain ⟨deg, degCall, degVal⟩ := spec_imp_exists (formal_degree_spec (Slice.len cert.factor))
  rw [Slice.len_val] at rootDegVal degVal
  simp only [rootDegCall, degCall, bind_tc_ok]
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
  have degLe : deg.val ≤ 32 := by
    have : cert.factor.val.length ≤ 33 := fitsF
    omega
  obtain ⟨i2, c2, v2⟩ := spec_imp_exists
    (Usize.add_spec (x := cert.left_order) (y := cert.right_order) (by scalar_tac))
  obtain ⟨i3, c3, v3⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := rootDeg) (by scalar_tac))
  obtain ⟨i4, c4, v4⟩ := spec_imp_exists (Usize.add_spec (x := i2) (y := i3) (by scalar_tac))
  obtain ⟨i5, c5, v5⟩ := spec_imp_exists (Usize.add_spec (x := i4) (y := deg) (by scalar_tac))
  simp only [c2, c3, c4, c5, bind_tc_ok]
  by_cases total : i5 > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [total]
  rw [if_neg total]
  simp only [word_from_u64_eq, bind_tc_ok]
  obtain ⟨o, scaledCall, scaledPost⟩ := spec_imp_exists
    (step_spec pw (ofU64 cert.scale) kernel.ZERO kernel.ZERO (Array.repeat 33#usize kernel.ZERO))
  rw [scaledCall, bind_tc_ok]
  cases o with
  | none => simp
  | some scaled =>
  obtain ⟨o, productCall, productPost⟩ := spec_imp_exists
    (product_spec rootw factorw cert.left_order cert.right_order)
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
  obtain ⟨r, leavesCall, leavesPost⟩ := spec_imp_exists
    (check_leaves_spec factorw deg cert.leaves (by omega))
  simp only [leavesCall, bind_tc_ok]
  cases r with
  | Err e => simp
  | Ok covered =>
  simp only [spec_ok]
  intro proof same
  cases same
  refine ⟨rfl, rfl, scalePos, ?_, ?_, shape⟩
  · -- `k p = u^α (1 − u)^β s² h` as polynomials, then evaluated.
    have identity : C (wval (ofU64 cert.scale)) * toPoly pw =
        toPoly rootw ^ 2 * toPoly factorw * (1 - X) ^ cert.right_order.val *
          X ^ cert.left_order.val := by
      rw [← productPost certified rfl, ← toPoly_congr (differencePost rfl),
        scaledPost scaled rfl, toPoly_repeat]
      simp only [wval_ZERO, map_zero, zero_mul, add_zero, mul_zero]
      ring
    intro u
    have evaluated := congrArg (fun q : ℤ[X] => q.eval₂ (Int.castRingHom ℝ) u) identity
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_one, eval₂_X] at evaluated
    simp only [eq_intCast] at evaluated
    rw [eval_loaded p pw fitsP sameP, eval_loaded cert.root rootw fitsR sameR,
      eval_loaded cert.factor factorw fitsF sameF, wval_ofU64] at evaluated
    simpa using evaluated
  · have high : ∀ j, deg.val < j → coef factorw j = 0 := by
      intro j above
      have outside : cert.factor.length ≤ j := by omega
      rw [sameF j, sliceCoef_ge cert.factor outside]
    intro u member
    have positive := leavesPost rfl u member
    rwa [factorValue_eq_eval factorw deg.val (by omega) high u,
      eval_loaded cert.factor factorw fitsF sameF] at positive

/-- A constant root slice evaluates to its one coefficient. -/
theorem sliceValue_constant (root : Slice I128) (c : I128) (listIs : root.val = [c]) (u : ℝ) :
    sliceValue root u = c.val := by
  rw [sliceValue_eq_range, listIs]
  simp [sliceCoef, listIs]

theorem accepted_of_ok {claim : kernel.UnitSignClaim} {p : Slice I128}
    {cert : kernel.UnitSignCertificate} {proof : kernel.UnitSignProof}
    (call : kernel.verify_unit_sign claim p cert = ok (.Ok proof)) :
    proof.claim = claim ∧ proof.polynomial = p ∧ Accepted claim p cert := by
  have spec := verify_spec claim p cert
  rw [call, spec_ok] at spec
  exact spec proof rfl

/-- An accepted `Nonnegative` certificate proves `0 ≤ p` on `[0, 1]`. -/
theorem verify_nonnegative {p : Slice I128} {cert : kernel.UnitSignCertificate}
    {proof : kernel.UnitSignProof}
    (accepted : kernel.verify_unit_sign .Nonnegative p cert = ok (.Ok proof)) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ) := by
  obtain ⟨_, _, facts⟩ := accepted_of_ok accepted
  intro u member
  change 0 ≤ sliceValue p u
  have scale : (0 : ℝ) < cert.scale.val := by exact_mod_cast facts.scale
  have factor := facts.factor u member
  have right : 0 ≤ 1 - u := by linarith [member.2]
  have left : 0 ≤ u := member.1
  have product : 0 ≤ (cert.scale.val : ℝ) * sliceValue p u := by
    rw [facts.identity u]
    positivity
  exact (mul_nonneg_iff_of_pos_left scale).mp product

/-- An accepted `Positive` certificate proves `0 < p` on `[0, 1]`. -/
theorem verify_positive {p : Slice I128} {cert : kernel.UnitSignCertificate}
    {proof : kernel.UnitSignProof}
    (accepted : kernel.verify_unit_sign .Positive p cert = ok (.Ok proof)) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ) := by
  obtain ⟨_, _, facts⟩ := accepted_of_ok accepted
  obtain ⟨leftZero, rightZero, c, rootIs, nonzero⟩ := facts.shape
  intro u member
  change 0 < sliceValue p u
  have scale : (0 : ℝ) < cert.scale.val := by exact_mod_cast facts.scale
  have factor := facts.factor u member
  have square : (0 : ℝ) < (c.val : ℝ) ^ 2 := by
    have : (c.val : ℝ) ≠ 0 := by exact_mod_cast nonzero
    positivity
  have product : 0 < (cert.scale.val : ℝ) * sliceValue p u := by
    rw [facts.identity u, sliceValue_constant cert.root c rootIs, leftZero, rightZero]
    simp only [pow_zero, mul_one]
    exact mul_pos square factor
  exact (mul_pos_iff_of_pos_left scale).mp product

/-- An accepted `FirstContact` certificate proves `0 < p` on `[0, 1)` and `p(1) = 0`. -/
theorem verify_first_contact {p : Slice I128} {cert : kernel.UnitSignCertificate}
    {proof : kernel.UnitSignProof}
    (accepted : kernel.verify_unit_sign .FirstContact p cert = ok (.Ok proof)) :
    (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ)) ∧
      ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * (1 : ℝ) ^ (i : ℕ) = 0 := by
  obtain ⟨_, _, facts⟩ := accepted_of_ok accepted
  obtain ⟨leftZero, rightPos, c, rootIs, nonzero⟩ := facts.shape
  have scale : (0 : ℝ) < cert.scale.val := by exact_mod_cast facts.scale
  have square : (0 : ℝ) < (c.val : ℝ) ^ 2 := by
    have : (c.val : ℝ) ≠ 0 := by exact_mod_cast nonzero
    positivity
  refine ⟨?_, ?_⟩
  · intro u member
    change 0 < sliceValue p u
    have factor := facts.factor u ⟨member.1, member.2.le⟩
    have right : 0 < 1 - u := by linarith [member.2]
    have product : 0 < (cert.scale.val : ℝ) * sliceValue p u := by
      rw [facts.identity u, sliceValue_constant cert.root c rootIs, leftZero]
      simp only [pow_zero, mul_one]
      positivity
    exact (mul_pos_iff_of_pos_left scale).mp product
  · change sliceValue p 1 = 0
    have product := facts.identity 1
    rw [sub_self, zero_pow (by omega), mul_zero, zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_left scale.ne'

private theorem horner_int (h : ℕ → ℤ) (x y : ℤ) (d j : ℕ) (below : j + 1 ≤ d) :
    ∑ m ∈ Finset.range (d - j + 1), h (j + m) * x ^ m * y ^ (d - j - m) =
      (∑ m ∈ Finset.range (d - (j + 1) + 1), h (j + 1 + m) * x ^ m *
        y ^ (d - (j + 1) - m)) * x + h j * y ^ (d - j) := by
  rw [show d - j + 1 = (d - (j + 1) + 1) + 1 by omega, Finset.sum_range_succ', Finset.sum_mul]
  simp only [add_zero, pow_zero, mul_one, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [show j + (m + 1) = j + 1 + m by omega, show d - j - (m + 1) = d - (j + 1) - m by omega,
    pow_succ]
  ring

/-- Horner's rule computes `Σ_i p_i x^i y^(n − i)` exactly, as a canonical word for canonical
stored words. -/
theorem homogeneous_value_spec (poly : Words) (degree : Usize) (x y : kernel.Word)
    (inside : degree.val < 33) (canon : Canon poly) :
    kernel.homogeneous_value poly degree x y ⦃ out => ∀ v, out = some v →
      wval v = ∑ m ∈ Finset.range (degree.val + 1),
        coef poly m * wval x ^ m * wval y ^ (degree.val - m) ∧ Canonical v ⦄ := by
  unfold kernel.homogeneous_value
  obtain ⟨top, readTop, topVal⟩ := read_words poly degree inside
  have topCanonical : Canonical top := by
    rw [read_word poly degree inside] at readTop
    rw [← Result.ok.inj readTop]
    exact canon degree.val
  rw [readTop, bind_tc_ok]
  unfold kernel.homogeneous_value_loop
  apply loop.spec_decr_nat
    (measure := fun state : kernel.Word × kernel.Word × Usize => state.2.2.val)
    (inv := fun state : kernel.Word × kernel.Word × Usize => state.2.2.val ≤ degree.val ∧
      wval state.2.1 = wval y ^ (degree.val - state.2.2.val) ∧
      wval state.1 = ∑ m ∈ Finset.range (degree.val - state.2.2.val + 1),
        coef poly (state.2.2.val + m) * wval x ^ m *
          wval y ^ (degree.val - state.2.2.val - m) ∧ Canonical state.1)
  · rintro ⟨value, weight, j⟩ ⟨bounded, weightIs, valueIs, valueCanonical⟩
    dsimp only at bounded weightIs valueIs valueCanonical
    simp only [kernel.homogeneous_value_loop.body, word_mul_eq, word_add_eq]
    by_cases running : j > 0#usize
    · rw [if_pos running]
      have positive : 0 < j.val := by scalar_tac
      obtain ⟨previous, previousCall, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      have previousIs : previous.val + 1 = j.val := by scalar_tac
      obtain ⟨c, readC, cVal⟩ := read_words poly previous (by omega)
      simp only [previousCall, bind_tc_ok]
      cases weightCall : mulW weight y with
      | none => simp
      | some nextWeight =>
      cases keptCall : mulW value x with
      | none => simp
      | some kept =>
      simp only [readC, bind_tc_ok]
      cases addedCall : mulW c nextWeight with
      | none => simp
      | some added =>
      cases sumCall : addW kept added with
      | none => simp [sumCall]
      | some sum =>
      simp only [sumCall, spec_ok]
      have nextWeightIs : wval nextWeight = wval y ^ (degree.val - previous.val) := by
        rw [mul_some weightCall, weightIs,
          show degree.val - previous.val = degree.val - j.val + 1 by omega, pow_succ]
      refine ⟨⟨by omega, nextWeightIs, ?_, add_canonical sumCall⟩, by omega⟩
      rw [add_some sumCall, mul_some keptCall, mul_some addedCall, valueIs, nextWeightIs, cVal,
        ← previousIs, horner_int (coef poly) (wval x) (wval y) degree.val previous.val
          (by omega)]
    · rw [if_neg running]
      simp only [spec_ok]
      intro v same
      cases same
      have finished : j.val = 0 := by scalar_tac
      refine ⟨?_, valueCanonical⟩
      rw [valueIs, finished]
      apply Finset.sum_congr (by simp)
      intro m _
      simp only [Nat.zero_add, Nat.sub_zero]
  · refine ⟨le_rfl, by simp [wval_ONE], ?_, topCanonical⟩
    rw [topVal, Nat.sub_self]
    simp

/-- The homogeneous sum is `y^n p(x / y)`. -/
theorem homogeneous_eq (p : Slice I128) (r : Words) (fits : p.length ≤ 33)
    (same : ∀ k, coef r k = sliceCoef p k) (n : ℕ) (degreeIs : n = p.length - 1)
    (x y : ℝ) (positive : 0 < y) :
    ∑ m ∈ Finset.range (n + 1), (coef r m : ℝ) * x ^ m * y ^ (n - m) =
      y ^ n * sliceValue p (x / y) := by
  have fits' : p.val.length ≤ 33 := fits
  rw [← eval_loaded p r fits same, eval_toPoly]
  rw [← Finset.sum_subset (Finset.range_mono (show n + 1 ≤ 33 by
    have : p.length = p.val.length := rfl
    omega)) (f := fun k => (coef r k : ℝ) * (x / y) ^ k) ?_]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m member
    have below : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp member)
    have split : y ^ n = y ^ m * y ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' below]
    rw [split, div_pow]
    field_simp
  · intro k _ outside
    simp only [Finset.mem_range, not_lt] at outside
    have beyond : p.length ≤ k := by
      have : p.length = p.val.length := rfl
      omega
    rw [same k, sliceCoef_ge p beyond]
    simp

/-- What a refutation proves at its point. -/
def Violated : kernel.UnitSignClaim → ℤ → Bool → Prop
  | .Nonnegative, value, _ => value < 0
  | .Positive, value, _ => value ≤ 0
  | .FirstContact, value, before => if before then value ≤ 0 else value ≠ 0

private theorem violates_spec (claim : kernel.UnitSignClaim) (value : kernel.Word)
    (canonical : Canonical value) (before : Bool) :
    ∃ b, kernel.violates claim value before = ok b ∧
      (b = true → Violated claim (wval value) before) := by
  match claim with
  | .Nonnegative =>
    refine ⟨value.negative, by simp [kernel.violates, word_is_negative_eq], ?_⟩
    intro holds
    exact (negative_iff canonical).mp holds
  | .Positive =>
    refine ⟨!decide (0 < wval value), by simp [kernel.violates, word_is_positive_eq], ?_⟩
    intro holds
    simp only [Violated]
    simpa using holds
  | .FirstContact =>
    cases before with
    | true =>
      refine ⟨!decide (0 < wval value), by simp [kernel.violates, word_is_positive_eq], ?_⟩
      intro holds
      simp only [Violated, if_true]
      simpa using holds
    | false =>
      refine ⟨!decide (wval value = 0), by simp [kernel.violates, word_is_zero_eq], ?_⟩
      intro holds
      simp only [Violated, Bool.false_eq_true, if_false]
      simpa using holds

/-- The violation a refutation proves, at its point `num / den`. -/
def Refuted : kernel.UnitSignClaim → Slice I128 → ℝ → Prop
  | .Nonnegative, p, u => u ∈ Set.Icc 0 1 ∧ sliceValue p u < 0
  | .Positive, p, u => u ∈ Set.Icc 0 1 ∧ sliceValue p u ≤ 0
  | .FirstContact, p, u =>
      (u ∈ Set.Ico 0 1 ∧ sliceValue p u ≤ 0) ∨ (u = 1 ∧ sliceValue p 1 ≠ 0)

/-- The emitted refuter returns a refutation only for a proved violation at its point. -/
theorem refute_spec (claim : kernel.UnitSignClaim) (p : Slice I128) (point : kernel.UnitPoint) :
    kernel.refute_unit_sign claim p point ⦃ r => ∀ w, r = .Ok w →
      w.claim = claim ∧ w.point = point ∧ w.polynomial = p ∧
        Refuted claim p ((point.numerator.val : ℝ) / point.denominator.val) ⦄ := by
  unfold kernel.refute_unit_sign
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec p)
  rw [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some pw =>
  obtain ⟨fits, same, canon⟩ := loadPost
  simp only
  by_cases zero : point.denominator = 0#u64
  · simp [zero]
  rw [if_neg zero]
  by_cases above : point.numerator > point.denominator
  · simp [above]
  rw [if_neg above]
  have denPos : 0 < point.denominator.val := by
    have := (UScalar.eq_equiv point.denominator 0#u64).not.1 zero
    simp at this
    omega
  have numLe : point.numerator.val ≤ point.denominator.val := by
    have := (UScalar.lt_equiv point.denominator point.numerator).not.1 above
    omega
  obtain ⟨degree, degreeCall, degreeVal⟩ := spec_imp_exists (formal_degree_spec (Slice.len p))
  rw [Slice.len_val] at degreeVal
  have degreeLe : degree.val < 33 := by
    have : p.val.length ≤ 33 := fits
    have : p.length = p.val.length := rfl
    omega
  simp only [word_from_u64_eq, degreeCall, bind_tc_ok]
  obtain ⟨o, valueCall, valuePost⟩ := spec_imp_exists
    (homogeneous_value_spec pw degree (ofU64 point.numerator) (ofU64 point.denominator)
      degreeLe canon)
  rw [valueCall, bind_tc_ok]
  cases o with
  | none => simp
  | some value =>
  obtain ⟨valueSum, valueCanonical⟩ := valuePost value rfl
  obtain ⟨b, violatesCall, violated⟩ := violates_spec claim value valueCanonical
    (decide (point.numerator < point.denominator))
  simp only [violatesCall, bind_tc_ok]
  cases b with
  | false => simp
  | true =>
  simp only [if_true, spec_ok]
  intro w same
  cases same
  refine ⟨rfl, rfl, rfl, ?_⟩
  have holds := violated rfl
  -- The sign of `value` is the sign of `p` at the point.
  have denReal : (0 : ℝ) < point.denominator.val := by exact_mod_cast denPos
  have valueIs : (wval value : ℝ) = (point.denominator.val : ℝ) ^ degree.val *
      sliceValue p ((point.numerator.val : ℝ) / point.denominator.val) := by
    rw [← homogeneous_eq p pw fits same degree.val degreeVal _ _ denReal, valueSum]
    push_cast
    rw [wval_ofU64, wval_ofU64]
    push_cast
    rfl
  have weight : (0 : ℝ) < (point.denominator.val : ℝ) ^ degree.val := by positivity
  have member : (point.numerator.val : ℝ) / point.denominator.val ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one denReal).2 (by exact_mod_cast numLe)⟩
  match claim with
  | .Nonnegative =>
    refine ⟨member, ?_⟩
    have negative : (wval value : ℝ) < 0 := by exact_mod_cast holds
    rw [valueIs] at negative
    by_contra nonneg
    exact absurd negative (not_lt.mpr (mul_nonneg weight.le (le_of_not_gt nonneg)))
  | .Positive =>
    refine ⟨member, ?_⟩
    have nonpos : (wval value : ℝ) ≤ 0 := by exact_mod_cast holds
    rw [valueIs] at nonpos
    by_contra positive
    exact absurd nonpos (not_le.mpr (mul_pos weight (lt_of_not_ge positive)))
  | .FirstContact =>
    by_cases before : point.numerator < point.denominator
    · left
      simp only [Violated, decide_eq_true before, if_true] at holds
      have below : point.numerator.val < point.denominator.val :=
        (UScalar.lt_equiv _ _).1 before
      refine ⟨⟨member.1, (div_lt_one denReal).2 (by exact_mod_cast below)⟩, ?_⟩
      have nonpos : (wval value : ℝ) ≤ 0 := by exact_mod_cast holds
      rw [valueIs] at nonpos
      by_contra positive
      exact absurd nonpos (not_le.mpr (mul_pos weight (lt_of_not_ge positive)))
    · right
      simp only [Violated, decide_eq_false before, Bool.false_eq_true, if_false] at holds
      have equal : point.numerator.val = point.denominator.val := by
        have := (UScalar.lt_equiv point.numerator point.denominator).not.1 before
        omega
      have one : (point.numerator.val : ℝ) / point.denominator.val = 1 := by
        rw [equal]
        exact div_self denReal.ne'
      refine ⟨one, ?_⟩
      rw [one] at valueIs
      intro vanishes
      apply holds
      have : (wval value : ℝ) = 0 := by rw [valueIs, vanishes, mul_zero]
      exact_mod_cast this

/-- A `Nonnegative` refutation proves a negative value in `[0, 1]`. -/
theorem refute_nonnegative {p : Slice I128} {point : kernel.UnitPoint}
    {w : kernel.UnitSignRefutation}
    (refuted : kernel.refute_unit_sign .Nonnegative p point = ok (.Ok w)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ) < 0 := by
  have spec := refute_spec .Nonnegative p point
  rw [refuted, spec_ok] at spec
  obtain ⟨_, _, _, member, negative⟩ := spec w rfl
  exact ⟨_, member, negative⟩

/-- A `Positive` refutation proves a nonpositive value in `[0, 1]`. -/
theorem refute_positive {p : Slice I128} {point : kernel.UnitPoint}
    {w : kernel.UnitSignRefutation}
    (refuted : kernel.refute_unit_sign .Positive p point = ok (.Ok w)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ) ≤ 0 := by
  have spec := refute_spec .Positive p point
  rw [refuted, spec_ok] at spec
  obtain ⟨_, _, _, member, nonpos⟩ := spec w rfl
  exact ⟨_, member, nonpos⟩

/-- A `FirstContact` refutation proves a nonpositive value in `[0, 1)` or `p(1) ≠ 0`. -/
theorem refute_first_contact {p : Slice I128} {point : kernel.UnitPoint}
    {w : kernel.UnitSignRefutation}
    (refuted : kernel.refute_unit_sign .FirstContact p point = ok (.Ok w)) :
    (∃ u ∈ Set.Ico (0 : ℝ) 1, ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ) ≤ 0) ∨
      ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * (1 : ℝ) ^ (i : ℕ) ≠ 0 := by
  have spec := refute_spec .FirstContact p point
  rw [refuted, spec_ok] at spec
  obtain ⟨_, _, _, violation⟩ := spec w rfl
  rcases violation with ⟨member, nonpos⟩ | ⟨_, nonzero⟩
  · exact Or.inl ⟨_, member, nonpos⟩
  · exact Or.inr nonzero

/-- The proof token of an accepted certificate names the claim and the exact slice checked. -/
theorem verify_claim {claim : kernel.UnitSignClaim} {p : Slice I128}
    {cert : kernel.UnitSignCertificate} {proof : kernel.UnitSignProof}
    (accepted : kernel.verify_unit_sign claim p cert = ok (.Ok proof)) :
    proof.claim = claim ∧ proof.polynomial = p :=
  ⟨(accepted_of_ok accepted).1, (accepted_of_ok accepted).2.1⟩

/-- A refutation names the claim, the point and the exact slice refuted. -/
theorem refute_token {claim : kernel.UnitSignClaim} {p : Slice I128}
    {point : kernel.UnitPoint} {w : kernel.UnitSignRefutation}
    (refuted : kernel.refute_unit_sign claim p point = ok (.Ok w)) :
    w.claim = claim ∧ w.point = point ∧ w.polynomial = p := by
  have spec := refute_spec claim p point
  rw [refuted, spec_ok] at spec
  obtain ⟨claimIs, pointIs, polynomialIs, _⟩ := spec w rfl
  exact ⟨claimIs, pointIs, polynomialIs⟩

end Navier.UnitSignCapture

/-- info: 'Navier.UnitSignCapture.verify_nonnegative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.verify_nonnegative

/-- info: 'Navier.UnitSignCapture.verify_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.verify_positive

/-- info: 'Navier.UnitSignCapture.verify_first_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.verify_first_contact

/-- info: 'Navier.UnitSignCapture.verify_claim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.verify_claim

/-- info: 'Navier.UnitSignCapture.refute_token' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.refute_token

/-- info: 'Navier.UnitSignCapture.refute_nonnegative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.refute_nonnegative

/-- info: 'Navier.UnitSignCapture.refute_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.refute_positive

/-- info: 'Navier.UnitSignCapture.refute_first_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.refute_first_contact
