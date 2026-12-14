import Navier.UnitSignCapture.Correctness
import Navier.UnitSignCapture.Capacity.Model.Leaves
import Navier.UnitSignCapture.Capacity.Stages

/-! Word-dependent link, the identity stage and the verifier (see `Model/Primitives.lean`).

`convolve_result`, `power_result`, `product_result`: the function returns `some r` iff
`ConvolveFits WordRange`, `PowerFits WordRange`, `ProductFits WordRange` of the coefficient words
respectively, and then `r` holds the pure value below 33 in canonical words. `verify_unit` (for
`claim` other than `FirstContact`, `p.length ≤ 33`, `g.length ≤ 33` and
`sliceCoef g = sliceCoef p`): `verify_unit_sign claim p (unitCert g leaves)` is `check_leaves`
on the loaded `g` at degree `g.length - 1`, followed by `Ok` or the refusal.
`verify_accepted`: what an accepted certificate satisfies. -/

namespace Navier.UnitSignCapture.Capacity

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial
  Navier.Semantics.UnitSign

set_option autoImplicit false

/-! Congruence: the stages read 33 coefficients. -/

theorem convAcc_congr {l l' r r' : ℕ → ℤ} (hl : ∀ k < 33, l k = l' k)
    (hr : ∀ k < 33, r k = r' k) (t : ℕ) : ∀ k < 33, convAcc l r t k = convAcc l' r' t k := by
  induction t with
  | zero => intro k _; rfl
  | succ t ih =>
    intro k hk
    simp only [convAcc]
    rw [hr (32 - t) (by omega)]
    exact stepCoef_congr 0 1 _ ih hl hk

theorem convolveFits_congr (ok : ℤ → Prop) {l l' r r' : ℕ → ℤ} (hl : ∀ k < 33, l k = l' k)
    (hr : ∀ k < 33, r k = r' k) : ConvolveFits ok l r ↔ ConvolveFits ok l' r' := by
  unfold ConvolveFits
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro ht
  rw [hr (32 - t) (by omega)]
  exact stepFits_congr ok 0 1 _ (convAcc_congr hl hr t) hl

theorem powAcc_congr {p p' : ℕ → ℤ} (low high : ℤ) (hp : ∀ k < 33, p k = p' k) (m : ℕ) :
    ∀ k < 33, powAcc p low high m k = powAcc p' low high m k := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    intro k hk
    simp only [powAcc]
    exact stepCoef_congr low high 0 ih (fun _ _ => rfl) hk

theorem powerFits_congr (ok : ℤ → Prop) {p p' : ℕ → ℤ} (low high : ℤ)
    (hp : ∀ k < 33, p k = p' k) (times : ℕ) :
    PowerFits ok p low high times ↔ PowerFits ok p' low high times := by
  unfold PowerFits
  apply forall_congr'
  intro m
  apply imp_congr_right
  intro _
  exact stepFits_congr ok low high 0 (powAcc_congr low high hp m) (fun _ _ => rfl)

/-! The unit root. -/

/-- The coefficients of the constant `1`. -/
def unitCoef (k : ℕ) : ℤ := if k = 0 then 1 else 0

/-- For `t ≤ 33`: `convAcc unitCoef r t k = if k < t then r (33 - t + k) else 0`. -/
theorem convAcc_unit (r : ℕ → ℤ) {t : ℕ} (ht : t ≤ 33) (k : ℕ) :
    convAcc unitCoef r t k = if k < t then r (33 - t + k) else 0 := by
  induction t generalizing k with
  | zero => simp [convAcc]
  | succ t ih' =>
    have ih := ih' (by omega)
    simp only [convAcc, stepCoef, prev, unitCoef, zero_mul, zero_add, one_mul]
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · simp
    · rw [if_neg (show k ≠ 0 by omega), ih, if_neg (show k ≠ 0 by omega), mul_zero, add_zero]
      by_cases below : k - 1 < t
      · rw [if_pos below, if_pos (by omega)]
        congr 1
        omega
      · rw [if_neg below, if_neg (by omega)]

/-- With `∀ i, ok (r i)` and `ok 0`: `ConvolveFits ok unitCoef r`. -/
theorem convolveFits_unit {ok : ℤ → Prop} {r : ℕ → ℤ} (hr : ∀ i, ok (r i)) (h0 : ok 0) :
    ConvolveFits ok unitCoef r := by
  intro t ht
  refine ⟨Or.inr (by rw [convAcc_unit r (by omega), if_neg (by omega)]), fun k _ => ?_⟩
  have word : ∀ j, ok (convAcc unitCoef r t j) := by
    intro j
    rw [convAcc_unit r (by omega)]
    split_ifs
    · exact hr _
    · exact h0
  have prevOk : ok (prev (convAcc unitCoef r t) k) := by
    unfold prev
    split_ifs
    · exact h0
    · exact word _
  unfold SlotFits stepCoef
  simp only [zero_mul, zero_add, one_mul, unitCoef]
  refine ⟨prevOk, h0, ?_, prevOk, ?_⟩
  · split_ifs
    · simpa using hr _
    · simpa using h0
  · rcases Nat.eq_zero_or_pos k with rfl | pos
    · simpa [prev] using hr _
    · simpa [prev, show k ≠ 0 by omega] using word _

/-- `convAcc` is linear in the left operand:
`convAcc (fun i => c * left i) right t k = c * convAcc left right t k`. -/
theorem convAcc_smul_left (c : ℤ) (left right : ℕ → ℤ) (t k : ℕ) :
    convAcc (fun i => c * left i) right t k = c * convAcc left right t k := by
  induction t generalizing k with
  | zero => simp [convAcc]
  | succ t ih =>
    have p : prev (convAcc (fun i => c * left i) right t) k =
        c * prev (convAcc left right t) k := by
      unfold prev
      split_ifs
      · ring
      · exact ih _
    simp only [convAcc, stepCoef]
    rw [p]
    ring

/-- With `∀ i, ok (c * r i)` and `ok 0`: `ConvolveFits ok (fun i => c * unitCoef i) r`. -/
theorem convolveFits_const {ok : ℤ → Prop} (c : ℤ) {r : ℕ → ℤ} (hr : ∀ i, ok (c * r i))
    (h0 : ok 0) : ConvolveFits ok (fun i => c * unitCoef i) r := by
  intro t ht
  have value (j : ℕ) : convAcc (fun i => c * unitCoef i) r t j =
      if j < t then c * r (33 - t + j) else 0 := by
    rw [convAcc_smul_left, convAcc_unit r (by omega)]
    split_ifs <;> ring
  refine ⟨Or.inr (by rw [value, if_neg (by omega)]), fun k _ => ?_⟩
  have word : ∀ j, ok (convAcc (fun i => c * unitCoef i) r t j) := by
    intro j
    rw [value]
    split_ifs
    · exact hr _
    · exact h0
  have prevOk : ok (prev (convAcc (fun i => c * unitCoef i) r t) k) := by
    unfold prev
    split_ifs
    · exact h0
    · exact word _
  have added : ok (r (32 - t) * (c * unitCoef k)) := by
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · simpa [unitCoef, mul_comm] using hr (32 - t)
    · simpa [unitCoef, show k ≠ 0 by omega] using h0
  have total :
      ok (prev (convAcc (fun i => c * unitCoef i) r t) k + r (32 - t) * (c * unitCoef k)) := by
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · simpa [prev, unitCoef, mul_comm] using hr (32 - t)
    · simpa [unitCoef, show k ≠ 0 by omega] using prevOk
  unfold SlotFits stepCoef
  simp only [zero_mul, zero_add, one_mul]
  exact ⟨prevOk, h0, added, prevOk, total⟩

/-! The loops. -/

/-- `none ↦ ¬ ConvolveFits WordRange ...`; `some r ↦ ConvolveFits WordRange ...`, `r` holds
`convAcc` after 33 steps below 33 and its words are canonical. -/
abbrev ConvOutcome (left right : Words) : Option Words → Prop
  | none => ¬ ConvolveFits WordRange (coef left) (coef right)
  | some r => ConvolveFits WordRange (coef left) (coef right) ∧
      (∀ k < 33, coef r k = convAcc (coef left) (coef right) 33 k) ∧ Canon r

/-- `convolve left right` returns `some r` iff `ConvolveFits WordRange (coef left) (coef right)`,
and then `coef r k = convAcc (coef left) (coef right) 33 k` for `k < 33` and `Canon r`. -/
theorem convolve_result (left right : Words) :
    kernel.convolve left right ⦃ o => ConvOutcome left right o ⦄ := by
  unfold kernel.convolve kernel.convolve_loop
  simp only [N_eq]
  apply loop.spec_decr_nat
    (measure := fun state : Words × Usize => state.2.val)
    (inv := fun state : Words × Usize => state.2.val ≤ 33 ∧
      (∀ k < 33, coef state.1 k = convAcc (coef left) (coef right) (33 - state.2.val) k) ∧
      (∀ t < 33 - state.2.val,
        StepFits WordRange (convAcc (coef left) (coef right) t) 0 1 (coef right (32 - t))
          (coef left)) ∧ Canon state.1)
  · rintro ⟨acc, j⟩ ⟨bounded, accIs, steps, accCanon⟩
    dsimp only at bounded accIs steps accCanon
    simp only [kernel.convolve_loop.body]
    by_cases running : j > 0#usize
    · rw [if_pos running]
      have positive : 0 < j.val := by scalar_tac
      obtain ⟨previous, previousCall, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      have previousIs : previous.val + 1 = j.val := by scalar_tac
      have inside : previous.val < 33 := by omega
      obtain ⟨c, read, cVal⟩ := read_words right previous inside
      simp only [previousCall, read, bind_tc_ok]
      set t := 33 - j.val with ht
      have tIs : previous.val = 32 - t := by omega
      obtain ⟨o, stepCall, stepPost⟩ := spec_imp_exists
        (step_result acc kernel.ZERO kernel.ONE c left)
      rw [stepCall, bind_tc_ok]
      have iff : StepFits WordRange (coef acc) (wval kernel.ZERO) (wval kernel.ONE) (wval c)
          (coef left) ↔
          StepFits WordRange (convAcc (coef left) (coef right) t) 0 1 (coef right (32 - t))
            (coef left) := by
        rw [wval_ZERO, wval_ONE, cVal, tIs]
        exact stepFits_congr WordRange 0 1 _ accIs (fun _ _ => rfl)
      cases o with
      | none =>
        simp only [spec_ok, ConvOutcome]
        exact fun all => stepPost (iff.2 (all t (by omega)))
      | some next =>
        obtain ⟨ok1, val1, nextCanon⟩ := stepPost
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_, ?_, nextCanon⟩, by omega⟩
        · rw [show 33 - previous.val = t + 1 by omega]
          intro k hk
          rw [val1 k hk, wval_ZERO, wval_ONE, cVal, tIs, convAcc]
          exact stepCoef_congr 0 1 _ accIs (fun _ _ => rfl) hk
        · intro t' ht'
          rw [show 33 - previous.val = t + 1 by omega] at ht'
          by_cases last : t' = t
          · subst last
            exact iff.1 ok1
          · exact steps t' (by omega)
    · rw [if_neg running]
      simp only [spec_ok, ConvOutcome]
      have finished : j.val = 0 := by scalar_tac
      rw [finished] at accIs steps
      exact ⟨steps, accIs, accCanon⟩
  · refine ⟨by simp, ?_, ?_, canon_repeat⟩
    · intro k _
      simp [coef_repeat, convAcc]
    · intro t ht
      simp at ht

/-- `none ↦ ¬ PowerFits WordRange ...`; `some r ↦ PowerFits WordRange ...`, `r` holds `powAcc`
below 33, and its words are canonical when those of `poly` are. -/
abbrev PowOutcome (poly : Words) (low high : kernel.Word) (times : Usize) : Option Words → Prop
  | none => ¬ PowerFits WordRange (coef poly) (wval low) (wval high) times.val
  | some r => PowerFits WordRange (coef poly) (wval low) (wval high) times.val ∧
      (∀ k < 33, coef r k = powAcc (coef poly) (wval low) (wval high) times.val k) ∧
      (Canon poly → Canon r)

/-- `power poly low high times` returns `some r` iff
`PowerFits WordRange (coef poly) (wval low) (wval high) times.val`, and then
`coef r k = powAcc (coef poly) (wval low) (wval high) times.val k` for `k < 33`, with `Canon r`
when `Canon poly`. -/
theorem power_result (poly : Words) (low high : kernel.Word) (times : Usize) :
    kernel.power poly low high times ⦃ o => PowOutcome poly low high times o ⦄ := by
  unfold kernel.power kernel.power_loop
  apply loop.spec_decr_nat
    (measure := fun state : Words × Usize => times.val - state.2.val)
    (inv := fun state : Words × Usize => state.2.val ≤ times.val ∧
      (∀ k < 33, coef state.1 k = powAcc (coef poly) (wval low) (wval high) state.2.val k) ∧
      (∀ m < state.2.val, StepFits WordRange (powAcc (coef poly) (wval low) (wval high) m)
        (wval low) (wval high) 0 (fun _ => 0)) ∧ (Canon poly → Canon state.1))
  · rintro ⟨acc, m⟩ ⟨bounded, accIs, steps, accCanon⟩
    dsimp only at bounded accIs steps accCanon
    simp only [kernel.power_loop.body]
    by_cases running : m < times
    · rw [if_pos running]
      have below : m.val < times.val := by scalar_tac
      obtain ⟨o, stepCall, stepPost⟩ := spec_imp_exists
        (step_result acc low high kernel.ZERO (Array.repeat 33#usize kernel.ZERO))
      rw [stepCall, bind_tc_ok]
      have zeroCoef : ∀ k < 33, coef (Array.repeat 33#usize kernel.ZERO) k =
          (fun _ => (0 : ℤ)) k := fun k _ => coef_repeat k
      have iff : StepFits WordRange (coef acc) (wval low) (wval high) (wval kernel.ZERO)
          (coef (Array.repeat 33#usize kernel.ZERO)) ↔
          StepFits WordRange (powAcc (coef poly) (wval low) (wval high) m.val) (wval low)
            (wval high) 0 (fun _ => 0) := by
        rw [wval_ZERO]
        exact stepFits_congr WordRange (wval low) (wval high) 0 accIs zeroCoef
      cases o with
      | none =>
        simp only [spec_ok, PowOutcome]
        exact fun all => stepPost (iff.2 (all m.val below))
      | some next =>
        obtain ⟨ok1, val1, nextCanon⟩ := stepPost
        obtain ⟨nextM, nextCall, _⟩ := spec_imp_exists
          (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
        have nextIs : nextM.val = m.val + 1 := by scalar_tac
        simp only [nextCall, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_, ?_, fun _ => nextCanon⟩, by omega⟩
        · rw [nextIs]
          intro k hk
          rw [val1 k hk, wval_ZERO, powAcc]
          exact stepCoef_congr (wval low) (wval high) 0 accIs zeroCoef hk
        · intro m' hm'
          rw [nextIs] at hm'
          by_cases last : m' = m.val
          · subst last
            exact iff.1 ok1
          · exact steps m' (by omega)
    · rw [if_neg running]
      simp only [spec_ok, PowOutcome]
      have finished : m.val = times.val := by scalar_tac
      rw [finished] at accIs steps
      exact ⟨steps, accIs, accCanon⟩
  · exact ⟨by simp, fun k _ => rfl, fun m hm => by simp at hm, id⟩

/-- `none ↦ ¬ ProductFits WordRange ...`; `some r ↦ ProductFits WordRange ...`, `r` holds the
pure product below 33 and its words are canonical. -/
abbrev ProdOutcome (root factor : Words) (left right : Usize) : Option Words → Prop
  | none => ¬ ProductFits WordRange (coef root) (coef factor) left.val right.val
  | some r => ProductFits WordRange (coef root) (coef factor) left.val right.val ∧
      (∀ k < 33, coef r k = powAcc (rightOf (coef root) (coef factor) right.val) 0 1 left.val k) ∧
      Canon r

/-- `product root factor left right` returns `some r` iff
`ProductFits WordRange (coef root) (coef factor) left.val right.val`, and then `coef r k` is the
pure product below 33 and `Canon r`. -/
theorem product_result (root factor : Words) (left right : Usize) :
    kernel.product root factor left right ⦃ o => ProdOutcome root factor left right o ⦄ := by
  unfold kernel.product
  obtain ⟨o, call, post⟩ := spec_imp_exists (convolve_result root root)
  rw [call, bind_tc_ok]
  cases o with
  | none =>
    simp only [spec_ok, ProdOutcome]
    exact fun all => post all.1
  | some square =>
  obtain ⟨fits1, squareIs, _⟩ := post
  obtain ⟨o, call, post⟩ := spec_imp_exists (convolve_result square factor)
  simp only [call, bind_tc_ok]
  have iff2 := convolveFits_congr WordRange squareIs (fun k (_ : k < 33) => rfl)
    (r := coef factor) (r' := coef factor)
  cases o with
  | none =>
    simp only [spec_ok, ProdOutcome]
    exact fun all => post (iff2.2 all.2.1)
  | some core =>
  obtain ⟨fits2, coreIs, coreCanon⟩ := post
  have coreIs' : ∀ k < 33, coef core k = coreOf (coef root) (coef factor) k := by
    intro k hk
    rw [coreIs k hk]
    exact convAcc_congr squareIs (fun _ _ => rfl) 33 k hk
  obtain ⟨o, call, post⟩ := spec_imp_exists
    (power_result core kernel.ONE kernel.MINUS_ONE right)
  simp only [call, bind_tc_ok]
  have iff3 := powerFits_congr WordRange 1 (-1) coreIs' right.val
  cases o with
  | none =>
    simp only [spec_ok, ProdOutcome]
    intro all
    apply post
    rw [wval_ONE, wval_MINUS_ONE]
    exact iff3.2 all.2.2.1
  | some shifted =>
  obtain ⟨fits3, shiftedIs, shiftedCanon⟩ := post
  rw [wval_ONE, wval_MINUS_ONE] at fits3 shiftedIs
  have shiftedIs' : ∀ k < 33, coef shifted k = rightOf (coef root) (coef factor) right.val k := by
    intro k hk
    rw [shiftedIs k hk]
    exact powAcc_congr 1 (-1) coreIs' right.val k hk
  obtain ⟨o, call, post⟩ := spec_imp_exists
    (power_result shifted kernel.ZERO kernel.ONE left)
  simp only [call]
  have iff4 := powerFits_congr WordRange 0 1 shiftedIs' left.val
  cases o with
  | none =>
    simp only [ProdOutcome]
    intro all
    apply post
    rw [wval_ZERO, wval_ONE]
    exact iff4.2 all.2.2.2
  | some r =>
  obtain ⟨fits4, rIs, rCanon⟩ := post
  rw [wval_ZERO, wval_ONE] at fits4 rIs
  refine ⟨⟨fits1, iff2.1 fits2, iff3.1 fits3, iff4.1 fits4⟩, fun k hk => ?_,
    rCanon (shiftedCanon coreCanon)⟩
  rw [rIs k hk]
  exact powAcc_congr 0 1 shiftedIs' left.val k hk

/-! The verifier. -/

theorem wordRange_coef (a : Words) (k : ℕ) : WordRange (coef a k) := word_range _

theorem wordRange_zero : WordRange 0 := wordRange_of_abs (e := 0) (by norm_num) (by simp)

/-- Every product of an `i128` input coefficient by a `u64` lies in the word range. -/
theorem wordRange_scaled (k : U64) (x : I128) : WordRange (k.val * x.val) := by
  have kb := k.hmax
  have xb := x.hBounds
  simp only [IScalarTy.I128_numBits_eq] at xb
  refine wordRange_of_abs (e := 191) (by norm_num) ?_
  rw [abs_mul]
  have : |(x.val : ℤ)| ≤ 2 ^ 127 := abs_le.mpr ⟨by norm_num at xb ⊢; omega, by
    norm_num at xb ⊢; omega⟩
  have : |(k.val : ℤ)| ≤ 2 ^ 64 := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have : k.val < 2 ^ 64 := by change k.val < 2 ^ 64 at kb; exact kb
    exact_mod_cast this.le
  calc |(k.val : ℤ)| * |(x.val : ℤ)| ≤ 2 ^ 64 * 2 ^ 127 := by gcongr
    _ = 2 ^ 191 := by norm_num

theorem abs_i128 (x : I128) : |(x.val : ℤ)| ≤ 2 ^ 127 := by
  have xb := x.hBounds
  simp only [IScalarTy.I128_numBits_eq] at xb
  exact abs_le.mpr ⟨by norm_num at xb ⊢; omega, by norm_num at xb ⊢; omega⟩

theorem abs_sliceCoef (s : Slice I128) (k : ℕ) : |sliceCoef s k| ≤ 2 ^ 127 := by
  unfold sliceCoef
  exact abs_i128 _

/-- The slice `[1]`. -/
def oneSlice : Slice I128 := ⟨[1#i128], by scalar_tac⟩

/-- The certificate `(1, 0, 0, [1], g, leaves)`. -/
def unitCert (g : Slice I128) (leaves : Slice kernel.DyadicLeaf) : kernel.UnitSignCertificate :=
  ⟨1#u64, 0#usize, 0#usize, oneSlice, g, leaves⟩

private theorem coef_one_slice (w : Words) (same : ∀ k, coef w k = sliceCoef oneSlice k) (k : ℕ) :
    coef w k = unitCoef k := by
  rw [same, unitCoef]
  rcases k with _ | k
  · rfl
  · simp [sliceCoef, oneSlice]

/-- For `p.length ≤ 33`, `g.length ≤ 33` and `∀ k, sliceCoef g k = sliceCoef p k`: there are loaded
words `gw` with `coef gw = sliceCoef g` and `deg` with `deg.val = g.length - 1` such that
`verify_unit_sign .Positive p (unitCert g leaves)` runs `check_leaves gw deg leaves` and returns
`Ok ⟨.Positive, p⟩` on `Ok` and the refusal otherwise. -/
theorem verify_unit (claim : kernel.UnitSignClaim) (notFirst : claim ≠ .FirstContact)
    (p g : Slice I128) (leaves : Slice kernel.DyadicLeaf)
    (fitsP : p.length ≤ 33) (fitsG : g.length ≤ 33) (same : ∀ k, sliceCoef g k = sliceCoef p k) :
    ∃ gw : Words, ∃ deg : Usize, (∀ k, coef gw k = sliceCoef g k) ∧ Canon gw ∧
      deg.val = g.length - 1 ∧
      kernel.verify_unit_sign claim p (unitCert g leaves) =
        (do
          let r ← kernel.check_leaves gw deg leaves
          match r with
          | .Ok _ => ok (.Ok ⟨claim, p⟩)
          | .Err e => ok (.Err e)) := by
  obtain ⟨o, loadP, postP⟩ := spec_imp_exists (load_spec p)
  cases o with
  | none => exact absurd fitsP (by simpa using postP)
  | some pw =>
  obtain ⟨-, sameP, canonP⟩ := postP
  obtain ⟨o, loadR, postR⟩ := spec_imp_exists (load_spec oneSlice)
  cases o with
  | none => exact absurd postR (by simp [oneSlice])
  | some rw =>
  obtain ⟨-, sameR, canonR⟩ := postR
  obtain ⟨o, loadG, postG⟩ := spec_imp_exists (load_spec g)
  cases o with
  | none => exact absurd fitsG (by simpa using postG)
  | some gw =>
  obtain ⟨-, sameG, canonG⟩ := postG
  obtain ⟨rootDeg, rootDegCall, rootDegVal⟩ := spec_imp_exists
    (formal_degree_spec (Slice.len oneSlice))
  obtain ⟨deg, degCall, degVal⟩ := spec_imp_exists (formal_degree_spec (Slice.len g))
  rw [Slice.len_val] at rootDegVal degVal
  have rootDeg0 : rootDeg.val = 0 := by rw [rootDegVal]; rfl
  refine ⟨gw, deg, sameG, canonG, degVal, ?_⟩
  unfold kernel.verify_unit_sign unitCert
  have shape : kernel.check_shape claim 0#usize 0#usize oneSlice = ok (.Ok ()) := by
    unfold kernel.check_shape
    have len : Slice.len oneSlice = 1#usize := by rfl
    obtain ⟨x, read, xIs⟩ := spec_imp_exists
      (Slice.index_usize_spec oneSlice 0#usize (by simp [oneSlice]))
    have x1 : x = 1#i128 := by simp [xIs, oneSlice]
    cases claim with
    | Nonnegative => simp [len, read, x1]
    | Positive => simp [len, read, x1]
    | FirstContact => exact absurd rfl notFirst
  simp only [shape, bind_tc_ok, loadP, loadR, loadG, rootDegCall, degCall]
  simp only [show ((1#u64 : U64) = 0#u64) = False by decide, if_false]
  have degLe : deg.val ≤ 32 := by omega
  obtain ⟨i2, c2, v2⟩ := spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
  obtain ⟨i3, c3, v3⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := rootDeg) (by scalar_tac))
  obtain ⟨i4, c4, v4⟩ := spec_imp_exists (Usize.add_spec (x := i2) (y := i3) (by scalar_tac))
  obtain ⟨i5, c5, v5⟩ := spec_imp_exists (Usize.add_spec (x := i4) (y := deg) (by scalar_tac))
  have small : ¬ (i5 > kernel.UNIT_SIGN_MAX_DEGREE) := by
    intro big
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE i5).1 big
    rw [max_degree_val] at this
    scalar_tac
  have zeroLe : ¬ ((0#usize : Usize) > kernel.UNIT_SIGN_MAX_DEGREE) := by
    intro big
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE 0#usize).1 big
    rw [max_degree_val] at this
    simp at this
  simp only [zeroLe, if_false, c2, c3, c4, c5, bind_tc_ok, small, word_from_u64_eq]
  have kOne : wval (ofU64 1#u64) = 1 := by rw [wval_ofU64]; rfl
  -- `k p` with `k = 1`
  have zeroCoef : ∀ i < 33, coef (Array.repeat 33#usize kernel.ZERO) i = (fun _ => (0 : ℤ)) i :=
    fun i _ => coef_repeat i
  have scaledFits : StepFits WordRange (coef pw) (wval (ofU64 1#u64)) (wval kernel.ZERO)
      (wval kernel.ZERO) (coef (Array.repeat 33#usize kernel.ZERO)) := by
    rw [stepFits_congr WordRange _ _ _ (fun _ _ => rfl) zeroCoef, kOne, wval_ZERO]
    refine ⟨Or.inl rfl, fun i _ => ?_⟩
    unfold SlotFits stepCoef
    simp only [zero_mul, one_mul, add_zero, mul_zero]
    exact ⟨wordRange_zero, wordRange_coef pw i, wordRange_zero, wordRange_coef pw i,
      wordRange_coef pw i⟩
  obtain ⟨scaled, scaledCall, scaledVal, scaledCanon⟩ := step_some scaledFits
  rw [scaledCall, bind_tc_ok]
  -- the product with root `[1]`
  have rootUnit := coef_one_slice rw sameR
  have squareUnit : ∀ i < 33, squareOf (coef rw) i = unitCoef i := by
    intro i hi
    have := convAcc_congr (l := coef rw) (l' := unitCoef) (r := coef rw) (r' := unitCoef)
      (fun j _ => rootUnit j) (fun j _ => rootUnit j) 33 i hi
    rw [squareOf, this, convAcc_unit _ le_rfl, if_pos hi, show 33 - 33 + i = i by omega]
  have productFits : ProductFits WordRange (coef rw) (coef gw) (0#usize : Usize).val
      (0#usize : Usize).val := by
    refine ⟨?_, ?_, fun m hm => by simp at hm, fun m hm => by simp at hm⟩
    · rw [convolveFits_congr WordRange (fun j _ => rootUnit j) (fun j _ => rootUnit j)]
      exact convolveFits_unit (fun i => by
          unfold unitCoef
          split_ifs
          · exact wordRange_of_abs (e := 0) (by norm_num) (by norm_num)
          · exact wordRange_zero)
        wordRange_zero
    · rw [convolveFits_congr WordRange squareUnit (fun j (_ : j < 33) => rfl)]
      exact convolveFits_unit (wordRange_coef gw) wordRange_zero
  obtain ⟨o, productCall, productPost⟩ := spec_imp_exists (product_result rw gw 0#usize 0#usize)
  cases o with
  | none => exact absurd productFits productPost
  | some certified =>
  obtain ⟨-, certifiedVal, certifiedCanon⟩ := productPost
  simp only [productCall, bind_tc_ok]
  have zeroVal : (0#usize : Usize).val = 0 := rfl
  rw [zeroVal] at certifiedVal
  have certifiedIs : ∀ i < 33, coef certified i = coef gw i := by
    intro i hi
    rw [certifiedVal i hi]
    simp only [rightOf, powAcc, coreOf]
    rw [convAcc_congr squareUnit (fun j (_ : j < 33) => rfl) 33 i hi, convAcc_unit _ le_rfl,
      if_pos hi, show 33 - 33 + i = i by omega]
  obtain ⟨o, diffCall, diffPost⟩ := spec_imp_exists
    (first_difference_result scaled certified scaledCanon certifiedCanon)
  have equal : ∀ i < 33, coef scaled i = coef certified i := by
    intro i hi
    rw [scaledVal i hi, certifiedIs i hi, stepCoef, kOne, wval_ZERO, sameG, same, ← sameP]
    simp [prev]
  have none : o = none := diffPost.2 equal
  subst none
  simp only [diffCall, bind_tc_ok]
  rfl

/-- The slice `[c]`. -/
def rootSlice (c : I128) : Slice I128 := ⟨[c], by scalar_tac⟩

/-- The certificate `(k, 0, 0, [c], g, leaves)`. -/
def constCert (k : U64) (c : I128) (g : Slice I128) (leaves : Slice kernel.DyadicLeaf) :
    kernel.UnitSignCertificate :=
  ⟨k, 0#usize, 0#usize, rootSlice c, g, leaves⟩

/-- For `p.length ≤ 33`, `g.length ≤ 33`, `0 < k.val`, `c.val ≠ 0` and
`k * p_i = c * c * g_i` for every `i`: there are loaded canonical words `gw` with
`coef gw = sliceCoef g` and `deg` with `deg.val = g.length - 1` such that
`verify_unit_sign .Positive p (constCert k c g leaves)` runs `check_leaves gw deg leaves` and
returns `Ok ⟨.Positive, p⟩` on `Ok` and the refusal otherwise. -/
theorem verify_const (p g : Slice I128) (leaves : Slice kernel.DyadicLeaf) (k : U64) (c : I128)
    (fitsP : p.length ≤ 33) (fitsG : g.length ≤ 33) (k0 : 0 < k.val) (c0 : c.val ≠ 0)
    (identity : ∀ i, (k.val : ℤ) * sliceCoef p i = c.val * c.val * sliceCoef g i) :
    ∃ gw : Words, ∃ deg : Usize, (∀ i, coef gw i = sliceCoef g i) ∧ Canon gw ∧
      deg.val = g.length - 1 ∧
      kernel.verify_unit_sign .Positive p (constCert k c g leaves) =
        (do
          let r ← kernel.check_leaves gw deg leaves
          match r with
          | .Ok _ => ok (.Ok ⟨.Positive, p⟩)
          | .Err e => ok (.Err e)) := by
  obtain ⟨o, loadP, postP⟩ := spec_imp_exists (load_spec p)
  cases o with
  | none => exact absurd fitsP (by simpa using postP)
  | some pw =>
  obtain ⟨-, sameP, _⟩ := postP
  obtain ⟨o, loadR, postR⟩ := spec_imp_exists (load_spec (rootSlice c))
  cases o with
  | none => exact absurd postR (by simp [rootSlice])
  | some rw =>
  obtain ⟨-, sameR, _⟩ := postR
  obtain ⟨o, loadG, postG⟩ := spec_imp_exists (load_spec g)
  cases o with
  | none => exact absurd fitsG (by simpa using postG)
  | some gw =>
  obtain ⟨-, sameG, canonG⟩ := postG
  obtain ⟨rootDeg, rootDegCall, rootDegVal⟩ := spec_imp_exists
    (formal_degree_spec (Slice.len (rootSlice c)))
  obtain ⟨deg, degCall, degVal⟩ := spec_imp_exists (formal_degree_spec (Slice.len g))
  rw [Slice.len_val] at rootDegVal degVal
  have rootDeg0 : rootDeg.val = 0 := by rw [rootDegVal]; rfl
  refine ⟨gw, deg, sameG, canonG, degVal, ?_⟩
  unfold kernel.verify_unit_sign constCert
  have shape : kernel.check_shape .Positive 0#usize 0#usize (rootSlice c) = ok (.Ok ()) := by
    unfold kernel.check_shape
    have len : Slice.len (rootSlice c) = 1#usize := by rfl
    obtain ⟨x, read, xIs⟩ := spec_imp_exists
      (Slice.index_usize_spec (rootSlice c) 0#usize (by simp [rootSlice]))
    have xc : x = c := by simp [xIs, rootSlice]
    have nonzero : (c != 0#i128) = true := bne_iff_ne.mpr (fun h => c0 (by rw [h]; rfl))
    simp [len, read, xc, nonzero]
  simp only [shape, bind_tc_ok, loadP, loadR, loadG, rootDegCall, degCall]
  have kne : k ≠ 0#u64 := fun h => by rw [h] at k0; simp at k0
  rw [if_neg kne]
  have degLe : deg.val ≤ 32 := by omega
  obtain ⟨i2, c2, v2⟩ := spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
  obtain ⟨i3, c3, v3⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := rootDeg) (by scalar_tac))
  obtain ⟨i4, c4, v4⟩ := spec_imp_exists (Usize.add_spec (x := i2) (y := i3) (by scalar_tac))
  obtain ⟨i5, c5, v5⟩ := spec_imp_exists (Usize.add_spec (x := i4) (y := deg) (by scalar_tac))
  have small : ¬ (i5 > kernel.UNIT_SIGN_MAX_DEGREE) := by
    intro big
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE i5).1 big
    rw [max_degree_val] at this
    scalar_tac
  have zeroLe : ¬ ((0#usize : Usize) > kernel.UNIT_SIGN_MAX_DEGREE) := by
    intro big
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE 0#usize).1 big
    rw [max_degree_val] at this
    simp at this
  simp only [zeroLe, if_false, c2, c3, c4, c5, bind_tc_ok, small, word_from_u64_eq]
  have kVal : wval (ofU64 k) = k.val := wval_ofU64 k
  have cb := abs_i128 c
  -- `k p`
  have zeroCoef : ∀ i < 33, coef (Array.repeat 33#usize kernel.ZERO) i = (fun _ => (0 : ℤ)) i :=
    fun i _ => coef_repeat i
  have stepFits : StepFits WordRange (coef pw) (wval (ofU64 k)) (wval kernel.ZERO)
      (wval kernel.ZERO) (coef (Array.repeat 33#usize kernel.ZERO)) := by
    rw [stepFits_congr WordRange _ _ _ (fun _ _ => rfl) zeroCoef, wval_ZERO]
    refine ⟨Or.inl rfl, fun i _ => ?_⟩
    unfold SlotFits stepCoef
    simp only [zero_mul, add_zero, mul_zero]
    have w : WordRange (wval (ofU64 k) * coef pw i) := by
      rw [kVal, sameP]
      refine wordRange_of_abs (e := 191) (by norm_num) ?_
      rw [abs_mul]
      have kb := k.hmax
      have : |(k.val : ℤ)| ≤ 2 ^ 64 := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        have : k.val < 2 ^ 64 := by change k.val < 2 ^ 64 at kb; exact kb
        exact_mod_cast this.le
      calc |(k.val : ℤ)| * |sliceCoef p i| ≤ 2 ^ 64 * 2 ^ 127 := by
            gcongr
            exact abs_sliceCoef p i
        _ = 2 ^ 191 := by norm_num
    exact ⟨wordRange_zero, w, wordRange_zero, w, w⟩
  obtain ⟨scaled, scaledCall, scaledVal, scaledCanon⟩ := step_some stepFits
  rw [scaledCall, bind_tc_ok]
  -- the product with root `[c]`
  have rootIs : ∀ i, coef rw i = c.val * unitCoef i := by
    intro i
    rw [sameR, unitCoef]
    rcases i with _ | i
    · simp [sliceCoef, rootSlice]
    · simp [sliceCoef, rootSlice]
  have squareIs : ∀ i < 33, squareOf (coef rw) i = c.val * c.val * unitCoef i := by
    intro i hi
    have := convAcc_congr (l := coef rw) (l' := fun j => c.val * unitCoef j) (r := coef rw)
      (r' := fun j => c.val * unitCoef j) (fun j _ => rootIs j) (fun j _ => rootIs j) 33 i hi
    rw [squareOf, this, convAcc_smul_left, convAcc_unit _ le_rfl, if_pos hi,
      show 33 - 33 + i = i by omega]
    ring
  have productFits : ProductFits WordRange (coef rw) (coef gw) (0#usize : Usize).val
      (0#usize : Usize).val := by
    refine ⟨?_, ?_, fun m hm => by simp at hm, fun m hm => by simp at hm⟩
    · rw [convolveFits_congr WordRange (fun j _ => rootIs j) (fun j _ => rootIs j)]
      refine convolveFits_const c.val (fun i => ?_) wordRange_zero
      unfold unitCoef
      split_ifs
      · simp only [mul_one]
        refine wordRange_of_abs (e := 254) (by norm_num) ?_
        rw [abs_mul]
        calc |(c.val : ℤ)| * |(c.val : ℤ)| ≤ 2 ^ 127 * 2 ^ 127 := by gcongr
          _ = 2 ^ 254 := by norm_num
      · simp only [mul_zero]; exact wordRange_zero
    · rw [convolveFits_congr WordRange (l' := fun j => c.val * c.val * unitCoef j) squareIs
        (fun j (_ : j < 33) => rfl)]
      refine convolveFits_const (c.val * c.val) (fun i => ?_) wordRange_zero
      rw [sameG]
      refine wordRange_of_abs (e := 381) (by norm_num) ?_
      rw [abs_mul, abs_mul]
      calc |(c.val : ℤ)| * |(c.val : ℤ)| * |sliceCoef g i| ≤ 2 ^ 127 * 2 ^ 127 * 2 ^ 127 := by
            gcongr
            exact abs_sliceCoef g i
        _ = 2 ^ 381 := by rw [← pow_add, ← pow_add]
  obtain ⟨o, productCall, productPost⟩ := spec_imp_exists (product_result rw gw 0#usize 0#usize)
  cases o with
  | none => exact absurd productFits productPost
  | some certified =>
  obtain ⟨-, certifiedVal, certifiedCanon⟩ := productPost
  simp only [productCall, bind_tc_ok]
  have zeroVal : (0#usize : Usize).val = 0 := rfl
  rw [zeroVal] at certifiedVal
  have certifiedIs : ∀ i < 33, coef certified i = c.val * c.val * coef gw i := by
    intro i hi
    rw [certifiedVal i hi]
    simp only [rightOf, powAcc, coreOf]
    rw [convAcc_congr (l' := fun j => c.val * c.val * unitCoef j) squareIs
      (fun j (_ : j < 33) => rfl) 33 i hi, convAcc_smul_left, convAcc_unit _ le_rfl,
      if_pos hi, show 33 - 33 + i = i by omega]
  obtain ⟨o, diffCall, diffPost⟩ := spec_imp_exists
    (first_difference_result scaled certified scaledCanon certifiedCanon)
  have equal : ∀ i < 33, coef scaled i = coef certified i := by
    intro i hi
    rw [scaledVal i hi, certifiedIs i hi, stepCoef, wval_ZERO, kVal, sameP, sameG, ← identity]
    simp [prev]
  have none : o = none := diffPost.2 equal
  subst none
  simp only [diffCall, bind_tc_ok]
  rfl

/-- The integer polynomial of a coefficient slice, read at 33 coefficients. -/
noncomputable def slicePoly (s : Slice I128) : ℤ[X] :=
  ∑ k ∈ Finset.range 33, C (sliceCoef s k) * X ^ k

/-- Loaded words with the coefficients of `s` have `toPoly w = slicePoly s`. -/
theorem toPoly_loaded {s : Slice I128} {w : Words} (same : ∀ k, coef w k = sliceCoef s k) :
    toPoly w = slicePoly s := by
  unfold toPoly slicePoly
  simp only [same]

/-- If `verify_unit_sign claim p cert` returns `Ok proof`: `ShapeOk claim`, `0 < cert.scale.val`,
`p`, `cert.root`, `cert.factor` of at most 33 coefficients,
`C k * slicePoly p = slicePoly root ^ 2 * slicePoly factor * (1 - X) ^ β * X ^ α`, and loaded
factor words `factorw` with `CoverAccepts factorw (cert.factor.length - 1) cert.leaves`. -/
theorem verify_accepted {claim : kernel.UnitSignClaim} {p : Slice I128}
    {cert : kernel.UnitSignCertificate} {proof : kernel.UnitSignProof}
    (call : kernel.verify_unit_sign claim p cert = ok (.Ok proof)) :
    ShapeOk claim cert.left_order.val cert.right_order.val cert.root ∧ 0 < cert.scale.val ∧
      p.length ≤ 33 ∧ cert.root.length ≤ 33 ∧ cert.factor.length ≤ 33 ∧
      C (cert.scale.val : ℤ) * slicePoly p = slicePoly cert.root ^ 2 * slicePoly cert.factor *
        (1 - X) ^ cert.right_order.val * X ^ cert.left_order.val ∧
      ∃ factorw : Words, (∀ k, coef factorw k = sliceCoef cert.factor k) ∧ Canon factorw ∧
        CoverAccepts factorw (cert.factor.length - 1) cert.leaves := by
  revert call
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
  obtain ⟨fitsF, sameF, canonF⟩ := loadPost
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
    (check_leaves_result factorw deg cert.leaves (by omega) canonF)
  simp only [leavesCall, bind_tc_ok]
  cases r with
  | Err e => simp
  | Ok covered =>
  intro _
  have identity : C (wval (ofU64 cert.scale)) * toPoly pw =
      toPoly rootw ^ 2 * toPoly factorw * (1 - X) ^ cert.right_order.val *
        X ^ cert.left_order.val := by
    rw [← productPost certified rfl, ← toPoly_congr (differencePost rfl),
      scaledPost scaled rfl, toPoly_repeat]
    simp only [wval_ZERO, map_zero, zero_mul, add_zero, mul_zero]
    ring
  rw [toPoly_loaded sameP, toPoly_loaded sameR, toPoly_loaded sameF, wval_ofU64] at identity
  refine ⟨shape, scalePos, fitsP, fitsR, fitsF, identity, factorw, sameF, canonF, ?_⟩
  rw [← degVal]
  exact leavesPost.1.1 rfl

/-- With `root.val = [c]`, the identity at `α = β = 0`, and `i < 33`:
`k * sliceCoef p i = c.val ^ 2 * sliceCoef factor i`. -/
theorem identity_coeff {p root factor : Slice I128} {k : ℤ} {c : I128}
    (rootIs : root.val = [c])
    (identity : C k * slicePoly p = slicePoly root ^ 2 * slicePoly factor * (1 - X) ^ 0 * X ^ 0)
    {i : ℕ} (hi : i < 33) : k * sliceCoef p i = c.val ^ 2 * sliceCoef factor i := by
  have rootPoly : slicePoly root = C c.val := by
    unfold slicePoly
    rw [Finset.sum_eq_single 0]
    · simp [sliceCoef, rootIs]
    · intro j _ hj
      rw [sliceCoef_ge root (by simp [Slice.length, rootIs]; omega)]
      simp
    · simp
  have coeffSlice (s : Slice I128) : (slicePoly s).coeff i = sliceCoef s i := by
    unfold slicePoly
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [coeff_C_mul_X_pow, if_neg (Ne.symm hj)]
    · intro absent
      exact absurd (Finset.mem_range.mpr hi) absent
  have := congrArg (fun q : ℤ[X] => q.coeff i) identity
  simp only [pow_zero, mul_one, rootPoly, coeff_C_mul, ← C_pow] at this
  rwa [coeffSlice, coeffSlice] at this

end Navier.UnitSignCapture.Capacity
