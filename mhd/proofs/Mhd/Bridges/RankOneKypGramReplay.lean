import Mhd.Bridges.RankOneKypWideLimbs
import Mhd.Bridges.WideWitnessValues
import Mhd.Frontiers.RankOneKypGrowthCertificate

/-! Soundness of the extracted integer Gram residual test at the collision midpoint. -/

namespace Mhd.RankOneKypGramReplay

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.RankOneKypWideWitness.wide_witness
open RankOneKypWideLimbs RankOneKypWideWitness RankOneKypWitnessArithmetic
open Matrix RankOneKypGrowthData RankOneKypGrowthCertificate RankOneKypJointDualData

set_option autoImplicit false

private abbrev Grid := Array (Array I128 7#usize) 7#usize

private def lookup {α : Type} [Inhabited α] (row : Array α 7#usize) (k : ℕ) : α :=
  row.val[k]?.getD default

private def entry (m : Grid) (i j : ℕ) : ℤ := (lookup (lookup m i) j).val

/-- The real matrix supplied to the Gram test, whose entries have denominator one million. -/
noncomputable def factorValue (m : Array (Array I128 7#usize) 7#usize) : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => (entry m i j : ℝ) / 1000000

private def gramEntry (m : Grid) (i j : ℕ) : ℤ :=
  ∑ k : Fin 7, entry m k i * entry m k j

private def residualNumerator (g a h : Grid) (i j : ℕ) : ℤ :=
  entry h i j * 8000000000 + gramEntry a i j * 20 - gramEntry g i j * 64 -
    (if i = j then 272000000000000 else 0)

private theorem read_index {α : Type} [Inhabited α] (row : Array α 7#usize)
    (i : Usize) (hi : i.val < 7) :
    row.index_usize i = ok (lookup row i.val) := by
  have hlen : i.val < row.val.length := row.property.symm ▸ hi
  simp [Array.index_usize, lookup, List.getElem?_eq_getElem hlen]

private theorem increment (i : Usize) (hi : i.val < 7) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have hmax : 4294967295 ≤ Usize.max := Usize.cMax_bound.1
  exact spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
    (by change i.val + 1 ≤ Usize.max; omega))

private theorem on_success {α : Type} {m : Result α} {out : α} {P : α → Prop}
    (hrun : m = ok out) (hs : spec m P) : P out := by
  simpa only [hrun, spec_ok] using hs

private theorem of_signed {a : I128} {z : limbs.Int} (h : limbs.from_i128 a = ok z) :
    value z = a.val := by
  have hv := on_success h (from_i128_spec a)
  exact hv

private theorem of_add {a b z : limbs.Int} (h : limbs.add a b = ok (some z)) :
    value z = value a + value b := (on_success h (add_spec a b)) z rfl

private theorem of_sub {a b z : limbs.Int} (h : limbs.sub a b = ok (some z)) :
    value z = value a - value b := (on_success h (sub_spec a b)) z rfl

private theorem of_mul {a b z : limbs.Int} (h : limbs.mul a b = ok (some z)) :
    value z = value a * value b := (on_success h (mul_spec a b)) z rfl

/-- In a successful traversal, every index up to the requested index must have passed
its test. A rejecting exit, failed array operation, or divergence cannot skip an index. -/
private theorem checked_indices {α : Type} (body : Usize → Result (ControlFlow Usize α))
    (accepted : α) (P : Fin 7 → Prop)
    (step : ∀ (k : Usize) (hk : k.val < 7) (flow : ControlFlow Usize α),
      body k = ok flow →
        match flow with
        | done r => r ≠ accepted
        | cont k' => k'.val = k.val + 1 ∧ P ⟨k.val, hk⟩)
    (run : loop body 0#usize = ok accepted) : ∀ j, P j := by
  intro j
  suffices fromStart : ∀ (k : Usize), k.val ≤ j.val → loop body k = ok accepted → P j by
    exact fromStart 0#usize (Nat.zero_le _) run
  intro k hk hr
  generalize hn : j.val - k.val = n
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    have hlt : k.val < 7 := lt_of_le_of_lt hk j.isLt
    rw [loop] at hr
    cases hb : body k with
    | fail e => simp [hb] at hr
    | div => simp [hb] at hr
    | ok flow =>
      cases flow with
      | done r =>
        have heq : r = accepted := by simpa only [hb, ok.injEq] using hr
        exact ((step k hlt _ hb) heq).elim
      | cont k' =>
        obtain ⟨hv, hp⟩ := step k hlt _ hb
        by_cases heq : k.val = j.val
        · exact (Fin.ext heq : (⟨k.val, hlt⟩ : Fin 7) = j) ▸ hp
        · exact ih (j.val - k'.val) (by omega) k' (by omega) (by simpa only [hb] using hr) rfl

private theorem dot_spec (m : Grid) (i j : Usize) (hi : i.val < 7) (hj : j.val < 7) :
    gram.dot m i j ⦃ fun r => ∀ out, r = some out → value out = gramEntry m i.val j.val ⦄ := by
  let partialSum (k : ℕ) := ∑ n ∈ Finset.range k, entry m n i.val * entry m n j.val
  let inv : Usize × limbs.Int → Prop := fun (k, s) => k.val ≤ 7 ∧ value s = partialSum k.val
  obtain ⟨zero, hz, hzval⟩ := spec_imp_exists (from_i128_spec 0#i128)
  unfold gram.dot gram.dot_loop
  rw [hz, bind_tc_ok]
  apply loop.spec_decr_nat (fun st => 7 - st.1.val) inv
  · rintro ⟨k, s⟩ ⟨hk, hs⟩
    unfold gram.dot_loop.body
    by_cases ht : k < 7#usize
    · have hlt : k.val < 7 := ht
      obtain ⟨a, ha, hav⟩ := spec_imp_exists
        (from_i128_spec (lookup (lookup m k.val) i.val))
      obtain ⟨b, hb, hbv⟩ := spec_imp_exists
        (from_i128_spec (lookup (lookup m k.val) j.val))
      obtain ⟨r, hprod, hprodv⟩ := spec_imp_exists (mul_spec a b)
      simp only [if_pos ht, read_index m k hlt, read_index (lookup m k.val) i hi,
        read_index (lookup m k.val) j hj, ha, hb, hprod, bind_tc_ok]
      cases r with
      | none => simp
      | some product =>
        obtain ⟨r, hadd, haddv⟩ := spec_imp_exists (add_spec s product)
        simp only [hadd, bind_tc_ok]
        cases r with
        | none => simp
        | some next =>
          obtain ⟨k', hk', hkv⟩ := increment k hlt
          simp only [hk', bind_tc_ok, spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [haddv next rfl, hprodv product rfl, hav, hbv, hs, hkv]
          exact (Finset.sum_range_succ _ _).symm
    · have hkeq : k.val = 7 := by
        change ¬ k.val < 7 at ht
        omega
      simp only [if_neg ht, spec_ok]
      rintro _ ⟨rfl⟩
      rw [hs, hkeq]
      exact (Fin.sum_univ_eq_sum_range _ _).symm
  · refine ⟨by decide, ?_⟩
    change value zero = partialSum 0
    change value zero = 0 at hzval
    simpa only [partialSum, Finset.range_zero, Finset.sum_empty] using hzval

private theorem of_dot {m : Grid} {i j : Usize} (hi : i.val < 7) (hj : j.val < 7)
    {out : limbs.Int} (h : gram.dot m i j = ok (some out)) :
    value out = gramEntry m i.val j.val := (on_success h (dot_spec m i j hi hj)) out rfl

private theorem of_residual {g a h : Grid} {i j : Usize} (hi : i.val < 7) (hj : j.val < 7)
    {out : limbs.Int} (hr : gram.residual g a h i j = ok (some out)) :
    value out = residualNumerator g a h i.val j.val := by
  have offset : (if i = j then ok 272000000000000#i128 else ok 0#i128) =
      ok (if i = j then 272000000000000#i128 else 0#i128) := by split <;> rfl
  simp (disch := rfl) only [gram.residual, offset, read_index h i hi, read_index (lookup h i.val) j hj,
    bind_tc_ok, bind_run (α := limbs.Int), bind_some] at hr
  obtain ⟨_, he, _, hc, _, hh, _, hda, _, hca, _, ha, _, hdg, _, hcg, _, hg,
    _, hsum, _, hdiff, _, hdiag, hsub⟩ := hr
  rw [of_sub hsub, of_sub hdiff, of_add hsum, of_mul hh, of_mul ha, of_mul hg,
    of_dot hi hj hda, of_dot hi hj hdg, of_signed he, of_signed hc, of_signed hca,
    of_signed hcg, of_signed hdiag]
  by_cases hij : i = j
  · subst j; simp [residualNumerator, entry]
  · have hv : i.val ≠ j.val := fun h => hij (UScalar.eq_of_val_eq h)
    simp [hij, hv, residualNumerator, entry]

private theorem of_bound {x : limbs.Int} (h : gram.within_residual_bound x = ok (some true)) :
    |value x| ≤ 64000000000 := by
  simp (disch := rfl) only [gram.within_residual_bound, bind_run (α := limbs.Int),
    bind_some, bind_run (α := Bool), ok.injEq, Option.some.injEq] at h
  obtain ⟨_, hb, _, hu, _, hl, p, hp, _, hn, q, hq, h⟩ := h
  have hb' : value _ = 64000000000 := of_signed hb
  have hu' := of_sub hu
  have hl' := of_add hl
  have hn' := on_success hn (neg_spec _)
  have hp' := on_success hp (positive_spec _)
  have hq' := on_success hq (positive_spec _)
  have hf : p = false ∧ q = false := by
    cases p <;> cases q <;> first | exact ⟨rfl, rfl⟩ | cases h
  obtain ⟨rfl, rfl⟩ := hf
  have hup := of_decide_eq_false hp'.symm
  have hlow := of_decide_eq_false hq'.symm
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem of_check_row (g a h : Grid) (i : Usize) (hi : i.val < 7)
    (hr : gram.check_row g a h i = ok (.Ok ())) (j : Fin 7) :
    |residualNumerator g a h i.val j| ≤ 64000000000 := by
  apply checked_indices (gram.check_row_loop.body g a h i) (.Ok ())
    (fun j => |residualNumerator g a h i.val j| ≤ 64000000000) _ hr j
  intro k hk flow hrun
  unfold gram.check_row_loop.body at hrun
  obtain ⟨k', hincr, hkv⟩ := increment k hk
  rw [if_pos (show k < 7#usize from hk)] at hrun
  obtain ⟨r, hrs, hrun⟩ := bind_eq_ok hrun
  cases r with
  | none => cases hrun; simp
  | some v =>
    obtain ⟨r, hb, hrun⟩ := bind_eq_ok hrun
    cases r with
    | none => cases hrun; simp
    | some b =>
      cases b with
      | false => cases hrun; simp
      | true =>
        simp only [if_true, hincr, bind_tc_ok, ok.injEq] at hrun
        subst flow
        exact ⟨hkv, of_residual hi hk hrs ▸ of_bound hb⟩

private theorem of_checked_rows (g a h : Grid)
    (hr : gram.verify_factor_loop g a h 0#usize = ok (.Ok ())) :
    ∀ i j : Fin 7, |residualNumerator g a h i j| ≤ 64000000000 := by
  apply checked_indices (gram.verify_factor_loop.body g a h) (.Ok ())
    (fun i => ∀ j : Fin 7, |residualNumerator g a h i j| ≤ 64000000000) _ hr
  intro k hk flow hrun
  unfold gram.verify_factor_loop.body at hrun
  obtain ⟨k', hincr, hkv⟩ := increment k hk
  rw [if_pos (show k < 7#usize from hk)] at hrun
  obtain ⟨r, hr, hrun⟩ := bind_eq_ok hrun
  cases r with
  | Err e => cases hrun; simp
  | Ok u =>
    cases u
    simp only [hincr, bind_tc_ok, ok.injEq] at hrun
    subst flow
    exact ⟨hkv, of_check_row g a h k hk hr⟩

private theorem factor_gram (g : Grid) (i j : Fin 7) :
    (gramEntry g i j : ℝ) = 1000000000000 * ((factorValue g)ᵀ * factorValue g) i j := by
  simp only [gramEntry, Int.cast_sum, Int.cast_mul, Matrix.mul_apply, Matrix.transpose_apply,
    factorValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private def resultGrid (computation : Result Grid) : Grid :=
  match computation with
  | ok m => m
  | _ => default

private abbrev midpointJacobian := resultGrid gram.jacobian
private abbrev centerHessian := resultGrid gram.half_hessian

private theorem jacobian_run : gram.jacobian = ok midpointJacobian := rfl
private theorem hessian_run : gram.half_hessian = ok centerHessian := rfl

set_option maxHeartbeats 1200000 in
private theorem jacobian_entry (i : Fin 6) (j : Fin 7) :
    (entry midpointJacobian i j : ℝ) = 8000000 * jacobian midpoint i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [jacobian, RankOneKypGrowthCertificate.midpoint, cons_val_succ] <;> norm_cast

private theorem jacobian_padding (j : Fin 7) : entry midpointJacobian 6 j = 0 := by
  fin_cases j <;> rfl

set_option maxHeartbeats 1200000 in
private theorem hessian_entry (i j : Fin 7) :
    (entry centerHessian i j : ℝ) = 8000 * halfHessian physicalWeightCenter i j := by
  have w0 : physicalWeightCenter 0 = 341602 / 1000 := rfl
  have w1 : physicalWeightCenter 1 = 330733 / 1000 := rfl
  have w2 : physicalWeightCenter 2 = 186905 / 1000 := rfl
  have w3 : physicalWeightCenter 3 = 129570 / 1000 := rfl
  have w4 : physicalWeightCenter 4 = -84681 / 1000 := rfl
  have w5 : physicalWeightCenter 5 = -16230 / 1000 := rfl
  fin_cases i <;> fin_cases j <;>
    norm_num [halfHessian, w0, w1, w2, w3, w4, w5, cons_val_succ] <;> norm_cast

private theorem jacobian_gram (i j : Fin 7) :
    (gramEntry midpointJacobian i j : ℝ) =
      64000000000000 * ((jacobian midpoint)ᵀ * jacobian midpoint) i j := by
  simp only [gramEntry, Int.cast_sum, Int.cast_mul]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, jacobian_padding, Int.cast_zero, mul_zero,
    add_zero, jacobian_entry, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem scaled_residual (g : Grid) (i j : Fin 7) :
    (residualNumerator g midpointJacobian centerHessian i j : ℝ) =
      64000000000000 * (halfHessian physicalWeightCenter i j +
        20 * ((jacobian midpoint)ᵀ * jacobian midpoint) i j -
        ((factorValue g)ᵀ * factorValue g) i j -
        (17 / 4) * (1 : Matrix (Fin 7) (Fin 7) ℝ) i j) := by
  simp only [residualNumerator, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat]
  rw [hessian_entry, jacobian_gram, factor_gram g]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hval, Matrix.one_apply_ne hij]
    ring

/-- Every successful Rust replay bounds all 49 midpoint residual entries for its input factor. -/
theorem verify_factor_sound {factor : Array (Array I128 7#usize) 7#usize}
    (h : gram.verify_factor factor = ok (.Ok ())) :
    MidpointGramCheck (factorValue factor) := by
  simp only [gram.verify_factor, jacobian_run, hessian_run, bind_tc_ok] at h
  intro i j
  have hraw := of_checked_rows factor midpointJacobian centerHessian h i j
  have hreals : |(residualNumerator factor midpointJacobian centerHessian i j : ℝ)| ≤ 64000000000 := by
    exact_mod_cast hraw
  rw [scaled_residual, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64000000000000)] at hreals
  linarith

end Mhd.RankOneKypGramReplay
