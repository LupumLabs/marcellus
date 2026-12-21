/-
  Machine-checked proofs of Ch. 33 book-versus-tax income divergence,
  exact multi-precision implied taxable income, Park & Tilford padding and
  direct-surplus-charge artifice, and United Cigar Stores effective-tax-rate
  brackets (Graham and Dodd, Security Analysis, Ch. 33, pp. 435-441).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.Participating
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.DebtDiscount

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.debt_discount
open SecurityAnalysis.Generated.book_tax_divergence

namespace SecurityAnalysis

private theorem bt_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem bt_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem bt_u128_add_wp (a b : Std.U128) (h : a.val + b.val ≤ U128.max) :
    (a + b) ⦃ z => z.val = a.val + b.val ⦄ := by
  have hspec := UScalar.add_spec (x := a) (y := b) (by simpa [U128.max] using h)
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem bt_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem bt_u128_mul_wp (a b : Std.U128) (h : a.val * b.val ≤ U128.max) :
    (a * b) ⦃ z => z.val = a.val * b.val ⦄ := by
  have hspec := UScalar.mul_spec (x := a) (y := b) (by simpa [U128.max] using h)
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem bt_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem bt_u128_rem_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a % b) ⦃ z => z.val = a.val % b.val ⦄ := by
  have hspec := UScalar.rem_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem bt_usize_add1_wp (a : Std.Usize) (h : a.val + 1 ≤ Usize.max) :
    (a + 1#usize) ⦃ z => z.val = a.val + 1 ⦄ := by
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  have hmax : UScalar.max UScalarTy.Usize = Usize.max := by scalar_tac
  have hbound : a.val + (1#usize : Std.Usize).val ≤ UScalar.max UScalarTy.Usize := by
    omega
  have hspec := UScalar.add_spec (x := a) (y := 1#usize) hbound
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; rw [h1] at hz_val; exact hz_val

private theorem bt_usize_sub1_wp (a : Std.Usize) (h : 1 ≤ a.val) :
    (a - 1#usize) ⦃ z => z.val = a.val - 1 ⦄ := by
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  have hspec := UScalar.sub_spec (x := a) (y := 1#usize) (by rw [h1]; exact h)
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; rw [h1] at hz_val; exact hz_val.1

private theorem bt_try_branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

private theorem bt_try_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl

private theorem bt_try_ok_wp {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E)
      ⦃ cf => cf = core.ops.control_flow.ControlFlow.Continue v ⦄ := by
  rw [bt_try_branch_ok, WP.spec_ok]

private theorem bt_try_err_wp {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E)
      ⦃ cf => cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) ⦄ := by
  rw [bt_try_branch_err, WP.spec_ok]

private theorem bt_from_residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      T (core.convert.FromSame E) (core.result.Result.Err e) =
      ok (core.result.Result.Err e) := rfl

private theorem bt_radix64_val : (RADIX_64 : Std.U128).val = 2 ^ 64 := by
  unfold RADIX_64; norm_num

private theorem bt_u128_max_val : U128.max = 2 ^ 128 - 1 := by scalar_tac

private theorem bt_slice_index (s : Slice Std.U128) (idx : Std.Usize) (hlt : idx.val < s.length) :
    Slice.index_usize s idx ⦃ x => s.val[idx.val]? = some x ⦄ := by
  have hspec := Slice.index_usize_spec s idx hlt
  obtain ⟨x, hx_eq, hx_val⟩ := WP.spec_imp_exists hspec
  rw [hx_eq, WP.spec_ok]
  have hlen : idx.val < s.val.length := hlt
  rw [List.getElem?_eq_getElem hlen]
  exact congrArg some hx_val.symm

private theorem bt_period_index (periods : Slice KernelBookTaxPeriod) (idx : Std.Usize)
    (hlt : idx.val < periods.length) :
    Slice.index_usize periods idx ⦃ p => periods.val[idx.val]? = some p ⦄ := by
  have hspec := Slice.index_usize_spec periods idx hlt
  obtain ⟨p, hp_eq, hp_val⟩ := WP.spec_imp_exists hspec
  rw [hp_eq, WP.spec_ok]
  have hlen : idx.val < periods.val.length := hlt
  rw [List.getElem?_eq_getElem hlen]
  exact congrArg some hp_val.symm

/-! ### Exact base-2^64 BigNat value and invariants -/

/-- Exact natural-number value of a little-endian base-`2^64` limb list. -/
def bigVal : List Std.U128 → ℕ
  | [] => 0
  | l :: ls => l.val + 2 ^ 64 * bigVal ls

/-- Every limb in a base-`2^64` limb list is strictly below `2^64`. -/
def bigLimbsOk (ls : List Std.U128) : Prop :=
  ∀ l ∈ ls, l.val < 2 ^ 64

/-- Limb value at index `k`, zero-padded beyond list length. -/
def limbVal (ls : List Std.U128) (k : ℕ) : ℕ :=
  (ls[k]?.map (fun x => x.val)).getD 0

/-- Exact prefix value `∑_{j < k} ls[j] * (2^64)^j`. -/
def bigValPrefix (ls : List Std.U128) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bigValPrefix ls k + limbVal ls k * (2 ^ 64) ^ k

private theorem bigVal_append_singleton (ls : List Std.U128) (x : Std.U128) :
    bigVal (ls ++ [x]) = bigVal ls + x.val * (2 ^ 64) ^ ls.length := by
  induction ls with
  | nil => simp [bigVal]
  | cons h t ih =>
    simp only [List.cons_append, List.length_cons, bigVal, ih, pow_succ]
    ring

private theorem bigVal_eq_prefix_of_ge :
    ∀ (ls : List Std.U128) (k : ℕ), ls.length ≤ k → bigVal ls = bigValPrefix ls k := by
  intro ls
  induction ls with
  | nil =>
    intro k _
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold bigValPrefix limbVal
      simp only [List.getElem?_nil, Option.map_none, Option.getD_none, zero_mul, add_zero]
      exact ih (Nat.zero_le _)
  | cons h t ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      have ht : bigVal t = bigValPrefix t k := ih k (by simpa using hk)
      have hshift : ∀ m, bigValPrefix (h :: t) (m + 1) = h.val + 2 ^ 64 * bigValPrefix t m := by
        intro m
        induction m with
        | zero =>
          simp [bigValPrefix, limbVal]
        | succ m ihm =>
          unfold bigValPrefix
          rw [ihm]
          have hlv : limbVal (h :: t) (m + 1) = limbVal t m := rfl
          rw [hlv, pow_succ]
          ring
      rw [hshift k, ← ht]; rfl

private theorem limbVal_lt_radix (ls : List Std.U128) (hok : bigLimbsOk ls) (k : ℕ) :
    limbVal ls k < 2 ^ 64 := by
  unfold limbVal
  cases h : ls[k]? with
  | none => norm_num
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    exact hok x (List.mem_of_getElem? h)

private theorem bigValPrefix_lt_pow (ls : List Std.U128) (hok : bigLimbsOk ls) :
    ∀ k, bigValPrefix ls k < (2 ^ 64) ^ k := by
  intro k
  induction k with
  | zero => simp [bigValPrefix]
  | succ k ih =>
    unfold bigValPrefix
    have hlt := limbVal_lt_radix ls hok k
    have h1 : limbVal ls k * (2 ^ 64) ^ k ≤ (2 ^ 64 - 1) * (2 ^ 64) ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 ^ 64 - 1) * (2 ^ 64) ^ k + (2 ^ 64) ^ k = (2 ^ 64) ^ (k + 1) := by
      rw [pow_succ]; have : (2 ^ 64 : ℕ) ≥ 1 := by norm_num
      zify [this]; ring
    omega

private theorem limb_at_spec (a : Slice Std.U128) (idx : Std.Usize) :
    limb_at a idx ⦃ x => x.val = limbVal a.val idx.val ⦄ := by
  unfold limb_at
  by_cases hlt : idx < Slice.len a
  · simp only [hlt, ↓reduceIte]
    have hltv : idx.val < a.length := by
      have : (Slice.len a).val = a.length := by scalar_tac
      scalar_tac
    have hspec := bt_slice_index a idx hltv
    obtain ⟨x, hx_eq, hx_mem⟩ := WP.spec_imp_exists hspec
    rw [hx_eq, WP.spec_ok]
    unfold limbVal; rw [hx_mem]; rfl
  · simp only [hlt, ↓reduceIte, WP.spec_ok]
    have hge : a.val.length ≤ idx.val := by
      have : (Slice.len a).val = a.length := by scalar_tac
      scalar_tac
    unfold limbVal
    rw [List.getElem?_eq_none hge]
    decide

private theorem big_cmp_loop_aux (a b : Slice Std.U128)
    (ha : bigLimbsOk a.val) (hb : bigLimbsOk b.val) :
    ∀ (k : ℕ) (i : Std.Usize), i.val = k →
      big_cmp_loop a b i ⦃ ord =>
        (ord = .Less ↔ bigValPrefix a.val k < bigValPrefix b.val k) ∧
        (ord = .Equal ↔ bigValPrefix a.val k = bigValPrefix b.val k) ∧
        (ord = .Greater ↔ bigValPrefix b.val k < bigValPrefix a.val k) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i hi
    unfold big_cmp_loop
    rw [loop]
    have hnot : ¬(i > 0#usize) := by scalar_tac
    have hbody : big_cmp_loop.body a b i = ok (done RatioOrdering.Equal) := by
      unfold big_cmp_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    simp [bigValPrefix]
  | succ k ih =>
    intro i hi
    unfold big_cmp_loop
    rw [loop]
    have hgt0 : i > 0#usize := by scalar_tac
    have hbody_spec : big_cmp_loop.body a b i ⦃ cf =>
        match cf with
        | done .Less => bigValPrefix a.val (k + 1) < bigValPrefix b.val (k + 1)
        | done .Greater => bigValPrefix b.val (k + 1) < bigValPrefix a.val (k + 1)
        | done .Equal => False
        | cont i1 => i1.val = k ∧ limbVal a.val k = limbVal b.val k ⦄ := by
      unfold big_cmp_loop.body
      simp only [hgt0, ↓reduceIte]
      apply bt_bind_wp (bt_usize_sub1_wp i (by omega)); intro i1 hi1_val
      have hi1k : i1.val = k := by omega
      apply bt_bind_wp (limb_at_spec a i1); intro la hla
      apply bt_bind_wp (limb_at_spec b i1); intro lb hlb
      rw [hi1k] at hla hlb
      have hpa := bigValPrefix_lt_pow a.val ha k
      have hpb := bigValPrefix_lt_pow b.val hb k
      by_cases hlt : la < lb
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hlt_raw : la.val < lb.val := hlt
        have hltv : limbVal a.val k < limbVal b.val k := by omega
        unfold bigValPrefix
        have hmul : (limbVal a.val k + 1) * (2 ^ 64) ^ k ≤ limbVal b.val k * (2 ^ 64) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
        have hexp : (limbVal a.val k + 1) * (2 ^ 64) ^ k =
            limbVal a.val k * (2 ^ 64) ^ k + (2 ^ 64) ^ k := by ring
        omega
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : la > lb
        · simp only [hgt, ↓reduceIte, WP.spec_ok]
          have hgt_raw : lb.val < la.val := hgt
          have hgtv : limbVal b.val k < limbVal a.val k := by omega
          unfold bigValPrefix
          have hmul : (limbVal b.val k + 1) * (2 ^ 64) ^ k ≤ limbVal a.val k * (2 ^ 64) ^ k :=
            Nat.mul_le_mul_right _ (by omega)
          have hexp : (limbVal b.val k + 1) * (2 ^ 64) ^ k =
              limbVal b.val k * (2 ^ 64) ^ k + (2 ^ 64) ^ k := by ring
          omega
        · simp only [hgt, ↓reduceIte, WP.spec_ok]
          have h1 : ¬(la.val < lb.val) := hlt
          have h2 : ¬(lb.val < la.val) := hgt
          have heqv : la.val = lb.val := by omega
          exact ⟨hi1k, by omega⟩
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq]
    cases cf with
    | done ord =>
      simp only [WP.spec_ok]
      cases ord with
      | Less => exact ⟨by simp [hcf], by simp [Nat.ne_of_lt hcf], by simp [Nat.not_lt.mpr (Nat.le_of_lt hcf)]⟩
      | Equal => exact False.elim hcf
      | Greater => exact ⟨by simp [Nat.not_lt.mpr (Nat.le_of_lt hcf)], by simp [Nat.ne_of_gt hcf], by simp [hcf]⟩
    | cont i1 =>
      rcases hcf with ⟨hi1k, hlimb_eq⟩
      dsimp only
      have hrec := ih i1 hi1k
      unfold big_cmp_loop at hrec
      obtain ⟨ord, hord_eq, hlt, heq, hgt⟩ := WP.spec_imp_exists hrec
      rw [hord_eq, WP.spec_ok]
      unfold bigValPrefix
      rw [hlimb_eq]
      exact ⟨by rw [hlt]; omega, by rw [heq]; omega, by rw [hgt]; omega⟩

private theorem big_cmp_spec (a b : Slice Std.U128)
    (ha : bigLimbsOk a.val) (hb : bigLimbsOk b.val) :
    big_cmp a b ⦃ ord =>
      (ord = .Less ↔ bigVal a.val < bigVal b.val) ∧
      (ord = .Equal ↔ bigVal a.val = bigVal b.val) ∧
      (ord = .Greater ↔ bigVal b.val < bigVal a.val) ⦄ := by
  unfold big_cmp
  have hmax_spec : (if Slice.len a > Slice.len b then ok (Slice.len a) else ok (Slice.len b)) ⦃ m =>
      a.length ≤ m.val ∧ b.length ≤ m.val ⦄ := by
    by_cases hgt : Slice.len a > Slice.len b
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have ha_l : (Slice.len a).val = a.length := by scalar_tac
      have hb_l : (Slice.len b).val = b.length := by scalar_tac
      have : (Slice.len b).val < (Slice.len a).val := by scalar_tac
      omega
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have ha_l : (Slice.len a).val = a.length := by scalar_tac
      have hb_l : (Slice.len b).val = b.length := by scalar_tac
      have : (Slice.len a).val ≤ (Slice.len b).val := by scalar_tac
      omega
  apply bt_bind_wp hmax_spec; intro m hm
  have hcmp := big_cmp_loop_aux a b ha hb m.val m rfl
  obtain ⟨ord, hord_eq, hlt, heq, hgt⟩ := WP.spec_imp_exists hcmp
  rw [hord_eq, WP.spec_ok]
  rw [← bigVal_eq_prefix_of_ge a.val m.val hm.1, ← bigVal_eq_prefix_of_ge b.val m.val hm.2] at hlt heq hgt
  exact ⟨hlt, heq, hgt⟩

private theorem big_add_loop_aux (a b : Slice Std.U128) (max_len : Std.Usize)
    (ha : bigLimbsOk a.val) (hb : bigLimbsOk b.val)
    (hmax_bound : max_len.val + 1 ≤ Usize.max) :
    ∀ (rem : ℕ) (out : alloc.vec.Vec Std.U128) (carry : Std.U128) (i : Std.Usize),
      i.val + rem = max_len.val →
      out.length = i.val →
      bigLimbsOk out.val →
      carry.val ≤ 1 →
      bigVal out.val + carry.val * (2 ^ 64) ^ i.val =
        bigValPrefix a.val i.val + bigValPrefix b.val i.val →
      big_add_loop a b max_len out carry i ⦃ res =>
        res.1.length = max_len.val ∧
        bigLimbsOk res.1.val ∧
        res.2.val ≤ 1 ∧
        bigVal res.1.val + res.2.val * (2 ^ 64) ^ max_len.val =
          bigValPrefix a.val max_len.val + bigValPrefix b.val max_len.val ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro out carry i hsum hlen hok hcarry hval
    unfold big_add_loop; rw [loop]; dsimp only
    have hnot : ¬(i < max_len) := by scalar_tac
    have hbody : big_add_loop.body a b max_len out carry i = ok (done (out, carry)) := by
      unfold big_add_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    have hieq : i.val = max_len.val := by omega
    rw [← hieq]
    exact ⟨hlen, hok, hcarry, hval⟩
  | succ rem ih =>
    intro out carry i hsum hlen hok hcarry hval
    unfold big_add_loop; rw [loop]; dsimp only
    have hlt : i < max_len := by scalar_tac
    have hrad := bt_radix64_val
    have hbody_spec : big_add_loop.body a b max_len out carry i ⦃ cf =>
        ∃ out1 carry1 i1, cf = cont (out1, carry1, i1) ∧
          i1.val = i.val + 1 ∧
          out1.length = i1.val ∧
          bigLimbsOk out1.val ∧
          carry1.val ≤ 1 ∧
          bigVal out1.val + carry1.val * (2 ^ 64) ^ i1.val =
            bigValPrefix a.val i1.val + bigValPrefix b.val i1.val ⦄ := by
      unfold big_add_loop.body; simp only [hlt, ↓reduceIte]
      apply bt_bind_wp (limb_at_spec a i); intro l1 hl1
      apply bt_bind_wp (limb_at_spec b i); intro l2 hl2
      have h1lt : l1.val < 2 ^ 64 := by rw [hl1]; exact limbVal_lt_radix a.val ha i.val
      have h2lt : l2.val < 2 ^ 64 := by rw [hl2]; exact limbVal_lt_radix b.val hb i.val
      have humax := bt_u128_max_val
      apply bt_bind_wp (bt_u128_add_wp l1 l2 (by omega)); intro l3 hl3_val
      apply bt_bind_wp (bt_u128_add_wp l3 carry (by omega)); intro s hs_val
      apply bt_bind_wp (bt_u128_rem_wp s RADIX_64 (by rw [hrad]; norm_num)); intro r hr_val
      have hout_lt : out.length < Usize.max := by omega
      apply bt_bind_wp (alloc.vec.Vec.push_spec out r hout_lt); intro out1 hout1
      apply bt_bind_wp (bt_u128_div_wp s RADIX_64 (by rw [hrad]; norm_num)); intro c1 hc1_val
      apply bt_bind_wp (bt_usize_add1_wp i (by omega)); intro i1 hi1_val
      simp only [WP.spec_ok]
      rw [hrad] at hr_val hc1_val
      have hr_lt : r.val < 2 ^ 64 := by rw [hr_val]; exact Nat.mod_lt _ (by norm_num)
      have hc1_le : c1.val ≤ 1 := by rw [hc1_val]; omega
      have hsplit : r.val + c1.val * 2 ^ 64 = l1.val + l2.val + carry.val := by
        have hdm := Nat.div_add_mod s.val (2 ^ 64)
        rw [hr_val, hc1_val]; omega
      refine ⟨out1, c1, i1, rfl, hi1_val, ?_, ?_, hc1_le, ?_⟩
      · change out1.val.length = i1.val; rw [hout1]; simp [hlen, hi1_val]
      · intro x hx
        rw [hout1, List.mem_append, List.mem_singleton] at hx
        rcases hx with h_old | h_new
        · exact hok x h_old
        · rw [h_new]; exact hr_lt
      · have hlen' : out.val.length = i.val := hlen
        rw [hout1, bigVal_append_singleton, hlen', hi1_val, pow_succ (2 ^ 64)]
        unfold bigValPrefix
        rw [← hl1, ← hl2]
        have halg : bigVal out.val + r.val * (2 ^ 64) ^ i.val + c1.val * ((2 ^ 64) ^ i.val * 2 ^ 64) =
            bigVal out.val + (r.val + c1.val * 2 ^ 64) * (2 ^ 64) ^ i.val := by ring
        rw [halg, hsplit]
        have halg2 : bigVal out.val + (l1.val + l2.val + carry.val) * (2 ^ 64) ^ i.val =
            (bigVal out.val + carry.val * (2 ^ 64) ^ i.val) +
            l1.val * (2 ^ 64) ^ i.val + l2.val * (2 ^ 64) ^ i.val := by ring
        rw [halg2, hval]; ring
    obtain ⟨cf, hbody_eq, out1, c1, i1, hcf, hi1, hlen1, hok1, hc1, hval1⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf]; dsimp only
    have hrec := ih out1 c1 i1 (by omega) hlen1 hok1 hc1 hval1
    unfold big_add_loop at hrec
    exact hrec

private theorem big_add_spec (a b : Slice Std.U128)
    (ha : bigLimbsOk a.val) (hb : bigLimbsOk b.val)
    (hlen_bound : max a.length b.length + 1 ≤ Usize.max) :
    big_add a b ⦃ out =>
      out.length ≤ max a.length b.length + 1 ∧
      bigLimbsOk out.val ∧
      bigVal out.val = bigVal a.val + bigVal b.val ⦄ := by
  unfold big_add
  have hmax_spec : (if Slice.len a > Slice.len b then ok (Slice.len a) else ok (Slice.len b)) ⦃ m =>
      m.val = max a.length b.length ⦄ := by
    by_cases hgt : Slice.len a > Slice.len b
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have ha_l : (Slice.len a).val = a.length := by scalar_tac
      have hb_l : (Slice.len b).val = b.length := by scalar_tac
      have : (Slice.len b).val < (Slice.len a).val := by scalar_tac
      omega
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have ha_l : (Slice.len a).val = a.length := by scalar_tac
      have hb_l : (Slice.len b).val = b.length := by scalar_tac
      have : (Slice.len a).val ≤ (Slice.len b).val := by scalar_tac
      omega
  apply bt_bind_wp hmax_spec; intro max_len hml
  have h0u : (0#u128 : Std.U128).val = 0 := by decide
  have h0z : (0#usize : Std.Usize).val = 0 := by decide
  have hloop := big_add_loop_aux a b max_len ha hb (by omega) max_len.val
    (alloc.vec.Vec.new Std.U128) 0#u128 0#usize (by omega)
    (by simp [h0z]) (by intro x hx; simp at hx)
    (by omega) (by simp [bigVal, bigValPrefix, h0u, h0z])
  obtain ⟨⟨out, carry⟩, hloop_eq, hout_len, hout_ok, hcarry_le, hval⟩ := WP.spec_imp_exists hloop
  dsimp only at hout_len hout_ok hcarry_le hval
  rw [hloop_eq, bind_tc_ok]
  change (if carry > 0#u128 then alloc.vec.Vec.push out carry else ok out) ⦃ _ ⦄
  have ha_le : a.val.length ≤ max_len.val := by change a.length ≤ max_len.val; omega
  have hb_le : b.val.length ≤ max_len.val := by change b.length ≤ max_len.val; omega
  rw [← bigVal_eq_prefix_of_ge a.val max_len.val ha_le,
      ← bigVal_eq_prefix_of_ge b.val max_len.val hb_le] at hval
  by_cases hc : carry > 0#u128
  · simp only [hc, ↓reduceIte]
    have hlt_max : out.length < Usize.max := by omega
    apply bt_mono_wp (alloc.vec.Vec.push_spec out carry hlt_max); intro out1 hout1
    refine ⟨?_, ?_, ?_⟩
    · change out1.val.length ≤ max a.length b.length + 1
      rw [hout1]; simp [hout_len, hml]
    · intro x hx
      rw [hout1, List.mem_append, List.mem_singleton] at hx
      rcases hx with h_old | h_new
      · exact hout_ok x h_old
      · rw [h_new]; omega
    · have hout_len' : out.val.length = max_len.val := hout_len
      rw [hout1, bigVal_append_singleton, hout_len']; exact hval
  · simp only [hc, ↓reduceIte, WP.spec_ok]
    have hc0 : carry.val = 0 := by scalar_tac
    rw [hc0, zero_mul, add_zero] at hval
    exact ⟨by omega, hout_ok, hval⟩

private theorem big_sub_ge_loop_aux (a b : Slice Std.U128)
    (ha : bigLimbsOk a.val) (hb : bigLimbsOk b.val)
    (hge : bigVal b.val ≤ bigVal a.val) (hlen_bound : a.length < Usize.max) :
    ∀ (rem : ℕ) (out : alloc.vec.Vec Std.U128) (borrow : Std.U128) (i : Std.Usize),
      i.val + rem = a.length →
      out.length = i.val →
      bigLimbsOk out.val →
      borrow.val ≤ 1 →
      bigVal out.val + bigValPrefix b.val i.val =
        bigValPrefix a.val i.val + borrow.val * (2 ^ 64) ^ i.val →
      big_sub_ge_loop a b out borrow i ⦃ res =>
        res.length = a.length ∧
        bigLimbsOk res.val ∧
        bigVal res.val + bigVal b.val = bigVal a.val ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro out borrow i hsum hlen hok hborrow hval
    unfold big_sub_ge_loop; rw [loop]; dsimp only
    have hnot : ¬(i < Slice.len a) := by
      have : (Slice.len a).val = a.length := by scalar_tac
      scalar_tac
    have hbody : big_sub_ge_loop.body a b out borrow i = ok (done out) := by
      unfold big_sub_ge_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    have hieq : i.val = a.length := by omega
    rw [hieq] at hlen hval
    have ha_eq := bigVal_eq_prefix_of_ge a.val a.length (le_refl _)
    rw [← ha_eq] at hval
    have hb_le : bigValPrefix b.val a.length ≤ bigVal b.val := by
      have hge_len := bigVal_eq_prefix_of_ge b.val (max a.length b.length) (le_max_right _ _)
      rw [hge_len]
      have hmono : ∀ m n, m ≤ n → bigValPrefix b.val m ≤ bigValPrefix b.val n := by
        intro m n hmn
        induction hmn with
        | refl => exact le_refl _
        | step _ ih =>
          rename_i k _
          have hstep : bigValPrefix b.val (k + 1) = bigValPrefix b.val k + limbVal b.val k * (2 ^ 64) ^ k := rfl
          rw [hstep]; omega
      exact hmono a.length (max a.length b.length) (le_max_left _ _)
    have hout_l : out.val.length = a.length := hlen
    have hout_lt : bigVal out.val < (2 ^ 64) ^ a.length := by
      rw [bigVal_eq_prefix_of_ge out.val a.length (Nat.le_of_eq hout_l)]
      exact bigValPrefix_lt_pow out.val hok a.length
    have hborrow0 : borrow.val = 0 := by
      by_contra hne
      have hb1 : borrow.val = 1 := by omega
      rw [hb1, one_mul] at hval
      omega
    rw [hborrow0, zero_mul, add_zero] at hval
    have hb_eq : bigValPrefix b.val a.length = bigVal b.val := by
      by_cases hlen_b : b.length ≤ a.length
      · exact (bigVal_eq_prefix_of_ge b.val a.length hlen_b).symm
      · have hgt_b : a.length < b.length := by omega
        have ha_lt : bigVal a.val < (2 ^ 64) ^ a.length := by
          rw [ha_eq]; exact bigValPrefix_lt_pow a.val ha a.length
        have htail : ∀ k, a.length ≤ k → bigValPrefix b.val k < (2 ^ 64) ^ a.length →
            bigValPrefix b.val k = bigValPrefix b.val a.length := by
          intro k hk
          induction hk with
          | refl => intro _; rfl
          | step hle ih =>
            rename_i m
            intro hlt_m
            have hpow_le : (2 ^ 64) ^ a.length ≤ (2 ^ 64) ^ m :=
              Nat.pow_le_pow_right (by norm_num) hle
            have hstep : bigValPrefix b.val (m + 1) = bigValPrefix b.val m + limbVal b.val m * (2 ^ 64) ^ m := rfl
            rw [hstep] at hlt_m ⊢
            have hlm0 : limbVal b.val m = 0 := by
              by_contra hne
              have h1 : (2 ^ 64) ^ m ≤ limbVal b.val m * (2 ^ 64) ^ m :=
                Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
              omega
            rw [hlm0, zero_mul, add_zero] at hlt_m ⊢
            exact ih hlt_m
        have hblt : bigValPrefix b.val b.length < (2 ^ 64) ^ a.length := by
          rw [← bigVal_eq_prefix_of_ge b.val b.length (le_refl _)]; omega
        have heq_b := htail b.length (Nat.le_of_lt hgt_b) hblt
        rw [← bigVal_eq_prefix_of_ge b.val b.length (le_refl _)] at heq_b
        exact heq_b.symm
    exact ⟨hlen, hok, by rw [← hb_eq]; exact hval⟩
  | succ rem ih =>
    intro out borrow i hsum hlen hok hborrow hval
    unfold big_sub_ge_loop; rw [loop]; dsimp only
    have hlt_len : i.val < a.length := by omega
    have hlt : i < Slice.len a := by
      have : (Slice.len a).val = a.length := by scalar_tac
      scalar_tac
    have hrad := bt_radix64_val
    have humax := bt_u128_max_val
    have hbody_spec : big_sub_ge_loop.body a b out borrow i ⦃ cf =>
        ∃ out1 borrow1 i1, cf = cont (out1, borrow1, i1) ∧
          i1.val = i.val + 1 ∧
          out1.length = i1.val ∧
          bigLimbsOk out1.val ∧
          borrow1.val ≤ 1 ∧
          bigVal out1.val + bigValPrefix b.val i1.val =
            bigValPrefix a.val i1.val + borrow1.val * (2 ^ 64) ^ i1.val ⦄ := by
      unfold big_sub_ge_loop.body; simp only [hlt, ↓reduceIte]
      apply bt_bind_wp (bt_slice_index a i hlt_len); intro la hla_mem
      have hla_val : la.val = limbVal a.val i.val := by unfold limbVal; rw [hla_mem]; rfl
      have hla_lt : la.val < 2 ^ 64 := ha la (List.mem_of_getElem? hla_mem)
      apply bt_bind_wp (limb_at_spec b i); intro lb hlb_val
      have hlb_lt : lb.val < 2 ^ 64 := by rw [hlb_val]; exact limbVal_lt_radix b.val hb i.val
      apply bt_bind_wp (bt_u128_add_wp lb borrow (by omega)); intro sub hsub_val
      have hout_lt : out.length < Usize.max := by omega
      have hbranch :
          (if la ≥ sub then do
              let i3 ← la - sub
              let out2 ← alloc.vec.Vec.push out i3
              ok (out2, 0#u128)
            else do
              let i3 ← RADIX_64 + la
              let i4 ← i3 - sub
              let out2 ← alloc.vec.Vec.push out i4
              ok (out2, 1#u128)) ⦃ p =>
            p.1.length = i.val + 1 ∧
            bigLimbsOk p.1.val ∧
            p.2.val ≤ 1 ∧
            bigVal p.1.val + bigValPrefix b.val (i.val + 1) =
              bigValPrefix a.val (i.val + 1) + p.2.val * (2 ^ 64) ^ (i.val + 1) ⦄ := by
        by_cases hge_s : la ≥ sub
        · simp only [hge_s, ↓reduceIte]
          have hge_sv : sub.val ≤ la.val := by scalar_tac
          apply bt_bind_wp (bt_u128_sub_wp la sub hge_sv); intro d hd_val
          apply bt_bind_wp (alloc.vec.Vec.push_spec out d hout_lt); intro out2 hout2
          simp only [WP.spec_ok]
          refine ⟨by change out2.val.length = i.val + 1; rw [hout2]; simp [hlen], ?_, by decide, ?_⟩
          · intro x hx
            rw [hout2, List.mem_append, List.mem_singleton] at hx
            rcases hx with h_old | h_new
            · exact hok x h_old
            · rw [h_new]; omega
          · have hlen' : out.val.length = i.val := hlen
            rw [hout2, bigVal_append_singleton, hlen']
            have h0u : (0#u128 : Std.U128).val = 0 := by decide
            rw [h0u, zero_mul, add_zero]
            unfold bigValPrefix; rw [← hla_val, ← hlb_val]
            have hstep : d.val + lb.val + borrow.val = la.val := by omega
            have halg : bigVal out.val + d.val * (2 ^ 64) ^ i.val +
                (bigValPrefix b.val i.val + lb.val * (2 ^ 64) ^ i.val) =
                (bigVal out.val + bigValPrefix b.val i.val) + (d.val + lb.val) * (2 ^ 64) ^ i.val := by ring
            rw [halg, hval]
            have halg2 : bigValPrefix a.val i.val + borrow.val * (2 ^ 64) ^ i.val +
                (d.val + lb.val) * (2 ^ 64) ^ i.val =
                bigValPrefix a.val i.val + (d.val + lb.val + borrow.val) * (2 ^ 64) ^ i.val := by ring
            rw [halg2, hstep]
        · simp only [hge_s, ↓reduceIte]
          have hlt_sv : la.val < sub.val := by scalar_tac
          apply bt_bind_wp (bt_u128_add_wp RADIX_64 la (by omega)); intro i3 hi3_val
          apply bt_bind_wp (bt_u128_sub_wp i3 sub (by omega)); intro d hd_val
          apply bt_bind_wp (alloc.vec.Vec.push_spec out d hout_lt); intro out2 hout2
          simp only [WP.spec_ok]
          refine ⟨by change out2.val.length = i.val + 1; rw [hout2]; simp [hlen], ?_, by decide, ?_⟩
          · intro x hx
            rw [hout2, List.mem_append, List.mem_singleton] at hx
            rcases hx with h_old | h_new
            · exact hok x h_old
            · rw [h_new]; omega
          · have hlen' : out.val.length = i.val := hlen
            rw [hout2, bigVal_append_singleton, hlen']
            have h1u : (1#u128 : Std.U128).val = 1 := by decide
            rw [h1u, one_mul, pow_succ (2 ^ 64)]
            unfold bigValPrefix; rw [← hla_val, ← hlb_val]
            have hstep : d.val + lb.val + borrow.val = 2 ^ 64 + la.val := by omega
            have halg : bigVal out.val + d.val * (2 ^ 64) ^ i.val +
                (bigValPrefix b.val i.val + lb.val * (2 ^ 64) ^ i.val) =
                (bigVal out.val + bigValPrefix b.val i.val) + (d.val + lb.val) * (2 ^ 64) ^ i.val := by ring
            rw [halg, hval]
            have halg2 : bigValPrefix a.val i.val + borrow.val * (2 ^ 64) ^ i.val +
                (d.val + lb.val) * (2 ^ 64) ^ i.val =
                bigValPrefix a.val i.val + (d.val + lb.val + borrow.val) * (2 ^ 64) ^ i.val := by ring
            rw [halg2, hstep]; ring
      obtain ⟨⟨out1, borrow1⟩, hbr_eq, hbr1, hbr2, hbr3, hbr4⟩ := WP.spec_imp_exists hbranch
      dsimp only at hbr1 hbr2 hbr3 hbr4
      rw [hbr_eq, bind_tc_ok]
      apply bt_bind_wp (bt_usize_add1_wp i (by omega)); intro i1 hi1_val
      simp only [WP.spec_ok]
      exact ⟨out1, borrow1, i1, rfl, hi1_val, by omega, hbr2, hbr3, by rw [hi1_val]; exact hbr4⟩
    obtain ⟨cf, hbody_eq, out1, borrow1, i1, hcf, hi1, hlen1, hok1, hbor1, hval1⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf]; dsimp only
    have hrec := ih out1 borrow1 i1 (by omega) hlen1 hok1 hbor1 hval1
    unfold big_sub_ge_loop at hrec
    exact hrec

private theorem big_sub_ge_spec (a b : Slice Std.U128)
    (ha : bigLimbsOk a.val) (hb : bigLimbsOk b.val)
    (hge : bigVal b.val ≤ bigVal a.val) (hlen_bound : a.length < Usize.max) :
    big_sub_ge a b ⦃ out =>
      out.length = a.length ∧
      bigLimbsOk out.val ∧
      bigVal out.val + bigVal b.val = bigVal a.val ⦄ := by
  unfold big_sub_ge
  have h0u : (0#u128 : Std.U128).val = 0 := by decide
  have h0z : (0#usize : Std.Usize).val = 0 := by decide
  exact big_sub_ge_loop_aux a b ha hb hge hlen_bound a.length (alloc.vec.Vec.new Std.U128) 0#u128 0#usize
    (by omega) (by simp [h0z]) (by intro x hx; simp at hx)
    (by omega) (by simp [bigVal, bigValPrefix, h0u, h0z])

private theorem big_mul_limb_loop_aux (a : Slice Std.U128) (f : Std.U128) (shift : ℕ)
    (ha : bigLimbsOk a.val) (hf : f.val < 2 ^ 64)
    (hshift_le : shift ≤ 1) (hlen_bound : a.length + 2 ≤ Usize.max) :
    ∀ (rem : ℕ) (out : alloc.vec.Vec Std.U128) (carry : Std.U128) (i : Std.Usize),
      i.val + rem = a.length →
      out.length = i.val + shift →
      bigLimbsOk out.val →
      carry.val < 2 ^ 64 →
      bigVal out.val + carry.val * (2 ^ 64) ^ (i.val + shift) =
        bigValPrefix a.val i.val * f.val * (2 ^ 64) ^ shift →
      big_mul_limb_loop a f out carry i ⦃ res =>
        res.1.length = a.length + shift ∧
        bigLimbsOk res.1.val ∧
        res.2.val < 2 ^ 64 ∧
        bigVal res.1.val + res.2.val * (2 ^ 64) ^ (a.length + shift) =
          bigVal a.val * f.val * (2 ^ 64) ^ shift ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro out carry i hsum hlen hok hcarry hval
    unfold big_mul_limb_loop; rw [loop]; dsimp only
    have hnot : ¬(i < Slice.len a) := by
      have : (Slice.len a).val = a.length := by scalar_tac
      scalar_tac
    have hbody : big_mul_limb_loop.body a f out carry i = ok (done (out, carry)) := by
      unfold big_mul_limb_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    have hieq : i.val = a.length := by omega
    rw [hieq] at hlen hval
    rw [← bigVal_eq_prefix_of_ge a.val a.length (le_refl _)] at hval
    exact ⟨hlen, hok, hcarry, hval⟩
  | succ rem ih =>
    intro out carry i hsum hlen hok hcarry hval
    unfold big_mul_limb_loop; rw [loop]; dsimp only
    have hlt_len : i.val < a.length := by omega
    have hlt : i < Slice.len a := by
      have : (Slice.len a).val = a.length := by scalar_tac
      scalar_tac
    have hrad := bt_radix64_val
    have humax := bt_u128_max_val
    have hbody_spec : big_mul_limb_loop.body a f out carry i ⦃ cf =>
        ∃ out1 carry1 i1, cf = cont (out1, carry1, i1) ∧
          i1.val = i.val + 1 ∧
          out1.length = i1.val + shift ∧
          bigLimbsOk out1.val ∧
          carry1.val < 2 ^ 64 ∧
          bigVal out1.val + carry1.val * (2 ^ 64) ^ (i1.val + shift) =
            bigValPrefix a.val i1.val * f.val * (2 ^ 64) ^ shift ⦄ := by
      unfold big_mul_limb_loop.body; simp only [hlt, ↓reduceIte]
      apply bt_bind_wp (bt_slice_index a i hlt_len); intro l2 hl2_mem
      have hl2_val : l2.val = limbVal a.val i.val := by unfold limbVal; rw [hl2_mem]; rfl
      have hl2_lt : l2.val < 2 ^ 64 := ha l2 (List.mem_of_getElem? hl2_mem)
      have hmul_le : l2.val * f.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hprod_le : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by norm_num
      apply bt_bind_wp (bt_u128_mul_wp l2 f (by omega)); intro l3 hl3_val
      apply bt_bind_wp (bt_u128_add_wp l3 carry (by omega)); intro prod hp_val
      apply bt_bind_wp (bt_u128_rem_wp prod RADIX_64 (by rw [hrad]; norm_num)); intro r hr_val
      have hout_lt : out.length < Usize.max := by omega
      apply bt_bind_wp (alloc.vec.Vec.push_spec out r hout_lt); intro out1 hout1
      apply bt_bind_wp (bt_u128_div_wp prod RADIX_64 (by rw [hrad]; norm_num)); intro c1 hc1_val
      apply bt_bind_wp (bt_usize_add1_wp i (by omega)); intro i1 hi1_val
      simp only [WP.spec_ok]
      rw [hrad] at hr_val hc1_val
      have hr_lt : r.val < 2 ^ 64 := by rw [hr_val]; exact Nat.mod_lt _ (by norm_num)
      have hc1_lt : c1.val < 2 ^ 64 := by
        rw [hc1_val]
        have hlt_pow : prod.val < 2 ^ 64 * 2 ^ 64 := by norm_num at hprod_le; omega
        exact Nat.div_lt_of_lt_mul hlt_pow
      have hsplit : r.val + c1.val * 2 ^ 64 = l2.val * f.val + carry.val := by
        have hdm := Nat.div_add_mod prod.val (2 ^ 64)
        rw [hr_val, hc1_val]; omega
      refine ⟨out1, c1, i1, rfl, hi1_val, ?_, ?_, hc1_lt, ?_⟩
      · change out1.val.length = i1.val + shift; rw [hout1]; simp [hlen, hi1_val]; omega
      · intro x hx
        rw [hout1, List.mem_append, List.mem_singleton] at hx
        rcases hx with h_old | h_new
        · exact hok x h_old
        · rw [h_new]; exact hr_lt
      · have hlen' : out.val.length = i.val + shift := hlen
        rw [hout1, bigVal_append_singleton, hlen', hi1_val]
        have hexp : i.val + 1 + shift = (i.val + shift) + 1 := by omega
        rw [hexp, pow_succ (2 ^ 64)]
        unfold bigValPrefix; rw [← hl2_val]
        have halg : bigVal out.val + r.val * (2 ^ 64) ^ (i.val + shift) +
            c1.val * ((2 ^ 64) ^ (i.val + shift) * 2 ^ 64) =
            bigVal out.val + (r.val + c1.val * 2 ^ 64) * (2 ^ 64) ^ (i.val + shift) := by ring
        rw [halg, hsplit]
        have halg2 : bigVal out.val + (l2.val * f.val + carry.val) * (2 ^ 64) ^ (i.val + shift) =
            (bigVal out.val + carry.val * (2 ^ 64) ^ (i.val + shift)) +
            l2.val * f.val * (2 ^ 64) ^ (i.val + shift) := by ring
        rw [halg2, hval, pow_add]; ring
    obtain ⟨cf, hbody_eq, out1, c1, i1, hcf, hi1, hlen1, hok1, hc1, hval1⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf]; dsimp only
    have hrec := ih out1 c1 i1 (by omega) hlen1 hok1 hc1 hval1
    unfold big_mul_limb_loop at hrec
    exact hrec

private theorem big_mul_limb_spec (a : Slice Std.U128) (f : Std.U128) (shift_one : Bool)
    (ha : bigLimbsOk a.val) (hf : f.val < 2 ^ 64) (hlen_bound : a.length + 2 ≤ Usize.max) :
    big_mul_limb a f shift_one ⦃ out =>
      out.length ≤ a.length + (if shift_one then 2 else 1) ∧
      bigLimbsOk out.val ∧
      bigVal out.val = bigVal a.val * f.val * (if shift_one then 2 ^ 64 else 1) ⦄ := by
  unfold big_mul_limb
  by_cases hf0 : f = 0#u128
  · simp only [hf0, ↓reduceIte, WP.spec_ok]
    refine ⟨by simp, by intro x hx; simp at hx, ?_⟩
    simp [bigVal]
  · simp only [hf0, ↓reduceIte]
    have h0u : (0#u128 : Std.U128).val = 0 := by decide
    have h0z : (0#usize : Std.Usize).val = 0 := by decide
    have hinit_all : ∀ (s : Bool),
        (if s then alloc.vec.Vec.push (alloc.vec.Vec.new Std.U128) 0#u128
         else ok (alloc.vec.Vec.new Std.U128)) ⦃ out =>
        out.length = (if s then 1 else 0) ∧
        bigLimbsOk out.val ∧ bigVal out.val = 0 ⦄ := by
      intro s
      by_cases hs : s = true
      · simp only [hs, ↓reduceIte]
        have hlt0 : (alloc.vec.Vec.new Std.U128).length < Usize.max := by
          simp; scalar_tac
        apply bt_mono_wp (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U128) 0#u128 hlt0)
        intro out hout
        refine ⟨by change out.val.length = 1; rw [hout]; simp, ?_, ?_⟩
        · intro x hx
          rw [hout] at hx; simp at hx; rw [hx]; rw [h0u]; norm_num
        · rw [hout]; simp [bigVal, h0u]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨by simp, by intro x hx; simp at hx, by simp [bigVal]⟩
    apply bt_bind_wp (hinit_all shift_one); intro out ⟨hlen0, hok0, hval0⟩
    set sh : ℕ := if shift_one then 1 else 0
    have hsh_le : sh ≤ 1 := by cases shift_one <;> decide
    have hloop := big_mul_limb_loop_aux a f sh ha hf hsh_le hlen_bound a.length out 0#u128 0#usize
      (by omega) (by omega) hok0 (by rw [h0u]; norm_num)
      (by rw [hval0, h0u, zero_mul, add_zero, h0z]; simp [bigValPrefix])
    obtain ⟨⟨out1, carry⟩, hloop_eq, hout1_len, hout1_ok, hcarry_lt, hval1⟩ := WP.spec_imp_exists hloop
    dsimp only at hout1_len hout1_ok hcarry_lt hval1
    rw [hloop_eq, bind_tc_ok]
    change (if carry > 0#u128 then alloc.vec.Vec.push out1 carry else ok out1) ⦃ _ ⦄
    have hpow_sh : (2 ^ 64 : ℕ) ^ sh = (if shift_one then 2 ^ 64 else 1) := by
      cases shift_one <;> simp [sh]
    rw [hpow_sh] at hval1
    by_cases hc : carry > 0#u128
    · simp only [hc, ↓reduceIte]
      have hout1_lt : out1.length < Usize.max := by omega
      apply bt_mono_wp (alloc.vec.Vec.push_spec out1 carry hout1_lt); intro out2 hout2
      refine ⟨?_, ?_, ?_⟩
      · change out2.val.length ≤ a.length + (if shift_one then 2 else 1)
        rw [hout2]; simp [hout1_len]; cases shift_one <;> simp [sh]
      · intro x hx
        rw [hout2, List.mem_append, List.mem_singleton] at hx
        rcases hx with h_old | h_new
        · exact hout1_ok x h_old
        · rw [h_new]; exact hcarry_lt
      · have hout1_len' : out1.val.length = a.length + sh := hout1_len
        rw [hout2, bigVal_append_singleton, hout1_len']; exact hval1
    · simp only [hc, ↓reduceIte, WP.spec_ok]
      have hc0 : carry.val = 0 := by scalar_tac
      rw [hc0, zero_mul, add_zero] at hval1
      refine ⟨?_, hout1_ok, hval1⟩
      cases shift_one <;> simp [sh] at hout1_len ⊢ <;> omega

private theorem big_mul_u128_spec (a : Slice Std.U128) (factor : Std.U128)
    (ha : bigLimbsOk a.val) (hlen_bound : a.length + 3 ≤ Usize.max) :
    big_mul_u128 a factor ⦃ out =>
      out.length ≤ a.length + 3 ∧
      bigLimbsOk out.val ∧
      bigVal out.val = bigVal a.val * factor.val ⦄ := by
  unfold big_mul_u128
  have hrad := bt_radix64_val
  apply bt_bind_wp (bt_u128_rem_wp factor RADIX_64 (by rw [hrad]; norm_num)); intro f_lo hflo_val
  apply bt_bind_wp (bt_u128_div_wp factor RADIX_64 (by rw [hrad]; norm_num)); intro f_hi hfhi_val
  rw [hrad] at hflo_val hfhi_val
  have hflo_lt : f_lo.val < 2 ^ 64 := by rw [hflo_val]; exact Nat.mod_lt _ (by norm_num)
  have hfhi_lt : f_hi.val < 2 ^ 64 := by
    rw [hfhi_val]
    have hfac_lt : factor.val < 2 ^ 64 * 2 ^ 64 := by
      have : factor.val < 2 ^ 128 := by scalar_tac
      norm_num at this ⊢; omega
    exact Nat.div_lt_of_lt_mul hfac_lt
  have hfac_split : f_hi.val * 2 ^ 64 + f_lo.val = factor.val := by
    rw [hfhi_val, hflo_val, Nat.mul_comm]; exact Nat.div_add_mod _ _
  apply bt_bind_wp (big_mul_limb_spec a f_lo false ha hflo_lt (by omega))
  intro lo_part ⟨hlo_len, hlo_ok, hlo_val⟩
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hlo_len hlo_val
  by_cases hhi0 : f_hi = 0#u128
  · simp only [hhi0, ↓reduceIte, WP.spec_ok]
    have hhi0v : f_hi.val = 0 := by rw [hhi0]; decide
    rw [hhi0v, zero_mul, zero_add] at hfac_split
    exact ⟨by omega, hlo_ok, by rw [hlo_val, hfac_split]⟩
  · simp only [hhi0, ↓reduceIte]
    apply bt_bind_wp (big_mul_limb_spec a f_hi true ha hfhi_lt (by omega))
    intro hi_part ⟨hhi_len, hhi_ok, hhi_val⟩
    simp only [↓reduceIte] at hhi_len hhi_val
    have hlo_vl : lo_part.val.length ≤ a.length + 1 := hlo_len
    have hhi_vl : hi_part.val.length ≤ a.length + 2 := hhi_len
    have hadd_bound : max (alloc.vec.Vec.deref lo_part).length (alloc.vec.Vec.deref hi_part).length + 1 ≤ Usize.max := by
      change max lo_part.val.length hi_part.val.length + 1 ≤ Usize.max
      omega
    have hadd := big_add_spec (alloc.vec.Vec.deref lo_part) (alloc.vec.Vec.deref hi_part) hlo_ok hhi_ok hadd_bound
    obtain ⟨out, hout_eq, hout_len, hout_ok, hout_val⟩ := WP.spec_imp_exists hadd
    rw [hout_eq, WP.spec_ok]
    refine ⟨?_, hout_ok, ?_⟩
    · change out.val.length ≤ a.length + 3
      change out.val.length ≤ max lo_part.val.length hi_part.val.length + 1 at hout_len
      omega
    · change bigVal out.val = bigVal lo_part.val + bigVal hi_part.val at hout_val
      rw [hout_val, hlo_val, hhi_val, ← hfac_split]; ring

private theorem big_reverse_limbs_loop_aux (rev : Slice Std.U128) (hlen_bound : rev.length < Usize.max) :
    ∀ (k : ℕ) (out : alloc.vec.Vec Std.U128) (idx : Std.Usize),
      idx.val = k → k ≤ rev.length →
      out.val = (rev.val.drop k).reverse →
      big_reverse_limbs_loop rev out idx ⦃ res => res.val = rev.val.reverse ⦄ := by
  intro k
  induction k with
  | zero =>
    intro out idx hidx _ hout
    unfold big_reverse_limbs_loop; rw [loop]; dsimp only
    have hnot : ¬(idx > 0#usize) := by scalar_tac
    have hbody : big_reverse_limbs_loop.body rev out idx = ok (done out) := by
      unfold big_reverse_limbs_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    simpa using hout
  | succ k ih =>
    intro out idx hidx hkle hout
    unfold big_reverse_limbs_loop; rw [loop]; dsimp only
    have hgt : idx > 0#usize := by scalar_tac
    have hbody_spec : big_reverse_limbs_loop.body rev out idx ⦃ cf =>
        ∃ out1 idx1, cf = cont (out1, idx1) ∧ idx1.val = k ∧ out1.val = (rev.val.drop k).reverse ⦄ := by
      unfold big_reverse_limbs_loop.body; simp only [hgt, ↓reduceIte]
      apply bt_bind_wp (bt_usize_sub1_wp idx (by omega)); intro idx1 hi1_val
      have hi1k : idx1.val = k := by omega
      apply bt_bind_wp (bt_slice_index rev idx1 (by omega)); intro x hx
      have hrev_vl : rev.val.length = rev.length := rfl
      have hout_lt : out.length < Usize.max := by
        change out.val.length < Usize.max
        rw [hout, List.length_reverse, List.length_drop]; omega
      apply bt_bind_wp (alloc.vec.Vec.push_spec out x hout_lt); intro out1 hout1
      simp only [WP.spec_ok]
      refine ⟨out1, idx1, rfl, hi1k, ?_⟩
      rw [hout1, hout]
      have hk_lt : k < rev.val.length := by omega
      have hx_eq : x = rev.val[k] := by
        rw [hi1k, List.getElem?_eq_getElem hk_lt] at hx
        exact (Option.some.inj hx).symm
      rw [hx_eq]
      have hdrop : rev.val.drop k = rev.val[k] :: rev.val.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
      rw [hdrop, List.reverse_cons]
    obtain ⟨cf, hbody_eq, out1, idx1, hcf, hi1, hout1⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf]; dsimp only
    have hrec := ih out1 idx1 hi1 (by omega) hout1
    unfold big_reverse_limbs_loop at hrec
    exact hrec

private theorem big_reverse_limbs_spec (rev : Slice Std.U128) (hlen_bound : rev.length < Usize.max) :
    big_reverse_limbs rev ⦃ res => res.val = rev.val.reverse ⦄ := by
  unfold big_reverse_limbs
  exact big_reverse_limbs_loop_aux rev hlen_bound rev.length (alloc.vec.Vec.new Std.U128) (Slice.len rev)
    (by scalar_tac) (le_refl _) (by simp)

private theorem bigVal_reverse_cons (ls : List Std.U128) (x : Std.U128) :
    bigVal ((ls ++ [x]).reverse) = x.val + 2 ^ 64 * bigVal ls.reverse := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, bigVal]

private theorem bigVal_take_succ (ls : List Std.U128) (k : ℕ) (hk : k < ls.length) :
    bigVal (ls.drop k) = ls[k].val + 2 ^ 64 * bigVal (ls.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, bigVal]

private theorem big_div_rem_u128_loop_aux (limbs : Slice Std.U128) (divisor : Std.U128)
    (hlim : bigLimbsOk limbs.val) (hd_pos : 0 < divisor.val) (hlen_bound : limbs.length < Usize.max) :
    ∀ (k : ℕ) (rev_q : alloc.vec.Vec Std.U128) (rem : Std.U128) (idx : Std.Usize),
      idx.val = k → k ≤ limbs.length →
      rev_q.length + k = limbs.length →
      bigLimbsOk rev_q.val →
      rem.val < divisor.val →
      bigVal rev_q.val.reverse * divisor.val + rem.val = bigVal (limbs.val.drop k) →
      big_div_rem_u128_loop limbs divisor rev_q rem idx ⦃ opt =>
        ∃ q r, opt = some (q, r) ∧
          q.length = limbs.length ∧
          bigLimbsOk q.val ∧
          r.val < divisor.val ∧
          bigVal q.val * divisor.val + r.val = bigVal limbs.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro rev_q rem idx hidx _ hlen hok hrem hval
    unfold big_div_rem_u128_loop; rw [loop]; dsimp only
    have hnot : ¬(idx > 0#usize) := by scalar_tac
    have hbody_spec : big_div_rem_u128_loop.body limbs divisor rev_q rem idx ⦃ cf =>
        ∃ q, cf = done (some (q, rem)) ∧ q.val = rev_q.val.reverse ⦄ := by
      unfold big_div_rem_u128_loop.body; simp only [hnot, ↓reduceIte]
      have hrev_vl : rev_q.val.length = rev_q.length := rfl
      have hrev_bound : (alloc.vec.Vec.deref rev_q).length < Usize.max := by
        change rev_q.val.length < Usize.max; omega
      apply bt_bind_wp (big_reverse_limbs_spec (alloc.vec.Vec.deref rev_q) hrev_bound); intro v hv
      simp only [WP.spec_ok]
      exact ⟨v, rfl, hv⟩
    obtain ⟨cf, hbody_eq, q, hcf, hq_val⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf, WP.spec_ok]
    refine ⟨q, rem, rfl, ?_, ?_, hrem, ?_⟩
    · change q.val.length = limbs.length; rw [hq_val, List.length_reverse]; omega
    · intro x hx; rw [hq_val, List.mem_reverse] at hx; exact hok x hx
    · rw [hq_val]; simpa using hval
  | succ k ih =>
    intro rev_q rem idx hidx hkle hlen hok hrem hval
    unfold big_div_rem_u128_loop; rw [loop]; dsimp only
    have hgt : idx > 0#usize := by scalar_tac
    have hrad := bt_radix64_val
    have humax := bt_u128_max_val
    have hbody_spec : big_div_rem_u128_loop.body limbs divisor rev_q rem idx ⦃ cf =>
        ∃ rev_q1 next_rem idx1, cf = cont (rev_q1, next_rem, idx1) ∧
          idx1.val = k ∧
          rev_q1.length + k = limbs.length ∧
          bigLimbsOk rev_q1.val ∧
          next_rem.val < divisor.val ∧
          bigVal rev_q1.val.reverse * divisor.val + next_rem.val = bigVal (limbs.val.drop k) ⦄ := by
      unfold big_div_rem_u128_loop.body; simp only [hgt, ↓reduceIte]
      apply bt_bind_wp (bt_usize_sub1_wp idx (by omega)); intro idx1 hi1_val
      have hi1k : idx1.val = k := by omega
      apply bt_bind_wp (bt_u128_div_wp rem RADIX_64 (by rw [hrad]; norm_num)); intro hi hhi_val
      apply bt_bind_wp (bt_u128_rem_wp rem RADIX_64 (by rw [hrad]; norm_num)); intro rem_lo hrlo_val
      rw [hrad] at hhi_val hrlo_val
      have hrlo_lt : rem_lo.val < 2 ^ 64 := by rw [hrlo_val]; exact Nat.mod_lt _ (by norm_num)
      have hmul_le : rem_lo.val * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      have hlim_c : (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by norm_num
      have hmul_u128 : rem_lo.val * (RADIX_64 : Std.U128).val ≤ U128.max := by
        rw [hrad, humax]; exact le_trans hmul_le (by norm_num)
      apply bt_bind_wp (bt_u128_mul_wp rem_lo RADIX_64 hmul_u128); intro i1 hi1_m_val
      apply bt_bind_wp (bt_slice_index limbs idx1 (by omega)); intro l2 hl2_mem
      have hl2_lt : l2.val < 2 ^ 64 := hlim l2 (List.mem_of_getElem? hl2_mem)
      have hadd_u128 : i1.val + l2.val ≤ U128.max := by
        rw [hi1_m_val, hrad, humax]
        have h1 : rem_lo.val * 2 ^ 64 + l2.val ≤ (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) :=
          Nat.add_le_add hmul_le (by omega)
        exact le_trans h1 hlim_c
      apply bt_bind_wp (bt_u128_add_wp i1 l2 hadd_u128); intro lo hlo_val
      apply bt_bind_wp (div_rem_u256_by_u128_spec { hi, lo } divisor); intro o ho
      cases o with
      | none => exact absurd ho (Nat.ne_of_gt hd_pos)
      | some p =>
        rcases p with ⟨q_wide, next_rem⟩
        rcases ho with ⟨_, hnext_rem_lt, hq_id⟩
        change (do
          let rev_q1 ← alloc.vec.Vec.push rev_q q_wide.lo
          ok (cont (rev_q1, next_rem, idx1))) ⦃ _ ⦄
        have hx_val : u256Val { hi, lo } = rem.val * 2 ^ 64 + l2.val := by
          unfold u256Val; dsimp only
          rw [hlo_val, hi1_m_val, hrad]
          have hrem_split : hi.val * 2 ^ 64 + rem_lo.val = rem.val := by
            rw [hhi_val, hrlo_val, Nat.mul_comm]; exact Nat.div_add_mod _ _
          have h2128 : (2 ^ 128 : ℕ) = 2 ^ 64 * 2 ^ 64 := by norm_num
          rw [h2128, ← hrem_split]; ring
        have hqw_lt : u256Val q_wide < 2 ^ 64 := by
          by_contra hge
          have hge' : 2 ^ 64 ≤ u256Val q_wide := Nat.le_of_not_lt hge
          have hmul1 : 2 ^ 64 * divisor.val ≤ u256Val q_wide * divisor.val := Nat.mul_le_mul_right _ hge'
          have hmul2 : rem.val * 2 ^ 64 + 2 ^ 64 ≤ divisor.val * 2 ^ 64 := by
            have : (rem.val + 1) * 2 ^ 64 ≤ divisor.val * 2 ^ 64 := Nat.mul_le_mul_right _ hrem
            linarith
          rw [hx_val] at hq_id
          linarith
        have hqw_hi0 : q_wide.hi.val = 0 := by
          unfold u256Val at hqw_lt
          by_contra hne
          have h1 : 2 ^ 128 ≤ q_wide.hi.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
          have h2 : (2 ^ 64 : ℕ) < 2 ^ 128 := by norm_num
          linarith
        have hqlo_eq : q_wide.lo.val = u256Val q_wide := by
          unfold u256Val; rw [hqw_hi0]; simp
        have hqlo_lt : q_wide.lo.val < 2 ^ 64 := by rw [hqlo_eq]; exact hqw_lt
        have hrev_vl : rev_q.val.length = rev_q.length := rfl
        have hlim_vl : limbs.val.length = limbs.length := rfl
        have hrev_lt : rev_q.length < Usize.max := by omega
        apply bt_bind_wp (alloc.vec.Vec.push_spec rev_q q_wide.lo hrev_lt); intro rev_q1 hrev_q1
        simp only [WP.spec_ok]
        refine ⟨rev_q1, next_rem, idx1, rfl, hi1k, ?_, ?_, hnext_rem_lt, ?_⟩
        · change rev_q1.val.length + k = limbs.length; rw [hrev_q1]; simp; omega
        · intro x hx
          rw [hrev_q1, List.mem_append, List.mem_singleton] at hx
          rcases hx with h_old | h_new
          · exact hok x h_old
          · rw [h_new]; exact hqlo_lt
        · rw [hrev_q1, bigVal_reverse_cons]
          have hk_lt : k < limbs.val.length := by omega
          have hl2_eq : l2 = limbs.val[k] := by
            rw [hi1k, List.getElem?_eq_getElem hk_lt] at hl2_mem
            exact (Option.some.inj hl2_mem).symm
          rw [bigVal_take_succ limbs.val k hk_lt, ← hl2_eq, ← hval]
          rw [← hqlo_eq, hx_val] at hq_id
          calc
            (q_wide.lo.val + 2 ^ 64 * bigVal rev_q.val.reverse) * divisor.val + next_rem.val
              = 2 ^ 64 * (bigVal rev_q.val.reverse * divisor.val) + (q_wide.lo.val * divisor.val + next_rem.val) := by ring
            _ = 2 ^ 64 * (bigVal rev_q.val.reverse * divisor.val) + (rem.val * 2 ^ 64 + l2.val) := by rw [hq_id]
            _ = l2.val + 2 ^ 64 * (bigVal rev_q.val.reverse * divisor.val + rem.val) := by ring
    obtain ⟨cf, hbody_eq, rev_q1, next_rem, idx1, hcf, hi1, hlen1, hok1, hrem1, hval1⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf]; dsimp only
    have hrec := ih rev_q1 next_rem idx1 hi1 (by omega) hlen1 hok1 hrem1 hval1
    unfold big_div_rem_u128_loop at hrec
    exact hrec

private theorem big_div_rem_u128_spec (limbs : Slice Std.U128) (divisor : Std.U128)
    (hlim : bigLimbsOk limbs.val) (hlen_bound : limbs.length < Usize.max) :
    big_div_rem_u128 limbs divisor ⦃ opt =>
      match opt with
      | none => divisor.val = 0
      | some (q, r) =>
          0 < divisor.val ∧ q.length = limbs.length ∧ bigLimbsOk q.val ∧
          r.val < divisor.val ∧ bigVal q.val * divisor.val + r.val = bigVal limbs.val ⦄ := by
  unfold big_div_rem_u128
  by_cases hd0 : divisor = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < divisor.val := by by_contra h; apply hd0; scalar_tac
    have h0u : (0#u128 : Std.U128).val = 0 := by decide
    have hloop := big_div_rem_u128_loop_aux limbs divisor hlim hd_pos hlen_bound
      limbs.length (alloc.vec.Vec.new Std.U128) 0#u128 (Slice.len limbs)
      (by scalar_tac) (le_refl _) (by simp)
      (by intro x hx; simp at hx) (by omega)
      (by simp [bigVal, h0u])
    obtain ⟨opt, hopt_eq, q, r, hopt_some, hq_len, hq_ok, hr_lt, hq_val⟩ := WP.spec_imp_exists hloop
    rw [hopt_eq, hopt_some, WP.spec_ok]
    exact ⟨hd_pos, hq_len, hq_ok, hr_lt, hq_val⟩

private theorem big_to_u128_loop_aux (a : Slice Std.U128) (ha : bigLimbsOk a.val)
    (hlen_bound : a.length < Usize.max) :
    ∀ (rem : ℕ) (i : Std.Usize),
      2 ≤ i.val → i.val + rem = max 2 a.length →
      (∀ j, 2 ≤ j → j < i.val → limbVal a.val j = 0) →
      big_to_u128_loop a i ⦃ opt =>
        match opt with
        | none => True
        | some out => out.val = bigVal a.val ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro i hi2 hsum hzeros
    unfold big_to_u128_loop; rw [loop]
    have hnot : ¬(i < Slice.len a) := by
      have : (Slice.len a).val = a.length := by scalar_tac
      scalar_tac
    have hrad := bt_radix64_val
    have humax := bt_u128_max_val
    have hbody_spec : big_to_u128_loop.body a i ⦃ cf =>
        ∃ out, cf = done (some out) ∧ out.val = bigVal a.val ⦄ := by
      unfold big_to_u128_loop.body; simp only [hnot, ↓reduceIte]
      apply bt_bind_wp (limb_at_spec a 1#usize); intro l1 hl1
      have h1z : (1#usize : Std.Usize).val = 1 := by decide
      have h0z : (0#usize : Std.Usize).val = 0 := by decide
      rw [h1z] at hl1
      have hl1_lt : l1.val < 2 ^ 64 := by rw [hl1]; exact limbVal_lt_radix a.val ha 1
      have hmul_le : l1.val * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      have hc : (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by norm_num
      have hmul_u128 : l1.val * (RADIX_64 : Std.U128).val ≤ U128.max := by
        rw [hrad, humax]; exact le_trans hmul_le (by norm_num)
      apply bt_bind_wp (bt_u128_mul_wp l1 RADIX_64 hmul_u128); intro l3 hl3_val
      apply bt_bind_wp (limb_at_spec a 0#usize); intro l0 hl0
      rw [h0z] at hl0
      have hl0_lt : l0.val < 2 ^ 64 := by rw [hl0]; exact limbVal_lt_radix a.val ha 0
      have hadd_u128 : l3.val + l0.val ≤ U128.max := by
        rw [hl3_val, hrad, humax]
        have h1 : l1.val * 2 ^ 64 + l0.val ≤ (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) :=
          Nat.add_le_add hmul_le (by omega)
        exact le_trans h1 hc
      apply bt_bind_wp (bt_u128_add_wp l3 l0 hadd_u128); intro out hout_val
      simp only [WP.spec_ok]
      refine ⟨out, rfl, ?_⟩
      have hpref2 : bigValPrefix a.val 2 = limbVal a.val 0 + limbVal a.val 1 * 2 ^ 64 := by
        simp [bigValPrefix]
      have hpref_eq : ∀ k, 2 ≤ k → k ≤ i.val → bigValPrefix a.val k = bigValPrefix a.val 2 := by
        intro k hk2 hki
        induction hk2 with
        | refl => rfl
        | step hle ih =>
          rename_i m
          unfold bigValPrefix
          rw [hzeros m hle (by omega), zero_mul, add_zero]
          exact ih (by omega)
      have ha_vl : a.val.length = a.length := rfl
      have ha_eq : bigVal a.val = bigValPrefix a.val i.val :=
        bigVal_eq_prefix_of_ge a.val i.val (by omega)
      rw [ha_eq, hpref_eq i.val hi2 (le_refl _), hpref2, ← hl0, ← hl1]
      rw [hout_val, hl3_val, hrad]; ring
    obtain ⟨cf, hbody_eq, out, hcf, hout⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf, WP.spec_ok]; exact hout
  | succ rem ih =>
    intro i hi2 hsum hzeros
    unfold big_to_u128_loop; rw [loop]
    have hlt_len : i.val < a.length := by omega
    have hlt : i < Slice.len a := by
      have : (Slice.len a).val = a.length := by scalar_tac
      scalar_tac
    have hbody_spec : big_to_u128_loop.body a i ⦃ cf =>
        match cf with
        | done none => True
        | done (some _) => False
        | cont i1 => i1.val = i.val + 1 ∧ limbVal a.val i.val = 0 ⦄ := by
      unfold big_to_u128_loop.body; simp only [hlt, ↓reduceIte]
      apply bt_bind_wp (bt_slice_index a i hlt_len); intro x hx
      by_cases hne : (x != 0#u128) = true
      · simp only [hne, ↓reduceIte, WP.spec_ok]
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hx0 : x = 0#u128 := by
          by_contra h; exact hne (by simp [bne_iff_ne, h])
        apply bt_bind_wp (bt_usize_add1_wp i (by omega)); intro i1 hi1_val
        simp only [WP.spec_ok]
        refine ⟨hi1_val, ?_⟩
        unfold limbVal; rw [hx, hx0]; decide
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq]
    cases cf with
    | done o =>
      cases o with
      | none => simp only [WP.spec_ok]
      | some _ => exact False.elim hcf
    | cont i1 =>
      rcases hcf with ⟨hi1, hl0⟩
      dsimp only
      have hrec := ih i1 (by omega) (by omega) (fun j hj2 hji => by
        by_cases hji0 : j < i.val
        · exact hzeros j hj2 hji0
        · have : j = i.val := by omega
          rw [this]; exact hl0)
      unfold big_to_u128_loop at hrec
      exact hrec

private theorem big_to_u128_spec (a : Slice Std.U128) (ha : bigLimbsOk a.val)
    (hlen_bound : a.length < Usize.max) :
    big_to_u128 a ⦃ opt =>
      match opt with
      | none => True
      | some out => out.val = bigVal a.val ⦄ := by
  unfold big_to_u128
  have h2 : (2#usize : Std.Usize).val = 2 := by decide
  exact big_to_u128_loop_aux a ha hlen_bound (max 2 a.length - 2) 2#usize
    (by omega) (by omega) (fun j hj1 hj2 => by omega)

/-! ### Exact fractional accumulator invariants -/

/-- Product of `Std.U128` factor values in a list. -/
def u128ListProd : List Std.U128 → ℕ
  | [] => 1
  | f :: fs => f.val * u128ListProd fs

private theorem u128ListProd_append_singleton (fs : List Std.U128) (x : Std.U128) :
    u128ListProd (fs ++ [x]) = u128ListProd fs * x.val := by
  induction fs with
  | nil => simp [u128ListProd]
  | cons h t ih => simp only [List.cons_append, u128ListProd, ih]; ring

/-- Invariant on `ExactFracAcc` after `k ≤ 32` terms. -/
def ExactFracInv (k : ℕ) (frac : ExactFracAcc) : Prop :=
  bigLimbsOk frac.num.val ∧
  bigLimbsOk frac.den.val ∧
  0 < bigVal frac.den.val ∧
  bigVal frac.den.val = u128ListProd frac.den_factors.val ∧
  (∀ f ∈ frac.den_factors.val, 0 < f.val) ∧
  frac.den.length ≤ 1 + 3 * k ∧
  frac.num.length ≤ 1 + 4 * k ∧
  frac.den_factors.length ≤ k

theorem add_proper_frac_exact_spec (k : ℕ) (hk : k < 32)
    (frac : ExactFracAcc) (rem n2 : Std.U128)
    (hinv : ExactFracInv k frac) (hn2_pos : 0 < n2.val) :
    add_proper_frac_exact frac rem n2 ⦃ res =>
      match res.1 with
      | core.result.Result.Err .Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok () =>
          ExactFracInv (k + 1) res.2 ∧
          (bigVal res.2.num.val : ℚ) / (bigVal res.2.den.val : ℚ) =
            (bigVal frac.num.val : ℚ) / (bigVal frac.den.val : ℚ) + (rem.val : ℚ) / (n2.val : ℚ) ⦄ := by
  unfold add_proper_frac_exact
  rcases hinv with ⟨hnum_ok, hden_ok, hden_pos, hden_prod, hf_pos, hden_len, hnum_len, hfac_len⟩
  have hden_vl : frac.den.val.length = frac.den.length := rfl
  have hnum_vl : frac.num.val.length = frac.num.length := rfl
  have hfac_vl : frac.den_factors.val.length = frac.den_factors.length := rfl
  have husize_512 : 512 ≤ Usize.max := by scalar_tac
  by_cases hrem0 : rem = 0#u128
  · simp only [hrem0, ↓reduceIte, WP.spec_ok]
    have h0u : (0#u128 : Std.U128).val = 0 := by decide
    refine ⟨⟨hnum_ok, hden_ok, hden_pos, hden_prod, hf_pos, by omega, by omega, by omega⟩, ?_⟩
    simp [h0u]
  · simp only [hrem0, ↓reduceIte]
    have hden_lt : (alloc.vec.Vec.deref frac.den).length < Usize.max := by
      change frac.den.val.length < Usize.max; omega
    apply bt_bind_wp (big_div_rem_u128_spec (alloc.vec.Vec.deref frac.den) n2 hden_ok hden_lt)
    intro o ho
    cases o with
    | none => exact absurd ho (Nat.ne_of_gt hn2_pos)
    | some p =>
      rcases p with ⟨q_den, den_mod⟩
      rcases ho with ⟨_, _, _, hdm_lt, hdm_id⟩
      change (do
        let g ← gcd_u128 n2 den_mod
        let d_step ← n2 / g
        let s1 := alloc.vec.Vec.deref frac.den
        let o1 ← big_div_rem_u128 s1 g
        match o1 with
        | none => ok (core.result.Result.Err BookTaxKernelError.Overflow, frac)
        | some p1 => _) ⦃ _ ⦄
      apply bt_bind_wp (gcd_u128_spec n2 den_mod); intro g hg
      have hdm_eq : den_mod.val = bigVal frac.den.val % n2.val := by
        change bigVal q_den.val * n2.val + den_mod.val = bigVal frac.den.val at hdm_id
        rw [← hdm_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdm_lt]
      have hg_eq : g.val = Nat.gcd (bigVal frac.den.val) n2.val := by
        rw [hg, hdm_eq, Nat.gcd_comm, ← Nat.gcd_rec]; exact Nat.gcd_comm _ _
      have hg_pos : 0 < g.val := by rw [hg_eq]; exact Nat.gcd_pos_of_pos_right _ hn2_pos
      have hg_dvd_den : g.val ∣ bigVal frac.den.val := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
      have hg_dvd_n2 : g.val ∣ n2.val := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
      apply bt_bind_wp (bt_u128_div_wp n2 g (Nat.ne_of_gt hg_pos)); intro d_step hdstep_val
      have hdstep_mul : d_step.val * g.val = n2.val := by rw [hdstep_val, Nat.div_mul_cancel hg_dvd_n2]
      have hdstep_pos : 0 < d_step.val := by
        apply Nat.pos_of_ne_zero; intro h; rw [h, zero_mul] at hdstep_mul
        exact Nat.ne_of_gt hn2_pos hdstep_mul.symm
      apply bt_bind_wp (big_div_rem_u128_spec (alloc.vec.Vec.deref frac.den) g hden_ok hden_lt)
      intro o1 ho1
      cases o1 with
      | none => exact absurd ho1 (Nat.ne_of_gt hg_pos)
      | some p1 =>
        rcases p1 with ⟨den_div_g, r_dg⟩
        rcases ho1 with ⟨_, hdg_len, hdg_ok, hrdg_lt, hdg_id⟩
        change (do
          let s2 := alloc.vec.Vec.deref frac.num
          let term1 ← big_mul_u128 s2 d_step
          let s3 := alloc.vec.Vec.deref den_div_g
          let term2 ← big_mul_u128 s3 rem
          let s4 := alloc.vec.Vec.deref term1
          let s5 := alloc.vec.Vec.deref term2
          let v ← big_add s4 s5
          let s6 := alloc.vec.Vec.deref frac.den
          let v1 ← big_mul_u128 s6 d_step
          if d_step > 1#u128 then
            let v2 ← alloc.vec.Vec.push frac.den_factors d_step
            ok (core.result.Result.Ok (), { num := v, den := v1, den_factors := v2 })
          else ok (core.result.Result.Ok (), { frac with num := v, den := v1 })) ⦃ _ ⦄
        have hrdg0 : r_dg.val = 0 := by
          change bigVal den_div_g.val * g.val + r_dg.val = bigVal frac.den.val at hdg_id
          have hmod : bigVal frac.den.val % g.val = 0 := Nat.mod_eq_zero_of_dvd hg_dvd_den
          have hrm : r_dg.val = bigVal frac.den.val % g.val := by
            rw [← hdg_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrdg_lt]
          rw [hrm, hmod]
        have hdg_mul : bigVal den_div_g.val * g.val = bigVal frac.den.val := by
          change bigVal den_div_g.val * g.val + r_dg.val = bigVal frac.den.val at hdg_id
          rw [hrdg0, add_zero] at hdg_id; exact hdg_id
        apply bt_bind_wp (big_mul_u128_spec (alloc.vec.Vec.deref frac.num) d_step hnum_ok (by change frac.num.val.length + 3 ≤ Usize.max; omega))
        intro term1 ⟨ht1_len, ht1_ok, ht1_val⟩
        apply bt_bind_wp (big_mul_u128_spec (alloc.vec.Vec.deref den_div_g) rem hdg_ok (by change den_div_g.val.length + 3 ≤ Usize.max; change den_div_g.val.length = frac.den.val.length at hdg_len; omega))
        intro term2 ⟨ht2_len, ht2_ok, ht2_val⟩
        have hadd_b : max (alloc.vec.Vec.deref term1).length (alloc.vec.Vec.deref term2).length + 1 ≤ Usize.max := by
          change max term1.val.length term2.val.length + 1 ≤ Usize.max
          change term1.val.length ≤ frac.num.val.length + 3 at ht1_len
          change term2.val.length ≤ den_div_g.val.length + 3 at ht2_len
          change den_div_g.val.length = frac.den.val.length at hdg_len
          omega
        apply bt_bind_wp (big_add_spec (alloc.vec.Vec.deref term1) (alloc.vec.Vec.deref term2) ht1_ok ht2_ok hadd_b)
        intro v ⟨hv_len, hv_ok, hv_val⟩
        apply bt_bind_wp (big_mul_u128_spec (alloc.vec.Vec.deref frac.den) d_step hden_ok (by change frac.den.val.length + 3 ≤ Usize.max; omega))
        intro v1 ⟨hv1_len, hv1_ok, hv1_val⟩
        have hv1_pos : 0 < bigVal v1.val := by
          change bigVal v1.val = bigVal frac.den.val * d_step.val at hv1_val
          rw [hv1_val]; exact Nat.mul_pos hden_pos hdstep_pos
        have hq_eq : (bigVal v.val : ℚ) / (bigVal v1.val : ℚ) =
            (bigVal frac.num.val : ℚ) / (bigVal frac.den.val : ℚ) + (rem.val : ℚ) / (n2.val : ℚ) := by
          change bigVal v.val = bigVal term1.val + bigVal term2.val at hv_val
          change bigVal term1.val = bigVal frac.num.val * d_step.val at ht1_val
          change bigVal term2.val = bigVal den_div_g.val * rem.val at ht2_val
          change bigVal v1.val = bigVal frac.den.val * d_step.val at hv1_val
          have hd_ne : (bigVal frac.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden_pos)
          have hds_ne : (d_step.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdstep_pos)
          have hn2_ne : (n2.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn2_pos)
          have hg_ne : (g.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg_pos)
          have hdg_q : (bigVal den_div_g.val : ℚ) * (g.val : ℚ) = (bigVal frac.den.val : ℚ) := by
            exact_mod_cast hdg_mul
          have hds_q : (d_step.val : ℚ) * (g.val : ℚ) = (n2.val : ℚ) := by
            exact_mod_cast hdstep_mul
          rw [hv_val, ht1_val, ht2_val, hv1_val]
          push_cast
          field_simp [hd_ne, hds_ne, hn2_ne]
          have hmul_g : ((bigVal frac.num.val : ℚ) * (d_step.val : ℚ) + (bigVal den_div_g.val : ℚ) * (rem.val : ℚ)) *
              (n2.val : ℚ) * (g.val : ℚ) =
              (d_step.val : ℚ) * ((bigVal frac.num.val : ℚ) * (n2.val : ℚ) + (rem.val : ℚ) * (bigVal frac.den.val : ℚ)) *
              (g.val : ℚ) := by
            calc
              ((bigVal frac.num.val : ℚ) * (d_step.val : ℚ) + (bigVal den_div_g.val : ℚ) * (rem.val : ℚ)) *
                  (n2.val : ℚ) * (g.val : ℚ)
                = (bigVal frac.num.val : ℚ) * (n2.val : ℚ) * (d_step.val : ℚ) * (g.val : ℚ) +
                  (rem.val : ℚ) * ((bigVal den_div_g.val : ℚ) * (g.val : ℚ)) * (n2.val : ℚ) := by ring
              _ = (bigVal frac.num.val : ℚ) * (n2.val : ℚ) * (d_step.val : ℚ) * (g.val : ℚ) +
                  (rem.val : ℚ) * (bigVal frac.den.val : ℚ) * ((d_step.val : ℚ) * (g.val : ℚ)) := by rw [hdg_q, hds_q]
              _ = (d_step.val : ℚ) * ((bigVal frac.num.val : ℚ) * (n2.val : ℚ) + (rem.val : ℚ) * (bigVal frac.den.val : ℚ)) *
                  (g.val : ℚ) := by ring
          exact mul_right_cancel₀ hg_ne hmul_g
        have hv_len_b : v.length ≤ 1 + 4 * (k + 1) := by
          change v.val.length ≤ 1 + 4 * (k + 1)
          change v.val.length ≤ max term1.val.length term2.val.length + 1 at hv_len
          change term1.val.length ≤ frac.num.val.length + 3 at ht1_len
          change term2.val.length ≤ den_div_g.val.length + 3 at ht2_len
          change den_div_g.val.length = frac.den.val.length at hdg_len
          omega
        have hv1_len_b : v1.length ≤ 1 + 3 * (k + 1) := by
          change v1.val.length ≤ 1 + 3 * (k + 1)
          change v1.val.length ≤ frac.den.val.length + 3 at hv1_len
          omega
        by_cases hgt1 : d_step > 1#u128
        · simp only [hgt1, ↓reduceIte]
          apply bt_bind_wp (alloc.vec.Vec.push_spec frac.den_factors d_step (by omega)); intro v2 hv2
          simp only [WP.spec_ok]
          refine ⟨⟨hv_ok, hv1_ok, hv1_pos, ?_, ?_, hv1_len_b, hv_len_b, ?_⟩, hq_eq⟩
          · rw [hv2, u128ListProd_append_singleton, ← hden_prod]; exact hv1_val
          · intro f hf
            rw [hv2, List.mem_append, List.mem_singleton] at hf
            rcases hf with h_old | h_new
            · exact hf_pos f h_old
            · rw [h_new]; exact hdstep_pos
          · change v2.val.length ≤ k + 1; rw [hv2]; simp; omega
        · simp only [hgt1, ↓reduceIte, WP.spec_ok]
          have hdstep1 : d_step.val = 1 := by
            have : d_step.val ≤ 1 := by scalar_tac
            omega
          refine ⟨⟨hv_ok, hv1_ok, hv1_pos, ?_, hf_pos, hv1_len_b, hv_len_b, Nat.le_succ_of_le hfac_len⟩, hq_eq⟩
          change bigVal v1.val = bigVal frac.den.val * d_step.val at hv1_val
          rw [hv1_val, hdstep1, mul_one, hden_prod]

private theorem extract_whole_carries_loop_aux (den : Slice Std.U128)
    (hden_ok : bigLimbsOk den.val) (hden_pos : 0 < bigVal den.val) :
    ∀ (q : ℕ) (num : alloc.vec.Vec Std.U128) (int_pos : U256),
      bigLimbsOk num.val →
      num.length < Usize.max →
      bigVal num.val / bigVal den.val = q →
      extract_whole_carries_loop num den int_pos ⦃ res =>
        match res with
        | core.result.Result.Err .Overflow => True
        | core.result.Result.Err _ => False
        | core.result.Result.Ok (num_f, int_f) =>
            bigLimbsOk num_f.val ∧
            num_f.length = num.length ∧
            bigVal num_f.val < bigVal den.val ∧
            u256Val int_f * bigVal den.val + bigVal num_f.val =
              u256Val int_pos * bigVal den.val + bigVal num.val ⦄ := by
  intro q
  induction q with
  | zero =>
    intro num int_pos hnum_ok hnum_len hq0
    unfold extract_whole_carries_loop; rw [loop]; dsimp only
    have hlt_val : bigVal num.val < bigVal den.val := by
      by_contra hge
      have hge' : bigVal den.val ≤ bigVal num.val := by omega
      have h1 : 1 ≤ bigVal num.val / bigVal den.val := Nat.div_pos hge' hden_pos
      omega
    have hbody_spec : extract_whole_carries_loop.body den num int_pos ⦃ cf =>
        cf = done (core.result.Result.Ok (num, int_pos)) ⦄ := by
      unfold extract_whole_carries_loop.body
      apply bt_bind_wp (big_cmp_spec (alloc.vec.Vec.deref num) den hnum_ok hden_ok); intro ro hro
      have hro_lt : ro = RatioOrdering.Less := hro.1.mpr hlt_val
      rw [hro_lt]
      simp only [bind_tc_ok, ↓reduceIte, WP.spec_ok]
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf, WP.spec_ok]
    exact ⟨hnum_ok, rfl, hlt_val, rfl⟩
  | succ q ih =>
    intro num int_pos hnum_ok hnum_len hq_succ
    unfold extract_whole_carries_loop; rw [loop]; dsimp only
    have hge_val : bigVal den.val ≤ bigVal num.val := by
      by_contra hlt
      have h0 : bigVal num.val / bigVal den.val = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hbody_spec : extract_whole_carries_loop.body den num int_pos ⦃ cf =>
        match cf with
        | done (core.result.Result.Err .Overflow) => True
        | done _ => False
        | cont (num1, next_int) =>
            bigLimbsOk num1.val ∧
            num1.length = num.length ∧
            bigVal num1.val / bigVal den.val = q ∧
            u256Val next_int * bigVal den.val + bigVal num1.val =
              u256Val int_pos * bigVal den.val + bigVal num.val ⦄ := by
      unfold extract_whole_carries_loop.body
      apply bt_bind_wp (big_cmp_spec (alloc.vec.Vec.deref num) den hnum_ok hden_ok); intro ro hro
      have hnot_lt : ro ≠ RatioOrdering.Less := by
        intro h
        have hlt_num : bigVal num.val < bigVal den.val := hro.1.mp h
        omega
      have hb_spec : (match ro with | .Less => ok true | .Equal => ok false | .Greater => ok false) ⦃ b => b = false ⦄ := by
        cases ro with
        | Less => exact absurd rfl hnot_lt
        | Equal => simp only [WP.spec_ok]
        | Greater => simp only [WP.spec_ok]
      apply bt_bind_wp hb_spec; intro b hb
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply bt_bind_wp (big_sub_ge_spec (alloc.vec.Vec.deref num) den hnum_ok hden_ok hge_val hnum_len)
      intro num1 ⟨hn1_len, hn1_ok, hn1_val⟩
      apply bt_bind_wp (add_u256_u128_spec int_pos 1#u128); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some next_int =>
        dsimp only at ho
        simp only [WP.spec_ok]
        have h1u : (1#u128 : Std.U128).val = 1 := by decide
        rw [h1u] at ho
        have hdiv_q : bigVal num1.val / bigVal den.val = q := by
          have hsub : bigVal num.val = bigVal num1.val + bigVal den.val := hn1_val.symm
          rw [hsub, Nat.add_div_right _ hden_pos] at hq_succ
          omega
        refine ⟨hn1_ok, hn1_len, hdiv_q, ?_⟩
        rw [ho]
        have hsub : bigVal num.val = bigVal num1.val + bigVal den.val := hn1_val.symm
        rw [hsub]; ring
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq]
    cases cf with
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok _ => exact False.elim hcf
      | Err err =>
        cases err with
        | Overflow => trivial
        | EmptyPeriods => exact False.elim hcf
        | TooManyPeriods => exact False.elim hcf
        | InvalidTaxRate => exact False.elim hcf
    | cont st =>
      rcases st with ⟨num1, next_int⟩
      rcases hcf with ⟨hn1_ok, hn1_len, hdiv_q, hcons⟩
      dsimp only
      have hrec := ih num1 next_int hn1_ok (by omega) hdiv_q
      unfold extract_whole_carries_loop at hrec
      obtain ⟨r, hr_eq, hr_prop⟩ := WP.spec_imp_exists hrec
      rw [hr_eq, WP.spec_ok]
      cases r with
      | Err err => cases err <;> exact hr_prop
      | Ok p =>
        rcases p with ⟨num_f, int_f⟩
        rcases hr_prop with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, by omega, h3, by rw [h4, hcons]⟩

private theorem reduce_exact_frac_by_factors_loop_aux (factors : Slice Std.U128)
    (hf_pos : ∀ f ∈ factors.val, 0 < f.val) (hlen_f : factors.length < Usize.max) :
    ∀ (rem : ℕ) (num den : alloc.vec.Vec Std.U128) (i : Std.Usize),
      i.val + rem = factors.length →
      bigLimbsOk num.val → bigLimbsOk den.val →
      num.length < Usize.max → den.length < Usize.max →
      0 < bigVal den.val →
      u128ListProd (factors.val.drop i.val) ∣ bigVal den.val →
      reduce_exact_frac_by_factors_loop num den factors i ⦃ res =>
        match res with
        | core.result.Result.Err .Overflow => True
        | core.result.Result.Err _ => False
        | core.result.Result.Ok (num_f, den_f) =>
            bigLimbsOk num_f.val ∧ bigLimbsOk den_f.val ∧
            num_f.length = num.length ∧ den_f.length = den.length ∧
            0 < bigVal den_f.val ∧
            bigVal num_f.val * bigVal den.val = bigVal num.val * bigVal den_f.val ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro num den i hsum hnok hdok hnlen hdlen hdpos _
    unfold reduce_exact_frac_by_factors_loop; rw [loop]; dsimp only
    have hnot : ¬(i < Slice.len factors) := by
      have : (Slice.len factors).val = factors.length := by scalar_tac
      scalar_tac
    have hbody : reduce_exact_frac_by_factors_loop.body factors num den i =
        ok (done (core.result.Result.Ok (num, den))) := by
      unfold reduce_exact_frac_by_factors_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    exact ⟨hnok, hdok, rfl, rfl, hdpos, rfl⟩
  | succ rem ih =>
    intro num den i hsum hnok hdok hnlen hdlen hdpos hdvd
    unfold reduce_exact_frac_by_factors_loop; rw [loop]; dsimp only
    have hlt_len : i.val < factors.length := by omega
    have hlt : i < Slice.len factors := by
      have : (Slice.len factors).val = factors.length := by scalar_tac
      scalar_tac
    have hbody_spec : reduce_exact_frac_by_factors_loop.body factors num den i ⦃ cf =>
        ∃ num1 den1 i1, cf = cont (num1, den1, i1) ∧
          i1.val = i.val + 1 ∧
          bigLimbsOk num1.val ∧ bigLimbsOk den1.val ∧
          num1.length = num.length ∧ den1.length = den.length ∧
          0 < bigVal den1.val ∧
          u128ListProd (factors.val.drop i1.val) ∣ bigVal den1.val ∧
          bigVal num1.val * bigVal den.val = bigVal num.val * bigVal den1.val ⦄ := by
      unfold reduce_exact_frac_by_factors_loop.body; simp only [hlt, ↓reduceIte]
      apply bt_bind_wp (bt_slice_index factors i hlt_len); intro s hs_mem
      have hs_pos : 0 < s.val := hf_pos s (List.mem_of_getElem? hs_mem)
      have hs_eq : s = factors.val[i.val] := by
        rw [List.getElem?_eq_getElem hlt_len] at hs_mem
        exact (Option.some.inj hs_mem).symm
      have hdrop_eq : factors.val.drop i.val = s :: factors.val.drop (i.val + 1) := by
        rw [hs_eq]; exact List.drop_eq_getElem_cons hlt_len
      rw [hdrop_eq, u128ListProd] at hdvd
      apply bt_bind_wp (big_div_rem_u128_spec (alloc.vec.Vec.deref num) s hnok hnlen); intro o ho
      cases o with
      | none => exact absurd ho (Nat.ne_of_gt hs_pos)
      | some p =>
        rcases p with ⟨q_n, num_mod⟩
        rcases ho with ⟨_, _, _, hnm_lt, hnm_id⟩
        change (do
          let g ← gcd_u128 s num_mod
          if g > 1#u128 then
            let s2 := alloc.vec.Vec.deref num
            let o1 ← big_div_rem_u128 s2 g
            match o1 with
            | none => ok (done (core.result.Result.Err BookTaxKernelError.Overflow))
            | some p1 =>
              let (next_num, _) := p1
              let s3 := alloc.vec.Vec.deref den
              let o2 ← big_div_rem_u128 s3 g
              match o2 with
              | none => ok (done (core.result.Result.Err BookTaxKernelError.Overflow))
              | some p2 =>
                let (next_den, _) := p2
                let i2 ← i + 1#usize
                ok (cont (next_num, next_den, i2))
          else let i2 ← i + 1#usize; ok (cont (num, den, i2))) ⦃ _ ⦄
        apply bt_bind_wp (gcd_u128_spec s num_mod); intro g hg
        have hnm_eq : num_mod.val = bigVal num.val % s.val := by
          change bigVal q_n.val * s.val + num_mod.val = bigVal num.val at hnm_id
          rw [← hnm_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hnm_lt]
        have hg_eq : g.val = Nat.gcd (bigVal num.val) s.val := by
          rw [hg, hnm_eq, Nat.gcd_comm, ← Nat.gcd_rec]; exact Nat.gcd_comm _ _
        have hg_pos : 0 < g.val := by rw [hg_eq]; exact Nat.gcd_pos_of_pos_right _ hs_pos
        have hg_dvd_num : g.val ∣ bigVal num.val := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
        have hg_dvd_s : g.val ∣ s.val := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
        have hg_dvd_den : g.val ∣ bigVal den.val := dvd_trans hg_dvd_s (dvd_trans (dvd_mul_right _ _) hdvd)
        by_cases hgt1 : g > 1#u128
        · simp only [hgt1, ↓reduceIte]
          apply bt_bind_wp (big_div_rem_u128_spec (alloc.vec.Vec.deref num) g hnok hnlen); intro o1 ho1
          cases o1 with
          | none => exact absurd ho1 (Nat.ne_of_gt hg_pos)
          | some p1 =>
            rcases p1 with ⟨next_num, r_n⟩
            rcases ho1 with ⟨_, hnn_len, hnn_ok, hrn_lt, hnn_id⟩
            change (do
              let s3 := alloc.vec.Vec.deref den
              let o2 ← big_div_rem_u128 s3 g
              match o2 with
              | none => ok (done (core.result.Result.Err BookTaxKernelError.Overflow))
              | some p2 =>
                let (next_den, _) := p2
                let i2 ← i + 1#usize
                ok (cont (next_num, next_den, i2))) ⦃ _ ⦄
            apply bt_bind_wp (big_div_rem_u128_spec (alloc.vec.Vec.deref den) g hdok hdlen); intro o2 ho2
            cases o2 with
            | none => exact absurd ho2 (Nat.ne_of_gt hg_pos)
            | some p2 =>
              rcases p2 with ⟨next_den, r_d⟩
              rcases ho2 with ⟨_, hnd_len, hnd_ok, hrd_lt, hnd_id⟩
              change (do let i2 ← i + 1#usize; ok (cont (next_num, next_den, i2))) ⦃ _ ⦄
              apply bt_bind_wp (bt_usize_add1_wp i (by omega)); intro i2 hi2_val
              simp only [WP.spec_ok]
              have hrn0 : r_n.val = 0 := by
                change bigVal next_num.val * g.val + r_n.val = bigVal num.val at hnn_id
                have hmod : bigVal num.val % g.val = 0 := Nat.mod_eq_zero_of_dvd hg_dvd_num
                have hrm : r_n.val = bigVal num.val % g.val := by
                  rw [← hnn_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrn_lt]
                rw [hrm, hmod]
              have hrd0 : r_d.val = 0 := by
                change bigVal next_den.val * g.val + r_d.val = bigVal den.val at hnd_id
                have hmod : bigVal den.val % g.val = 0 := Nat.mod_eq_zero_of_dvd hg_dvd_den
                have hrm : r_d.val = bigVal den.val % g.val := by
                  rw [← hnd_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrd_lt]
                rw [hrm, hmod]
              have hnn_mul : bigVal next_num.val * g.val = bigVal num.val := by
                change bigVal next_num.val * g.val + r_n.val = bigVal num.val at hnn_id
                rw [hrn0, add_zero] at hnn_id; exact hnn_id
              have hnd_mul : bigVal next_den.val * g.val = bigVal den.val := by
                change bigVal next_den.val * g.val + r_d.val = bigVal den.val at hnd_id
                rw [hrd0, add_zero] at hnd_id; exact hnd_id
              have hnd_pos : 0 < bigVal next_den.val := by
                apply Nat.pos_of_ne_zero; intro h; rw [h, zero_mul] at hnd_mul
                exact Nat.ne_of_gt hdpos hnd_mul.symm
              have hnd_dvd : u128ListProd (factors.val.drop (i.val + 1)) ∣ bigVal next_den.val := by
                have hgp : g.val * u128ListProd (factors.val.drop (i.val + 1)) ∣ bigVal next_den.val * g.val := by
                  rw [hnd_mul]; exact dvd_trans (Nat.mul_dvd_mul_right hg_dvd_s _) hdvd
                rw [Nat.mul_comm (bigVal next_den.val) g.val] at hgp
                exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hgp
              refine ⟨next_num, next_den, i2, rfl, hi2_val, hnn_ok, hnd_ok, hnn_len, hnd_len,
                hnd_pos, by rw [hi2_val]; exact hnd_dvd, ?_⟩
              calc
                bigVal next_num.val * bigVal den.val
                  = bigVal next_num.val * (bigVal next_den.val * g.val) := by rw [hnd_mul]
                _ = (bigVal next_num.val * g.val) * bigVal next_den.val := by ring
                _ = bigVal num.val * bigVal next_den.val := by rw [hnn_mul]
        · simp only [hgt1, ↓reduceIte]
          apply bt_bind_wp (bt_usize_add1_wp i (by omega)); intro i2 hi2_val
          simp only [WP.spec_ok]
          refine ⟨num, den, i2, rfl, hi2_val, hnok, hdok, rfl, rfl, hdpos, ?_, rfl⟩
          rw [hi2_val]; exact dvd_trans (dvd_mul_left _ _) hdvd
    obtain ⟨cf, hbody_eq, num1, den1, i1, hcf, hi1, hn1_ok, hd1_ok, hn1_len, hd1_len, hd1_pos, hd1_dvd, hcross1⟩ :=
      WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf]; dsimp only
    have hrec := ih num1 den1 i1 (by omega) hn1_ok hd1_ok (by omega) (by omega) hd1_pos hd1_dvd
    unfold reduce_exact_frac_by_factors_loop at hrec
    obtain ⟨r, hr_eq, hr_prop⟩ := WP.spec_imp_exists hrec
    rw [hr_eq, WP.spec_ok]
    cases r with
    | Err err => cases err <;> exact hr_prop
    | Ok p =>
      rcases p with ⟨num_f, den_f⟩
      rcases hr_prop with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, by omega, by omega, h5, ?_⟩
      have hmul : bigVal num_f.val * bigVal den.val * bigVal den1.val =
          bigVal num.val * bigVal den_f.val * bigVal den1.val := by
        calc
          bigVal num_f.val * bigVal den.val * bigVal den1.val
            = (bigVal num_f.val * bigVal den1.val) * bigVal den.val := by ring
          _ = (bigVal num1.val * bigVal den_f.val) * bigVal den.val := by rw [h6]
          _ = (bigVal num1.val * bigVal den.val) * bigVal den_f.val := by ring
          _ = (bigVal num.val * bigVal den1.val) * bigVal den_f.val := by rw [hcross1]
          _ = bigVal num.val * bigVal den_f.val * bigVal den1.val := by ring
      exact Nat.eq_of_mul_eq_mul_right hd1_pos hmul

theorem finalize_exact_frac_spec (k : ℕ) (hk : k ≤ 32)
    (frac : ExactFracAcc) (int_pos : U256) (hinv : ExactFracInv k frac) :
    finalize_exact_frac frac int_pos ⦃ res =>
      match res with
      | core.result.Result.Err .Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok (final_int, final_num, final_den) =>
          0 < final_den.val ∧
          (u256Val final_int : ℚ) + (final_num.val : ℚ) / (final_den.val : ℚ) =
            (u256Val int_pos : ℚ) + (bigVal frac.num.val : ℚ) / (bigVal frac.den.val : ℚ) ⦄ := by
  unfold finalize_exact_frac
  rcases hinv with ⟨hnum_ok, hden_ok, hden_pos, hden_prod, hf_pos, hden_len, hnum_len, hfac_len⟩
  have hden_vl : frac.den.val.length = frac.den.length := rfl
  have hnum_vl : frac.num.val.length = frac.num.length := rfl
  have hfac_vl : frac.den_factors.val.length = frac.den_factors.length := rfl
  have h0z : (0#usize : Std.Usize).val = 0 := by decide
  have husize_512 : 512 ≤ Usize.max := by scalar_tac
  have hex := extract_whole_carries_loop_aux (alloc.vec.Vec.deref frac.den) hden_ok hden_pos
    (bigVal frac.num.val / bigVal frac.den.val) frac.num int_pos hnum_ok (by omega) rfl
  apply bt_bind_wp hex; intro r hr
  cases r with
  | Err err =>
    cases err with
    | EmptyPeriods => exact False.elim hr
    | TooManyPeriods => exact False.elim hr
    | InvalidTaxRate => exact False.elim hr
    | Overflow =>
      apply bt_bind_wp (bt_try_err_wp BookTaxKernelError.Overflow); intro cf hcf; rw [hcf]
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  | Ok p =>
    rcases p with ⟨carried_num, next_int⟩
    rcases hr with ⟨hcn_ok, hcn_len, _, hcarry_eq⟩
    apply bt_bind_wp (bt_try_ok_wp (carried_num, next_int)); intro cf hcf; rw [hcf]
    have hred := reduce_exact_frac_by_factors_loop_aux (alloc.vec.Vec.deref frac.den_factors)
      hf_pos (by change frac.den_factors.val.length < Usize.max; omega)
      (alloc.vec.Vec.deref frac.den_factors).length carried_num frac.den 0#usize
      (by omega)
      hcn_ok hden_ok (by omega) (by omega) hden_pos
      (by change u128ListProd (List.drop (0#usize : Std.Usize).val frac.den_factors.val) ∣ bigVal frac.den.val
          rw [h0z, List.drop_zero, ← hden_prod])
    apply bt_bind_wp hred; intro r1 hr1
    cases r1 with
    | Err err =>
      cases err with
      | EmptyPeriods => exact False.elim hr1
      | TooManyPeriods => exact False.elim hr1
      | InvalidTaxRate => exact False.elim hr1
      | Overflow =>
        apply bt_bind_wp (bt_try_err_wp BookTaxKernelError.Overflow); intro cf hcf; rw [hcf]
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    | Ok p1 =>
      rcases p1 with ⟨red_num, red_den⟩
      rcases hr1 with ⟨hrn_ok, hrd_ok, hrn_len, hrd_len, hrd_pos, hcross⟩
      apply bt_bind_wp (bt_try_ok_wp (red_num, red_den)); intro cf hcf; rw [hcf]
      have hrn_vl : red_num.val.length = red_num.length := rfl
      have hrd_vl : red_den.val.length = red_den.length := rfl
      apply bt_bind_wp (big_to_u128_spec (alloc.vec.Vec.deref red_num) hrn_ok (by change red_num.val.length < Usize.max; omega))
      intro o ho; cases o with | none => simp only [WP.spec_ok] | some final_num =>
      dsimp only at ho
      apply bt_bind_wp (big_to_u128_spec (alloc.vec.Vec.deref red_den) hrd_ok (by change red_den.val.length < Usize.max; omega))
      intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some final_den =>
      dsimp only at ho1
      simp only [WP.spec_ok]
      have hfd_pos : 0 < final_den.val := by rw [ho1]; exact hrd_pos
      refine ⟨hfd_pos, ?_⟩
      have hd_ne : (bigVal frac.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden_pos)
      have hfd_ne : (final_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hfd_pos)
      have hfrac_eq : (final_num.val : ℚ) / (final_den.val : ℚ) =
          (bigVal carried_num.val : ℚ) / (bigVal frac.den.val : ℚ) := by
        rw [div_eq_div_iff hfd_ne hd_ne]
        have : final_num.val * bigVal frac.den.val = bigVal carried_num.val * final_den.val := by
          rw [ho, ho1]; exact hcross
        exact_mod_cast this
      rw [hfrac_eq]
      have hcarry_q : (u256Val next_int : ℚ) * (bigVal frac.den.val : ℚ) + (bigVal carried_num.val : ℚ) =
          (u256Val int_pos : ℚ) * (bigVal frac.den.val : ℚ) + (bigVal frac.num.val : ℚ) := by
        exact_mod_cast hcarry_eq
      field_simp [hd_ne]
      linarith

/-! ### Domain prefix definitions over `Slice KernelBookTaxPeriod` -/

/-- Default zero period for out-of-bounds indexing. -/
def btZeroPeriod : KernelBookTaxPeriod :=
  { reported_pretax_income := 0#i128, current_tax_accrued := 0#u128,
    statutory_tax_rate_num := 1#u128, statutory_tax_rate_den := 1#u128,
    intangible_writeup_padding := 0#u128, direct_surplus_charges := 0#u128 }

/-- Period at index `k` (or `btZeroPeriod` if out of bounds). -/
def btAt (periods : Slice KernelBookTaxPeriod) (k : ℕ) : KernelBookTaxPeriod :=
  (periods.val[k]?).getD btZeroPeriod

/-- Exact implied taxable income `tax * den / num` for a single period. -/
def btPeriodImpliedQ (p : KernelBookTaxPeriod) : ℚ :=
  ((p.current_tax_accrued.val : ℚ) * (p.statutory_tax_rate_den.val : ℚ)) /
    (p.statutory_tax_rate_num.val : ℚ)

/-- Predicate: period's reported pre-tax income strictly exceeds implied taxable income. -/
def btPeriodExceeds (p : KernelBookTaxPeriod) : Prop :=
  0 ≤ p.reported_pretax_income.val ∧
    (p.current_tax_accrued.val : ℤ) * (p.statutory_tax_rate_den.val : ℤ) <
      p.reported_pretax_income.val * (p.statutory_tax_rate_num.val : ℤ)

private instance (p : KernelBookTaxPeriod) : Decidable (btPeriodExceeds p) := by
  unfold btPeriodExceeds; infer_instance

/-- Prefix sum of reported pre-tax income. -/
def btReportedSum (periods : Slice KernelBookTaxPeriod) : ℕ → ℤ
  | 0 => 0
  | k + 1 => btReportedSum periods k + (btAt periods k).reported_pretax_income.val

/-- Prefix sum of current tax accrued. -/
def btTaxSum (periods : Slice KernelBookTaxPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 => btTaxSum periods k + (btAt periods k).current_tax_accrued.val

/-- Prefix sum of intangible write-up padding. -/
def btPaddingSum (periods : Slice KernelBookTaxPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 => btPaddingSum periods k + (btAt periods k).intangible_writeup_padding.val

/-- Prefix sum of direct surplus charges. -/
def btSurplusSum (periods : Slice KernelBookTaxPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 => btSurplusSum periods k + (btAt periods k).direct_surplus_charges.val

/-- Prefix sum of exact rational implied taxable income `∑ tax_j * den_j / num_j`. -/
def btImpliedSumQ (periods : Slice KernelBookTaxPeriod) : ℕ → ℚ
  | 0 => 0
  | k + 1 => btImpliedSumQ periods k + btPeriodImpliedQ (btAt periods k)

/-- Count of periods where book reported income strictly exceeds implied taxable income. -/
def btBookExceedsCount (periods : Slice KernelBookTaxPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 => btBookExceedsCount periods k + (if btPeriodExceeds (btAt periods k) then 1 else 0)

/-- Count of periods with positive intangible padding or direct surplus charges. -/
def btPaddedCount (periods : Slice KernelBookTaxPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let p := btAt periods k
      btPaddedCount periods k +
        (if 0 < p.intangible_writeup_padding.val ∨ 0 < p.direct_surplus_charges.val then 1 else 0)

private theorem bt_counts_le (periods : Slice KernelBookTaxPeriod) :
    ∀ k, btBookExceedsCount periods k ≤ k ∧ btPaddedCount periods k ≤ k := by
  intro k
  induction k with
  | zero => simp [btBookExceedsCount, btPaddedCount]
  | succ k ih =>
    unfold btBookExceedsCount btPaddedCount; dsimp only
    constructor <;> (split_ifs <;> omega)

private theorem validate_tax_rates_loop_aux (periods : Slice KernelBookTaxPeriod)
    (hlen_bound : periods.length ≤ 32) :
    ∀ (rem : ℕ) (i : Std.Usize),
      i.val + rem = periods.length →
      (∀ j < i.val, 0 < (btAt periods j).statutory_tax_rate_num.val ∧
        (btAt periods j).statutory_tax_rate_num.val ≤ (btAt periods j).statutory_tax_rate_den.val) →
      validate_tax_rates_loop periods i ⦃ res =>
        match res with
        | core.result.Result.Ok () =>
            ∀ j < periods.length, 0 < (btAt periods j).statutory_tax_rate_num.val ∧
              (btAt periods j).statutory_tax_rate_num.val ≤ (btAt periods j).statutory_tax_rate_den.val
        | core.result.Result.Err .InvalidTaxRate =>
            ∃ j < periods.length,
              (btAt periods j).statutory_tax_rate_num.val = 0 ∨
              (btAt periods j).statutory_tax_rate_den.val = 0 ∨
              (btAt periods j).statutory_tax_rate_den.val < (btAt periods j).statutory_tax_rate_num.val
        | core.result.Result.Err _ => False ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum hprev
    unfold validate_tax_rates_loop; rw [loop]
    have hnot : ¬(i < Slice.len periods) := by
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    have hbody : validate_tax_rates_loop.body periods i = ok (done (core.result.Result.Ok ())) := by
      unfold validate_tax_rates_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    intro j hj; exact hprev j (by omega)
  | succ rem ih =>
    intro i hsum hprev
    unfold validate_tax_rates_loop; rw [loop]
    have hlt_len : i.val < periods.length := by omega
    have hlt : i < Slice.len periods := by
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    have husize_32 : 32 ≤ Usize.max := by scalar_tac
    have hbody_spec : validate_tax_rates_loop.body periods i ⦃ cf =>
        match cf with
        | done (core.result.Result.Err .InvalidTaxRate) =>
            (btAt periods i.val).statutory_tax_rate_num.val = 0 ∨
            (btAt periods i.val).statutory_tax_rate_den.val = 0 ∨
            (btAt periods i.val).statutory_tax_rate_den.val < (btAt periods i.val).statutory_tax_rate_num.val
        | done _ => False
        | cont i2 =>
            i2.val = i.val + 1 ∧
            0 < (btAt periods i.val).statutory_tax_rate_num.val ∧
            (btAt periods i.val).statutory_tax_rate_num.val ≤ (btAt periods i.val).statutory_tax_rate_den.val ⦄ := by
      unfold validate_tax_rates_loop.body; simp only [hlt, ↓reduceIte]
      apply bt_bind_wp (bt_period_index periods i hlt_len); intro p hp
      have hpat : btAt periods i.val = p := by unfold btAt; rw [hp]; rfl
      rw [hpat]
      by_cases hn0 : p.statutory_tax_rate_num = 0#u128
      · simp only [hn0, ↓reduceIte, WP.spec_ok]; left; scalar_tac
      · simp only [hn0, ↓reduceIte]
        have hn_pos : 0 < p.statutory_tax_rate_num.val := by by_contra h; apply hn0; scalar_tac
        by_cases hd0 : p.statutory_tax_rate_den = 0#u128
        · simp only [hd0, ↓reduceIte, WP.spec_ok]; right; left; scalar_tac
        · simp only [hd0, ↓reduceIte]
          by_cases hgt : p.statutory_tax_rate_num > p.statutory_tax_rate_den
          · simp only [hgt, ↓reduceIte, WP.spec_ok]; right; right; scalar_tac
          · simp only [hgt, ↓reduceIte]
            have hle : p.statutory_tax_rate_num.val ≤ p.statutory_tax_rate_den.val := by scalar_tac
            apply bt_bind_wp (bt_usize_add1_wp i (by omega)); intro i2 hi2_val
            simp only [WP.spec_ok]
            exact ⟨hi2_val, hn_pos, hle⟩
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq]
    cases cf with
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok _ => exact False.elim hcf
      | Err err =>
        cases err with
        | InvalidTaxRate => exact ⟨i.val, hlt_len, hcf⟩
        | EmptyPeriods => exact False.elim hcf
        | TooManyPeriods => exact False.elim hcf
        | Overflow => exact False.elim hcf
    | cont i2 =>
      rcases hcf with ⟨hi2, hnpos, hle⟩
      dsimp only
      have hrec := ih i2 (by omega) (fun j hj => by
        by_cases hji : j < i.val
        · exact hprev j hji
        · have : j = i.val := by omega
          rw [this]; exact ⟨hnpos, hle⟩)
      unfold validate_tax_rates_loop at hrec
      exact hrec

private theorem period_book_exceeds_tax_spec (p : KernelBookTaxPeriod) :
    period_book_exceeds_tax p ⦃ b => b = true ↔ btPeriodExceeds p ⦄ := by
  unfold period_book_exceeds_tax
  apply bt_bind_wp (non_negative_i128_to_u128_spec p.reported_pretax_income); intro o ho
  cases o with
  | none =>
    simp only [WP.spec_ok]
    unfold btPeriodExceeds
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨hnn, _⟩; omega
  | some rp_u =>
    rcases ho with ⟨hrp_eq, hrp_nn⟩
    apply bt_bind_wp (mul_u128_wide_spec rp_u p.statutory_tax_rate_num); intro lhs hlhs
    apply bt_bind_wp (mul_u128_wide_spec p.current_tax_accrued p.statutory_tax_rate_den); intro rhs hrhs
    apply bt_bind_wp (cmp_u256_spec lhs rhs); intro ro hro
    rcases hro with ⟨hlt, heq, hgt⟩
    have hlhs_i : ((lhs.hi.val * 2 ^ 128 + lhs.lo.val : ℕ) : ℤ) =
        p.reported_pretax_income.val * (p.statutory_tax_rate_num.val : ℤ) := by
      rw [hlhs]; push_cast; rw [hrp_eq]
    have hrhs_i : ((rhs.hi.val * 2 ^ 128 + rhs.lo.val : ℕ) : ℤ) =
        (p.current_tax_accrued.val : ℤ) * (p.statutory_tax_rate_den.val : ℤ) := by
      rw [hrhs]; push_cast; rfl
    cases ro with
    | Less =>
      have h1 : lhs.hi.val * 2 ^ 128 + lhs.lo.val < rhs.hi.val * 2 ^ 128 + rhs.lo.val := hlt.mp rfl
      simp only [WP.spec_ok]; unfold btPeriodExceeds
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨_, hlt_i⟩
        have h1_i : ((lhs.hi.val * 2 ^ 128 + lhs.lo.val : ℕ) : ℤ) <
            ((rhs.hi.val * 2 ^ 128 + rhs.lo.val : ℕ) : ℤ) := by exact_mod_cast h1
        rw [hlhs_i, hrhs_i] at h1_i; omega
    | Equal =>
      have h1 : lhs.hi.val * 2 ^ 128 + lhs.lo.val = rhs.hi.val * 2 ^ 128 + rhs.lo.val := heq.mp rfl
      simp only [WP.spec_ok]; unfold btPeriodExceeds
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨_, hlt_i⟩
        have h1_i : ((lhs.hi.val * 2 ^ 128 + lhs.lo.val : ℕ) : ℤ) =
            ((rhs.hi.val * 2 ^ 128 + rhs.lo.val : ℕ) : ℤ) := by exact_mod_cast h1
        rw [hlhs_i, hrhs_i] at h1_i; omega
    | Greater =>
      have h1 : rhs.hi.val * 2 ^ 128 + rhs.lo.val < lhs.hi.val * 2 ^ 128 + lhs.lo.val := hgt.mp rfl
      simp only [WP.spec_ok]; unfold btPeriodExceeds
      have h1_i : ((rhs.hi.val * 2 ^ 128 + rhs.lo.val : ℕ) : ℤ) <
          ((lhs.hi.val * 2 ^ 128 + lhs.lo.val : ℕ) : ℤ) := by exact_mod_cast h1
      rw [hlhs_i, hrhs_i] at h1_i
      exact ⟨fun _ => ⟨hrp_nn, h1_i⟩, fun _ => trivial⟩

private def BtAccInv (periods : Slice KernelBookTaxPeriod) (k : ℕ)
    (acc : BookTaxAcc) (frac : ExactFracAcc) : Prop :=
  ExactFracInv k frac ∧
  accVal acc.reported_acc = btReportedSum periods k ∧
  acc.total_tax.val = btTaxSum periods k ∧
  acc.total_padding.val = btPaddingSum periods k ∧
  acc.total_surplus_charges.val = btSurplusSum periods k ∧
  (u256Val acc.implied_int_pos : ℚ) + (bigVal frac.num.val : ℚ) / (bigVal frac.den.val : ℚ) =
    btImpliedSumQ periods k ∧
  acc.book_exceeds_tax_count.val = btBookExceedsCount periods k ∧
  acc.padded_count.val = btPaddedCount periods k

private theorem step_book_tax_period_spec (periods : Slice KernelBookTaxPeriod) (k : ℕ)
    (hk_lt : k < periods.length) (hlen_le : periods.length ≤ 32)
    (acc : BookTaxAcc) (frac : ExactFracAcc) (p : KernelBookTaxPeriod)
    (hp_at : btAt periods k = p)
    (hrate : 0 < p.statutory_tax_rate_num.val ∧ p.statutory_tax_rate_num.val ≤ p.statutory_tax_rate_den.val)
    (hinv : BtAccInv periods k acc frac) :
    step_book_tax_period acc frac p ⦃ res =>
      match res.1 with
      | core.result.Result.Err .Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok next_acc => BtAccInv periods (k + 1) next_acc res.2 ⦄ := by
  unfold step_book_tax_period
  rcases hinv with ⟨hf_inv, hrep, htax, hpad, hsur, himp, hbe, hpc⟩
  have ⟨hbe_le, hpc_le⟩ := bt_counts_le periods k
  have husize_32 : 32 ≤ Usize.max := by scalar_tac
  apply bt_bind_wp (acc_add_i128_spec acc.reported_acc p.reported_pretax_income); intro o ho
  cases o with | none => simp only [WP.spec_ok] | some reported_acc =>
  dsimp only at ho
  have hcadd : ∀ (x y : Std.U128), lift (U128.checked_add x y) ⦃ o =>
      match o with | none => True | some s => s.val = x.val + y.val ⦄ := by
    intro x y; step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac
  apply bt_bind_wp (hcadd acc.total_tax p.current_tax_accrued); intro o1 ho1
  cases o1 with | none => simp only [WP.spec_ok] | some total_tax =>
  dsimp only at ho1
  apply bt_bind_wp (hcadd acc.total_padding p.intangible_writeup_padding); intro o2 ho2
  cases o2 with | none => simp only [WP.spec_ok] | some total_padding =>
  dsimp only at ho2
  apply bt_bind_wp (hcadd acc.total_surplus_charges p.direct_surplus_charges); intro o3 ho3
  cases o3 with | none => simp only [WP.spec_ok] | some total_surplus_charges =>
  dsimp only at ho3
  apply bt_bind_wp (gcd_u128_spec p.current_tax_accrued p.statutory_tax_rate_num); intro g1 hg1
  have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hrate.1
  have hg1_dvd_t : g1.val ∣ p.current_tax_accrued.val := by rw [hg1]; exact Nat.gcd_dvd_left _ _
  have hg1_dvd_n : g1.val ∣ p.statutory_tax_rate_num.val := by rw [hg1]; exact Nat.gcd_dvd_right _ _
  apply bt_bind_wp (bt_u128_div_wp p.current_tax_accrued g1 (Nat.ne_of_gt hg1_pos)); intro t1 ht1_val
  apply bt_bind_wp (bt_u128_div_wp p.statutory_tax_rate_num g1 (Nat.ne_of_gt hg1_pos)); intro n1 hn1_val
  have ht1_mul : t1.val * g1.val = p.current_tax_accrued.val := by rw [ht1_val, Nat.div_mul_cancel hg1_dvd_t]
  have hn1_mul : n1.val * g1.val = p.statutory_tax_rate_num.val := by rw [hn1_val, Nat.div_mul_cancel hg1_dvd_n]
  have hn1_pos : 0 < n1.val := by
    apply Nat.pos_of_ne_zero; intro h; rw [h, zero_mul] at hn1_mul
    exact Nat.ne_of_gt hrate.1 hn1_mul.symm
  apply bt_bind_wp (gcd_u128_spec p.statutory_tax_rate_den n1); intro g2 hg2
  have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hn1_pos
  have hg2_dvd_d : g2.val ∣ p.statutory_tax_rate_den.val := by rw [hg2]; exact Nat.gcd_dvd_left _ _
  have hg2_dvd_n1 : g2.val ∣ n1.val := by rw [hg2]; exact Nat.gcd_dvd_right _ _
  apply bt_bind_wp (bt_u128_div_wp p.statutory_tax_rate_den g2 (Nat.ne_of_gt hg2_pos)); intro d1 hd1_val
  apply bt_bind_wp (bt_u128_div_wp n1 g2 (Nat.ne_of_gt hg2_pos)); intro n2 hn2_val
  have hd1_mul : d1.val * g2.val = p.statutory_tax_rate_den.val := by rw [hd1_val, Nat.div_mul_cancel hg2_dvd_d]
  have hn2_mul : n2.val * g2.val = n1.val := by rw [hn2_val, Nat.div_mul_cancel hg2_dvd_n1]
  have hn2_pos : 0 < n2.val := by
    apply Nat.pos_of_ne_zero; intro h; rw [h, zero_mul] at hn2_mul
    exact Nat.ne_of_gt hn1_pos hn2_mul.symm
  apply bt_bind_wp (mul_u128_wide_spec t1 d1); intro prod_wide hprod_w
  apply bt_bind_wp (div_rem_u256_by_u128_spec prod_wide n2); intro o4 ho4
  cases o4 with
  | none => exact absurd ho4 (Nat.ne_of_gt hn2_pos)
  | some p1 =>
    rcases p1 with ⟨q_wide, rem⟩
    rcases ho4 with ⟨_, _, hq_id⟩
    dsimp only
    apply bt_bind_wp (add_u256_spec acc.implied_int_pos q_wide); intro o5 ho5
    cases o5 with | none => simp only [WP.spec_ok] | some implied_int_pos =>
    dsimp only at ho5 ⊢
    apply bt_bind_wp (add_proper_frac_exact_spec k (by omega) frac rem n2 hf_inv hn2_pos)
    rintro ⟨r, frac1⟩ hfrac1
    dsimp only at hfrac1 ⊢
    cases r with
    | Err err =>
      cases err with
      | EmptyPeriods => exact False.elim hfrac1
      | TooManyPeriods => exact False.elim hfrac1
      | InvalidTaxRate => exact False.elim hfrac1
      | Overflow =>
        apply bt_bind_wp (bt_try_err_wp BookTaxKernelError.Overflow); intro cf hcf; rw [hcf]
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    | Ok u =>
      cases u
      rcases hfrac1 with ⟨hf1_inv, hf1_q⟩
      apply bt_bind_wp (bt_try_ok_wp ()); intro cf hcf; rw [hcf]
      apply bt_bind_wp (period_book_exceeds_tax_spec p); intro b hb
      have hbe_step : (if b = true then acc.book_exceeds_tax_count + 1#usize else ok acc.book_exceeds_tax_count) ⦃ c =>
          c.val = btBookExceedsCount periods (k + 1) ⦄ := by
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          apply bt_mono_wp (bt_usize_add1_wp acc.book_exceeds_tax_count (by omega)); intro c hc_val
          unfold btBookExceedsCount; rw [hp_at]
          have hex : btPeriodExceeds p := hb.mp hbt
          simp only [hex, ↓reduceIte]; omega
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          unfold btBookExceedsCount; rw [hp_at]
          have hnex : ¬btPeriodExceeds p := fun h => hbt (hb.mpr h)
          simp only [hnex, ↓reduceIte]; omega
      apply bt_bind_wp hbe_step; intro be_cnt hbe_cnt
      have hterm_q : (u256Val q_wide : ℚ) + (rem.val : ℚ) / (n2.val : ℚ) = btPeriodImpliedQ p := by
        unfold btPeriodImpliedQ
        have hn2_ne : (n2.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn2_pos)
        have hn_ne : (p.statutory_tax_rate_num.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrate.1)
        have hq_nat : u256Val q_wide * n2.val + rem.val = t1.val * d1.val := by
          rw [hq_id]; exact hprod_w
        have hq_q : (u256Val q_wide : ℚ) * (n2.val : ℚ) + (rem.val : ℚ) = (t1.val : ℚ) * (d1.val : ℚ) := by
          exact_mod_cast hq_nat
        have hcross_nat : t1.val * d1.val * p.statutory_tax_rate_num.val =
            p.current_tax_accrued.val * p.statutory_tax_rate_den.val * n2.val := by
          rw [← ht1_mul, ← hd1_mul, ← hn1_mul, ← hn2_mul]; ring
        have hcross_q : (t1.val : ℚ) * (d1.val : ℚ) * (p.statutory_tax_rate_num.val : ℚ) =
            (p.current_tax_accrued.val : ℚ) * (p.statutory_tax_rate_den.val : ℚ) * (n2.val : ℚ) := by
          exact_mod_cast hcross_nat
        field_simp [hn2_ne, hn_ne]
        calc
          ((u256Val q_wide : ℚ) * (n2.val : ℚ) + (rem.val : ℚ)) * (p.statutory_tax_rate_num.val : ℚ)
            = ((t1.val : ℚ) * (d1.val : ℚ)) * (p.statutory_tax_rate_num.val : ℚ) := by rw [hq_q]
          _ = (p.current_tax_accrued.val : ℚ) * (p.statutory_tax_rate_den.val : ℚ) * (n2.val : ℚ) := hcross_q
          _ = (n2.val : ℚ) * (p.current_tax_accrued.val : ℚ) * (p.statutory_tax_rate_den.val : ℚ) := by ring
      have himp_next : (u256Val implied_int_pos : ℚ) + (bigVal frac1.num.val : ℚ) / (bigVal frac1.den.val : ℚ) =
          btImpliedSumQ periods (k + 1) := by
        unfold btImpliedSumQ; rw [hp_at, ← himp, ← hterm_q, hf1_q]
        have hi_q : (u256Val implied_int_pos : ℚ) = (u256Val acc.implied_int_pos : ℚ) + (u256Val q_wide : ℚ) := by
          exact_mod_cast ho5
        linarith
      have hrep_next : accVal reported_acc = btReportedSum periods (k + 1) := by
        unfold btReportedSum; rw [hp_at, ho, hrep]
      have htax_next : total_tax.val = btTaxSum periods (k + 1) := by
        unfold btTaxSum; rw [hp_at, ho1, htax]
      have hpad_next : total_padding.val = btPaddingSum periods (k + 1) := by
        unfold btPaddingSum; rw [hp_at, ho2, hpad]
      have hsur_next : total_surplus_charges.val = btSurplusSum periods (k + 1) := by
        unfold btSurplusSum; rw [hp_at, ho3, hsur]
      by_cases hp1 : p.intangible_writeup_padding > 0#u128
      · simp only [hp1, ↓reduceIte]
        have hp1v : 0 < p.intangible_writeup_padding.val := by scalar_tac
        apply bt_bind_wp (bt_usize_add1_wp acc.padded_count (by omega)); intro pc1 hpc1_val
        simp only [WP.spec_ok]
        unfold BtAccInv; dsimp only
        have hpc_next : pc1.val = btPaddedCount periods (k + 1) := by
          unfold btPaddedCount; dsimp only; rw [hp_at]
          have hor : 0 < p.intangible_writeup_padding.val ∨ 0 < p.direct_surplus_charges.val := Or.inl hp1v
          simp only [hor, ↓reduceIte]; omega
        exact ⟨hf1_inv, hrep_next, htax_next, hpad_next, hsur_next, himp_next, hbe_cnt, hpc_next⟩
      · simp only [hp1, ↓reduceIte]
        have hp1v : p.intangible_writeup_padding.val = 0 := by scalar_tac
        by_cases hp2 : p.direct_surplus_charges > 0#u128
        · simp only [hp2, ↓reduceIte]
          have hp2v : 0 < p.direct_surplus_charges.val := by scalar_tac
          apply bt_bind_wp (bt_usize_add1_wp acc.padded_count (by omega)); intro pc1 hpc1_val
          simp only [WP.spec_ok]
          unfold BtAccInv; dsimp only
          have hpc_next : pc1.val = btPaddedCount periods (k + 1) := by
            unfold btPaddedCount; dsimp only; rw [hp_at]
            have hor : 0 < p.intangible_writeup_padding.val ∨ 0 < p.direct_surplus_charges.val := Or.inr hp2v
            simp only [hor, ↓reduceIte]; omega
          exact ⟨hf1_inv, hrep_next, htax_next, hpad_next, hsur_next, himp_next, hbe_cnt, hpc_next⟩
        · simp only [hp2, ↓reduceIte, WP.spec_ok]
          have hp2v : p.direct_surplus_charges.val = 0 := by scalar_tac
          unfold BtAccInv; dsimp only
          have hpc_next : acc.padded_count.val = btPaddedCount periods (k + 1) := by
            unfold btPaddedCount; dsimp only; rw [hp_at]
            have hnor : ¬(0 < p.intangible_writeup_padding.val ∨ 0 < p.direct_surplus_charges.val) := by omega
            simp only [hnor, ↓reduceIte]; omega
          exact ⟨hf1_inv, hrep_next, htax_next, hpad_next, hsur_next, himp_next, hbe_cnt, hpc_next⟩

private theorem accumulate_book_tax_periods_loop_aux (periods : Slice KernelBookTaxPeriod)
    (hlen_le : periods.length ≤ 32)
    (hrates : ∀ j < periods.length, 0 < (btAt periods j).statutory_tax_rate_num.val ∧
      (btAt periods j).statutory_tax_rate_num.val ≤ (btAt periods j).statutory_tax_rate_den.val) :
    ∀ (rem : ℕ) (acc : BookTaxAcc) (frac : ExactFracAcc) (i : Std.Usize),
      i.val + rem = periods.length →
      BtAccInv periods i.val acc frac →
      accumulate_book_tax_periods_loop periods acc frac i ⦃ res =>
        match res with
        | core.result.Result.Err .Overflow => True
        | core.result.Result.Err _ => False
        | core.result.Result.Ok (final_acc, frac_num, frac_den) =>
            0 < frac_den.val ∧
            accVal final_acc.reported_acc = btReportedSum periods periods.length ∧
            final_acc.total_tax.val = btTaxSum periods periods.length ∧
            final_acc.total_padding.val = btPaddingSum periods periods.length ∧
            final_acc.total_surplus_charges.val = btSurplusSum periods periods.length ∧
            (u256Val final_acc.implied_int_pos : ℚ) + (frac_num.val : ℚ) / (frac_den.val : ℚ) =
              btImpliedSumQ periods periods.length ∧
            final_acc.book_exceeds_tax_count.val = btBookExceedsCount periods periods.length ∧
            final_acc.padded_count.val = btPaddedCount periods periods.length ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro acc frac i hsum hinv
    unfold accumulate_book_tax_periods_loop; rw [loop]; dsimp only
    have hnot : ¬(i < Slice.len periods) := by
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    have hieq : i.val = periods.length := by omega
    rw [hieq] at hinv
    rcases hinv with ⟨hf_inv, hrep, htax, hpad, hsur, himp, hbe, hpc⟩
    have hbody_spec : accumulate_book_tax_periods_loop.body periods acc frac i ⦃ cf =>
        match cf with
        | cont _ => False
        | done (core.result.Result.Err .Overflow) => True
        | done (core.result.Result.Err _) => False
        | done (core.result.Result.Ok (final_acc, frac_num, frac_den)) =>
            0 < frac_den.val ∧
            accVal final_acc.reported_acc = btReportedSum periods periods.length ∧
            final_acc.total_tax.val = btTaxSum periods periods.length ∧
            final_acc.total_padding.val = btPaddingSum periods periods.length ∧
            final_acc.total_surplus_charges.val = btSurplusSum periods periods.length ∧
            (u256Val final_acc.implied_int_pos : ℚ) + (frac_num.val : ℚ) / (frac_den.val : ℚ) =
              btImpliedSumQ periods periods.length ∧
            final_acc.book_exceeds_tax_count.val = btBookExceedsCount periods periods.length ∧
            final_acc.padded_count.val = btPaddedCount periods periods.length ⦄ := by
      unfold accumulate_book_tax_periods_loop.body; simp only [hnot, ↓reduceIte]
      apply bt_bind_wp (finalize_exact_frac_spec periods.length hlen_le frac acc.implied_int_pos hf_inv)
      intro r hr
      cases r with
      | Err err =>
        cases err with
        | EmptyPeriods => exact False.elim hr
        | TooManyPeriods => exact False.elim hr
        | InvalidTaxRate => exact False.elim hr
        | Overflow =>
          apply bt_bind_wp (bt_try_err_wp BookTaxKernelError.Overflow); intro cf hcf; rw [hcf]
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      | Ok val =>
        rcases val with ⟨final_int, frac_num, frac_den⟩
        rcases hr with ⟨hfd_pos, hfin_q⟩
        apply bt_bind_wp (bt_try_ok_wp (final_int, frac_num, frac_den)); intro cf hcf; rw [hcf]
        change ok (done (core.result.Result.Ok ({ acc with implied_int_pos := final_int }, frac_num, frac_den))) ⦃ _ ⦄
        rw [WP.spec_ok]
        exact ⟨hfd_pos, hrep, htax, hpad, hsur, by rw [hfin_q, himp], hbe, hpc⟩
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq]
    cases cf with
    | cont _ => exact False.elim hcf
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok p => exact hcf
      | Err err => cases err <;> exact hcf
  | succ rem ih =>
    intro acc frac i hsum hinv
    unfold accumulate_book_tax_periods_loop; rw [loop]; dsimp only
    have hlt_len : i.val < periods.length := by omega
    have hlt : i < Slice.len periods := by
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    have husize_32 : 32 ≤ Usize.max := by scalar_tac
    have hbody_spec : accumulate_book_tax_periods_loop.body periods acc frac i ⦃ cf =>
        match cf with
        | done (core.result.Result.Err .Overflow) => True
        | done _ => False
        | cont (next_acc, frac1, i2) => i2.val = i.val + 1 ∧ BtAccInv periods i2.val next_acc frac1 ⦄ := by
      unfold accumulate_book_tax_periods_loop.body; simp only [hlt, ↓reduceIte]
      apply bt_bind_wp (bt_period_index periods i hlt_len); intro kbtp hkbtp
      have hpat : btAt periods i.val = kbtp := by unfold btAt; rw [hkbtp]; rfl
      have hrate := hrates i.val hlt_len
      rw [hpat] at hrate
      apply bt_bind_wp (step_book_tax_period_spec periods i.val hlt_len hlen_le acc frac kbtp hpat hrate hinv)
      rintro ⟨r, frac1⟩ hr
      dsimp only at hr
      cases r with
      | Err err =>
        cases err with
        | EmptyPeriods => exact False.elim hr
        | TooManyPeriods => exact False.elim hr
        | InvalidTaxRate => exact False.elim hr
        | Overflow =>
          apply bt_bind_wp (bt_try_err_wp BookTaxKernelError.Overflow); intro cf hcf; rw [hcf]
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      | Ok val =>
        apply bt_bind_wp (bt_try_ok_wp val); intro cf hcf; rw [hcf]
        apply bt_bind_wp (bt_usize_add1_wp i (by omega)); intro i2 hi2_val
        simp only [WP.spec_ok]
        exact ⟨hi2_val, by rw [hi2_val]; exact hr⟩
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq]
    cases cf with
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok _ => exact False.elim hcf
      | Err err =>
        cases err with
        | Overflow => trivial
        | EmptyPeriods => exact False.elim hcf
        | TooManyPeriods => exact False.elim hcf
        | InvalidTaxRate => exact False.elim hcf
    | cont st =>
      rcases st with ⟨next_acc, frac1, i2⟩
      rcases hcf with ⟨hi2, hinv1⟩
      dsimp only
      have hrec := ih next_acc frac1 i2 (by omega) hinv1
      unfold accumulate_book_tax_periods_loop at hrec
      exact hrec

private theorem signed_acc_mag_spec (acc : SignedAcc256) :
    signed_acc_mag acc ⦃ opt =>
      match opt with
      | none => True
      | some (mag, is_neg) => signedMagQ mag.val is_neg = (accVal acc : ℚ) ⦄ := by
  unfold signed_acc_mag
  apply bt_bind_wp (cmp_u256_spec acc.pos acc.neg); intro ro hro
  rcases hro with ⟨hlt, heq, hgt⟩
  cases ro with
  | Less =>
    have hlt_v : u256Val acc.pos < u256Val acc.neg := hlt.mp rfl
    apply bt_bind_wp (sub_u256_to_u128_spec acc.neg acc.pos); intro o ho
    cases o with | none => simp only [WP.spec_ok] | some mag =>
    dsimp only at ho; simp only [WP.spec_ok]
    unfold signedMagQ accVal; simp only [↓reduceIte]
    have hm_q : (mag.val : ℚ) + (u256Val acc.pos : ℚ) = (u256Val acc.neg : ℚ) := by exact_mod_cast ho
    push_cast; linarith
  | Equal =>
    have heq_v : u256Val acc.pos = u256Val acc.neg := heq.mp rfl
    simp only [WP.spec_ok]
    unfold signedMagQ accVal; simp only [Bool.false_eq_true, ↓reduceIte, heq_v, sub_self, Int.cast_zero]
    have h0 : (0#u128 : Std.U128).val = 0 := by decide
    rw [h0]; simp
  | Greater =>
    have hgt_v : u256Val acc.neg < u256Val acc.pos := hgt.mp rfl
    apply bt_bind_wp (sub_u256_to_u128_spec acc.pos acc.neg); intro o ho
    cases o with | none => simp only [WP.spec_ok] | some mag =>
    dsimp only at ho; simp only [WP.spec_ok]
    unfold signedMagQ accVal; simp only [Bool.false_eq_true, ↓reduceIte]
    have hm_q : (mag.val : ℚ) + (u256Val acc.neg : ℚ) = (u256Val acc.pos : ℚ) := by exact_mod_cast ho
    push_cast; linarith

private theorem optional_tax_rate_spec (total_tax : Std.U128) (pretax : Std.I128) :
    optional_tax_rate total_tax pretax ⦃ res =>
      match res with
      | core.result.Result.Err .Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok opt =>
          match opt with
          | none => pretax.val ≤ 0
          | some r =>
              0 < pretax.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
              ratU128Q r = (total_tax.val : ℚ) / (pretax.val : ℚ) ⦄ := by
  unfold optional_tax_rate
  by_cases hle : pretax ≤ 0#i128
  · simp only [hle, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [hle, ↓reduceIte]
    have hpos : 0 < pretax.val := by scalar_tac
    apply bt_bind_wp (non_negative_i128_to_u128_spec pretax); intro o ho
    cases o with | none => simp only [WP.spec_ok] | some pretax_u =>
    rcases ho with ⟨hpu_val, _⟩
    apply bt_bind_wp (reduce_rational_u128_spec total_tax pretax_u); intro r hr
    cases r with
    | Err _ => simp only [WP.spec_ok]
    | Ok rate =>
      rcases hr with ⟨_, hrd_pos, hcross, hcop⟩
      simp only [WP.spec_ok]
      refine ⟨hpos, hrd_pos, hcop, ?_⟩
      unfold ratU128Q
      have h1 : (rate.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
      have h2 : (pretax.val : ℚ) ≠ 0 := by exact_mod_cast (Int.ne_of_gt hpos)
      rw [div_eq_div_iff h1 h2]
      have hpu_q : (pretax_u.val : ℚ) = (pretax.val : ℚ) := by exact_mod_cast hpu_val
      rw [← hpu_q]; exact_mod_cast hcross

/-- Postcondition satisfied by every `Ok audit` returned by `evaluate_book_tax_divergence`. -/
def BookTaxOk (periods : Slice KernelBookTaxPeriod) (a : KernelBookTaxAudit) : Prop :=
  0 < periods.length ∧
  periods.length ≤ 32 ∧
  (∀ j < periods.length, 0 < (btAt periods j).statutory_tax_rate_num.val ∧
    (btAt periods j).statutory_tax_rate_num.val ≤ (btAt periods j).statutory_tax_rate_den.val) ∧
  a.period_count.val = periods.length ∧
  a.total_reported_pretax_income.val = btReportedSum periods periods.length ∧
  a.total_current_tax_accrued.val = btTaxSum periods periods.length ∧
  a.total_intangible_padding.val = btPaddingSum periods periods.length ∧
  a.total_direct_surplus_charges.val = btSurplusSum periods periods.length ∧
  0 < a.total_implied_taxable_income.den.val ∧
  Nat.Coprime a.total_implied_taxable_income.num.val a.total_implied_taxable_income.den.val ∧
  ratU128Q a.total_implied_taxable_income = btImpliedSumQ periods periods.length ∧
  0 < a.book_minus_tax_divergence.den.val ∧
  Nat.Coprime a.book_minus_tax_divergence.num.val.natAbs a.book_minus_tax_divergence.den.val ∧
  ratVal a.book_minus_tax_divergence =
    (a.total_reported_pretax_income.val : ℚ) - btImpliedSumQ periods periods.length ∧
  0 < a.unexplained_book_tax_gap.den.val ∧
  Nat.Coprime a.unexplained_book_tax_gap.num.val.natAbs a.unexplained_book_tax_gap.den.val ∧
  ratVal a.unexplained_book_tax_gap =
    (a.total_reported_pretax_income.val : ℚ) - btImpliedSumQ periods periods.length -
      (a.total_intangible_padding.val : ℚ) ∧
  a.adjusted_pretax_income.val =
    a.total_reported_pretax_income.val - (a.total_intangible_padding.val : ℤ) -
      (a.total_direct_surplus_charges.val : ℤ) ∧
  (match a.effective_tax_rate with
   | none => a.total_reported_pretax_income.val ≤ 0
   | some r =>
       0 < a.total_reported_pretax_income.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
       ratU128Q r = (a.total_current_tax_accrued.val : ℚ) / (a.total_reported_pretax_income.val : ℚ)) ∧
  (match a.adjusted_effective_tax_rate with
   | none => a.adjusted_pretax_income.val ≤ 0
   | some r =>
       0 < a.adjusted_pretax_income.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
       ratU128Q r = (a.total_current_tax_accrued.val : ℚ) / (a.adjusted_pretax_income.val : ℚ)) ∧
  a.book_exceeds_tax_period_count.val = btBookExceedsCount periods periods.length ∧
  a.padded_period_count.val = btPaddedCount periods periods.length ∧
  (a.has_padding_or_surplus_artifice = true ↔
    0 < a.total_intangible_padding.val ∨ 0 < a.total_direct_surplus_charges.val)

private theorem finalize_book_tax_audit_spec
    (periods : Slice KernelBookTaxPeriod) (period_count : Std.Usize)
    (acc : BookTaxAcc) (frac_num frac_den : Std.U128)
    (hpos : 0 < periods.length) (hlen_le : periods.length ≤ 32)
    (hrates : ∀ j < periods.length, 0 < (btAt periods j).statutory_tax_rate_num.val ∧
      (btAt periods j).statutory_tax_rate_num.val ≤ (btAt periods j).statutory_tax_rate_den.val)
    (hpc : period_count.val = periods.length)
    (hfd_pos : 0 < frac_den.val)
    (hrep : accVal acc.reported_acc = btReportedSum periods periods.length)
    (htax : acc.total_tax.val = btTaxSum periods periods.length)
    (hpad : acc.total_padding.val = btPaddingSum periods periods.length)
    (hsur : acc.total_surplus_charges.val = btSurplusSum periods periods.length)
    (himp : (u256Val acc.implied_int_pos : ℚ) + (frac_num.val : ℚ) / (frac_den.val : ℚ) =
      btImpliedSumQ periods periods.length)
    (hbe : acc.book_exceeds_tax_count.val = btBookExceedsCount periods periods.length)
    (hpadded : acc.padded_count.val = btPaddedCount periods periods.length) :
    finalize_book_tax_audit period_count acc frac_num frac_den ⦃ res =>
      match res with
      | core.result.Result.Err .Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok audit => BookTaxOk periods audit ⦄ := by
  unfold finalize_book_tax_audit
  apply bt_bind_wp (acc_to_i128_spec acc.reported_acc); intro o ho
  cases o with | none => simp only [WP.spec_ok] | some tot_rep =>
  dsimp only at ho
  have hrep_eq : tot_rep.val = btReportedSum periods periods.length := by rw [ho, hrep]
  apply bt_bind_wp (sub_u256_to_u128_spec acc.implied_int_pos { hi := 0#u128, lo := 0#u128 }); intro o1 ho1
  cases o1 with | none => simp only [WP.spec_ok] | some imp_int =>
  dsimp only at ho1
  have himp_int_eq : imp_int.val = u256Val acc.implied_int_pos := by
    have h0 : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; decide
    rw [h0, add_zero] at ho1; exact ho1
  have hcmul : lift (U128.checked_mul imp_int frac_den) ⦃ o =>
      match o with | none => True | some s => s.val = imp_int.val * frac_den.val ⦄ := by
    step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac
  apply bt_bind_wp hcmul; intro o2 ho2
  cases o2 with | none => simp only [WP.spec_ok] | some imp_sc =>
  dsimp only at ho2
  have hcadd : lift (U128.checked_add imp_sc frac_num) ⦃ o =>
      match o with | none => True | some s => s.val = imp_sc.val + frac_num.val ⦄ := by
    step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac
  apply bt_bind_wp hcadd; intro o3 ho3
  cases o3 with | none => simp only [WP.spec_ok] | some imp_tot_num =>
  dsimp only at ho3
  apply bt_bind_wp (reduce_rational_u128_spec imp_tot_num frac_den); intro r hr
  cases r with
  | Err _ => simp only [WP.spec_ok]
  | Ok tot_imp =>
    rcases hr with ⟨_, himp_d, himp_cross, himp_cop⟩
    have hfd_ne : (frac_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hfd_pos)
    have himp_rat : ratU128Q tot_imp = btImpliedSumQ periods periods.length := by
      unfold ratU128Q
      have h1 : (tot_imp.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt himp_d)
      rw [← himp, ← himp_int_eq]
      have hcr_q : (tot_imp.num.val : ℚ) * (frac_den.val : ℚ) =
          ((imp_int.val : ℚ) * (frac_den.val : ℚ) + (frac_num.val : ℚ)) * (tot_imp.den.val : ℚ) := by
        have hnat : tot_imp.num.val * frac_den.val = (imp_int.val * frac_den.val + frac_num.val) * tot_imp.den.val := by
          rw [← ho2, ← ho3]; exact himp_cross
        exact_mod_cast hnat
      field_simp [h1, hfd_ne]
      linarith
    apply bt_bind_wp (add_u256_spec acc.reported_acc.neg acc.implied_int_pos); intro o4 ho4
    cases o4 with | none => simp only [WP.spec_ok] | some div_neg =>
    dsimp only at ho4
    apply bt_bind_wp (signed_acc_mag_spec { acc.reported_acc with neg := div_neg }); intro o5 ho5
    cases o5 with | none => simp only [WP.spec_ok] | some p_div =>
    rcases p_div with ⟨div_mag, div_is_neg⟩
    dsimp only at ho5
    change (do
      let o6 ← combine_wide_int_and_ratio div_mag div_is_neg frac_num (frac_num != 0#u128) frac_den
      match o6 with
      | none => ok (core.result.Result.Err BookTaxKernelError.Overflow)
      | some book_minus_tax_divergence => _) ⦃ _ ⦄
    apply bt_bind_wp (combine_wide_int_and_ratio_spec div_mag div_is_neg frac_num (frac_num != 0#u128) frac_den)
    intro o6 ho6; cases o6 with | none => simp only [WP.spec_ok] | some bm_div =>
    rcases ho6 with ⟨_, hdiv_d, hdiv_cop, hdiv_q⟩
    have hneg_frac : signedMagQ frac_num.val (frac_num != 0#u128) = -(frac_num.val : ℚ) := by
      unfold signedMagQ
      by_cases h0 : frac_num = 0#u128
      · have h0v : frac_num.val = 0 := by rw [h0]; decide
        have hb : (frac_num != 0#u128) = false := by simp [h0]
        rw [hb]; simp [h0v]
      · have hb : (frac_num != 0#u128) = true := by simp [bne_iff_ne, h0]
        rw [hb]; simp
    have hdiv_rat : ratVal bm_div = (tot_rep.val : ℚ) - btImpliedSumQ periods periods.length := by
      rw [hdiv_q, ho5, hneg_frac, ← himp]
      unfold accVal; dsimp only
      have hdn_i : (u256Val div_neg : ℤ) = (u256Val acc.reported_acc.neg : ℤ) + (u256Val acc.implied_int_pos : ℤ) := by
        exact_mod_cast ho4
      have htot_i : tot_rep.val = (u256Val acc.reported_acc.pos : ℤ) - (u256Val acc.reported_acc.neg : ℤ) := ho
      rw [hdn_i, htot_i]; push_cast; ring
    apply bt_bind_wp (add_u256_u128_spec div_neg acc.total_padding); intro o7 ho7
    cases o7 with | none => simp only [WP.spec_ok] | some unexp_neg =>
    dsimp only at ho7
    apply bt_bind_wp (signed_acc_mag_spec { acc.reported_acc with neg := unexp_neg }); intro o8 ho8
    cases o8 with | none => simp only [WP.spec_ok] | some p_un =>
    rcases p_un with ⟨unexp_mag, unexp_is_neg⟩
    dsimp only at ho8
    change (do
      let o9 ← combine_wide_int_and_ratio unexp_mag unexp_is_neg frac_num (frac_num != 0#u128) frac_den
      match o9 with
      | none => ok (core.result.Result.Err BookTaxKernelError.Overflow)
      | some unexplained_book_tax_gap => _) ⦃ _ ⦄
    apply bt_bind_wp (combine_wide_int_and_ratio_spec unexp_mag unexp_is_neg frac_num (frac_num != 0#u128) frac_den)
    intro o9 ho9; cases o9 with | none => simp only [WP.spec_ok] | some unexp =>
    rcases ho9 with ⟨_, hun_d, hun_cop, hun_q⟩
    have hun_rat : ratVal unexp =
        (tot_rep.val : ℚ) - btImpliedSumQ periods periods.length - (acc.total_padding.val : ℚ) := by
      rw [hun_q, ho8, hneg_frac, ← himp]
      unfold accVal; dsimp only
      have hun_i : (u256Val unexp_neg : ℤ) =
          (u256Val acc.reported_acc.neg : ℤ) + (u256Val acc.implied_int_pos : ℤ) + (acc.total_padding.val : ℤ) := by
        have : u256Val unexp_neg = u256Val acc.reported_acc.neg + u256Val acc.implied_int_pos + acc.total_padding.val := by
          rw [ho7, ho4]
        exact_mod_cast this
      have htot_i : tot_rep.val = (u256Val acc.reported_acc.pos : ℤ) - (u256Val acc.reported_acc.neg : ℤ) := ho
      rw [hun_i, htot_i]; push_cast; ring
    apply bt_bind_wp (add_u256_u128_spec acc.reported_acc.neg acc.total_padding); intro o10 ho10
    cases o10 with | none => simp only [WP.spec_ok] | some adj_neg1 =>
    dsimp only at ho10
    apply bt_bind_wp (add_u256_u128_spec adj_neg1 acc.total_surplus_charges); intro o11 ho11
    cases o11 with | none => simp only [WP.spec_ok] | some adj_neg2 =>
    dsimp only at ho11
    apply bt_bind_wp (acc_to_i128_spec { acc.reported_acc with neg := adj_neg2 }); intro o12 ho12
    cases o12 with | none => simp only [WP.spec_ok] | some adj_pretax =>
    dsimp only at ho12
    have hadj_eq : adj_pretax.val =
        tot_rep.val - (acc.total_padding.val : ℤ) - (acc.total_surplus_charges.val : ℤ) := by
      unfold accVal at ho ho12; dsimp only at ho12
      have han_i : (u256Val adj_neg2 : ℤ) =
          (u256Val acc.reported_acc.neg : ℤ) + (acc.total_padding.val : ℤ) + (acc.total_surplus_charges.val : ℤ) := by
        have : u256Val adj_neg2 = u256Val acc.reported_acc.neg + acc.total_padding.val + acc.total_surplus_charges.val := by
          rw [ho11, ho10]
        exact_mod_cast this
      linarith
    apply bt_bind_wp (optional_tax_rate_spec acc.total_tax tot_rep); intro r1 hr1
    cases r1 with
    | Err err =>
      cases err with
      | EmptyPeriods => exact False.elim hr1
      | TooManyPeriods => exact False.elim hr1
      | InvalidTaxRate => exact False.elim hr1
      | Overflow =>
        apply bt_bind_wp (bt_try_err_wp BookTaxKernelError.Overflow); intro cf hcf; rw [hcf]
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    | Ok eff_opt =>
      apply bt_bind_wp (bt_try_ok_wp eff_opt); intro cf hcf; rw [hcf]
      apply bt_bind_wp (optional_tax_rate_spec acc.total_tax adj_pretax); intro r2 hr2
      cases r2 with
      | Err err =>
        cases err with
        | EmptyPeriods => exact False.elim hr2
        | TooManyPeriods => exact False.elim hr2
        | InvalidTaxRate => exact False.elim hr2
        | Overflow =>
          apply bt_bind_wp (bt_try_err_wp BookTaxKernelError.Overflow); intro cf hcf; rw [hcf]
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      | Ok adj_eff_opt =>
        apply bt_bind_wp (bt_try_ok_wp adj_eff_opt); intro cf hcf; rw [hcf]
        by_cases hp_gt : acc.total_padding > 0#u128
        · simp only [hp_gt, ↓reduceIte, WP.spec_ok]
          have hp_pos : 0 < acc.total_padding.val := by scalar_tac
          unfold BookTaxOk; dsimp only
          exact ⟨hpos, hlen_le, hrates, hpc, hrep_eq, htax, hpad, hsur,
            himp_d, himp_cop, himp_rat, hdiv_d, hdiv_cop, hdiv_rat,
            hun_d, hun_cop, hun_rat, hadj_eq, hr1, hr2, hbe, hpadded,
            ⟨fun _ => Or.inl hp_pos, fun _ => rfl⟩⟩
        · simp only [hp_gt, ↓reduceIte, WP.spec_ok]
          have hp0 : acc.total_padding.val = 0 := by scalar_tac
          unfold BookTaxOk; dsimp only
          refine ⟨hpos, hlen_le, hrates, hpc, hrep_eq, htax, hpad, hsur,
            himp_d, himp_cop, himp_rat, hdiv_d, hdiv_cop, hdiv_rat,
            hun_d, hun_cop, hun_rat, hadj_eq, hr1, hr2, hbe, hpadded, ?_⟩
          rw [decide_eq_true_iff]
          constructor
          · intro hs; right; scalar_tac
          · rintro (hp | hs)
            · omega
            · scalar_tac

/-- Theorem 1: Full functional specification of `evaluate_book_tax_divergence`. -/
@[step]
theorem evaluate_book_tax_divergence_spec (periods : Slice KernelBookTaxPeriod) :
    evaluate_book_tax_divergence periods ⦃ res =>
      match res with
      | core.result.Result.Err .EmptyPeriods => periods.length = 0
      | core.result.Result.Err .TooManyPeriods => 32 < periods.length
      | core.result.Result.Err .InvalidTaxRate =>
          0 < periods.length ∧ periods.length ≤ 32 ∧
          ∃ j < periods.length,
            (btAt periods j).statutory_tax_rate_num.val = 0 ∨
            (btAt periods j).statutory_tax_rate_den.val = 0 ∨
            (btAt periods j).statutory_tax_rate_den.val < (btAt periods j).statutory_tax_rate_num.val
      | core.result.Result.Err .Overflow =>
          0 < periods.length ∧ periods.length ≤ 32 ∧
          ∀ j < periods.length,
            0 < (btAt periods j).statutory_tax_rate_num.val ∧
            (btAt periods j).statutory_tax_rate_num.val ≤ (btAt periods j).statutory_tax_rate_den.val
      | core.result.Result.Ok audit => BookTaxOk periods audit ⦄ := by
  unfold evaluate_book_tax_divergence
  apply bt_bind_wp (core.slice.Slice.is_empty_spec periods); intro b hb_val
  by_cases hbe : b = true
  · simp only [hbe, ↓reduceIte, WP.spec_ok]; exact hb_val.mp hbe
  · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < periods.length := by
      by_contra h0; exact hbe (hb_val.mpr (by omega))
    have hmax_val : (MAX_BOOK_TAX_PERIODS : Std.Usize).val = 32 := by
      unfold MAX_BOOK_TAX_PERIODS; decide
    by_cases hgt : Slice.len periods > MAX_BOOK_TAX_PERIODS
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    · simp only [hgt, ↓reduceIte]
      have hlen_le : periods.length ≤ 32 := by
        have : (Slice.len periods).val = periods.length := by scalar_tac
        scalar_tac
      have h0z : (0#usize : Std.Usize).val = 0 := by decide
      have hval_rates := validate_tax_rates_loop_aux periods hlen_le periods.length 0#usize
        (by omega) (fun j hj => by omega)
      apply bt_bind_wp hval_rates; intro r hr
      cases r with
      | Err err =>
        cases err with
        | EmptyPeriods => exact False.elim hr
        | TooManyPeriods => exact False.elim hr
        | Overflow => exact False.elim hr
        | InvalidTaxRate =>
          apply bt_bind_wp (bt_try_err_wp BookTaxKernelError.InvalidTaxRate); intro cf hcf; rw [hcf]
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
          exact ⟨hpos, hlen_le, hr⟩
      | Ok u =>
        cases u
        apply bt_bind_wp (bt_try_ok_wp ()); intro cf hcf; rw [hcf]
        have hacc_spec : accumulate_book_tax_periods periods ⦃ res =>
            match res with
            | core.result.Result.Err .Overflow => True
            | core.result.Result.Err _ => False
            | core.result.Result.Ok (final_acc, frac_num, frac_den) =>
                0 < frac_den.val ∧
                accVal final_acc.reported_acc = btReportedSum periods periods.length ∧
                final_acc.total_tax.val = btTaxSum periods periods.length ∧
                final_acc.total_padding.val = btPaddingSum periods periods.length ∧
                final_acc.total_surplus_charges.val = btSurplusSum periods periods.length ∧
                (u256Val final_acc.implied_int_pos : ℚ) + (frac_num.val : ℚ) / (frac_den.val : ℚ) =
                  btImpliedSumQ periods periods.length ∧
                final_acc.book_exceeds_tax_count.val = btBookExceedsCount periods periods.length ∧
                final_acc.padded_count.val = btPaddedCount periods periods.length ⦄ := by
          unfold accumulate_book_tax_periods
          have hlt0 : (alloc.vec.Vec.new Std.U128).length < Usize.max := by
            simp; scalar_tac
          apply bt_bind_wp (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U128) 1#u128 hlt0)
          intro init_den hiden
          have h1u : (1#u128 : Std.U128).val = 1 := by decide
          have hinit_inv : BtAccInv periods 0
              { reported_acc := SignedAcc256.ZERO, total_tax := 0#u128, total_padding := 0#u128,
                total_surplus_charges := 0#u128, implied_int_pos := { hi := 0#u128, lo := 0#u128 },
                book_exceeds_tax_count := 0#usize, padded_count := 0#usize }
              { num := alloc.vec.Vec.new Std.U128, den := init_den,
                den_factors := alloc.vec.Vec.new Std.U128 } := by
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx; simp at hx
            · intro x hx; rw [hiden] at hx; simp at hx; rw [hx, h1u]; norm_num
            · rw [hiden]; simp [bigVal, h1u]
            · rw [hiden]; simp [bigVal, u128ListProd, h1u]
            · intro f hf; simp at hf
            · change init_den.val.length ≤ 1; rw [hiden]; simp
            · simp
            · simp
            · simp [accVal_zero, btReportedSum]
            · simp [btTaxSum]
            · simp [btPaddingSum]
            · simp [btSurplusSum]
            · have hz : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; decide
              simp [hz, bigVal, btImpliedSumQ]
            · simp [btBookExceedsCount]
            · simp [btPaddedCount]
          exact accumulate_book_tax_periods_loop_aux periods hlen_le hr periods.length
            _ _ 0#usize (by omega) (by rw [h0z]; exact hinit_inv)
        apply bt_bind_wp hacc_spec; intro r1 hr1
        cases r1 with
        | Err err =>
          cases err with
          | EmptyPeriods => exact False.elim hr1
          | TooManyPeriods => exact False.elim hr1
          | InvalidTaxRate => exact False.elim hr1
          | Overflow =>
            apply bt_bind_wp (bt_try_err_wp BookTaxKernelError.Overflow); intro cf hcf; rw [hcf]
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
            exact ⟨hpos, hlen_le, hr⟩
        | Ok val =>
          rcases val with ⟨acc, frac_num, frac_den⟩
          rcases hr1 with ⟨hfd, h1, h2, h3, h4, h5, h6, h7⟩
          apply bt_bind_wp (bt_try_ok_wp (acc, frac_num, frac_den)); intro cf hcf; rw [hcf]
          apply bt_mono_wp (finalize_book_tax_audit_spec periods (Slice.len periods) acc frac_num frac_den
            hpos hlen_le hr (by scalar_tac) hfd h1 h2 h3 h4 h5 h6 h7)
          intro res hres
          cases res with
          | Ok a => exact hres
          | Err err =>
            cases err with
            | Overflow => exact ⟨hpos, hlen_le, hr⟩
            | EmptyPeriods => exact False.elim hres
            | TooManyPeriods => exact False.elim hres
            | InvalidTaxRate => exact False.elim hres

/-! ### Economic Laws of Ch. 33 Book-vs.-Tax Divergence -/

/-- Theorem 2: Exact book-vs.-tax and Park & Tilford conservation identities. -/
theorem book_tax_divergence_conservation
    (periods : Slice KernelBookTaxPeriod) (a : KernelBookTaxAudit)
    (hok : BookTaxOk periods a) :
    ratVal a.book_minus_tax_divergence + ratU128Q a.total_implied_taxable_income =
      (a.total_reported_pretax_income.val : ℚ) ∧
    ratVal a.unexplained_book_tax_gap + (a.total_intangible_padding.val : ℚ) =
      ratVal a.book_minus_tax_divergence ∧
    a.adjusted_pretax_income.val + (a.total_intangible_padding.val : ℤ) +
      (a.total_direct_surplus_charges.val : ℤ) = a.total_reported_pretax_income.val := by
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, himp, _, _, hdiv, _, _, hun, hadj, _⟩
  exact ⟨by linarith, by linarith, by omega⟩

/-- Theorem 3: Park & Tilford padding and direct-surplus-charge law (Ch. 33, pp. 436-438).
    Any positive intangible write-up padding or direct surplus charge flags artifice,
    strictly reduces adjusted pre-tax income below reported pre-tax income, and
    (whenever total tax is positive and both effective rates are defined) strictly
    raises the adjusted effective tax rate above the headline effective tax rate. -/
theorem book_tax_park_tilford_padding_law
    (periods : Slice KernelBookTaxPeriod) (a : KernelBookTaxAudit)
    (hok : BookTaxOk periods a) :
    ((0 < a.total_intangible_padding.val ∨ 0 < a.total_direct_surplus_charges.val) →
      a.has_padding_or_surplus_artifice = true ∧
      a.adjusted_pretax_income.val < a.total_reported_pretax_income.val) ∧
    (∀ eff adj_eff,
      (0 < a.total_intangible_padding.val ∨ 0 < a.total_direct_surplus_charges.val) →
      0 < a.total_current_tax_accrued.val →
      a.effective_tax_rate = some eff →
      a.adjusted_effective_tax_rate = some adj_eff →
      ratU128Q eff < ratU128Q adj_eff) := by
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hadj, heff, hadj_eff, _, _, hart⟩
  constructor
  · intro hpos
    exact ⟨hart.mpr hpos, by omega⟩
  · intro eff adj_eff hpos htax_pos he1 he2
    rw [he1] at heff; rw [he2] at hadj_eff
    rcases heff with ⟨hrep_pos, _, _, heff_q⟩
    rcases hadj_eff with ⟨hadj_pos, _, _, hadj_q⟩
    rw [heff_q, hadj_q]
    have htax_q : (0 : ℚ) < (a.total_current_tax_accrued.val : ℚ) := by exact_mod_cast htax_pos
    have hadj_q_pos : (0 : ℚ) < (a.adjusted_pretax_income.val : ℚ) := by exact_mod_cast hadj_pos
    have hrep_q_pos : (0 : ℚ) < (a.total_reported_pretax_income.val : ℚ) := by exact_mod_cast hrep_pos
    have hlt_q : (a.adjusted_pretax_income.val : ℚ) < (a.total_reported_pretax_income.val : ℚ) := by
      have : a.adjusted_pretax_income.val < a.total_reported_pretax_income.val := by omega
      exact_mod_cast this
    exact div_lt_div_of_pos_left htax_q hadj_q_pos hlt_q

private theorem bt_statutory_match_aux (periods : Slice KernelBookTaxPeriod) :
    ∀ k, (∀ j < k, 0 < (btAt periods j).statutory_tax_rate_num.val ∧
          0 ≤ (btAt periods j).reported_pretax_income.val ∧
          ((btAt periods j).current_tax_accrued.val : ℤ) * ((btAt periods j).statutory_tax_rate_den.val : ℤ) =
            (btAt periods j).reported_pretax_income.val * ((btAt periods j).statutory_tax_rate_num.val : ℤ)) →
      btImpliedSumQ periods k = (btReportedSum periods k : ℚ) ∧
      btBookExceedsCount periods k = 0 := by
  intro k
  induction k with
  | zero => intro _; simp [btImpliedSumQ, btReportedSum, btBookExceedsCount]
  | succ k ih =>
    intro h
    have ⟨himp, hbe⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rcases h k (Nat.lt_succ_self k) with ⟨hn_pos, _, hmatch⟩
    unfold btImpliedSumQ btReportedSum btBookExceedsCount btPeriodImpliedQ btPeriodExceeds
    have hn_ne : ((btAt periods k).statutory_tax_rate_num.val : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn_pos)
    have hterm : ((btAt periods k).current_tax_accrued.val : ℚ) * ((btAt periods k).statutory_tax_rate_den.val : ℚ) /
        ((btAt periods k).statutory_tax_rate_num.val : ℚ) =
        ((btAt periods k).reported_pretax_income.val : ℚ) := by
      rw [div_eq_iff hn_ne]; exact_mod_cast hmatch
    have hnot_ex : ¬(0 ≤ (btAt periods k).reported_pretax_income.val ∧
        ((btAt periods k).current_tax_accrued.val : ℤ) * ((btAt periods k).statutory_tax_rate_den.val : ℤ) <
          (btAt periods k).reported_pretax_income.val * ((btAt periods k).statutory_tax_rate_num.val : ℤ)) := by
      rintro ⟨_, hlt⟩; omega
    simp only [hnot_ex, ↓reduceIte, add_zero]
    exact ⟨by rw [himp, hterm]; push_cast; rfl, hbe⟩

/-- Theorem 4: Statutory match identity. When every period's tax accrual matches its
    non-negative reported pre-tax income at the statutory rate, implied taxable income
    equals reported income, divergence vanishes, and zero periods exceed tax income. -/
theorem book_tax_statutory_match_identity
    (periods : Slice KernelBookTaxPeriod) (a : KernelBookTaxAudit)
    (hok : BookTaxOk periods a)
    (hmatch : ∀ j < periods.length,
      0 ≤ (btAt periods j).reported_pretax_income.val ∧
      ((btAt periods j).current_tax_accrued.val : ℤ) * ((btAt periods j).statutory_tax_rate_den.val : ℤ) =
        (btAt periods j).reported_pretax_income.val * ((btAt periods j).statutory_tax_rate_num.val : ℤ)) :
    ratU128Q a.total_implied_taxable_income = (a.total_reported_pretax_income.val : ℚ) ∧
    ratVal a.book_minus_tax_divergence = 0 ∧
    a.book_exceeds_tax_period_count.val = 0 ∧
    (a.total_intangible_padding.val = 0 → a.total_direct_surplus_charges.val = 0 →
      a.adjusted_pretax_income.val = a.total_reported_pretax_income.val ∧
      ratVal a.unexplained_book_tax_gap = 0) := by
  rcases hok with ⟨_, _, hrates, _, hrep, _, _, _, _, _, himp, _, _, hdiv, _, _, hun, hadj, _, _, hbe, _⟩
  have ⟨hsum_eq, hbe0⟩ := bt_statutory_match_aux periods periods.length
    (fun j hj => ⟨(hrates j hj).1, (hmatch j hj).1, (hmatch j hj).2⟩)
  rw [← hrep] at hsum_eq
  refine ⟨by rw [himp, hsum_eq], by rw [hdiv, hsum_eq, sub_self], by rw [hbe, hbe0], ?_⟩
  intro hp0 hs0
  refine ⟨by omega, ?_⟩
  rw [hun, hsum_eq, hp0]; simp

private theorem bt_uniform_rate_implied_aux (periods : Slice KernelBookTaxPeriod) (num den : ℕ)
    (hn_pos : 0 < num) :
    ∀ k, (∀ j < k, 0 < (btAt periods j).statutory_tax_rate_num.val ∧
          (btAt periods j).statutory_tax_rate_num.val * den =
            num * (btAt periods j).statutory_tax_rate_den.val) →
      btImpliedSumQ periods k = ((btTaxSum periods k : ℚ) * (den : ℚ)) / (num : ℚ) := by
  intro k
  induction k with
  | zero => intro _; simp [btImpliedSumQ, btTaxSum]
  | succ k ih =>
    intro h
    have hprev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rcases h k (Nat.lt_succ_self k) with ⟨hkn_pos, hcross⟩
    unfold btImpliedSumQ btTaxSum btPeriodImpliedQ
    have hkn_ne : ((btAt periods k).statutory_tax_rate_num.val : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hkn_pos)
    have hn_ne : (num : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn_pos)
    have hrate_eq : ((btAt periods k).statutory_tax_rate_den.val : ℚ) /
        ((btAt periods k).statutory_tax_rate_num.val : ℚ) = (den : ℚ) / (num : ℚ) := by
      rw [div_eq_div_iff hkn_ne hn_ne]
      have hq : ((btAt periods k).statutory_tax_rate_num.val : ℚ) * (den : ℚ) =
          (num : ℚ) * ((btAt periods k).statutory_tax_rate_den.val : ℚ) := by
        exact_mod_cast hcross
      linarith
    have hterm : ((btAt periods k).current_tax_accrued.val : ℚ) *
        ((btAt periods k).statutory_tax_rate_den.val : ℚ) /
        ((btAt periods k).statutory_tax_rate_num.val : ℚ) =
        ((btAt periods k).current_tax_accrued.val : ℚ) * (den : ℚ) / (num : ℚ) := by
      rw [mul_div_assoc, hrate_eq, ← mul_div_assoc]
    rw [hprev, hterm]
    push_cast
    ring

/-- Theorem 5: United Cigar Stores effective-tax-rate bracket law (Ch. 33, pp. 438-441).
    Under any uniform statutory tax rate `num / den` (allowing equivalent unreduced
    representations across periods via `num_j * den = num * den_j`) and positive total
    reported pre-tax income, `effective_tax_rate < num / den` iff
    `book_minus_tax_divergence > 0` (with matching equality and reverse-inequality
    equivalences). -/
theorem book_tax_effective_rate_bracket_law
    (periods : Slice KernelBookTaxPeriod) (a : KernelBookTaxAudit)
    (num den : ℕ) (eff : RationalU128)
    (hok : BookTaxOk periods a)
    (hn_pos : 0 < num) (hd_pos : 0 < den)
    (hunif : ∀ j < periods.length,
      (btAt periods j).statutory_tax_rate_num.val * den =
        num * (btAt periods j).statutory_tax_rate_den.val)
    (heff : a.effective_tax_rate = some eff) :
    (ratU128Q eff < (num : ℚ) / (den : ℚ) ↔ 0 < ratVal a.book_minus_tax_divergence) ∧
    (ratU128Q eff = (num : ℚ) / (den : ℚ) ↔ ratVal a.book_minus_tax_divergence = 0) ∧
    ((num : ℚ) / (den : ℚ) < ratU128Q eff ↔ ratVal a.book_minus_tax_divergence < 0) := by
  rcases hok with ⟨_, _, hrates, _, _, htax, _, _, _, _, _, _, _, hdiv, _, _, _, _, heff_spec, _⟩
  rw [heff] at heff_spec
  rcases heff_spec with ⟨hrep_pos, _, _, heff_q⟩
  have himp_eq := bt_uniform_rate_implied_aux periods num den hn_pos periods.length
    (fun j hj => ⟨(hrates j hj).1, hunif j hj⟩)
  rw [← htax] at himp_eq
  rw [himp_eq] at hdiv
  have hn_q : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hn_pos
  have hd_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hd_pos
  have hrep_q : (0 : ℚ) < (a.total_reported_pretax_income.val : ℚ) := by exact_mod_cast hrep_pos
  rw [heff_q, hdiv]
  have h1 : (a.total_current_tax_accrued.val : ℚ) / (a.total_reported_pretax_income.val : ℚ) <
      (num : ℚ) / (den : ℚ) ↔
      (a.total_current_tax_accrued.val : ℚ) * (den : ℚ) <
        (num : ℚ) * (a.total_reported_pretax_income.val : ℚ) :=
    div_lt_div_iff₀ hrep_q hd_q
  have h2 : 0 < (a.total_reported_pretax_income.val : ℚ) -
      (a.total_current_tax_accrued.val : ℚ) * (den : ℚ) / (num : ℚ) ↔
      (a.total_current_tax_accrued.val : ℚ) * (den : ℚ) <
        (num : ℚ) * (a.total_reported_pretax_income.val : ℚ) := by
    rw [sub_pos, div_lt_iff₀ hn_q]; constructor <;> intro h <;> linarith
  have h3 : (a.total_current_tax_accrued.val : ℚ) / (a.total_reported_pretax_income.val : ℚ) =
      (num : ℚ) / (den : ℚ) ↔
      (a.total_current_tax_accrued.val : ℚ) * (den : ℚ) =
        (num : ℚ) * (a.total_reported_pretax_income.val : ℚ) :=
    div_eq_div_iff (ne_of_gt hrep_q) (ne_of_gt hd_q)
  have h4 : (a.total_reported_pretax_income.val : ℚ) -
      (a.total_current_tax_accrued.val : ℚ) * (den : ℚ) / (num : ℚ) = 0 ↔
      (a.total_current_tax_accrued.val : ℚ) * (den : ℚ) =
        (num : ℚ) * (a.total_reported_pretax_income.val : ℚ) := by
    rw [sub_eq_zero, eq_comm, div_eq_iff (ne_of_gt hn_q)]; constructor <;> intro h <;> linarith
  have h5 : (num : ℚ) / (den : ℚ) <
      (a.total_current_tax_accrued.val : ℚ) / (a.total_reported_pretax_income.val : ℚ) ↔
      (num : ℚ) * (a.total_reported_pretax_income.val : ℚ) <
        (a.total_current_tax_accrued.val : ℚ) * (den : ℚ) :=
    div_lt_div_iff₀ hd_q hrep_q
  have h6 : (a.total_reported_pretax_income.val : ℚ) -
      (a.total_current_tax_accrued.val : ℚ) * (den : ℚ) / (num : ℚ) < 0 ↔
      (num : ℚ) * (a.total_reported_pretax_income.val : ℚ) <
        (a.total_current_tax_accrued.val : ℚ) * (den : ℚ) := by
    rw [sub_neg, lt_div_iff₀ hn_q]; constructor <;> intro h <;> linarith
  exact ⟨h1.trans h2.symm, h3.trans h4.symm, h5.trans h6.symm⟩

private theorem bt_padding_shift_aux (p1 p2 : Slice KernelBookTaxPeriod) :
    ∀ k,
      (∀ j < k,
        (btAt p2 j).current_tax_accrued = (btAt p1 j).current_tax_accrued ∧
        (btAt p2 j).statutory_tax_rate_num = (btAt p1 j).statutory_tax_rate_num ∧
        (btAt p2 j).statutory_tax_rate_den = (btAt p1 j).statutory_tax_rate_den ∧
        (btAt p2 j).direct_surplus_charges = (btAt p1 j).direct_surplus_charges ∧
        (btAt p2 j).reported_pretax_income.val - ((btAt p2 j).intangible_writeup_padding.val : ℤ) =
          (btAt p1 j).reported_pretax_income.val - ((btAt p1 j).intangible_writeup_padding.val : ℤ)) →
      btImpliedSumQ p2 k = btImpliedSumQ p1 k ∧
      btSurplusSum p2 k = btSurplusSum p1 k ∧
      btReportedSum p2 k - (btPaddingSum p2 k : ℤ) = btReportedSum p1 k - (btPaddingSum p1 k : ℤ) := by
  intro k
  induction k with
  | zero => intro _; simp [btImpliedSumQ, btSurplusSum, btReportedSum, btPaddingSum]
  | succ k ih =>
    intro h
    have ⟨himp, hsur, hdiff⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rcases h k (Nat.lt_succ_self k) with ⟨ht, hn, hd, hs, hdp⟩
    unfold btImpliedSumQ btSurplusSum btReportedSum btPaddingSum btPeriodImpliedQ
    rw [himp, hsur, ht, hn, hd, hs]
    exact ⟨rfl, rfl, by push_cast; linarith⟩

/-- Theorem 6: Untaxed intangible padding invariance law (Park & Tilford, Ch. 33).
    Inflating reported pre-tax income and intangible write-up padding by equal amounts
    on unchanged tax accruals, statutory rates, and direct surplus charges leaves
    `adjusted_pretax_income`, `total_implied_taxable_income`, and `unexplained_book_tax_gap`
    strictly invariant, while shifting `book_minus_tax_divergence` by the exact padding delta. -/
theorem book_tax_untaxed_padding_invariance_law
    (p1 p2 : Slice KernelBookTaxPeriod)
    (a1 a2 : KernelBookTaxAudit)
    (hok1 : BookTaxOk p1 a1) (hok2 : BookTaxOk p2 a2)
    (hlen : p2.length = p1.length)
    (hmatch : ∀ j < p1.length,
      (btAt p2 j).current_tax_accrued = (btAt p1 j).current_tax_accrued ∧
      (btAt p2 j).statutory_tax_rate_num = (btAt p1 j).statutory_tax_rate_num ∧
      (btAt p2 j).statutory_tax_rate_den = (btAt p1 j).statutory_tax_rate_den ∧
      (btAt p2 j).direct_surplus_charges = (btAt p1 j).direct_surplus_charges ∧
      (btAt p2 j).reported_pretax_income.val - ((btAt p2 j).intangible_writeup_padding.val : ℤ) =
        (btAt p1 j).reported_pretax_income.val - ((btAt p1 j).intangible_writeup_padding.val : ℤ)) :
    a2.adjusted_pretax_income.val = a1.adjusted_pretax_income.val ∧
    ratU128Q a2.total_implied_taxable_income = ratU128Q a1.total_implied_taxable_income ∧
    ratVal a2.unexplained_book_tax_gap = ratVal a1.unexplained_book_tax_gap ∧
    ratVal a2.book_minus_tax_divergence =
      ratVal a1.book_minus_tax_divergence +
        ((a2.total_intangible_padding.val : ℚ) - (a1.total_intangible_padding.val : ℚ)) := by
  rcases hok1 with ⟨_, _, _, _, hrep1, _, hpad1, hsur1, _, _, himp1, _, _, hdiv1, _, _, hun1, hadj1, _⟩
  rcases hok2 with ⟨_, _, _, _, hrep2, _, hpad2, hsur2, _, _, himp2, _, _, hdiv2, _, _, hun2, hadj2, _⟩
  have ⟨himp_eq, hsur_eq, hdiff_eq⟩ := bt_padding_shift_aux p1 p2 p1.length hmatch
  have himp_eq' : btImpliedSumQ p2 p2.length = btImpliedSumQ p1 p1.length := by rw [hlen]; exact himp_eq
  have hsur_eq' : btSurplusSum p2 p2.length = btSurplusSum p1 p1.length := by rw [hlen]; exact hsur_eq
  have hdiff_eq' : btReportedSum p2 p2.length - (btPaddingSum p2 p2.length : ℤ) =
      btReportedSum p1 p1.length - (btPaddingSum p1 p1.length : ℤ) := by rw [hlen]; exact hdiff_eq
  rw [← hrep1, ← hpad1, ← hrep2, ← hpad2] at hdiff_eq'
  have hdiff_q : (a2.total_reported_pretax_income.val : ℚ) - (a2.total_intangible_padding.val : ℚ) =
      (a1.total_reported_pretax_income.val : ℚ) - (a1.total_intangible_padding.val : ℚ) := by
    exact_mod_cast hdiff_eq'
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · rw [himp2, himp1, himp_eq']
  · rw [hun2, hun1, himp_eq']; linarith
  · rw [hdiv2, hdiv1, himp_eq']; linarith

private theorem bt_zero_tax_aux (periods : Slice KernelBookTaxPeriod) :
    ∀ k, btTaxSum periods k = 0 →
      (∀ j < k, 0 < (btAt periods j).statutory_tax_rate_num.val) →
      btImpliedSumQ periods k = 0 ∧
      (0 < btReportedSum periods k → 0 < btBookExceedsCount periods k) := by
  intro k
  induction k with
  | zero => intro _ _; simp [btImpliedSumQ, btReportedSum, btBookExceedsCount]
  | succ k ih =>
    intro htax0 hrates
    unfold btTaxSum at htax0
    have hprev0 : btTaxSum periods k = 0 := by omega
    have hk0 : (btAt periods k).current_tax_accrued.val = 0 := by omega
    have ⟨himp, hbe⟩ := ih hprev0 (fun j hj => hrates j (Nat.lt_succ_of_lt hj))
    have hkn_pos : 0 < (btAt periods k).statutory_tax_rate_num.val := hrates k (Nat.lt_succ_self k)
    constructor
    · unfold btImpliedSumQ btPeriodImpliedQ; rw [himp, hk0]; simp
    · intro hrep_pos
      unfold btReportedSum at hrep_pos
      unfold btBookExceedsCount
      by_cases hk_pos : 0 < (btAt periods k).reported_pretax_income.val
      · have hex : btPeriodExceeds (btAt periods k) := by
          unfold btPeriodExceeds; rw [hk0]
          have : 0 < (btAt periods k).reported_pretax_income.val *
              ((btAt periods k).statutory_tax_rate_num.val : ℤ) :=
            mul_pos hk_pos (by exact_mod_cast hkn_pos)
          exact ⟨by omega, by simpa using this⟩
        simp only [hex, ↓reduceIte]; omega
      · have hprev_pos : 0 < btReportedSum periods k := by omega
        have := hbe hprev_pos; omega

/-- Theorem 7: Zero-tax overstatement law. If total current tax accrued is zero, then
    implied taxable income is zero, `book_minus_tax_divergence = total_reported_pretax_income`,
    and positive total reported pre-tax income forces at least one book-exceeds-tax period. -/
theorem book_tax_zero_tax_overstatement_law
    (periods : Slice KernelBookTaxPeriod) (a : KernelBookTaxAudit)
    (hok : BookTaxOk periods a)
    (htax0 : a.total_current_tax_accrued.val = 0) :
    ratU128Q a.total_implied_taxable_income = 0 ∧
    ratVal a.book_minus_tax_divergence = (a.total_reported_pretax_income.val : ℚ) ∧
    (0 < a.total_reported_pretax_income.val → 0 < a.book_exceeds_tax_period_count.val) := by
  rcases hok with ⟨_, _, hrates, _, hrep, htax, _, _, _, _, himp, _, _, hdiv, _, _, _, _, _, _, hbe, _⟩
  rw [htax] at htax0
  have ⟨himp0, hbe_pos⟩ := bt_zero_tax_aux periods periods.length htax0 (fun j hj => (hrates j hj).1)
  refine ⟨by rw [himp, himp0], by rw [hdiv, himp0, sub_zero], ?_⟩
  intro hpos; rw [hbe]; exact hbe_pos (by omega)

private theorem bt_no_exceeds_implies_le_aux (periods : Slice KernelBookTaxPeriod) :
    ∀ k, btBookExceedsCount periods k = 0 →
      (∀ j < k, 0 < (btAt periods j).statutory_tax_rate_num.val) →
      (btReportedSum periods k : ℚ) ≤ btImpliedSumQ periods k := by
  intro k
  induction k with
  | zero => intro _ _; simp [btReportedSum, btImpliedSumQ]
  | succ k ih =>
    intro h0 hrates
    unfold btBookExceedsCount at h0
    have hprev0 : btBookExceedsCount periods k = 0 := by omega
    have hprev_le := ih hprev0 (fun j hj => hrates j (Nat.lt_succ_of_lt hj))
    have hkn_pos : 0 < (btAt periods k).statutory_tax_rate_num.val := hrates k (Nat.lt_succ_self k)
    have hnot_ex : ¬btPeriodExceeds (btAt periods k) := by
      intro hex; simp [hex] at h0
    unfold btReportedSum btImpliedSumQ btPeriodImpliedQ
    have hk_le : ((btAt periods k).reported_pretax_income.val : ℚ) ≤
        ((btAt periods k).current_tax_accrued.val : ℚ) * ((btAt periods k).statutory_tax_rate_den.val : ℚ) /
          ((btAt periods k).statutory_tax_rate_num.val : ℚ) := by
      have hkn_q : (0 : ℚ) < ((btAt periods k).statutory_tax_rate_num.val : ℚ) := by exact_mod_cast hkn_pos
      by_cases hnn : 0 ≤ (btAt periods k).reported_pretax_income.val
      · have hle_i : (btAt periods k).reported_pretax_income.val *
            ((btAt periods k).statutory_tax_rate_num.val : ℤ) ≤
            ((btAt periods k).current_tax_accrued.val : ℤ) * ((btAt periods k).statutory_tax_rate_den.val : ℤ) := by
          unfold btPeriodExceeds at hnot_ex; omega
        rw [le_div_iff₀ hkn_q]; exact_mod_cast hle_i
      · have hneg_q : ((btAt periods k).reported_pretax_income.val : ℚ) ≤ 0 := by
          have : (btAt periods k).reported_pretax_income.val ≤ 0 := by omega
          exact_mod_cast this
        have hrhs_nn : 0 ≤ ((btAt periods k).current_tax_accrued.val : ℚ) *
            ((btAt periods k).statutory_tax_rate_den.val : ℚ) /
            ((btAt periods k).statutory_tax_rate_num.val : ℚ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hkn_q)
        linarith
    push_cast; linarith

private theorem bt_tax_mono_aux (p1 p2 : Slice KernelBookTaxPeriod) :
    ∀ k,
      (∀ j < k,
        0 < (btAt p1 j).statutory_tax_rate_num.val ∧
        (btAt p2 j).reported_pretax_income = (btAt p1 j).reported_pretax_income ∧
        (btAt p2 j).statutory_tax_rate_num = (btAt p1 j).statutory_tax_rate_num ∧
        (btAt p2 j).statutory_tax_rate_den = (btAt p1 j).statutory_tax_rate_den ∧
        (btAt p1 j).current_tax_accrued.val ≤ (btAt p2 j).current_tax_accrued.val) →
      btReportedSum p2 k = btReportedSum p1 k ∧
      btImpliedSumQ p1 k ≤ btImpliedSumQ p2 k := by
  intro k
  induction k with
  | zero => intro _; simp [btReportedSum, btImpliedSumQ]
  | succ k ih =>
    intro h
    have ⟨hrep, himp⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rcases h k (Nat.lt_succ_self k) with ⟨hn_pos, hr, hn, hd, ht⟩
    unfold btReportedSum btImpliedSumQ btPeriodImpliedQ
    rw [hrep, hr, hn, hd]
    have hn_q : (0 : ℚ) < ((btAt p1 k).statutory_tax_rate_num.val : ℚ) := by exact_mod_cast hn_pos
    have hd_q : (0 : ℚ) ≤ ((btAt p1 k).statutory_tax_rate_den.val : ℚ) := Nat.cast_nonneg _
    have ht_q : ((btAt p1 k).current_tax_accrued.val : ℚ) ≤ ((btAt p2 k).current_tax_accrued.val : ℚ) := by
      exact_mod_cast ht
    have hterm : ((btAt p1 k).current_tax_accrued.val : ℚ) * ((btAt p1 k).statutory_tax_rate_den.val : ℚ) /
        ((btAt p1 k).statutory_tax_rate_num.val : ℚ) ≤
        ((btAt p2 k).current_tax_accrued.val : ℚ) * ((btAt p1 k).statutory_tax_rate_den.val : ℚ) /
        ((btAt p1 k).statutory_tax_rate_num.val : ℚ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_q hd_q) (le_of_lt hn_q)
    exact ⟨rfl, by linarith⟩

/-- Theorem 8: Period-count bound and tax-accrual monotonicity law.
    `book_exceeds_tax_period_count ≤ period_count`; if zero periods exceed tax income,
    aggregate `book_minus_tax_divergence ≤ 0`; and raising current tax accruals on fixed
    reported income and statutory rates monotonically increases implied taxable income
    and reduces `book_minus_tax_divergence`. -/
theorem book_tax_period_count_and_tax_monotonicity
    (p1 p2 : Slice KernelBookTaxPeriod)
    (a1 a2 : KernelBookTaxAudit)
    (hok1 : BookTaxOk p1 a1) (hok2 : BookTaxOk p2 a2)
    (hlen : p2.length = p1.length)
    (hmono : ∀ j < p1.length,
      (btAt p2 j).reported_pretax_income = (btAt p1 j).reported_pretax_income ∧
      (btAt p2 j).statutory_tax_rate_num = (btAt p1 j).statutory_tax_rate_num ∧
      (btAt p2 j).statutory_tax_rate_den = (btAt p1 j).statutory_tax_rate_den ∧
      (btAt p1 j).current_tax_accrued.val ≤ (btAt p2 j).current_tax_accrued.val) :
    a1.book_exceeds_tax_period_count.val ≤ a1.period_count.val ∧
    (a1.book_exceeds_tax_period_count.val = 0 → ratVal a1.book_minus_tax_divergence ≤ 0) ∧
    ratU128Q a1.total_implied_taxable_income ≤ ratU128Q a2.total_implied_taxable_income ∧
    ratVal a2.book_minus_tax_divergence ≤ ratVal a1.book_minus_tax_divergence := by
  rcases hok1 with ⟨_, _, hrates1, hpc1, hrep1, _, _, _, _, _, himp1, _, _, hdiv1, _, _, _, _, _, _, hbe1, _⟩
  rcases hok2 with ⟨_, _, _, _, hrep2, _, _, _, _, _, himp2, _, _, hdiv2, _⟩
  have ⟨hbe_le, _⟩ := bt_counts_le p1 p1.length
  have ⟨hrep_eq, himp_le⟩ := bt_tax_mono_aux p1 p2 p1.length (fun j hj =>
    ⟨(hrates1 j hj).1, (hmono j hj).1, (hmono j hj).2.1, (hmono j hj).2.2.1, (hmono j hj).2.2.2⟩)
  have hrep_eq' : btReportedSum p2 p2.length = btReportedSum p1 p1.length := by rw [hlen]; exact hrep_eq
  have himp_le' : btImpliedSumQ p1 p1.length ≤ btImpliedSumQ p2 p2.length := by rw [hlen]; exact himp_le
  refine ⟨by omega, ?_, by rw [himp1, himp2]; exact himp_le', ?_⟩
  · intro h0
    rw [hbe1] at h0
    have hle := bt_no_exceeds_implies_le_aux p1 p1.length h0 (fun j hj => (hrates1 j hj).1)
    rw [← hrep1] at hle
    rw [hdiv1]; linarith
  · rw [hdiv1, hdiv2, hrep2, hrep_eq', ← hrep1]; linarith

end SecurityAnalysis
