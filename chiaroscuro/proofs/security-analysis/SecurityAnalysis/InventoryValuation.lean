/-
  Machine-checked proofs of multi-period normal-stock / LIFO versus FIFO
  inventory valuation, clean-surplus reserve conservation, rising-market
  paper-profit overstatement, full price-cycle self-cancellation, base-stock
  liquidation reserve release, L1/L_inf distortion bounds with first-peak
  attainment, zero-base-stock collapse, and ending-cost monotonicity
  (Graham and Dodd, Security Analysis, Ch. 32, pp. 429-430: National Lead Co.,
  Swift & Co.).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.inventory_valuation

namespace SecurityAnalysis

/-- Exact FIFO carrying value `units * unit_cost`. -/
def invFifoVal (units unitCost : ℕ) : ℕ := units * unitCost

/-- Exact normal-stock carrying value: base-stock layer at `baseUnitCost` plus
    any excess layer at current `unitCost`. -/
def invNormalStockVal (baseUnits baseCost units unitCost : ℕ) : ℕ :=
  min units baseUnits * baseCost + (units - min units baseUnits) * unitCost

/-- Exact inventory valuation reserve `FIFO - Normal-Stock`. -/
def invReserve (baseUnits baseCost units unitCost : ℕ) : ℤ :=
  (invFifoVal units unitCost : ℤ) - (invNormalStockVal baseUnits baseCost units unitCost : ℤ)

/-- Exact sum of pre-inventory operating flows over a list of periods. -/
def invOpFlowSum : List KernelInventoryPeriod → ℤ
  | [] => 0
  | p :: ps => p.operating_flow_before_inventory_change.val + invOpFlowSum ps

/-- Exact count of periods where ending inventory dips below `baseUnits`. -/
def invDipCount (baseUnits : ℕ) : List KernelInventoryPeriod → ℕ
  | [] => 0
  | p :: ps => (if p.ending_units.val < baseUnits then 1 else 0) + invDipCount baseUnits ps

/-- Reserve immediately before period `k` (opening reserve at `k = 0`, or the
    ending reserve of period `k - 1`). -/
def invPrevReserve (baseUnits baseCost openUnits openCost : ℕ)
    (l : List KernelInventoryPeriod) (k : ℕ) : ℤ :=
  match k with
  | 0 => invReserve baseUnits baseCost openUnits openCost
  | j + 1 =>
      match l[j]? with
      | none => invReserve baseUnits baseCost openUnits openCost
      | some p => invReserve baseUnits baseCost p.ending_units.val p.ending_unit_cost.val

/-- Signed period paper inventory profit `reserve(k) - reserve(k - 1)` for `k < l.length`. -/
def invPeriodPaper (baseUnits baseCost openUnits openCost : ℕ)
    (l : List KernelInventoryPeriod) (k : ℕ) : ℤ :=
  match l[k]? with
  | none => 0
  | some p =>
      invReserve baseUnits baseCost p.ending_units.val p.ending_unit_cost.val -
        invPrevReserve baseUnits baseCost openUnits openCost l k

/-- Exact `L1` sum of `|period paper profit|` across the list given the starting
    valuation reserve `prevRes`. -/
def invTotalAbsPaper (baseUnits baseCost : ℕ) : ℤ → List KernelInventoryPeriod → ℕ
  | _, [] => 0
  | prevRes, p :: ps =>
      let currRes := invReserve baseUnits baseCost p.ending_units.val p.ending_unit_cost.val
      (currRes - prevRes).natAbs + invTotalAbsPaper baseUnits baseCost currRes ps

/-- Exact `L_inf` maximum of `|period paper profit|` across the list given the
    starting valuation reserve `prevRes`. -/
def invMaxAbsPaper (baseUnits baseCost : ℕ) : ℤ → List KernelInventoryPeriod → ℕ
  | _, [] => 0
  | prevRes, p :: ps =>
      let currRes := invReserve baseUnits baseCost p.ending_units.val p.ending_unit_cost.val
      max (currRes - prevRes).natAbs (invMaxAbsPaper baseUnits baseCost currRes ps)

private theorem invReserve_eq_base_layer_diff (baseUnits baseCost units unitCost : ℕ) :
    invReserve baseUnits baseCost units unitCost =
      (min units baseUnits : ℤ) * ((unitCost : ℤ) - (baseCost : ℤ)) := by
  unfold invReserve invFifoVal invNormalStockVal
  have hle : min units baseUnits ≤ units := Nat.min_le_left units baseUnits
  have hsub : ((units - min units baseUnits : ℕ) : ℤ) =
      (units : ℤ) - ((min units baseUnits : ℕ) : ℤ) := Int.ofNat_sub hle
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsub, Nat.cast_min]
  ring

private theorem invOpFlowSum_append (l1 l2 : List KernelInventoryPeriod) :
    invOpFlowSum (l1 ++ l2) = invOpFlowSum l1 + invOpFlowSum l2 := by
  induction l1 with
  | nil => simp [invOpFlowSum]
  | cons x xs ih => simp [invOpFlowSum, ih]; ring

private theorem invOpFlowSum_take_succ (l : List KernelInventoryPeriod) (k : ℕ) (hk : k < l.length) :
    invOpFlowSum (l.take (k + 1)) =
      invOpFlowSum (l.take k) + l[k].operating_flow_before_inventory_change.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, invOpFlowSum_append]
  simp [invOpFlowSum]

private theorem invDipCount_append (baseUnits : ℕ) (l1 l2 : List KernelInventoryPeriod) :
    invDipCount baseUnits (l1 ++ l2) = invDipCount baseUnits l1 + invDipCount baseUnits l2 := by
  induction l1 with
  | nil => simp [invDipCount]
  | cons x xs ih => simp [invDipCount, ih]; omega

private theorem invDipCount_take_succ (baseUnits : ℕ) (l : List KernelInventoryPeriod)
    (k : ℕ) (hk : k < l.length) :
    invDipCount baseUnits (l.take (k + 1)) =
      invDipCount baseUnits (l.take k) + (if l[k].ending_units.val < baseUnits then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, invDipCount_append]
  simp [invDipCount]

private theorem invTotalAbsPaper_append (baseUnits baseCost : ℕ)
    (prevRes : ℤ) (l1 l2 : List KernelInventoryPeriod) :
    invTotalAbsPaper baseUnits baseCost prevRes (l1 ++ l2) =
      invTotalAbsPaper baseUnits baseCost prevRes l1 +
      invTotalAbsPaper baseUnits baseCost
        (match l1.getLast? with
         | none => prevRes
         | some p => invReserve baseUnits baseCost p.ending_units.val p.ending_unit_cost.val)
        l2 := by
  induction l1 generalizing prevRes with
  | nil => simp [invTotalAbsPaper]
  | cons x xs ih =>
    cases xs with
    | nil => simp [invTotalAbsPaper]
    | cons y ys =>
      rw [List.cons_append]
      dsimp only [invTotalAbsPaper]
      rw [ih (invReserve baseUnits baseCost x.ending_units.val x.ending_unit_cost.val),
        List.getLast?_cons_cons]
      have hgl : (y :: ys).getLast? = some ((y :: ys).getLast (List.cons_ne_nil y ys)) :=
        List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)
      rw [hgl]
      dsimp only [invTotalAbsPaper]
      omega

private theorem invMaxAbsPaper_append (baseUnits baseCost : ℕ)
    (prevRes : ℤ) (l1 l2 : List KernelInventoryPeriod) :
    invMaxAbsPaper baseUnits baseCost prevRes (l1 ++ l2) =
      max (invMaxAbsPaper baseUnits baseCost prevRes l1)
          (invMaxAbsPaper baseUnits baseCost
            (match l1.getLast? with
             | none => prevRes
             | some p => invReserve baseUnits baseCost p.ending_units.val p.ending_unit_cost.val)
            l2) := by
  induction l1 generalizing prevRes with
  | nil => simp [invMaxAbsPaper]
  | cons x xs ih =>
    cases xs with
    | nil => simp [invMaxAbsPaper]
    | cons y ys =>
      rw [List.cons_append]
      dsimp only [invMaxAbsPaper]
      rw [ih (invReserve baseUnits baseCost x.ending_units.val x.ending_unit_cost.val),
        List.getLast?_cons_cons, Nat.max_assoc]
      have hgl : (y :: ys).getLast? = some ((y :: ys).getLast (List.cons_ne_nil y ys)) :=
        List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)
      rw [hgl]
      rfl

private theorem list_take_getLast? (l : List KernelInventoryPeriod) (k : ℕ) (hk : k ≤ l.length) :
    (l.take k).getLast? = match k with | 0 => none | j + 1 => l[j]? := by
  cases k with
  | zero => simp
  | succ j =>
    have hj : j < l.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.getLast?_append_of_ne_nil]
    · simp
    · simp

private theorem invTotalAbsPaper_take_succ (baseUnits baseCost openUnits openCost : ℕ)
    (l : List KernelInventoryPeriod) (k : ℕ) (hk : k < l.length) :
    invTotalAbsPaper baseUnits baseCost (invReserve baseUnits baseCost openUnits openCost) (l.take (k + 1)) =
      invTotalAbsPaper baseUnits baseCost (invReserve baseUnits baseCost openUnits openCost) (l.take k) +
        (invPeriodPaper baseUnits baseCost openUnits openCost l k).natAbs := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, invTotalAbsPaper_append]
  rw [list_take_getLast? l k (le_of_lt hk)]
  unfold invPeriodPaper invPrevReserve
  rw [List.getElem?_eq_getElem hk]
  cases k with
  | zero => simp [invTotalAbsPaper]
  | succ j =>
    have hj : j < l.length := by omega
    dsimp only
    rw [List.getElem?_eq_getElem hj]
    simp [invTotalAbsPaper]

private theorem invMaxAbsPaper_take_succ (baseUnits baseCost openUnits openCost : ℕ)
    (l : List KernelInventoryPeriod) (k : ℕ) (hk : k < l.length) :
    invMaxAbsPaper baseUnits baseCost (invReserve baseUnits baseCost openUnits openCost) (l.take (k + 1)) =
      max (invMaxAbsPaper baseUnits baseCost (invReserve baseUnits baseCost openUnits openCost) (l.take k))
          (invPeriodPaper baseUnits baseCost openUnits openCost l k).natAbs := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, invMaxAbsPaper_append]
  rw [list_take_getLast? l k (le_of_lt hk)]
  unfold invPeriodPaper invPrevReserve
  rw [List.getElem?_eq_getElem hk]
  cases k with
  | zero => simp [invMaxAbsPaper]
  | succ j =>
    have hj : j < l.length := by omega
    dsimp only
    rw [List.getElem?_eq_getElem hj]
    simp [invMaxAbsPaper]

private theorem iv_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem iv_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem iv_i128_gt_zero_iff (x : Std.I128) :
    decide (x > 0#i128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem iv_i128_eq_zero_iff (x : Std.I128) :
    decide (x = 0#i128) = true ↔ x.val = 0 := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; subst h; decide
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem iv_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem iv_u128_add_wp (a b : Std.U128) (h : a.val + b.val ≤ UScalar.max UScalarTy.U128) :
    (a + b) ⦃ z => z.val = a.val + b.val ⦄ := by
  have hspec := UScalar.add_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem iv_usize_add_wp (a b : Std.Usize) (h : a.val + b.val ≤ UScalar.max UScalarTy.Usize) :
    (a + b) ⦃ z => z.val = a.val + b.val ⦄ := by
  have hspec := UScalar.add_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem iv_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem iv_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem iv_slice_index_wp {α : Type} (s : Slice α) (i : Std.Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]'hi ⦄ := by
  have hspec := Slice.index_usize_spec s i (by scalar_tac)
  obtain ⟨x, hx_eq, hx_val⟩ := WP.spec_imp_exists hspec
  rw [hx_eq, WP.spec_ok]; simpa using hx_val

private theorem iv_slice_is_empty_wp {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s ⦃ b => b = true ↔ s.val.length = 0 ⦄ := by
  have hspec := core.slice.Slice.is_empty_spec s
  obtain ⟨b, hb_eq, hb_val⟩ := WP.spec_imp_exists hspec
  rw [hb_eq, WP.spec_ok, hb_val]

private theorem iv_compute_snapshot_spec
    (base_stock_units base_unit_cost units unit_cost : Std.U128) :
    inventory_valuation.compute_snapshot base_stock_units base_unit_cost units unit_cost ⦃ opt =>
      match opt with
      | none => True
      | some snap =>
          snap.fifo_value.val = invFifoVal units.val unit_cost.val ∧
          snap.normal_stock_value.val =
            invNormalStockVal base_stock_units.val base_unit_cost.val units.val unit_cost.val ∧
          snap.valuation_reserve.val =
            invReserve base_stock_units.val base_unit_cost.val units.val unit_cost.val ⦄ := by
  unfold inventory_valuation.compute_snapshot
  apply iv_bind_wp (iv_checked_mul_wp units unit_cost); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some fifo_value =>
    have hlayer : (if units < base_stock_units then ok units else ok base_stock_units)
        ⦃ bl => bl.val = min units.val base_stock_units.val ⦄ := by
      by_cases hlt : units < base_stock_units
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have : units.val < base_stock_units.val := by scalar_tac
        omega
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have : base_stock_units.val ≤ units.val := by scalar_tac
        omega
    apply iv_bind_wp hlayer; intro base_layer hbl
    have hbl_le : base_layer.val ≤ units.val := by rw [hbl]; exact Nat.min_le_left _ _
    apply iv_bind_wp (iv_u128_sub_wp units base_layer hbl_le); intro excess_units hexcess
    apply iv_bind_wp (iv_checked_mul_wp base_layer base_unit_cost); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some base_part =>
      apply iv_bind_wp (iv_checked_mul_wp excess_units unit_cost); intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some excess_part =>
        apply iv_bind_wp (iv_checked_add_wp base_part excess_part); intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some normal_stock_value =>
          apply iv_bind_wp (checked_sub_u128_to_i128_spec fifo_value normal_stock_value)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some valuation_reserve =>
            simp only [WP.spec_ok]
            have hfifo : fifo_value.val = invFifoVal units.val unit_cost.val := ho
            have hns : normal_stock_value.val =
                invNormalStockVal base_stock_units.val base_unit_cost.val units.val unit_cost.val := by
              unfold invNormalStockVal
              rw [ho3, ho1, ho2, hexcess, hbl]
            refine ⟨hfifo, hns, ?_⟩
            unfold invReserve
            rw [ho4, hfifo, hns]

private theorem iv_sub_i128_ge_to_u128_spec (hi lo : Std.I128) (hge : lo.val ≤ hi.val) :
    inventory_valuation.sub_i128_ge_to_u128 hi lo ⦃ d =>
      (d.val : ℤ) = hi.val - lo.val ⦄ := by
  unfold inventory_valuation.sub_i128_ge_to_u128
  by_cases hle : hi <= lo
  · simp only [hle, ↓reduceIte, WP.spec_ok]
    have heq : hi.val = lo.val := by scalar_tac
    have h0 : (0#u128).val = 0 := by decide
    rw [h0, heq]; omega
  · simp only [hle, ↓reduceIte]
    have hlt : lo.val < hi.val := by scalar_tac
    apply iv_bind_wp (non_negative_i128_to_u128_spec hi); intro o ho
    cases o with
    | none =>
      have hhi_neg : hi.val < 0 := ho
      have hlo_neg : lo.val < 0 := by omega
      apply iv_bind_wp (negative_i128_magnitude_spec hi); intro o1 ho1
      cases o1 with
      | none => omega
      | some hi_mag =>
        dsimp only at ho1
        apply iv_bind_wp (negative_i128_magnitude_spec lo); intro o2 ho2
        cases o2 with
        | none => omega
        | some lo_mag =>
          dsimp only at ho2 ⊢
          have hmag_le : hi_mag.val ≤ lo_mag.val := by omega
          obtain ⟨d, hd_eq, hd_val⟩ := WP.spec_imp_exists (iv_u128_sub_wp lo_mag hi_mag hmag_le)
          rw [hd_eq, WP.spec_ok]
          omega
    | some hi_u =>
      dsimp only at ho
      have hhi_eq : (hi_u.val : ℤ) = hi.val := ho.1
      apply iv_bind_wp (non_negative_i128_to_u128_spec lo); intro o1 ho1
      cases o1 with
      | none =>
        have hlo_neg : lo.val < 0 := ho1
        apply iv_bind_wp (negative_i128_magnitude_spec lo); intro o2 ho2
        cases o2 with
        | none => omega
        | some lo_mag =>
          dsimp only at ho2 ⊢
          have hsum_le : hi_u.val + lo_mag.val ≤ UScalar.max UScalarTy.U128 := by
            have h1 : hi.val ≤ 2 ^ 127 - 1 := by scalar_tac
            have h2 : -(2 ^ 127) ≤ lo.val := by scalar_tac
            have hmax : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac
            omega
          obtain ⟨d, hd_eq, hd_val⟩ := WP.spec_imp_exists (iv_u128_add_wp hi_u lo_mag hsum_le)
          rw [hd_eq, WP.spec_ok]
          omega
      | some lo_u =>
        dsimp only at ho1 ⊢
        have hlo_eq : (lo_u.val : ℤ) = lo.val := ho1.1
        have hule : lo_u.val ≤ hi_u.val := by omega
        obtain ⟨d, hd_eq, hd_val⟩ := WP.spec_imp_exists (iv_u128_sub_wp hi_u lo_u hule)
        rw [hd_eq, WP.spec_ok]
        omega

private theorem iv_abs_diff_i128_spec (a b : Std.I128) :
    inventory_valuation.abs_diff_i128 a b ⦃ d =>
      d.val = (a.val - b.val).natAbs ⦄ := by
  unfold inventory_valuation.abs_diff_i128
  by_cases hge : a >= b
  · simp only [hge, ↓reduceIte]
    have hle : b.val ≤ a.val := by scalar_tac
    obtain ⟨d, hd_eq, hd_val⟩ := WP.spec_imp_exists (iv_sub_i128_ge_to_u128_spec a b hle)
    rw [hd_eq, WP.spec_ok]
    omega
  · simp only [hge, ↓reduceIte]
    have hle : a.val ≤ b.val := by scalar_tac
    obtain ⟨d, hd_eq, hd_val⟩ := WP.spec_imp_exists (iv_sub_i128_ge_to_u128_spec b a hle)
    rw [hd_eq, WP.spec_ok]
    omega

private theorem iv_acc_add_u128_diff_spec (acc : SignedAcc256) (add_val sub_val : Std.U128) :
    inventory_valuation.acc_add_u128_diff acc add_val sub_val ⦃ opt =>
      match opt with
      | none => True
      | some acc' =>
          (u256Val acc'.pos : ℤ) - (u256Val acc'.neg : ℤ) =
            ((u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ)) +
              (add_val.val : ℤ) - (sub_val.val : ℤ) ⦄ := by
  unfold inventory_valuation.acc_add_u128_diff
  apply iv_bind_wp (add_u256_u128_spec acc.pos add_val); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some pos =>
    apply iv_bind_wp (add_u256_u128_spec acc.neg sub_val); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some neg =>
      simp only [WP.spec_ok]
      rw [ho, ho1]; push_cast; ring

private theorem iv_sub_i128_checked_spec (a b : Std.I128) :
    inventory_valuation.sub_i128_checked a b ⦃ opt =>
      match opt with
      | none => True
      | some d => d.val = a.val - b.val ⦄ := by
  unfold inventory_valuation.sub_i128_checked
  apply iv_bind_wp (acc_add_i128_spec SignedAcc256.ZERO a); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some acc1 =>
    dsimp only at ho
    unfold accVal at ho
    have hzero_p : u256Val SignedAcc256.ZERO.pos = 0 := by
      unfold SignedAcc256.ZERO u256Val; decide
    have hzero_n : u256Val SignedAcc256.ZERO.neg = 0 := by
      unfold SignedAcc256.ZERO u256Val; decide
    have hacc1_val : (u256Val acc1.pos : ℤ) - (u256Val acc1.neg : ℤ) = a.val := by
      rw [ho, hzero_p, hzero_n]; simp
    apply iv_bind_wp (non_negative_i128_to_u128_spec b); intro o1 ho1
    cases o1 with
    | none =>
      have hb_neg : b.val < 0 := ho1
      apply iv_bind_wp (negative_i128_magnitude_spec b); intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some b_mag =>
        dsimp only at ho2
        apply iv_bind_wp (add_u256_u128_spec acc1.pos b_mag); intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some pos =>
          dsimp only at ho3 ⊢
          obtain ⟨o4, ho4_eq, ho4_val⟩ := WP.spec_imp_exists (acc_to_i128_spec { acc1 with pos })
          rw [ho4_eq, WP.spec_ok]
          cases o4 with
          | none => trivial
          | some d =>
            dsimp only at ho4_val ⊢
            unfold accVal at ho4_val
            dsimp only at ho4_val
            rw [ho4_val, ho3]; push_cast; omega
    | some b_u =>
      dsimp only at ho1
      have hb_eq : (b_u.val : ℤ) = b.val := ho1.1
      apply iv_bind_wp (add_u256_u128_spec acc1.neg b_u); intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some neg =>
        dsimp only at ho2 ⊢
        obtain ⟨o3, ho3_eq, ho3_val⟩ := WP.spec_imp_exists (acc_to_i128_spec { acc1 with neg })
        rw [ho3_eq, WP.spec_ok]
        cases o3 with
        | none => trivial
        | some d =>
          dsimp only at ho3_val ⊢
          unfold accVal at ho3_val
          dsimp only at ho3_val
          rw [ho3_val, ho2]; push_cast; omega

private theorem iv_validate_loop_spec
    (periods : Slice KernelInventoryPeriod)
    (hlen : periods.val.length ≤ 32) :
    ∀ (rem : ℕ) (i : Std.Usize),
      i.val + rem = periods.val.length →
      (∀ j : ℕ, (hj : j < periods.val.length) → j < i.val →
        0 < (periods.val[j]'hj).ending_unit_cost.val) →
      inventory_valuation.validate_period_unit_costs_loop periods i ⦃ r =>
        match r with
        | core.result.Result.Ok _ =>
            ∀ j : ℕ, (hj : j < periods.val.length) →
              0 < (periods.val[j]'hj).ending_unit_cost.val
        | core.result.Result.Err idx =>
            idx.val < periods.val.length ∧
            (∀ hidx : idx.val < periods.val.length,
              (periods.val[idx.val]'hidx).ending_unit_cost.val = 0) ∧
            (∀ j : ℕ, (hj : j < periods.val.length) → j < idx.val →
              0 < (periods.val[j]'hj).ending_unit_cost.val) ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro i hi hprev
    unfold inventory_valuation.validate_period_unit_costs_loop
    rw [loop]
    have hbody : inventory_valuation.validate_period_unit_costs_loop.body periods i ⦃ cf =>
        cf = done (core.result.Result.Ok ()) ⦄ := by
      unfold inventory_valuation.validate_period_unit_costs_loop.body
      have hge : ¬ (i < Slice.len periods) := by scalar_tac
      simp only [hge, ↓reduceIte, WP.spec_ok]
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    rw [hcf_eq, hcf_prop, WP.spec_ok]
    intro j hj
    exact hprev j hj (by omega)
  | succ rem ih =>
    intro i hi hprev
    unfold inventory_valuation.validate_period_unit_costs_loop
    rw [loop]
    have hi_lt : i.val < periods.val.length := by omega
    have hbody : inventory_valuation.validate_period_unit_costs_loop.body periods i ⦃ cf =>
        match cf with
        | done (core.result.Result.Err idx) =>
            idx = i ∧ (periods.val[i.val]'hi_lt).ending_unit_cost.val = 0
        | done (core.result.Result.Ok _) => False
        | cont i2 =>
            i2.val = i.val + 1 ∧ 0 < (periods.val[i.val]'hi_lt).ending_unit_cost.val ⦄ := by
      unfold inventory_valuation.validate_period_unit_costs_loop.body
      have hlt : i < Slice.len periods := by scalar_tac
      simp only [hlt, ↓reduceIte]
      apply iv_bind_wp (iv_slice_index_wp periods i hi_lt); intro kip hkip
      by_cases hz : kip.ending_unit_cost = 0#u128
      · rw [if_pos hz, WP.spec_ok]
        have hz_val : kip.ending_unit_cost.val = 0 := by rw [hz]; decide
        exact ⟨rfl, by rw [← hkip, hz_val]⟩
      · rw [if_neg hz]
        have hcost_pos : 0 < kip.ending_unit_cost.val := iv_u128_pos hz
        have hadd_le : i.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
        apply iv_bind_wp (iv_usize_add_wp i 1#usize hadd_le); intro i2 hi2
        rw [WP.spec_ok]
        have h1 : (1#usize).val = 1 := by decide
        exact ⟨by omega, by rw [← hkip]; exact hcost_pos⟩
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    rw [hcf_eq]
    cases cf with
    | done r =>
      cases r with
      | Ok _ => exact False.elim hcf_prop
      | Err idx =>
        rw [WP.spec_ok]
        obtain ⟨hidx_eq, hz⟩ := hcf_prop
        subst hidx_eq
        exact ⟨hi_lt, fun _ => hz, hprev⟩
    | cont i2 =>
      obtain ⟨hi2_val, hcost_pos⟩ := hcf_prop
      apply ih i2 (by omega)
      intro j hj hj_lt
      by_cases hjeq : j = i.val
      · subst hjeq; exact hcost_pos
      · exact hprev j hj (by omega)

/-- Loop invariant for `accumulate_inventory_periods_loop` at prefix index `i`. -/
private def InvLoopInv (base_stock_units base_unit_cost : Std.U128)
    (open_units open_cost : ℕ) (opening : InventorySnapshot)
    (periods : Slice KernelInventoryPeriod) (state : InventoryLoopAcc) (i : ℕ) : Prop :=
  i ≤ periods.val.length ∧
  state.ending_snapshot.fifo_value.val =
    (match i with
     | 0 => invFifoVal open_units open_cost
     | j + 1 =>
         match periods.val[j]? with
         | none => invFifoVal open_units open_cost
         | some p => invFifoVal p.ending_units.val p.ending_unit_cost.val) ∧
  state.ending_snapshot.normal_stock_value.val =
    (match i with
     | 0 => invNormalStockVal base_stock_units.val base_unit_cost.val open_units open_cost
     | j + 1 =>
         match periods.val[j]? with
         | none => invNormalStockVal base_stock_units.val base_unit_cost.val open_units open_cost
         | some p =>
             invNormalStockVal base_stock_units.val base_unit_cost.val
               p.ending_units.val p.ending_unit_cost.val) ∧
  state.ending_snapshot.valuation_reserve.val =
    invPrevReserve base_stock_units.val base_unit_cost.val open_units open_cost periods.val i ∧
  (u256Val state.fifo_earnings_acc.pos : ℤ) - (u256Val state.fifo_earnings_acc.neg : ℤ) =
    invOpFlowSum (periods.val.take i) +
      (state.ending_snapshot.fifo_value.val : ℤ) - (opening.fifo_value.val : ℤ) ∧
  (u256Val state.normal_earnings_acc.pos : ℤ) - (u256Val state.normal_earnings_acc.neg : ℤ) =
    invOpFlowSum (periods.val.take i) +
      (state.ending_snapshot.normal_stock_value.val : ℤ) - (opening.normal_stock_value.val : ℤ) ∧
  state.total_abs_distortion.val =
    invTotalAbsPaper base_stock_units.val base_unit_cost.val
      (invReserve base_stock_units.val base_unit_cost.val open_units open_cost)
      (periods.val.take i) ∧
  state.max_abs_distortion.val =
    invMaxAbsPaper base_stock_units.val base_unit_cost.val
      (invReserve base_stock_units.val base_unit_cost.val open_units open_cost)
      (periods.val.take i) ∧
  state.dip_count.val = invDipCount base_stock_units.val (periods.val.take i) ∧
  state.dip_count.val ≤ i ∧
  (state.ending_snapshot.valuation_reserve.val - opening.valuation_reserve.val).natAbs ≤
    state.total_abs_distortion.val ∧
  state.max_abs_distortion.val ≤ state.total_abs_distortion.val ∧
  state.total_abs_distortion.val ≤ i * state.max_abs_distortion.val ∧
  (0 < i →
    state.peak_index.val < i ∧
    (invPeriodPaper base_stock_units.val base_unit_cost.val open_units open_cost
      periods.val state.peak_index.val).natAbs = state.max_abs_distortion.val ∧
    (∀ j : ℕ, j < i →
      (invPeriodPaper base_stock_units.val base_unit_cost.val open_units open_cost
        periods.val j).natAbs ≤ state.max_abs_distortion.val) ∧
    (∀ j : ℕ, j < state.peak_index.val →
      (invPeriodPaper base_stock_units.val base_unit_cost.val open_units open_cost
        periods.val j).natAbs < state.max_abs_distortion.val))

private theorem iv_step_inventory_period_spec
    (base_stock_units base_unit_cost : Std.U128)
    (open_units open_cost : ℕ) (opening : InventorySnapshot)
    (periods : Slice KernelInventoryPeriod)
    (hlen : periods.val.length ≤ 32)
    (state : InventoryLoopAcc) (i : Std.Usize)
    (hi_lt : i.val < periods.val.length)
    (hinv : InvLoopInv base_stock_units base_unit_cost open_units open_cost opening periods state i.val) :
    inventory_valuation.step_inventory_period
      base_stock_units base_unit_cost state (periods.val[i.val]'hi_lt) i ⦃ opt =>
      match opt with
      | none => True
      | some next_state =>
          InvLoopInv base_stock_units base_unit_cost open_units open_cost
            opening periods next_state (i.val + 1) ⦄ := by
  set p := periods.val[i.val]'hi_lt
  obtain ⟨_, _, _, hprev_res, hfifo_acc, hns_acc, htot_abs, hmax_abs, hdip_eq, hdip_le,
    htri, hmax_le_tot, htot_le_mul, hpeak⟩ := hinv
  unfold inventory_valuation.step_inventory_period
  apply iv_bind_wp (iv_compute_snapshot_spec base_stock_units base_unit_cost p.ending_units p.ending_unit_cost)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some curr =>
    obtain ⟨hcurr_fifo, hcurr_ns, hcurr_res⟩ := ho
    apply iv_bind_wp (acc_add_i128_spec state.fifo_earnings_acc p.operating_flow_before_inventory_change)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some f1 =>
      dsimp only at ho1; unfold accVal at ho1
      apply iv_bind_wp (iv_acc_add_u128_diff_spec f1 curr.fifo_value state.ending_snapshot.fifo_value)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some fifo_earnings_acc =>
        apply iv_bind_wp (acc_add_i128_spec state.normal_earnings_acc p.operating_flow_before_inventory_change)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some n1 =>
          dsimp only at ho3; unfold accVal at ho3
          apply iv_bind_wp (iv_acc_add_u128_diff_spec n1 curr.normal_stock_value state.ending_snapshot.normal_stock_value)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some normal_earnings_acc =>
            apply iv_bind_wp (iv_abs_diff_i128_spec curr.valuation_reserve state.ending_snapshot.valuation_reserve)
            intro abs_paper habs_paper
            apply iv_bind_wp (iv_checked_add_wp state.total_abs_distortion abs_paper)
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some total_abs_distortion =>
              have hpaper_eq :
                  invPeriodPaper base_stock_units.val base_unit_cost.val open_units open_cost
                    periods.val i.val =
                  curr.valuation_reserve.val - state.ending_snapshot.valuation_reserve.val := by
                unfold invPeriodPaper
                rw [List.getElem?_eq_getElem hi_lt]
                dsimp only
                rw [hcurr_res, hprev_res]
              have habs_eq :
                  abs_paper.val =
                    (invPeriodPaper base_stock_units.val base_unit_cost.val open_units open_cost
                      periods.val i.val).natAbs := by
                rw [habs_paper, hpaper_eq]
              have hpeak_branch :
                  (if i = 0#usize then ok (abs_paper, i)
                   else if abs_paper > state.max_abs_distortion then ok (abs_paper, i)
                   else ok (state.max_abs_distortion, state.peak_index)) ⦃ pr =>
                    pr.1.val = max state.max_abs_distortion.val abs_paper.val ∧
                    pr.2.val < i.val + 1 ∧
                    (invPeriodPaper base_stock_units.val base_unit_cost.val open_units open_cost
                      periods.val pr.2.val).natAbs = pr.1.val ∧
                    (∀ j : ℕ, j < i.val + 1 →
                      (invPeriodPaper base_stock_units.val base_unit_cost.val open_units open_cost
                        periods.val j).natAbs ≤ pr.1.val) ∧
                    (∀ j : ℕ, j < pr.2.val →
                      (invPeriodPaper base_stock_units.val base_unit_cost.val open_units open_cost
                        periods.val j).natAbs < pr.1.val) ⦄ := by
                by_cases hi0 : i = 0#usize
                · rw [if_pos hi0, WP.spec_ok]
                  dsimp only
                  have hi0_val : i.val = 0 := by rw [hi0]; decide
                  have hmax0 : state.max_abs_distortion.val = 0 := by
                    rw [hmax_abs, hi0_val]; simp [invMaxAbsPaper]
                  refine ⟨by rw [hmax0]; omega, by omega, by rw [← habs_eq], ?_, ?_⟩
                  · intro j hj
                    have hj0 : j = 0 := by omega
                    rw [hj0, ← hi0_val, ← habs_eq]
                  · intro j hj; omega
                · rw [if_neg hi0]
                  have hi_pos : 0 < i.val := by
                    have : i.val ≠ 0 := by intro hv; apply hi0; scalar_tac
                    omega
                  obtain ⟨hpk_lt, hpk_val, hpk_le, hpk_strict⟩ := hpeak hi_pos
                  by_cases hgt : abs_paper > state.max_abs_distortion
                  · rw [if_pos hgt, WP.spec_ok]
                    dsimp only
                    have hgt_nat : state.max_abs_distortion.val < abs_paper.val := by scalar_tac
                    refine ⟨by omega, by omega, by rw [← habs_eq], ?_, ?_⟩
                    · intro j hj
                      by_cases hjeq : j = i.val
                      · rw [hjeq, ← habs_eq]
                      · have := hpk_le j (by omega); omega
                    · intro j hj
                      have := hpk_le j hj; omega
                  · rw [if_neg hgt, WP.spec_ok]
                    dsimp only
                    have hle_nat : abs_paper.val ≤ state.max_abs_distortion.val := by scalar_tac
                    refine ⟨by omega, by omega, hpk_val, ?_, hpk_strict⟩
                    intro j hj
                    by_cases hjeq : j = i.val
                    · rw [hjeq, ← habs_eq]; exact hle_nat
                    · exact hpk_le j (by omega)
              apply iv_bind_wp hpeak_branch; intro pr hpr
              rcases pr with ⟨max_abs_distortion, peak_index⟩; dsimp only at hpr ⊢
              obtain ⟨hmax_upd, hpk_lt', hpk_val', hpk_le', hpk_strict'⟩ := hpr
              have hdip_branch :
                  (if p.ending_units < base_stock_units then
                    do
                      let dip_count ← state.dip_count + 1#usize
                      ok (some ({
                        ending_snapshot := curr,
                        fifo_earnings_acc,
                        normal_earnings_acc,
                        total_abs_distortion,
                        max_abs_distortion,
                        peak_index,
                        dip_count
                      } : InventoryLoopAcc))
                  else
                    ok (some ({ state with
                      ending_snapshot := curr,
                      fifo_earnings_acc,
                      normal_earnings_acc,
                      total_abs_distortion,
                      max_abs_distortion,
                      peak_index
                    } : InventoryLoopAcc))) ⦃ opt' =>
                      match opt' with
                      | none => True
                      | some ns =>
                          ns.ending_snapshot = curr ∧
                          ns.fifo_earnings_acc = fifo_earnings_acc ∧
                          ns.normal_earnings_acc = normal_earnings_acc ∧
                          ns.total_abs_distortion = total_abs_distortion ∧
                          ns.max_abs_distortion = max_abs_distortion ∧
                          ns.peak_index = peak_index ∧
                          ns.dip_count.val =
                            state.dip_count.val +
                              (if p.ending_units.val < base_stock_units.val then 1 else 0) ⦄ := by
                by_cases hdip : p.ending_units < base_stock_units
                · rw [if_pos hdip]
                  have hdip_nat : p.ending_units.val < base_stock_units.val := by scalar_tac
                  have hadd_dip : state.dip_count.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
                    have h1 : (1#usize).val = 1 := by decide
                    have : state.dip_count.val ≤ 32 := by omega
                    scalar_tac
                  apply iv_bind_wp (iv_usize_add_wp state.dip_count 1#usize hadd_dip)
                  intro dip_count hdc
                  rw [WP.spec_ok]
                  dsimp only
                  rw [if_pos hdip_nat]
                  have h1 : (1#usize).val = 1 := by decide
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩
                · rw [if_neg hdip, WP.spec_ok]
                  dsimp only
                  have hndip_nat : ¬ (p.ending_units.val < base_stock_units.val) := by scalar_tac
                  rw [if_neg hndip_nat]
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩
              obtain ⟨opt', hopt'_eq, hopt'_prop⟩ := WP.spec_imp_exists hdip_branch
              change (if p.ending_units < base_stock_units then _ else _) ⦃ _ => _ ⦄
              rw [hopt'_eq, WP.spec_ok]
              cases opt' with
              | none => trivial
              | some ns =>
                dsimp only at hopt'_prop ⊢
                obtain ⟨hns_snap, hns_facc, hns_nacc, hns_tot, hns_max, hns_pk, hns_dip⟩ := hopt'_prop
                unfold InvLoopInv
                rw [hns_snap, hns_facc, hns_nacc, hns_tot, hns_max, hns_pk]
                refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [List.getElem?_eq_getElem hi_lt]; exact hcurr_fifo
                · simp only [List.getElem?_eq_getElem hi_lt]; exact hcurr_ns
                · unfold invPrevReserve; simp only [List.getElem?_eq_getElem hi_lt]; exact hcurr_res
                · rw [ho2, ho1, hfifo_acc, invOpFlowSum_take_succ periods.val i.val hi_lt]; ring
                · rw [ho4, ho3, hns_acc, invOpFlowSum_take_succ periods.val i.val hi_lt]; ring
                · rw [ho5, htot_abs, habs_eq,
                    invTotalAbsPaper_take_succ base_stock_units.val base_unit_cost.val
                      open_units open_cost periods.val i.val hi_lt]
                · rw [hmax_upd, hmax_abs, habs_eq,
                    invMaxAbsPaper_take_succ base_stock_units.val base_unit_cost.val
                      open_units open_cost periods.val i.val hi_lt]
                · rw [hns_dip, hdip_eq, invDipCount_take_succ base_stock_units.val periods.val i.val hi_lt]
                · rw [hns_dip]; split_ifs <;> omega
                · rw [ho5, habs_paper]
                  have hsplit : curr.valuation_reserve.val - opening.valuation_reserve.val =
                      (curr.valuation_reserve.val - state.ending_snapshot.valuation_reserve.val) +
                      (state.ending_snapshot.valuation_reserve.val - opening.valuation_reserve.val) := by
                    ring
                  rw [hsplit]
                  have htr := Int.natAbs_add_le
                    (curr.valuation_reserve.val - state.ending_snapshot.valuation_reserve.val)
                    (state.ending_snapshot.valuation_reserve.val - opening.valuation_reserve.val)
                  omega
                · rw [hmax_upd, ho5]; omega
                · rw [hmax_upd, ho5]
                  have hle1 : state.max_abs_distortion.val ≤ max state.max_abs_distortion.val abs_paper.val :=
                    Nat.le_max_left _ _
                  have hle2 : abs_paper.val ≤ max state.max_abs_distortion.val abs_paper.val :=
                    Nat.le_max_right _ _
                  have hm1 : i.val * state.max_abs_distortion.val ≤
                      i.val * max state.max_abs_distortion.val abs_paper.val :=
                    Nat.mul_le_mul_left i.val hle1
                  calc
                    state.total_abs_distortion.val + abs_paper.val
                        ≤ i.val * state.max_abs_distortion.val + abs_paper.val := by omega
                    _ ≤ i.val * max state.max_abs_distortion.val abs_paper.val +
                          max state.max_abs_distortion.val abs_paper.val := by omega
                    _ = (i.val + 1) * max state.max_abs_distortion.val abs_paper.val := by ring
                · intro _
                  exact ⟨hpk_lt', hpk_val', hpk_le', hpk_strict'⟩

private theorem iv_loop_unfold_done {α β : Type} (f : α → Result (ControlFlow α β)) (x : α)
    (r : β) (h : f x = ok (done r)) :
    loop f x = ok r := by
  rw [loop]; simp [h]

private theorem iv_loop_unfold_cont {α β : Type} (f : α → Result (ControlFlow α β)) (x x' : α)
    (h : f x = ok (cont x')) :
    loop f x = loop f x' := by
  rw [loop]; simp [h]

private theorem iv_accumulate_loop_spec
    (base_stock_units base_unit_cost : Std.U128)
    (open_units open_cost : ℕ) (opening : InventorySnapshot)
    (periods : Slice KernelInventoryPeriod)
    (hlen : periods.val.length ≤ 32) :
    ∀ (rem : ℕ) (state : InventoryLoopAcc) (i : Std.Usize),
      i.val + rem = periods.val.length →
      InvLoopInv base_stock_units base_unit_cost open_units open_cost opening periods state i.val →
      inventory_valuation.accumulate_inventory_periods_loop
        base_stock_units base_unit_cost periods state i ⦃ opt =>
        match opt with
        | none => True
        | some final_state =>
            InvLoopInv base_stock_units base_unit_cost open_units open_cost
              opening periods final_state periods.val.length ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro state i hi hinv
    unfold inventory_valuation.accumulate_inventory_periods_loop
    have hbody : inventory_valuation.accumulate_inventory_periods_loop.body
        base_stock_units base_unit_cost periods state i ⦃ cf =>
          cf = done (some state) ⦄ := by
      unfold inventory_valuation.accumulate_inventory_periods_loop.body
      have hge : ¬ (i < Slice.len periods) := by scalar_tac
      simp only [hge, ↓reduceIte, WP.spec_ok]
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    rw [hcf_prop] at hcf_eq
    rw [iv_loop_unfold_done _ (state, i) (some state) hcf_eq, WP.spec_ok]
    have hieq : i.val = periods.val.length := by omega
    rw [← hieq]; exact hinv
  | succ rem ih =>
    intro state i hi hinv
    unfold inventory_valuation.accumulate_inventory_periods_loop
    have hi_lt : i.val < periods.val.length := by omega
    have hbody : inventory_valuation.accumulate_inventory_periods_loop.body
        base_stock_units base_unit_cost periods state i ⦃ cf =>
          match cf with
          | done none => True
          | done (some _) => False
          | cont (next_state, i2) =>
              i2.val = i.val + 1 ∧
              InvLoopInv base_stock_units base_unit_cost open_units open_cost
                opening periods next_state (i.val + 1) ⦄ := by
      unfold inventory_valuation.accumulate_inventory_periods_loop.body
      have hlt : i < Slice.len periods := by scalar_tac
      simp only [hlt, ↓reduceIte]
      apply iv_bind_wp (iv_slice_index_wp periods i hi_lt); intro kip hkip
      rw [hkip]
      apply iv_bind_wp (iv_step_inventory_period_spec base_stock_units base_unit_cost
        open_units open_cost opening periods hlen state i hi_lt hinv)
      intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some next_state =>
        have hadd_le : i.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
        apply iv_bind_wp (iv_usize_add_wp i 1#usize hadd_le); intro i2 hi2
        simp only [WP.spec_ok]
        have h1 : (1#usize).val = 1 := by decide
        exact ⟨by omega, ho⟩
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    cases cf with
    | done o =>
      rw [iv_loop_unfold_done _ (state, i) o hcf_eq]
      cases o with
      | none => rw [WP.spec_ok]; trivial
      | some _ => exact False.elim hcf_prop
    | cont pair =>
      rw [iv_loop_unfold_cont _ (state, i) pair hcf_eq]
      rcases pair with ⟨next_state, i2⟩
      obtain ⟨hi2_val, hinv'⟩ := hcf_prop
      apply ih next_state i2 (by omega)
      rw [hi2_val]; exact hinv'

/-- **Theorem 1 (Full functional specification of `evaluate_inventory_valuation`)**.
    Establishes strict validation precedence (`ZeroBaseUnitCost` before
    `ZeroOpeningUnitCost` before `EmptyPeriods` before `TooManyPeriods` before
    `ZeroPeriodUnitCost` with first-offending index before `Overflow`) and exact
    multi-period invariants for FIFO and normal-stock carrying values, reserves,
    cumulative earnings, cumulative paper inventory profit, `L1`/`L_inf`
    period distortion metrics with first-peak attainment, dip counts, and flags. -/
theorem evaluate_inventory_valuation_spec
    (input : KernelInventoryValuationInput)
    (periods : Slice KernelInventoryPeriod) :
    evaluate_inventory_valuation input periods ⦃ r =>
      match r with
      | core.result.Result.Err InventoryValuationKernelError.ZeroBaseUnitCost =>
          input.base_unit_cost.val = 0
      | core.result.Result.Err InventoryValuationKernelError.ZeroOpeningUnitCost =>
          0 < input.base_unit_cost.val ∧ input.opening_unit_cost.val = 0
      | core.result.Result.Err InventoryValuationKernelError.EmptyPeriods =>
          0 < input.base_unit_cost.val ∧
          0 < input.opening_unit_cost.val ∧
          periods.val.length = 0
      | core.result.Result.Err InventoryValuationKernelError.TooManyPeriods =>
          0 < input.base_unit_cost.val ∧
          0 < input.opening_unit_cost.val ∧
          32 < periods.val.length
      | core.result.Result.Err (InventoryValuationKernelError.ZeroPeriodUnitCost idx) =>
          0 < input.base_unit_cost.val ∧
          0 < input.opening_unit_cost.val ∧
          0 < periods.val.length ∧
          periods.val.length ≤ 32 ∧
          idx.val < periods.val.length ∧
          (∀ hidx : idx.val < periods.val.length,
            (periods.val[idx.val]'hidx).ending_unit_cost.val = 0) ∧
          (∀ j : ℕ, (hj : j < periods.val.length) → j < idx.val →
            0 < (periods.val[j]'hj).ending_unit_cost.val)
      | core.result.Result.Err InventoryValuationKernelError.Overflow =>
          0 < input.base_unit_cost.val ∧
          0 < input.opening_unit_cost.val ∧
          0 < periods.val.length ∧
          periods.val.length ≤ 32 ∧
          (∀ j : ℕ, (hj : j < periods.val.length) →
            0 < (periods.val[j]'hj).ending_unit_cost.val)
      | core.result.Result.Ok a =>
          0 < input.base_unit_cost.val ∧
          0 < input.opening_unit_cost.val ∧
          0 < periods.val.length ∧
          periods.val.length ≤ 32 ∧
          (∀ j : ℕ, (hj : j < periods.val.length) →
            0 < (periods.val[j]'hj).ending_unit_cost.val) ∧
          a.period_count.val = periods.val.length ∧
          a.opening_fifo_inventory.val =
            invFifoVal input.opening_units.val input.opening_unit_cost.val ∧
          a.opening_normal_stock_inventory.val =
            invNormalStockVal input.base_stock_units.val input.base_unit_cost.val
              input.opening_units.val input.opening_unit_cost.val ∧
          a.opening_valuation_reserve.val =
            invReserve input.base_stock_units.val input.base_unit_cost.val
              input.opening_units.val input.opening_unit_cost.val ∧
          (∃ last : KernelInventoryPeriod,
            periods.val[periods.val.length - 1]? = some last ∧
            a.ending_fifo_inventory.val =
              invFifoVal last.ending_units.val last.ending_unit_cost.val ∧
            a.ending_normal_stock_inventory.val =
              invNormalStockVal input.base_stock_units.val input.base_unit_cost.val
                last.ending_units.val last.ending_unit_cost.val ∧
            a.ending_valuation_reserve.val =
              invReserve input.base_stock_units.val input.base_unit_cost.val
                last.ending_units.val last.ending_unit_cost.val) ∧
          a.cumulative_fifo_earnings.val =
            invOpFlowSum periods.val +
              (a.ending_fifo_inventory.val : ℤ) - (a.opening_fifo_inventory.val : ℤ) ∧
          a.cumulative_normal_stock_earnings.val =
            invOpFlowSum periods.val +
              (a.ending_normal_stock_inventory.val : ℤ) -
              (a.opening_normal_stock_inventory.val : ℤ) ∧
          a.cumulative_paper_inventory_profit.val =
            a.cumulative_fifo_earnings.val - a.cumulative_normal_stock_earnings.val ∧
          a.total_abs_period_paper_profit.val =
            invTotalAbsPaper input.base_stock_units.val input.base_unit_cost.val
              a.opening_valuation_reserve.val periods.val ∧
          a.max_abs_period_paper_profit.val =
            invMaxAbsPaper input.base_stock_units.val input.base_unit_cost.val
              a.opening_valuation_reserve.val periods.val ∧
          a.base_stock_dip_period_count.val =
            invDipCount input.base_stock_units.val periods.val ∧
          (a.ending_valuation_reserve.val - a.opening_valuation_reserve.val).natAbs ≤
            a.total_abs_period_paper_profit.val ∧
          a.max_abs_period_paper_profit.val ≤ a.total_abs_period_paper_profit.val ∧
          a.total_abs_period_paper_profit.val ≤
            a.period_count.val * a.max_abs_period_paper_profit.val ∧
          a.peak_distortion_period_index.val < periods.val.length ∧
          (invPeriodPaper input.base_stock_units.val input.base_unit_cost.val
            input.opening_units.val input.opening_unit_cost.val
            periods.val a.peak_distortion_period_index.val).natAbs =
              a.max_abs_period_paper_profit.val ∧
          (∀ j : ℕ, j < periods.val.length →
            (invPeriodPaper input.base_stock_units.val input.base_unit_cost.val
              input.opening_units.val input.opening_unit_cost.val
              periods.val j).natAbs ≤ a.max_abs_period_paper_profit.val) ∧
          (∀ j : ℕ, j < a.peak_distortion_period_index.val →
            (invPeriodPaper input.base_stock_units.val input.base_unit_cost.val
              input.opening_units.val input.opening_unit_cost.val
              periods.val j).natAbs < a.max_abs_period_paper_profit.val) ∧
          (a.fifo_overstates_cumulative = true ↔
            0 < a.cumulative_paper_inventory_profit.val) ∧
          (a.cycle_self_canceled = true ↔
            a.cumulative_paper_inventory_profit.val = 0) ⦄ := by
  unfold inventory_valuation.evaluate_inventory_valuation
  by_cases hbc : input.base_unit_cost = 0#u128
  · simp only [hbc, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hbc, ↓reduceIte]
    have hbc_pos : 0 < input.base_unit_cost.val := iv_u128_pos hbc
    by_cases hoc : input.opening_unit_cost = 0#u128
    · simp only [hoc, ↓reduceIte, WP.spec_ok]; exact ⟨hbc_pos, by decide⟩
    · simp only [hoc, ↓reduceIte]
      have hoc_pos : 0 < input.opening_unit_cost.val := iv_u128_pos hoc
      apply iv_bind_wp (iv_slice_is_empty_wp periods); intro b hb
      by_cases hemp : b = true
      · simp only [hemp, ↓reduceIte, WP.spec_ok]
        exact ⟨hbc_pos, hoc_pos, hb.mp hemp⟩
      · rw [if_neg hemp]
        have hlen_pos : 0 < periods.val.length := by
          have hne : periods.val.length ≠ 0 := fun h0 => hemp (hb.mpr h0)
          omega
        by_cases htoo : Slice.len periods > MAX_INVENTORY_PERIODS
        · rw [if_pos htoo, WP.spec_ok]
          have hmax_val : MAX_INVENTORY_PERIODS.val = 32 := by
            unfold MAX_INVENTORY_PERIODS; decide
          have : 32 < periods.val.length := by scalar_tac
          exact ⟨hbc_pos, hoc_pos, this⟩
        · simp only [htoo, ↓reduceIte]
          have hmax_val : MAX_INVENTORY_PERIODS.val = 32 := by
            unfold MAX_INVENTORY_PERIODS; decide
          have hlen_le : periods.val.length ≤ 32 := by scalar_tac
          have hval_spec :
              inventory_valuation.validate_period_unit_costs periods ⦃ rv =>
                match rv with
                | core.result.Result.Ok _ =>
                    ∀ j : ℕ, (hj : j < periods.val.length) →
                      0 < (periods.val[j]'hj).ending_unit_cost.val
                | core.result.Result.Err idx =>
                    idx.val < periods.val.length ∧
                    (∀ hidx : idx.val < periods.val.length,
                      (periods.val[idx.val]'hidx).ending_unit_cost.val = 0) ∧
                    (∀ j : ℕ, (hj : j < periods.val.length) → j < idx.val →
                      0 < (periods.val[j]'hj).ending_unit_cost.val) ⦄ := by
            unfold inventory_valuation.validate_period_unit_costs
            have h0 : (0#usize).val = 0 := by decide
            exact iv_validate_loop_spec periods hlen_le periods.val.length 0#usize
              (by omega) (fun j _ hj => by omega)
          apply iv_bind_wp hval_spec; intro rv hrv
          cases rv with
          | Err idx =>
            simp only [WP.spec_ok]
            obtain ⟨hidx_lt, hidx_z, hidx_prev⟩ := hrv
            exact ⟨hbc_pos, hoc_pos, hlen_pos, hlen_le, hidx_lt, hidx_z, hidx_prev⟩
          | Ok _ =>
            apply iv_bind_wp (iv_compute_snapshot_spec
              input.base_stock_units input.base_unit_cost input.opening_units input.opening_unit_cost)
            intro o ho
            cases o with
            | none =>
              simp only [WP.spec_ok]; exact ⟨hbc_pos, hoc_pos, hlen_pos, hlen_le, hrv⟩
            | some opening =>
              obtain ⟨hopen_fifo, hopen_ns, hopen_res⟩ := ho
              have hinit : InvLoopInv input.base_stock_units input.base_unit_cost
                  input.opening_units.val input.opening_unit_cost.val opening periods
                  { ending_snapshot := opening,
                    fifo_earnings_acc := SignedAcc256.ZERO,
                    normal_earnings_acc := SignedAcc256.ZERO,
                    total_abs_distortion := 0#u128,
                    max_abs_distortion := 0#u128,
                    peak_index := 0#usize,
                    dip_count := 0#usize } 0 := by
                have hzp : u256Val SignedAcc256.ZERO.pos = 0 := by
                  unfold SignedAcc256.ZERO u256Val; decide
                have hzn : u256Val SignedAcc256.ZERO.neg = 0 := by
                  unfold SignedAcc256.ZERO u256Val; decide
                have hz128 : (0#u128).val = 0 := by decide
                have hzus : (0#usize).val = 0 := by decide
                unfold InvLoopInv invPrevReserve
                refine ⟨by omega, hopen_fifo, hopen_ns, hopen_res, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp [hzp, hzn, invOpFlowSum]
                · simp [hzp, hzn, invOpFlowSum]
                · simp [hz128, invTotalAbsPaper]
                · simp [hz128, invMaxAbsPaper]
                · simp [hzus, invDipCount]
                · simp [hzus]
                · simp [hz128]
                · simp [hz128]
                · simp [hz128]
                · intro h0; omega
              have hacc_spec :
                  inventory_valuation.accumulate_inventory_periods
                    input.base_stock_units input.base_unit_cost opening periods ⦃ o1 =>
                    match o1 with
                    | none => True
                    | some acc =>
                        InvLoopInv input.base_stock_units input.base_unit_cost
                          input.opening_units.val input.opening_unit_cost.val
                          opening periods acc periods.val.length ⦄ := by
                unfold inventory_valuation.accumulate_inventory_periods
                have h0 : (0#usize).val = 0 := by decide
                exact iv_accumulate_loop_spec input.base_stock_units input.base_unit_cost
                  input.opening_units.val input.opening_unit_cost.val opening
                  periods hlen_le periods.val.length _ 0#usize (by omega)
                  (by rw [h0]; exact hinit)
              apply iv_bind_wp hacc_spec; intro o1 ho1
              cases o1 with
              | none =>
                simp only [WP.spec_ok]; exact ⟨hbc_pos, hoc_pos, hlen_pos, hlen_le, hrv⟩
              | some acc =>
                obtain ⟨_, hend_fifo, hend_ns, hend_res, hfifo_acc, hns_acc, htot_abs, hmax_abs,
                  hdip_eq, _, htri, hmax_le_tot, htot_le_mul, hpeak⟩ := ho1
                apply iv_bind_wp (acc_to_i128_spec acc.fifo_earnings_acc); intro o2 ho2
                cases o2 with
                | none =>
                  simp only [WP.spec_ok]; exact ⟨hbc_pos, hoc_pos, hlen_pos, hlen_le, hrv⟩
                | some cumulative_fifo_earnings =>
                  dsimp only at ho2; unfold accVal at ho2
                  apply iv_bind_wp (acc_to_i128_spec acc.normal_earnings_acc); intro o3 ho3
                  cases o3 with
                  | none =>
                    simp only [WP.spec_ok]; exact ⟨hbc_pos, hoc_pos, hlen_pos, hlen_le, hrv⟩
                  | some cumulative_normal_stock_earnings =>
                    dsimp only at ho3; unfold accVal at ho3
                    apply iv_bind_wp (iv_sub_i128_checked_spec
                      cumulative_fifo_earnings cumulative_normal_stock_earnings)
                    intro o4 ho4
                    cases o4 with
                    | none =>
                      simp only [WP.spec_ok]; exact ⟨hbc_pos, hoc_pos, hlen_pos, hlen_le, hrv⟩
                    | some cumulative_paper_inventory_profit =>
                      simp only [WP.spec_ok]
                      obtain ⟨hpk_lt, hpk_val, hpk_le, hpk_strict⟩ := hpeak hlen_pos
                      have htake_all : periods.val.take periods.val.length = periods.val :=
                        List.take_length
                      have hlast_idx : periods.val.length - 1 < periods.val.length := by omega
                      set last := periods.val[periods.val.length - 1]'hlast_idx
                      have hlast_some : periods.val[periods.val.length - 1]? = some last :=
                        List.getElem?_eq_getElem hlast_idx
                      have hsplit_len : ∃ m : ℕ, periods.val.length = m + 1 ∧ m = periods.val.length - 1 :=
                        ⟨periods.val.length - 1, by omega, rfl⟩
                      obtain ⟨m, hm_len, hm_eq⟩ := hsplit_len
                      have hlast_m : periods.val[m]? = some last := by rw [hm_eq]; exact hlast_some
                      have hend_fifo' : acc.ending_snapshot.fifo_value.val =
                          invFifoVal last.ending_units.val last.ending_unit_cost.val := by
                        rw [hm_len] at hend_fifo
                        dsimp only at hend_fifo
                        rw [hlast_m] at hend_fifo
                        exact hend_fifo
                      have hend_ns' : acc.ending_snapshot.normal_stock_value.val =
                          invNormalStockVal input.base_stock_units.val input.base_unit_cost.val
                            last.ending_units.val last.ending_unit_cost.val := by
                        rw [hm_len] at hend_ns
                        dsimp only at hend_ns
                        rw [hlast_m] at hend_ns
                        exact hend_ns
                      have hend_res' : acc.ending_snapshot.valuation_reserve.val =
                          invReserve input.base_stock_units.val input.base_unit_cost.val
                            last.ending_units.val last.ending_unit_cost.val := by
                        unfold invPrevReserve at hend_res
                        rw [hm_len] at hend_res
                        dsimp only at hend_res
                        rw [hlast_m] at hend_res
                        exact hend_res
                      refine ⟨hbc_pos, hoc_pos, hlen_pos, hlen_le, hrv,
                        by scalar_tac, hopen_fifo, hopen_ns, hopen_res,
                        ⟨last, hlast_some, hend_fifo', hend_ns', hend_res'⟩,
                        ?_, ?_, ho4, ?_, ?_, ?_, htri, hmax_le_tot, ?_,
                        hpk_lt, hpk_val, hpk_le, hpk_strict,
                        iv_i128_gt_zero_iff cumulative_paper_inventory_profit,
                        iv_i128_eq_zero_iff cumulative_paper_inventory_profit⟩
                      · rw [ho2, hfifo_acc, htake_all]
                      · rw [ho3, hns_acc, htake_all]
                      · rw [htot_abs, htake_all, hopen_res]
                      · rw [hmax_abs, htake_all, hopen_res]
                      · rw [hdip_eq, htake_all]
                      · have hpc : (Slice.len periods).val = periods.val.length := by scalar_tac
                        rw [hpc]; exact htot_le_mul

/-- **Theorem 2 (Valuation reserve and telescoping clean-surplus conservation)**.
    Opening and ending reserves equal the base-stock layer multiplied by the
    unit-cost spread over `base_unit_cost`; cumulative FIFO and normal-stock
    earnings telescope cleanly across all periods; and cumulative paper
    inventory profit equals `ending_valuation_reserve - opening_valuation_reserve`,
    independent of intermediate period prices and operating flows. -/
theorem inventory_valuation_reserve_and_clean_surplus_conservation
    (input : KernelInventoryValuationInput)
    (periods : Slice KernelInventoryPeriod)
    (a : KernelInventoryValuationAudit)
    (hok : evaluate_inventory_valuation input periods = ok (core.result.Result.Ok a)) :
    a.opening_valuation_reserve.val =
      (min input.opening_units.val input.base_stock_units.val : ℤ) *
        ((input.opening_unit_cost.val : ℤ) - (input.base_unit_cost.val : ℤ)) ∧
    (∃ last : KernelInventoryPeriod,
      periods.val[periods.val.length - 1]? = some last ∧
      a.ending_valuation_reserve.val =
        (min last.ending_units.val input.base_stock_units.val : ℤ) *
          ((last.ending_unit_cost.val : ℤ) - (input.base_unit_cost.val : ℤ))) ∧
    a.cumulative_paper_inventory_profit.val =
      a.ending_valuation_reserve.val - a.opening_valuation_reserve.val ∧
    a.cumulative_fifo_earnings.val - a.cumulative_normal_stock_earnings.val =
      a.ending_valuation_reserve.val - a.opening_valuation_reserve.val := by
  have hspec := evaluate_inventory_valuation_spec input periods
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, _, _, _, _, hof, hons, hores, ⟨last, hlast_eq, hef, hens, heres⟩,
    hcfifo, hcns, hcpaper, _⟩ := hspec
  have hores' : a.opening_valuation_reserve.val =
      (a.opening_fifo_inventory.val : ℤ) - (a.opening_normal_stock_inventory.val : ℤ) := by
    rw [hores, hof, hons]; rfl
  have heres' : a.ending_valuation_reserve.val =
      (a.ending_fifo_inventory.val : ℤ) - (a.ending_normal_stock_inventory.val : ℤ) := by
    rw [heres, hef, hens]; rfl
  have hdiff : a.cumulative_fifo_earnings.val - a.cumulative_normal_stock_earnings.val =
      a.ending_valuation_reserve.val - a.opening_valuation_reserve.val := by
    rw [hcfifo, hcns, hores', heres']; ring
  refine ⟨?_, ⟨last, hlast_eq, ?_⟩, ?_, hdiff⟩
  · rw [hores, invReserve_eq_base_layer_diff]
  · rw [heres, invReserve_eq_base_layer_diff]
  · rw [hcpaper, hdiff]

/-- **Theorem 3 (Rising-market paper-profit overstatement law)**.
    When normal base stock is positive and maintained at opening and ending
    dates (`base_stock_units ≤ opening_units` and `base_stock_units ≤ last.ending_units`)
    and ending unit cost strictly exceeds opening unit cost, FIFO strictly
    overstates cumulative earnings by `base_stock_units * (ending_cost - opening_cost)`,
    setting `fifo_overstates_cumulative = true` and `cycle_self_canceled = false`. -/
theorem inventory_valuation_rising_market_paper_profit_law
    (input : KernelInventoryValuationInput)
    (periods : Slice KernelInventoryPeriod)
    (a : KernelInventoryValuationAudit)
    (last : KernelInventoryPeriod)
    (hok : evaluate_inventory_valuation input periods = ok (core.result.Result.Ok a))
    (hlast : periods.val[periods.val.length - 1]? = some last)
    (hbs_pos : 0 < input.base_stock_units.val)
    (hopen_ge : input.base_stock_units.val ≤ input.opening_units.val)
    (hend_ge : input.base_stock_units.val ≤ last.ending_units.val)
    (hrise : input.opening_unit_cost.val < last.ending_unit_cost.val) :
    a.cumulative_paper_inventory_profit.val =
      (input.base_stock_units.val : ℤ) *
        ((last.ending_unit_cost.val : ℤ) - (input.opening_unit_cost.val : ℤ)) ∧
    0 < a.cumulative_paper_inventory_profit.val ∧
    a.cumulative_normal_stock_earnings.val < a.cumulative_fifo_earnings.val ∧
    a.fifo_overstates_cumulative = true ∧
    a.cycle_self_canceled = false := by
  have hcons := inventory_valuation_reserve_and_clean_surplus_conservation input periods a hok
  have hspec := evaluate_inventory_valuation_spec input periods
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hores, ⟨last', hlast', heres⟩, hcpaper, hdiff⟩ := hcons
  have hlast_eq : last' = last := Option.some.inj (hlast'.symm.trans hlast)
  rw [hlast_eq] at heres
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hover_iff, hcancel_iff⟩ :=
    hspec
  have hmin_open : (min input.opening_units.val input.base_stock_units.val : ℤ) =
      (input.base_stock_units.val : ℤ) := by
    have : min input.opening_units.val input.base_stock_units.val = input.base_stock_units.val :=
      Nat.min_eq_right hopen_ge
    exact_mod_cast this
  have hmin_end : (min last.ending_units.val input.base_stock_units.val : ℤ) =
      (input.base_stock_units.val : ℤ) := by
    have : min last.ending_units.val input.base_stock_units.val = input.base_stock_units.val :=
      Nat.min_eq_right hend_ge
    exact_mod_cast this
  have hformula :
      a.cumulative_paper_inventory_profit.val =
        (input.base_stock_units.val : ℤ) *
          ((last.ending_unit_cost.val : ℤ) - (input.opening_unit_cost.val : ℤ)) := by
    rw [hcpaper, heres, hores, hmin_open, hmin_end]; ring
  have hpos : 0 < a.cumulative_paper_inventory_profit.val := by
    rw [hformula]; exact mul_pos (by omega) (by omega)
  refine ⟨hformula, hpos, by omega, hover_iff.mpr hpos, ?_⟩
  cases hc : a.cycle_self_canceled
  · rfl
  · have := hcancel_iff.mp hc; omega

/-- **Theorem 4 (Full price-cycle self-cancellation law)**.
    Whenever opening and ending inventory hold at least the normal base stock
    and ending unit cost returns to opening unit cost, the ending valuation
    reserve equals the opening reserve, cumulative FIFO and normal-stock
    earnings coincide exactly, cumulative paper profit vanishes, and
    `cycle_self_canceled = true` regardless of intermediate price swings. -/
theorem inventory_valuation_full_cycle_self_cancellation_law
    (input : KernelInventoryValuationInput)
    (periods : Slice KernelInventoryPeriod)
    (a : KernelInventoryValuationAudit)
    (last : KernelInventoryPeriod)
    (hok : evaluate_inventory_valuation input periods = ok (core.result.Result.Ok a))
    (hlast : periods.val[periods.val.length - 1]? = some last)
    (hopen_ge : input.base_stock_units.val ≤ input.opening_units.val)
    (hend_ge : input.base_stock_units.val ≤ last.ending_units.val)
    (hret : last.ending_unit_cost.val = input.opening_unit_cost.val) :
    a.ending_valuation_reserve.val = a.opening_valuation_reserve.val ∧
    a.cumulative_fifo_earnings.val = a.cumulative_normal_stock_earnings.val ∧
    a.cumulative_paper_inventory_profit.val = 0 ∧
    a.fifo_overstates_cumulative = false ∧
    a.cycle_self_canceled = true := by
  have hcons := inventory_valuation_reserve_and_clean_surplus_conservation input periods a hok
  have hspec := evaluate_inventory_valuation_spec input periods
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hores, ⟨last', hlast', heres⟩, hcpaper, hdiff⟩ := hcons
  have hlast_eq : last' = last := Option.some.inj (hlast'.symm.trans hlast)
  rw [hlast_eq] at heres
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hover_iff, hcancel_iff⟩ :=
    hspec
  have hres_eq : a.ending_valuation_reserve.val = a.opening_valuation_reserve.val := by
    have hmo : (min input.opening_units.val input.base_stock_units.val : ℤ) =
        (input.base_stock_units.val : ℤ) := by
      have : min input.opening_units.val input.base_stock_units.val = input.base_stock_units.val :=
        Nat.min_eq_right hopen_ge
      exact_mod_cast this
    have hme : (min last.ending_units.val input.base_stock_units.val : ℤ) =
        (input.base_stock_units.val : ℤ) := by
      have : min last.ending_units.val input.base_stock_units.val = input.base_stock_units.val :=
        Nat.min_eq_right hend_ge
      exact_mod_cast this
    rw [heres, hores, hmo, hme, hret]
  have hp0 : a.cumulative_paper_inventory_profit.val = 0 := by rw [hcpaper, hres_eq]; ring
  refine ⟨hres_eq, by omega, hp0, ?_, hcancel_iff.mpr hp0⟩
  cases ho : a.fifo_overstates_cumulative
  · rfl
  · have := hover_iff.mp ho; omega

/-- **Theorem 5 (Base-stock liquidation reserve-release law)**.
    When a company starts with full base stock at a market cost strictly above
    `base_unit_cost` and liquidates ending inventory below `base_stock_units`
    at that same unit cost, the normal-stock method releases deferred reserve
    into income: cumulative normal-stock earnings strictly exceed FIFO earnings
    by `(base_stock_units - ending_units) * (opening_unit_cost - base_unit_cost)`,
    at least one base-stock dip period is recorded, and `fifo_overstates_cumulative`
    and `cycle_self_canceled` are both false. -/
theorem inventory_valuation_base_stock_liquidation_release_law
    (input : KernelInventoryValuationInput)
    (periods : Slice KernelInventoryPeriod)
    (a : KernelInventoryValuationAudit)
    (last : KernelInventoryPeriod)
    (hok : evaluate_inventory_valuation input periods = ok (core.result.Result.Ok a))
    (hlast : periods.val[periods.val.length - 1]? = some last)
    (hopen_ge : input.base_stock_units.val ≤ input.opening_units.val)
    (hdip : last.ending_units.val < input.base_stock_units.val)
    (habove : input.base_unit_cost.val < input.opening_unit_cost.val)
    (hcost_eq : last.ending_unit_cost.val = input.opening_unit_cost.val) :
    a.ending_valuation_reserve.val < a.opening_valuation_reserve.val ∧
    a.cumulative_paper_inventory_profit.val =
      -(((input.base_stock_units.val - last.ending_units.val : ℕ) : ℤ) *
        ((input.opening_unit_cost.val : ℤ) - (input.base_unit_cost.val : ℤ))) ∧
    a.cumulative_fifo_earnings.val < a.cumulative_normal_stock_earnings.val ∧
    0 < a.base_stock_dip_period_count.val ∧
    a.fifo_overstates_cumulative = false ∧
    a.cycle_self_canceled = false := by
  have hcons := inventory_valuation_reserve_and_clean_surplus_conservation input periods a hok
  have hspec := evaluate_inventory_valuation_spec input periods
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hores, ⟨last', hlast', heres⟩, hcpaper, hdiff⟩ := hcons
  have hlast_eq : last' = last := Option.some.inj (hlast'.symm.trans hlast)
  rw [hlast_eq] at heres
  obtain ⟨_, _, hlen_pos, _, _, _, _, _, _, _, _, _, _, _, _, hdip_eq,
    _, _, _, _, _, _, _, hover_iff, hcancel_iff⟩ := hspec
  have hmin_open : (min input.opening_units.val input.base_stock_units.val : ℤ) =
      (input.base_stock_units.val : ℤ) := by
    have : min input.opening_units.val input.base_stock_units.val = input.base_stock_units.val :=
      Nat.min_eq_right hopen_ge
    exact_mod_cast this
  have hmin_end : (min last.ending_units.val input.base_stock_units.val : ℤ) =
      (last.ending_units.val : ℤ) := by
    have : min last.ending_units.val input.base_stock_units.val = last.ending_units.val :=
      Nat.min_eq_left (le_of_lt hdip)
    exact_mod_cast this
  have hformula :
      a.cumulative_paper_inventory_profit.val =
        -(((input.base_stock_units.val - last.ending_units.val : ℕ) : ℤ) *
          ((input.opening_unit_cost.val : ℤ) - (input.base_unit_cost.val : ℤ))) := by
    rw [hcpaper, heres, hores, hmin_open, hmin_end, hcost_eq]
    have hsub : ((input.base_stock_units.val - last.ending_units.val : ℕ) : ℤ) =
        (input.base_stock_units.val : ℤ) - (last.ending_units.val : ℤ) := by omega
    rw [hsub]; ring
  have hneg : a.cumulative_paper_inventory_profit.val < 0 := by
    rw [hformula]
    have hpos : 0 < ((input.base_stock_units.val - last.ending_units.val : ℕ) : ℤ) *
        ((input.opening_unit_cost.val : ℤ) - (input.base_unit_cost.val : ℤ)) :=
      mul_pos (by omega) (by omega)
    omega
  have hdip_pos : 0 < a.base_stock_dip_period_count.val := by
    rw [hdip_eq]
    have hlast_idx : periods.val.length - 1 < periods.val.length := by omega
    have htake : periods.val = periods.val.take ((periods.val.length - 1) + 1) := by
      have : (periods.val.length - 1) + 1 = periods.val.length := by omega
      rw [this, List.take_length]
    rw [htake, invDipCount_take_succ input.base_stock_units.val periods.val (periods.val.length - 1) hlast_idx]
    have hget : periods.val[periods.val.length - 1]'hlast_idx = last := by
      have := List.getElem?_eq_getElem hlast_idx
      exact Option.some.inj (this.symm.trans hlast)
    rw [hget, if_pos hdip]; omega
  refine ⟨by omega, hformula, by omega, hdip_pos, ?_, ?_⟩
  · cases ho : a.fifo_overstates_cumulative
    · rfl
    · have := hover_iff.mp ho; omega
  · cases hc : a.cycle_self_canceled
    · rfl
    · have := hcancel_iff.mp hc; omega

/-- **Theorem 6 (`L1`/`L_inf` period distortion bounds and first-peak attainment)**.
    Cumulative paper profit magnitude is bounded by total absolute period paper
    profit; `max_abs_period_paper_profit` lies between `total / period_count`
    and `total`; and `peak_distortion_period_index` is the first period in
    `0..period_count` attaining the maximum absolute period paper profit. -/
theorem inventory_valuation_distortion_l1_linf_bound_and_attainment
    (input : KernelInventoryValuationInput)
    (periods : Slice KernelInventoryPeriod)
    (a : KernelInventoryValuationAudit)
    (hok : evaluate_inventory_valuation input periods = ok (core.result.Result.Ok a)) :
    a.cumulative_paper_inventory_profit.val.natAbs ≤ a.total_abs_period_paper_profit.val ∧
    a.max_abs_period_paper_profit.val ≤ a.total_abs_period_paper_profit.val ∧
    a.total_abs_period_paper_profit.val ≤
      a.period_count.val * a.max_abs_period_paper_profit.val ∧
    a.peak_distortion_period_index.val < a.period_count.val ∧
    (invPeriodPaper input.base_stock_units.val input.base_unit_cost.val
      input.opening_units.val input.opening_unit_cost.val
      periods.val a.peak_distortion_period_index.val).natAbs =
        a.max_abs_period_paper_profit.val ∧
    (∀ j : ℕ, j < a.period_count.val →
      (invPeriodPaper input.base_stock_units.val input.base_unit_cost.val
        input.opening_units.val input.opening_unit_cost.val
        periods.val j).natAbs ≤ a.max_abs_period_paper_profit.val) ∧
    (∀ j : ℕ, j < a.peak_distortion_period_index.val →
      (invPeriodPaper input.base_stock_units.val input.base_unit_cost.val
        input.opening_units.val input.opening_unit_cost.val
        periods.val j).natAbs < a.max_abs_period_paper_profit.val) := by
  have hcons := inventory_valuation_reserve_and_clean_surplus_conservation input periods a hok
  have hspec := evaluate_inventory_valuation_spec input periods
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, hcpaper, _⟩ := hcons
  obtain ⟨_, _, _, _, _, hpc, _, _, _, _, _, _, _, _, _, _,
    htri, hmax_le, htot_le, hpk_lt, hpk_val, hpk_le, hpk_strict, _, _⟩ := hspec
  rw [← hpc] at hpk_lt hpk_le
  exact ⟨by rw [hcpaper]; exact htri, hmax_le, htot_le, hpk_lt, hpk_val, hpk_le, hpk_strict⟩

private theorem invTotalAbsPaper_zero_base (baseCost : ℕ) (l : List KernelInventoryPeriod) :
    invTotalAbsPaper 0 baseCost 0 l = 0 := by
  induction l with
  | nil => simp [invTotalAbsPaper]
  | cons p ps ih =>
    have hr : invReserve 0 baseCost p.ending_units.val p.ending_unit_cost.val = 0 := by
      rw [invReserve_eq_base_layer_diff]; simp
    simp [invTotalAbsPaper, hr, ih]

private theorem invMaxAbsPaper_zero_base (baseCost : ℕ) (l : List KernelInventoryPeriod) :
    invMaxAbsPaper 0 baseCost 0 l = 0 := by
  induction l with
  | nil => simp [invMaxAbsPaper]
  | cons p ps ih =>
    have hr : invReserve 0 baseCost p.ending_units.val p.ending_unit_cost.val = 0 := by
      rw [invReserve_eq_base_layer_diff]; simp
    simp [invMaxAbsPaper, hr, ih]

private theorem invDipCount_zero_base (l : List KernelInventoryPeriod) :
    invDipCount 0 l = 0 := by
  induction l with
  | nil => simp [invDipCount]
  | cons p ps ih => simp [invDipCount, ih]

/-- **Theorem 7 (Zero base-stock collapse identity)**.
    When `base_stock_units = 0`, the normal-stock method collapses identically
    to FIFO: opening and ending inventories coincide, reserves and all period
    and cumulative paper profits vanish, peak index and dip count are zero,
    `fifo_overstates_cumulative = false`, and `cycle_self_canceled = true`. -/
theorem inventory_valuation_zero_base_stock_collapse_identity
    (input : KernelInventoryValuationInput)
    (periods : Slice KernelInventoryPeriod)
    (a : KernelInventoryValuationAudit)
    (hok : evaluate_inventory_valuation input periods = ok (core.result.Result.Ok a))
    (hbs0 : input.base_stock_units.val = 0) :
    a.opening_normal_stock_inventory.val = a.opening_fifo_inventory.val ∧
    a.ending_normal_stock_inventory.val = a.ending_fifo_inventory.val ∧
    a.opening_valuation_reserve.val = 0 ∧
    a.ending_valuation_reserve.val = 0 ∧
    a.cumulative_normal_stock_earnings.val = a.cumulative_fifo_earnings.val ∧
    a.cumulative_paper_inventory_profit.val = 0 ∧
    a.total_abs_period_paper_profit.val = 0 ∧
    a.max_abs_period_paper_profit.val = 0 ∧
    a.peak_distortion_period_index.val = 0 ∧
    a.base_stock_dip_period_count.val = 0 ∧
    a.fifo_overstates_cumulative = false ∧
    a.cycle_self_canceled = true := by
  have hcons := inventory_valuation_reserve_and_clean_surplus_conservation input periods a hok
  have hspec := evaluate_inventory_valuation_spec input periods
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hores, ⟨last, _, heres⟩, hcpaper, hdiff⟩ := hcons
  obtain ⟨_, _, _, _, _, _, hof, hons, _, ⟨last', _, hef, hens, _⟩,
    _, _, _, htot, hmax, hdip, _, _, _, _, _, _, hpk_strict, hover_iff, hcancel_iff⟩ := hspec
  have hores0 : a.opening_valuation_reserve.val = 0 := by rw [hores, hbs0]; simp
  have heres0 : a.ending_valuation_reserve.val = 0 := by rw [heres, hbs0]; simp
  have hp0 : a.cumulative_paper_inventory_profit.val = 0 := by rw [hcpaper, heres0, hores0]; simp
  have htot0 : a.total_abs_period_paper_profit.val = 0 := by
    rw [htot, hbs0, hores0, invTotalAbsPaper_zero_base]
  have hmax0 : a.max_abs_period_paper_profit.val = 0 := by
    rw [hmax, hbs0, hores0, invMaxAbsPaper_zero_base]
  have hdip0 : a.base_stock_dip_period_count.val = 0 := by
    rw [hdip, hbs0, invDipCount_zero_base]
  have hpk0 : a.peak_distortion_period_index.val = 0 := by
    by_contra hne
    have hlt := hpk_strict 0 (by omega)
    rw [hmax0] at hlt; omega
  have hopen_eq : a.opening_normal_stock_inventory.val = a.opening_fifo_inventory.val := by
    rw [hons, hof, hbs0]; unfold invNormalStockVal invFifoVal; simp
  have hend_eq : a.ending_normal_stock_inventory.val = a.ending_fifo_inventory.val := by
    rw [hens, hef, hbs0]; unfold invNormalStockVal invFifoVal; simp
  refine ⟨hopen_eq, hend_eq, hores0, heres0, by omega, hp0, htot0, hmax0, hpk0, hdip0, ?_, hcancel_iff.mpr hp0⟩
  cases ho : a.fifo_overstates_cumulative
  · rfl
  · have := hover_iff.mp ho; omega

/-- **Theorem 8 (Ending unit-cost monotonicity of reserves and paper profits)**.
    Holding the opening parameters and final ending unit quantity fixed, a
    higher ending unit cost weakly increases ending FIFO inventory, ending
    normal-stock inventory, ending valuation reserve, and cumulative paper
    inventory profit, and preserves `fifo_overstates_cumulative`; when both
    `base_stock_units` and ending units are positive, a strictly higher ending
    unit cost strictly increases both ending reserve and cumulative paper profit. -/
theorem inventory_valuation_ending_cost_monotonicity
    (input : KernelInventoryValuationInput)
    (periods1 periods2 : Slice KernelInventoryPeriod)
    (a1 a2 : KernelInventoryValuationAudit)
    (last1 last2 : KernelInventoryPeriod)
    (hok1 : evaluate_inventory_valuation input periods1 = ok (core.result.Result.Ok a1))
    (hok2 : evaluate_inventory_valuation input periods2 = ok (core.result.Result.Ok a2))
    (hlast1 : periods1.val[periods1.val.length - 1]? = some last1)
    (hlast2 : periods2.val[periods2.val.length - 1]? = some last2)
    (hunits : last1.ending_units.val = last2.ending_units.val)
    (hcost_le : last1.ending_unit_cost.val ≤ last2.ending_unit_cost.val) :
    a1.ending_fifo_inventory.val ≤ a2.ending_fifo_inventory.val ∧
    a1.ending_normal_stock_inventory.val ≤ a2.ending_normal_stock_inventory.val ∧
    a1.ending_valuation_reserve.val ≤ a2.ending_valuation_reserve.val ∧
    a1.cumulative_paper_inventory_profit.val ≤ a2.cumulative_paper_inventory_profit.val ∧
    (a1.fifo_overstates_cumulative = true → a2.fifo_overstates_cumulative = true) ∧
    (0 < input.base_stock_units.val → 0 < last1.ending_units.val →
      last1.ending_unit_cost.val < last2.ending_unit_cost.val →
      a1.ending_valuation_reserve.val < a2.ending_valuation_reserve.val ∧
      a1.cumulative_paper_inventory_profit.val < a2.cumulative_paper_inventory_profit.val) := by
  have hcons1 := inventory_valuation_reserve_and_clean_surplus_conservation input periods1 a1 hok1
  have hcons2 := inventory_valuation_reserve_and_clean_surplus_conservation input periods2 a2 hok2
  have hspec1 := evaluate_inventory_valuation_spec input periods1
  have hspec2 := evaluate_inventory_valuation_spec input periods2
  rw [hok1, WP.spec_ok] at hspec1
  rw [hok2, WP.spec_ok] at hspec2
  obtain ⟨hores1, ⟨l1', hl1', heres1⟩, hcp1, _⟩ := hcons1
  obtain ⟨hores2, ⟨l2', hl2', heres2⟩, hcp2, _⟩ := hcons2
  have hl1_eq : l1' = last1 := Option.some.inj (hl1'.symm.trans hlast1)
  have hl2_eq : l2' = last2 := Option.some.inj (hl2'.symm.trans hlast2)
  rw [hl1_eq] at heres1
  rw [hl2_eq] at heres2
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨l1'', hl1'', hef1, hens1, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hover1, _⟩ := hspec1
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨l2'', hl2'', hef2, hens2, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hover2, _⟩ := hspec2
  have hl1''_eq : l1'' = last1 := Option.some.inj (hl1''.symm.trans hlast1)
  have hl2''_eq : l2'' = last2 := Option.some.inj (hl2''.symm.trans hlast2)
  rw [hl1''_eq] at hef1 hens1
  rw [hl2''_eq] at hef2 hens2
  have hores_eq : a1.opening_valuation_reserve.val = a2.opening_valuation_reserve.val := by
    rw [hores1, hores2]
  have hfifo_le : a1.ending_fifo_inventory.val ≤ a2.ending_fifo_inventory.val := by
    rw [hef1, hef2]; unfold invFifoVal; rw [hunits]; exact Nat.mul_le_mul_left _ hcost_le
  have hns_le : a1.ending_normal_stock_inventory.val ≤ a2.ending_normal_stock_inventory.val := by
    rw [hens1, hens2]; unfold invNormalStockVal; rw [hunits]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost_le) _
  have hres_le : a1.ending_valuation_reserve.val ≤ a2.ending_valuation_reserve.val := by
    rw [heres1, heres2, hunits]
    have hnn : (0 : ℤ) ≤ (min last2.ending_units.val input.base_stock_units.val : ℤ) := by omega
    exact mul_le_mul_of_nonneg_left (by omega) hnn
  have hcp_le : a1.cumulative_paper_inventory_profit.val ≤ a2.cumulative_paper_inventory_profit.val := by
    rw [hcp1, hcp2, hores_eq]; omega
  refine ⟨hfifo_le, hns_le, hres_le, hcp_le, ?_, ?_⟩
  · intro ho1; apply hover2.mpr; have := hover1.mp ho1; omega
  · intro hbs_pos hu_pos hcost_lt
    have hmin_pos : (0 : ℤ) < (min last2.ending_units.val input.base_stock_units.val : ℤ) := by omega
    have hres_lt : a1.ending_valuation_reserve.val < a2.ending_valuation_reserve.val := by
      rw [heres1, heres2, hunits]
      exact mul_lt_mul_of_pos_left (by omega) hmin_pos
    exact ⟨hres_lt, by rw [hcp1, hcp2, hores_eq]; omega⟩

end SecurityAnalysis
