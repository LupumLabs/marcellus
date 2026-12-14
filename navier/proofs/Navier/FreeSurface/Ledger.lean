import Navier.FreeSurfaceSource.Funs

/-! Exact replacement arithmetic and the bounded source ring update. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceSource

namespace Navier.FreeSurface.Ledger

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def Replacement (total old new : Std.U128)
    (reply : core.result.Result Std.U128 free_surface.Error) : Prop :=
  match reply with
  | .Ok returned => old.val ≤ total.val ∧ returned.val + old.val = total.val + new.val
  | .Err error => error = .Arithmetic ∧
      (total.val < old.val ∨ 2 ^ 128 ≤ total.val - old.val + new.val)

theorem replace_exact (total old new : Std.U128) :
    ∃ reply, free_surface.ledger.replace total old new = ok reply ∧
      Replacement total old new reply := by
  have subSpec := Std.U128.checked_sub_bv_spec total old
  cases subtracted : Std.U128.checked_sub total old with
  | none =>
    simp only [subtracted] at subSpec
    exact ⟨.Err .Arithmetic, by simp [free_surface.ledger.replace, subtracted, lift],
      rfl, Or.inl (by omega)⟩
  | some retained =>
    simp only [subtracted] at subSpec
    have addSpec := Std.U128.checked_add_bv_spec retained new
    cases added : Std.U128.checked_add retained new with
    | none =>
      simp only [added, Std.U128.max_eq] at addSpec
      exact ⟨.Err .Arithmetic,
        by simp [free_surface.ledger.replace, subtracted, added, lift, bind_tc_ok],
        rfl, Or.inr (by omega)⟩
    | some returned =>
      simp only [added] at addSpec
      exact ⟨.Ok returned,
        by simp [free_surface.ledger.replace, subtracted, added, lift, bind_tc_ok],
        by omega, by omega⟩

theorem replace_total (total old new : Std.U128) (contained : old.val ≤ total.val)
    (bounded : total.val - old.val + new.val < 2 ^ 128) :
    ∃ returned, free_surface.ledger.replace total old new = ok (.Ok returned) ∧
      returned.val + old.val = total.val + new.val := by
  obtain ⟨reply, actual, meaning⟩ := replace_exact total old new
  cases reply with
  | Ok returned => exact ⟨returned, actual, meaning.2⟩
  | Err error =>
    rcases meaning.2 with impossible | impossible <;> omega

def ChargeBound (charge : free_surface.CellCharge) : Prop :=
  charge.forcing_squared.val ≤ 36877368136023967 ∧
  charge.residual_squared.val ≤ 199424442726489 ∧
  charge.kinematic.val ≤ 830572410819 ∧
  charge.jump.val ≤ 32753539334144 * charge.events.val ∧
  charge.events.val ≤ 1

theorem chart_charge_bound (chart : free_surface.Chart) (swap : Bool) :
    ∃ charge, free_surface.profile.Chart.charge chart swap = ok charge ∧ ChargeBound charge := by
  cases chart <;> cases swap <;>
    simp [free_surface.profile.Chart.charge, free_surface.profile.EVENT_JUMP_Q64, ChargeBound]

theorem uniform_template_caps (cells events forcing residual kinematic jump : ℕ)
    (window : cells ≤ 513) (eventLimit : events ≤ 4)
    (forcingBound : forcing ≤ cells * 36877368136023967)
    (residualBound : residual ≤ cells * 199424442726489)
    (kinematicBound : kinematic ≤ cells * 830572410819)
    (jumpBound : jump ≤ events * 32753539334144) :
    forcing ≤ 19342813113834066795 ∧ residual ≤ 123794003928538027 ∧
      kinematic ≤ 2029141848108050 ∧ jump ≤ 1291272085159668 := by
  omega

theorem install_total (before : free_surface.ledger.Ledger)
    (charge : free_surface.CellCharge) (totals : free_surface.LedgerTotals)
    (position : before.position.val < 513) :
    ∃ after, free_surface.ledger.Ledger.install before charge totals = ok after ∧
      after.ring = before.ring.set before.position charge ∧ after.totals = totals ∧
      after.position.val = (before.position.val + 1) % 513 ∧ after.position.val < 513 := by
  obtain ⟨⟨old, back⟩, indexed, _, callback⟩ := spec_imp_exists
    (Array.index_mut_usize_spec before.ring before.position (by simpa using position))
  have last : free_surface.WINDOW_CELLS - 1#usize = ok 512#usize := by
    unfold free_surface.WINDOW_CELLS
    obtain ⟨last, actual, value⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := 513#usize) (y := 1#usize) (by scalar_tac))
    have same : last = 512#usize := by scalar_tac
    simpa only [same] using actual
  by_cases final : before.position = 512#usize
  · refine ⟨⟨before.ring.set before.position charge, 0#usize, totals⟩, ?_, rfl, rfl, ?_, by change (0#usize).val < 513; decide⟩
    · simp only [free_surface.ledger.Ledger.install, indexed, callback, last, bind_tc_ok,
        if_pos final]
      rfl
    · have value : before.position.val = 512 := by scalar_tac
      simp [value]
  · obtain ⟨next, incremented, value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := before.position) (y := 1#usize) (by scalar_tac))
    have nextValue : next.val = before.position.val + 1 := by
      simpa only [show (1#usize).val = 1 from rfl] using value
    have nextBound : before.position.val + 1 < 513 := by
      have notLast : before.position.val ≠ 512 := by
        intro same
        apply final
        scalar_tac
      omega
    refine ⟨⟨before.ring.set before.position charge, next, totals⟩, ?_, rfl, rfl, ?_, ?_⟩
    · simp only [free_surface.ledger.Ledger.install, indexed, callback, last, if_neg final,
        incremented, bind_tc_ok]
      rfl
    · rw [nextValue, Nat.mod_eq_of_lt nextBound]
    · change next.val < 513
      omega

theorem map_sum_set {α : Type} (values : List α) (measure : α → ℕ)
    (index : ℕ) (replacement : α) (bound : index < values.length) :
    ((values.set index replacement).map measure).sum + measure values[index] =
      (values.map measure).sum + measure replacement := by
  induction values generalizing index with
  | nil => simp at bound
  | cons first rest induction =>
    cases index with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]
      omega
    | succ index =>
      have smaller : index < rest.length := by simpa using bound
      have result := induction index smaller
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

inductive Field where
  | forcing | residual | kinematic | jump | events

def chargeValue : Field → free_surface.CellCharge → ℕ
  | .forcing, charge => charge.forcing_squared.val
  | .residual, charge => charge.residual_squared.val
  | .kinematic, charge => charge.kinematic.val
  | .jump, charge => charge.jump.val
  | .events, charge => charge.events.val

def totalValue : Field → free_surface.LedgerTotals → ℕ
  | .forcing, totals => totals.forcing_squared.val
  | .residual, totals => totals.residual_squared.val
  | .kinematic, totals => totals.kinematic.val
  | .jump, totals => totals.jump.val
  | .events, totals => totals.events.val

def sum (field : Field) (values : List free_surface.CellCharge) : ℕ :=
  (values.map (chargeValue field)).sum

def Consistent (ledger : free_surface.ledger.Ledger) : Prop :=
  ∀ field, totalValue field ledger.totals = sum field ledger.ring.val

def Bounded (ledger : free_surface.ledger.Ledger) : Prop :=
  ledger.position.val < 513 ∧ Consistent ledger ∧
    (∀ charge ∈ ledger.ring.val, ChargeBound charge) ∧ sum .events ledger.ring.val ≤ 4

def nextRing (ledger : free_surface.ledger.Ledger) (charge : free_surface.CellCharge) :=
  ledger.ring.set ledger.position charge

private theorem member_le_sum {α : Type} (values : List α) (measure : α → ℕ)
    (index : ℕ) (bound : index < values.length) :
    measure values[index] ≤ (values.map measure).sum := by
  induction values generalizing index with
  | nil => simp at bound
  | cons first rest induction =>
    cases index with
    | zero => simp
    | succ index =>
      have smaller : index < rest.length := by simpa using bound
      have result := induction index smaller
      simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
      omega

private theorem all_set {α : Type} (predicate : α → Prop) (values : List α)
    (index : ℕ) (replacement : α) (old : ∀ value ∈ values, predicate value)
    (new : predicate replacement) : ∀ value ∈ values.set index replacement, predicate value := by
  induction values generalizing index with
  | nil => simp
  | cons first rest induction =>
    cases index with
    | zero =>
      simpa only [List.set_cons_zero, List.mem_cons, forall_eq_or_imp] using
        (show predicate replacement ∧ ∀ value ∈ rest, predicate value from
          ⟨new, fun value member => old value (List.mem_cons_of_mem first member)⟩)
    | succ index =>
      simp only [List.set_cons_succ, List.mem_cons, forall_eq_or_imp]
      exact ⟨old first (by simp), induction index
        (fun value member => old value (List.mem_cons_of_mem first member))⟩

private theorem sum_bound {α : Type} (values : List α) (measure : α → ℕ) (cap : ℕ)
    (bounded : ∀ value ∈ values, measure value ≤ cap) :
    (values.map measure).sum ≤ values.length * cap := by
  induction values with
  | nil => simp
  | cons first rest induction =>
    have firstBound := bounded first (by simp)
    have restBound := induction (fun value member => bounded value (List.mem_cons_of_mem first member))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem jump_bound (values : List free_surface.CellCharge)
    (bounded : ∀ charge ∈ values, ChargeBound charge) :
    sum .jump values ≤ sum .events values * 32753539334144 := by
  induction values with
  | nil => simp [sum]
  | cons first rest induction =>
    have firstBound := (bounded first (by simp)).2.2.2.1
    have restBound := induction (fun value member => bounded value (List.mem_cons_of_mem first member))
    simp only [sum, List.map_cons, List.sum_cons, chargeValue] at *
    omega

theorem ring_caps (ring : Array free_surface.CellCharge 513#usize)
    (bounded : ∀ charge ∈ ring.val, ChargeBound charge) (events : sum .events ring.val ≤ 4) :
    sum .forcing ring.val ≤ 19342813113834066795 ∧
    sum .residual ring.val ≤ 123794003928538027 ∧
    sum .kinematic ring.val ≤ 2029141848108050 ∧
    sum .jump ring.val ≤ 1291272085159668 := by
  have forcing := sum_bound ring.val (chargeValue .forcing) 36877368136023967
    (fun charge member => (bounded charge member).1)
  have residual := sum_bound ring.val (chargeValue .residual) 199424442726489
    (fun charge member => (bounded charge member).2.1)
  have kinematic := sum_bound ring.val (chargeValue .kinematic) 830572410819
    (fun charge member => (bounded charge member).2.2.1)
  exact uniform_template_caps 513 (sum .events ring.val) _ _ _ _ (by omega) events
    (by simpa only [sum, ring.property, show (513#usize).val = 513 from rfl] using forcing)
    (by simpa only [sum, ring.property, show (513#usize).val = 513 from rfl] using residual)
    (by simpa only [sum, ring.property, show (513#usize).val = 513 from rfl] using kinematic)
    (jump_bound ring.val bounded)

theorem next_ring_caps (before : free_surface.ledger.Ledger) (charge : free_surface.CellCharge)
    (bounded : Bounded before) (new : ChargeBound charge)
    (events : sum .events (nextRing before charge).val ≤ 4) :
    (∀ value ∈ (nextRing before charge).val, ChargeBound value) ∧
      sum .forcing (nextRing before charge).val ≤ 19342813113834066795 ∧
      sum .residual (nextRing before charge).val ≤ 123794003928538027 ∧
      sum .kinematic (nextRing before charge).val ≤ 2029141848108050 ∧
      sum .jump (nextRing before charge).val ≤ 1291272085159668 := by
  have all : ∀ value ∈ (nextRing before charge).val, ChargeBound value := by
    exact all_set ChargeBound before.ring.val before.position.val charge bounded.2.2.1 new
  exact ⟨all, ring_caps _ all events⟩

private theorem replace_ring (before : free_surface.ledger.Ledger)
    (charge old : free_surface.CellCharge) (field : Field) (total previous incoming : Std.U128)
    (position : before.position.val < 513) (consistent : Consistent before)
    (selected : old = before.ring.val[before.position.val]'(by simpa using position))
    (totalEq : total.val = totalValue field before.totals)
    (previousEq : previous.val = chargeValue field old)
    (incomingEq : incoming.val = chargeValue field charge)
    (bounded : sum field (nextRing before charge).val < 2 ^ 128) :
    ∃ value, free_surface.ledger.replace total previous incoming = ok (.Ok value) ∧
      value.val = sum field (nextRing before charge).val := by
  have contains := member_le_sum before.ring.val (chargeValue field) before.position.val
    (by simpa using position)
  have update := map_sum_set before.ring.val (chargeValue field) before.position.val charge
    (by simpa using position)
  have totalMeaning : total.val = sum field before.ring.val := (totalEq.trans (consistent field))
  have oldMeaning : previous.val = chargeValue field
      (before.ring.val[before.position.val]'(by simpa using position)) := by rw [previousEq, selected]
  have replacementMeaning : sum field (nextRing before charge).val + previous.val =
      total.val + incoming.val := by
    simpa only [nextRing, Array.set_val_eq, sum, oldMeaning, totalMeaning, incomingEq] using update
  have contained : previous.val ≤ total.val := by
    simpa only [oldMeaning, totalMeaning, sum] using contains
  have replacementValue : total.val - previous.val + incoming.val =
      sum field (nextRing before charge).val := by omega
  obtain ⟨value, actual, meaning⟩ := replace_total total previous incoming
    contained (by rw [replacementValue]; exact bounded)
  exact ⟨value, actual, by omega⟩

private theorem cast64 (value : Std.U64) :
    (core.convert.num.FromU128U64.from value).val = value.val := by
  simp only [core.convert.num.FromU128U64.from]
  change (BitVec.setWidth 128 value.bv).toNat = value.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := value.bv.isLt; omega)

theorem prospective_total (before : free_surface.ledger.Ledger) (charge : free_surface.CellCharge)
    (bounded : Bounded before) (new : ChargeBound charge)
    (events : sum .events (nextRing before charge).val ≤ 4) :
    ∃ totals, free_surface.ledger.Ledger.prospective before charge = ok (.Ok totals) ∧
      (∀ field, totalValue field totals = sum field (nextRing before charge).val) := by
  obtain ⟨old, indexed, selected⟩ := spec_imp_exists
    (Array.index_usize_spec before.ring before.position (by simpa using bounded.1))
  obtain ⟨_, forcingCap, residualCap, kinematicCap, jumpCap⟩ :=
    next_ring_caps before charge bounded new events
  obtain ⟨forcing, forceCall, forceValue⟩ := replace_ring before charge old .forcing
    before.totals.forcing_squared old.forcing_squared charge.forcing_squared bounded.1 bounded.2.1
    selected rfl rfl rfl (by omega)
  obtain ⟨residual, residualCall, residualValue⟩ := replace_ring before charge old .residual
    before.totals.residual_squared old.residual_squared charge.residual_squared bounded.1 bounded.2.1
    selected rfl rfl rfl (by omega)
  obtain ⟨kinematic, kinematicCall, kinematicValue⟩ := replace_ring before charge old .kinematic
    before.totals.kinematic (core.convert.num.FromU128U64.from old.kinematic)
    (core.convert.num.FromU128U64.from charge.kinematic) bounded.1 bounded.2.1
    selected rfl (cast64 _) (cast64 _) (by omega)
  obtain ⟨jump, jumpCall, jumpValue⟩ := replace_ring before charge old .jump
    before.totals.jump (core.convert.num.FromU128U64.from old.jump)
    (core.convert.num.FromU128U64.from charge.jump) bounded.1 bounded.2.1
    selected rfl (cast64 _) (cast64 _) (by omega)
  have oldEvents := member_le_sum before.ring.val (chargeValue .events) before.position.val
    (by simpa using bounded.1)
  have eventUpdate := map_sum_set before.ring.val (chargeValue .events) before.position.val charge
    (by simpa using bounded.1)
  have totalEvents := bounded.2.1 .events
  have eventEq : sum .events (nextRing before charge).val + old.events.val =
      before.totals.events.val + charge.events.val := by
    simpa only [nextRing, Array.set_val_eq, sum, chargeValue, selected, totalValue] using
      eventUpdate.trans (congrArg (· + charge.events.val) totalEvents.symm)
  have contained : old.events.val ≤ before.totals.events.val := by
    rw [← selected] at oldEvents
    change old.events.val ≤ sum .events before.ring.val at oldEvents
    change before.totals.events.val = sum .events before.ring.val at totalEvents
    omega
  have subSpec := Std.U8.checked_sub_bv_spec before.totals.events old.events
  cases subtracted : Std.U8.checked_sub before.totals.events old.events with
  | none => simp only [subtracted] at subSpec; omega
  | some retained =>
    simp only [subtracted] at subSpec
    have addSpec := Std.U8.checked_add_bv_spec retained charge.events
    cases added : Std.U8.checked_add retained charge.events with
    | none => simp only [added, Std.U8.max_eq] at addSpec; omega
    | some eventCount =>
      simp only [added] at addSpec
      have eventValue : eventCount.val = sum .events (nextRing before charge).val := by omega
      have eventLimit : ¬4 < eventCount.val := by omega
      have forceLimit : ¬free_surface.ledger.F_CAP.val < forcing.val := by
        simp only [free_surface.ledger.F_CAP]
        scalar_tac
      have residualLimit : ¬free_surface.ledger.R_CAP.val < residual.val := by
        simp only [free_surface.ledger.R_CAP]
        scalar_tac
      have kinematicLimit : ¬free_surface.ledger.K_CAP.val < kinematic.val := by
        simp only [free_surface.ledger.K_CAP]
        scalar_tac
      have jumpLimit : ¬free_surface.ledger.D_CAP.val < jump.val := by
        simp only [free_surface.ledger.D_CAP]
        scalar_tac
      let totals : free_surface.LedgerTotals := ⟨forcing, residual, kinematic, jump, eventCount⟩
      refine ⟨totals, ?_, ?_⟩
      · simp [free_surface.ledger.Ledger.prospective, indexed, subtracted, added, lift,
          bind_tc_ok, eventLimit, forceCall, residualCall, kinematicCall, jumpCall,
          core.result.Result.Insts.CoreOpsTry.branch, forceLimit, residualLimit,
          kinematicLimit, jumpLimit, totals]
      · intro field
        cases field <;> assumption

theorem new_bounded :
    ∃ ledger, free_surface.ledger.Ledger.new = ok ledger ∧ Bounded ledger := by
  refine ⟨⟨Array.repeat 513#usize free_surface.ledger.ZERO_CHARGE, 0#usize,
    free_surface.ledger.ZERO_TOTALS⟩, rfl, ?_⟩
  refine ⟨by change (0#usize).val < 513; decide, ?_, ?_, ?_⟩
  · intro field
    cases field <;> simp [totalValue, sum, chargeValue, free_surface.ledger.ZERO_TOTALS,
      free_surface.ledger.ZERO_CHARGE, Array.repeat_val]
  · intro charge member
    simp only [Array.repeat_val, List.mem_replicate] at member
    rcases member with ⟨_, equal⟩
    rw [equal]
    simp [ChargeBound, free_surface.ledger.ZERO_CHARGE]
  · simp [sum, chargeValue, free_surface.ledger.ZERO_CHARGE, Array.repeat_val]

theorem install_bounded (before after : free_surface.ledger.Ledger)
    (charge : free_surface.CellCharge) (totals : free_surface.LedgerTotals)
    (bounded : Bounded before) (new : ChargeBound charge)
    (events : sum .events (nextRing before charge).val ≤ 4)
    (fields : ∀ field, totalValue field totals = sum field (nextRing before charge).val)
    (actual : free_surface.ledger.Ledger.install before charge totals = ok after) :
    Bounded after := by
  obtain ⟨expected, installed, ring, stored, _, position⟩ :=
    install_total before charge totals bounded.1
  rw [actual] at installed
  cases installed
  have charges := (next_ring_caps before charge bounded new events).1
  refine ⟨position, ?_, ?_, ?_⟩
  · intro field
    rw [stored, fields, ring]
    rfl
  · rw [ring]
    exact charges
  · rw [ring]
    exact events

theorem prospective_install (before : free_surface.ledger.Ledger) (charge : free_surface.CellCharge)
    (bounded : Bounded before) (new : ChargeBound charge)
    (events : sum .events (nextRing before charge).val ≤ 4) :
    ∃ totals after, free_surface.ledger.Ledger.prospective before charge = ok (.Ok totals) ∧
      free_surface.ledger.Ledger.install before charge totals = ok after ∧ Bounded after := by
  obtain ⟨totals, proposed, fields⟩ := prospective_total before charge bounded new events
  obtain ⟨after, installed, _⟩ := install_total before charge totals bounded.1
  exact ⟨totals, after, proposed, installed,
    install_bounded before after charge totals bounded new events fields installed⟩

theorem prospective_returns (before : free_surface.ledger.Ledger) (charge : free_surface.CellCharge)
    (position : before.position.val < 513) :
    ∃ reply, free_surface.ledger.Ledger.prospective before charge = ok reply := by
  obtain ⟨old, indexed, _⟩ := spec_imp_exists
    (Array.index_usize_spec before.ring before.position (by simpa using position))
  unfold free_surface.ledger.Ledger.prospective
  simp only [indexed, bind_tc_ok, lift, core.result.Result.Insts.CoreOpsTry.branch]
  cases subtracted : Std.U8.checked_sub before.totals.events old.events with
  | none => exact ⟨.Err .Arithmetic, rfl⟩
  | some retained =>
    dsimp only
    cases added : Std.U8.checked_add retained charge.events with
    | none => exact ⟨.Err .Arithmetic, rfl⟩
    | some eventCount =>
      dsimp only
      by_cases excess : eventCount > 4#u8
      · exact ⟨.Err .EventLimit, by simp only [if_pos excess]⟩
      · simp only [if_neg excess]
        obtain ⟨forcing, forceCall, _⟩ := replace_exact before.totals.forcing_squared
          old.forcing_squared charge.forcing_squared
        simp only [forceCall, bind_tc_ok]
        cases forcing with
        | Err error => exact ⟨.Err error, rfl⟩
        | Ok forcing =>
          simp only [bind_tc_ok]
          obtain ⟨residual, residualCall, _⟩ := replace_exact before.totals.residual_squared
            old.residual_squared charge.residual_squared
          simp only [residualCall, bind_tc_ok]
          cases residual with
          | Err error => exact ⟨.Err error, rfl⟩
          | Ok residual =>
            simp only [bind_tc_ok]
            obtain ⟨kinematic, kinematicCall, _⟩ := replace_exact before.totals.kinematic
              (core.convert.num.FromU128U64.from old.kinematic)
              (core.convert.num.FromU128U64.from charge.kinematic)
            simp only [kinematicCall, bind_tc_ok]
            cases kinematic with
            | Err error => exact ⟨.Err error, rfl⟩
            | Ok kinematic =>
              simp only [bind_tc_ok]
              obtain ⟨jump, jumpCall, _⟩ := replace_exact before.totals.jump
                (core.convert.num.FromU128U64.from old.jump)
                (core.convert.num.FromU128U64.from charge.jump)
              simp only [jumpCall, bind_tc_ok]
              cases jump with
              | Err error => exact ⟨.Err error, rfl⟩
              | Ok jump =>
                simp only [bind_tc_ok]
                split_ifs <;> exact ⟨_, rfl⟩

end Navier.FreeSurface.Ledger
