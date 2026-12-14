import Navier.Stokes3MixedAppendCapture.Append

/-! The emitted cursor visits the exact physical half-box and stops at the first refusal. -/

open Aeneas Aeneas.Std Result WP ControlFlow
open NavierStokes3MixedAppendCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3MixedAppendCapture

open NavierStokes3MixedScanCapture (word mode index_word)

set_option autoImplicit false
set_option maxHeartbeats 750000

abbrev Collected := Bool × Inputs × Outputs
abbrev ScanState := Inputs × Outputs × I64 × I64 × I64 × Bool

private def coordinateRange (first last : Int) : List Int :=
  (List.range (last + 1 - first).toNat).map (fun (i : Nat) => Int.add first (Int.ofNat i))

private theorem range_step {a b : Int} (h : a ≤ b) :
    coordinateRange a b = a :: coordinateRange (a + 1) b := by
  unfold coordinateRange
  have size : (b + 1 - a).toNat = (b + 1 - (a + 1)).toNat + 1 := by omega
  rw [size, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.cons.injEq]
  refine ⟨by change a + 0 = a; omega, ?_⟩
  apply List.map_congr_left
  intro i _
  change a + ((i + 1 : Nat) : Int) = a + 1 + (i : Int)
  push_cast
  ring

private theorem range_empty {a b : Int} (h : b < a) : coordinateRange a b = [] := by
  unfold coordinateRange
  rw [show (b + 1 - a).toNat = 0 by omega]
  simp

private def zRange (n2 x y z : Int) : List (Fin 3 → Int) :=
  (coordinateRange z n2).map fun c => ![x,y,c]

private def yzRange (n1 n2 x y : Int) : List (Fin 3 → Int) :=
  (coordinateRange y n1).flatMap fun b => zRange n2 x b (-n2)

private def remaining (n0 n1 n2 x y z : Int) : List (Fin 3 → Int) :=
  if x ≤ n0 then zRange n2 x y z ++ yzRange n1 n2 x (y+1) ++
    (coordinateRange (x+1) n0).flatMap (fun a => yzRange n1 n2 a (-n1))
  else []

private theorem remaining_tail_z {n0 n1 n2 x y z : Int} (hx : x ≤ n0) (hz : z < n2) :
    remaining n0 n1 n2 x y z = ![x,y,z] :: remaining n0 n1 n2 x y (z+1) := by
  unfold remaining zRange
  simp only [if_pos hx]
  rw [range_step hz.le]
  rfl

private theorem remaining_tail_y {n0 n1 n2 x y z : Int} (hx : x ≤ n0) (hy : y < n1)
    (hz : z = n2) : remaining n0 n1 n2 x y z =
      ![x,y,z] :: remaining n0 n1 n2 x (y+1) (-n2) := by
  subst z
  unfold remaining yzRange zRange
  simp only [if_pos hx]
  rw [range_step (le_refl n2), range_empty (lt_add_one n2), range_step (by omega : y+1 ≤ n1)]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.cons_append, List.nil_append,
    List.append_assoc]

private theorem remaining_tail_x {n0 n1 n2 x y z : Int} (hx : x ≤ n0) (lowerY : 0 ≤ n1)
    (hy : y = n1) (hz : z = n2) : remaining n0 n1 n2 x y z =
      ![x,y,z] :: remaining n0 n1 n2 (x+1) (-n1) (-n2) := by
  subst y z
  unfold remaining
  rw [if_pos hx]
  have last : zRange n2 x n1 n2 = [![x,n1,n2]] := by
    unfold zRange
    rw [range_step (le_refl n2), range_empty (lt_add_one n2)]
    rfl
  have empty : yzRange n1 n2 x (n1+1) = [] := by
    unfold yzRange
    rw [range_empty (lt_add_one n1)]
    rfl
  rw [last, empty]
  by_cases next : x + 1 ≤ n0
  · rw [if_pos next, range_step next]
    have first : yzRange n1 n2 (x+1) (-n1) =
        zRange n2 (x+1) (-n1) (-n2) ++ yzRange n1 n2 (x+1) (-n1+1) := by
      unfold yzRange
      rw [range_step (by omega : -n1 ≤ n1)]
      rfl
    simp only [List.append_nil, List.singleton_append, List.flatMap_cons]
    rw [first, List.append_assoc]
  · rw [if_neg next, range_empty (by omega : n0 < x+1)]
    rfl

open Navier.Stokes3Analytic.Observation.MixedScan

private theorem start_traversal {N : Fin 3 → Nat} :
    remaining (N 0 : Int) (N 1 : Int) (N 2 : Int) 0 (-(N 1 : Int)) (-(N 2 : Int)) =
      Navier.Stokes3Analytic.Observation.MixedScan.traversal N := by
  unfold remaining
  rw [if_pos (Int.natCast_nonneg _)]
  let n0 := (N 0 : Int)
  let n1 := (N 1 : Int)
  let n2 := (N 2 : Int)
  change zRange n2 0 (-n1) (-n2) ++ yzRange n1 n2 0 (-n1+1) ++ _ = _
  have firstY : yzRange n1 n2 0 (-n1) = zRange n2 0 (-n1) (-n2) ++ yzRange n1 n2 0 (-n1+1) := by
    unfold yzRange
    rw [range_step (by dsimp [n1]; omega : -n1 ≤ n1)]
    rfl
  rw [← firstY]
  calc
    _ = (coordinateRange 0 n0).flatMap (fun a => yzRange n1 n2 a (-n1)) := by
      rw [range_step (by dsimp [n0]; omega : 0 ≤ n0)]
      rfl
    _ = Navier.Stokes3Analytic.Observation.MixedScan.traversal N := by
      unfold yzRange zRange Navier.Stokes3Analytic.Observation.MixedScan.traversal
      have unfoldRange (lo hi : Int) : coordinateRange lo hi =
          (List.range (hi + 1 - lo).toNat).map (fun (i : Nat) => Int.add lo (Int.ofNat i)) := rfl
      simp only [unfoldRange]
      have r0 : (n0 + 1 - 0).toNat = N 0 + 1 := by dsimp [n0]; omega
      have r1 : (n1 + 1 - (-n1)).toNat = 2 * N 1 + 1 := by dsimp [n1]; omega
      have r2 : (n2 + 1 - (-n2)).toNat = 2 * N 2 + 1 := by dsimp [n2]; omega
      rw [r0, r1, r2]
      rfl

def traverseFold {α β : Type}
    (step : (Fin 3 → Int) → (Bool × α × β) → Bool × α × β) (todo : List (Fin 3 → Int))
    (state : Bool × α × β) : Bool × α × β :=
  match todo with
  | [] => state
  | j :: tail => if state.1 then traverseFold step tail (step j state) else state

private theorem fold_refused {α β : Type}
    (step : (Fin 3 → Int) → (Bool × α × β) → Bool × α × β)
    (todo : List (Fin 3 → Int)) (inputs : α) (outputs : β) :
    traverseFold step todo (false, inputs, outputs) = (false, inputs, outputs) := by
  cases todo <;> rfl

private theorem make_modes (a b c : I64) :
    mode (Array.make 3#usize [a,b,c]) = ![a.val,b.val,c.val] := by
  funext i
  fin_cases i <;> rfl

/-- Relate the actual emitted cursor to the ordered fold with immediate
refusal. The per-point equation can be instantiated with the checked append. -/
theorem scan_inputs_equation {α β : Type} (f : kernel.Frame) (piLo : I128) (shifts : Shifts)
    (inputs : Inputs) (outputs : Outputs) (readInputs : Inputs → α) (readOutputs : Outputs → β)
    (half0 : ∀ i, 0 ≤ mode f.half i) (halfCap : ∀ i, mode f.half i ≤ 2^12)
    (valid : Inputs → Outputs → Prop) (initial : valid inputs outputs)
    (step : (Fin 3 → Int) → (Bool × α × β) → Bool × α × β)
    (advance : ∀ (j : Frequency) (a : Inputs) (b : Outputs), valid a b →
      inBox f.half (mode j) → 0 ≤ mode j 0 →
      mixed.append_input f piLo shifts j a b ⦃ out =>
        (out.1, readInputs out.2.1, readOutputs out.2.2) =
          step (mode j) (true, readInputs a, readOutputs b) ∧
        (out.1 = true → valid out.2.1 out.2.2) ⦄) :
    mixed.scan_inputs f piLo shifts inputs outputs ⦃ out =>
      (out.1, readInputs out.2.1, readOutputs out.2.2) = traverseFold step
        (Navier.Stokes3Analytic.Observation.MixedScan.traversal (fun i => (mode f.half i).toNat))
        (true, readInputs inputs, readOutputs outputs) ⦄ := by
  let n0 := word f.half 0
  let n1 := word f.half 1
  let n2 := word f.half 2
  obtain ⟨y0, yCall, yVal⟩ := negative_half n1 (half0 1)
  obtain ⟨z0, zCall, zVal⟩ := negative_half n2 (half0 2)
  have n0pos : 0 ≤ n0.val := half0 0
  have n1pos : 0 ≤ n1.val := half0 1
  have n2pos : 0 ≤ n2.val := half0 2
  have n0cap : n0.val ≤ 2^12 := halfCap 0
  have n1cap : n1.val ≤ 2^12 := halfCap 1
  have n2cap : n2.val ≤ 2^12 := halfCap 2
  let project (s : Collected) : Bool × α × β := (s.1, readInputs s.2.1, readOutputs s.2.2)
  let expected := traverseFold step (remaining n0.val n1.val n2.val 0 y0.val z0.val)
    (project (true, inputs, outputs))
  have total :
      mixed.scan_inputs_loop f.scale f.period f.half f.adjugate f.determinant
        f.axis f.component f.support f.values f.sinc f.extent f.viscous f.decay piLo shifts
        inputs outputs n0 n1 n2 y0 z0 0#i64 y0 z0 true ⦃ out => project out = expected ⦄ := by
    unfold mixed.scan_inputs_loop
    let remainder (s : ScanState) := remaining n0.val n1.val n2.val s.2.2.1.val s.2.2.2.1.val s.2.2.2.2.1.val
    apply loop.spec_decr_nat (measure := fun s : ScanState => if s.2.2.2.2.2 then (remainder s).length + 1 else 0)
      (inv := fun s : ScanState =>
        (s.2.2.2.2.2 = true → valid s.1 s.2.1) ∧
        0 ≤ s.2.2.1.val ∧ s.2.2.1.val ≤ n0.val + 1 ∧
        -n1.val ≤ s.2.2.2.1.val ∧ s.2.2.2.1.val ≤ n1.val ∧
        -n2.val ≤ s.2.2.2.2.1.val ∧ s.2.2.2.2.1.val ≤ n2.val ∧
        traverseFold step (remainder s) (project (s.2.2.2.2.2, s.1, s.2.1)) = expected)
    · rintro ⟨a, b, x, y, z, fits⟩ ⟨good, x0, xHi, yLo, yHi, zLo, zHi, fold⟩
      change 0 ≤ x.val at x0
      change x.val ≤ n0.val + 1 at xHi
      change -n1.val ≤ y.val at yLo
      change y.val ≤ n1.val at yHi
      change -n2.val ≤ z.val at zLo
      change z.val ≤ n2.val at zHi
      change traverseFold step (remaining n0.val n1.val n2.val x.val y.val z.val)
        (fits, readInputs a, readOutputs b) = expected at fold
      by_cases more : x ≤ n0
      · have xLe : x.val ≤ n0.val := more
        cases fits with
        | false =>
          simp only [mixed.scan_inputs_loop.body, if_pos more, Bool.false_eq_true, if_false, spec_ok]
          simpa only [project, fold_refused] using fold
        | true =>
          let j := Array.make 3#usize [x,y,z]
          have jVal : mode j = ![x.val,y.val,z.val] := make_modes x y z
          have inside : inBox f.half (mode j) := by
            rw [jVal]
            intro i
            fin_cases i
            · change |x.val| ≤ n0.val
              rw [abs_le]
              omega
            · change |y.val| ≤ n1.val
              exact abs_le.mpr ⟨yLo, yHi⟩
            · change |z.val| ≤ n2.val
              exact abs_le.mpr ⟨zLo, zHi⟩
          obtain ⟨out, called, outVal, outGood⟩ := spec_imp_exists (advance j a b (good rfl) inside (by
            rw [jVal]; exact x0))
          rcases out with ⟨committed, a', b'⟩
          change (committed, readInputs a', readOutputs b') =
            step (mode j) (true, readInputs a, readOutputs b) at outVal
          have call : mixed.append_input f piLo shifts (Array.make 3#usize [x,y,z]) a b =
              ok (committed, a', b') := called
          cases f
          simp only [mixed.scan_inputs_loop.body, if_pos more, if_true, call, bind_tc_ok]
          cases committed with
          | false =>
            change (ok (.cont (a', b', x, y, z, false)) : Result (ControlFlow ScanState Collected)) ⦃ _ => _ ⦄
            rw [spec_ok]
            refine ⟨⟨by simp, x0, xHi, yLo, yHi, zLo, zHi, ?_⟩, ?_⟩
            · simp only [project, remainder, fold_refused]
              have tail : ∃ rest, remaining n0.val n1.val n2.val x.val y.val z.val =
                  mode j :: rest := by
                rw [jVal]
                by_cases zNext : z.val < n2.val
                · exact ⟨_, remaining_tail_z xLe zNext⟩
                have zEnd : z.val = n2.val := by omega
                by_cases yNext : y.val < n1.val
                · exact ⟨_, remaining_tail_y xLe yNext zEnd⟩
                have yEnd : y.val = n1.val := by omega
                exact ⟨_, remaining_tail_x xLe n1pos yEnd zEnd⟩
              obtain ⟨rest, tail⟩ := tail
              rw [tail] at fold
              simpa only [traverseFold, if_true, ← outVal, fold_refused] using fold
            · simp [remainder]
          | true =>
            by_cases zNext : z < n2
            · have nextLt : z.val < n2.val := zNext
              have tail := remaining_tail_z (n1 := n1.val) (y := y.val) xLe nextLt
              rw [tail] at fold
              simp only [traverseFold, if_true, ← jVal, ← outVal] at fold
              obtain ⟨z', nextCall, nextVal⟩ := increment_word z (zHi.trans n2cap)
              simp only [if_pos zNext, nextCall, bind_tc_ok]
              refine ⟨⟨fun _ => outGood rfl, x0, xHi, yLo, yHi, ?_, ?_, ?_⟩, ?_⟩
              · change -n2.val ≤ z'.val; omega
              · change z'.val ≤ n2.val; omega
              · simpa only [project, remainder, nextVal] using fold
              · simp only [remainder, if_true, nextVal, tail, List.length_cons, Nat.lt_succ_self]
            · have zEnd : z.val = n2.val := by change ¬ z.val < n2.val at zNext; omega
              by_cases yNext : y < n1
              · have nextLt : y.val < n1.val := yNext
                have tail := remaining_tail_y xLe nextLt zEnd
                rw [tail] at fold
                simp only [traverseFold, if_true, ← jVal, ← outVal] at fold
                obtain ⟨y', nextCall, nextVal⟩ := increment_word y (yHi.trans n1cap)
                simp only [if_neg zNext, if_pos yNext, nextCall, bind_tc_ok]
                refine ⟨⟨fun _ => outGood rfl, x0, xHi, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
                · change -n1.val ≤ y'.val; omega
                · change y'.val ≤ n1.val; omega
                · change -n2.val ≤ z0.val; omega
                · change z0.val ≤ n2.val; omega
                · simpa only [project, remainder, nextVal, zVal] using fold
                · simp only [remainder, if_true, nextVal, zVal, tail, List.length_cons, Nat.lt_succ_self]
              · have yEnd : y.val = n1.val := by change ¬ y.val < n1.val at yNext; omega
                have tail := remaining_tail_x xLe n1pos yEnd zEnd
                rw [tail] at fold
                simp only [traverseFold, if_true, ← jVal, ← outVal] at fold
                obtain ⟨x', nextCall, nextVal⟩ := increment_word x (xLe.trans n0cap)
                simp only [if_neg zNext, if_neg yNext, nextCall, bind_tc_ok]
                refine ⟨⟨fun _ => outGood rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
                · change 0 ≤ x'.val; omega
                · change x'.val ≤ n0.val + 1; omega
                · change -n1.val ≤ y0.val; omega
                · change y0.val ≤ n1.val; omega
                · change -n2.val ≤ z0.val; omega
                · change z0.val ≤ n2.val; omega
                · simpa only [project, remainder, nextVal, yVal, zVal] using fold
                · simp only [remainder, if_true, nextVal, yVal, zVal, tail, List.length_cons, Nat.lt_succ_self]
      · have endX : ¬ x.val ≤ n0.val := more
        simp only [mixed.scan_inputs_loop.body, if_neg more, spec_ok]
        simpa only [project, remaining, if_neg endX, traverseFold] using fold
    · refine ⟨fun _ => initial, Int.le_refl 0, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · change 0 ≤ n0.val + 1; omega
      · change -n1.val ≤ y0.val; omega
      · change y0.val ≤ n1.val; omega
      · change -n2.val ≤ z0.val; omega
      · change z0.val ≤ n2.val; omega
  obtain ⟨out, called, eq⟩ := spec_imp_exists total
  simp only [mixed.scan_inputs, index_word f.half 0#usize 0 rfl,
    index_word f.half 1#usize 1 rfl, index_word f.half 2#usize 2 rfl,
    bind_tc_ok, show (-. word f.half 1) = ok y0 from yCall,
    show (-. word f.half 2) = ok z0 from zCall]
  have called' : mixed.scan_inputs_loop f.scale f.period f.half f.adjugate f.determinant
    f.axis f.component f.support f.values f.sinc f.extent f.viscous f.decay piLo shifts
    inputs outputs (word f.half 0) (word f.half 1) (word f.half 2) y0 z0 0#i64 y0 z0 true = ok out :=
    called
  rw [called', spec_ok]
  have complete := start_traversal (N := fun i => (mode f.half i).toNat)
  change remaining ((mode f.half 0).toNat : Int) ((mode f.half 1).toNat : Int)
    ((mode f.half 2).toNat : Int) 0 (-((mode f.half 1).toNat : Int))
    (-((mode f.half 2).toNat : Int)) = _ at complete
  rw [Int.toNat_of_nonneg (half0 0), Int.toNat_of_nonneg (half0 1),
    Int.toNat_of_nonneg (half0 2)] at complete
  have route : remaining n0.val n1.val n2.val 0 y0.val z0.val =
      Navier.Stokes3Analytic.Observation.MixedScan.traversal (fun i => (mode f.half i).toNat) := by
    rw [yVal, zVal]
    exact complete
  simpa only [expected, project, route] using eq

end NavierStokes3MixedAppendCapture

/-- info: 'NavierStokes3MixedAppendCapture.scan_inputs_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.scan_inputs_equation
