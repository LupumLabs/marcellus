import Navier.PoloidalCompleteWork.BaseAmplitude
import Navier.PoloidalCompleteWork.ViscousTable

/-! Exact accepting one-step coefficient changes of the captured viscous loop.
A checked refusal terminates with its original typed error. -/
namespace Navier.PoloidalCompleteWork.ViscousSteps
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays PolynomialUpdates
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def StepMeaning (self : Tensor) (time : Std.Usize) (increment : Polynomial) :
    ControlFlow (Tensor×Std.Usize) ((core.result.Result Unit Refusal)×Tensor) → Prop
  | .cont (updated,next) => next.val=time.val+1 ∧ tensorValue updated=tensorValue self+increment
  | .done (reply,_) => ReplyMeaning (fun _ => False) reply

private theorem advance_spec (self updated : Tensor) (time : Std.Usize) (increment : Polynomial)
    (within : time.val < 2) (meaning : tensorValue updated=tensorValue self+increment) :
    (do let next ← time+1#usize
        ok (ControlFlow.cont (updated,next))) ⦃ StepMeaning self time increment ⦄ := by
  obtain ⟨next,called,value⟩ := spec_imp_exists
    (Usize.add_spec (x:=time) (y:=1#usize) (by scalar_tac))
  rw [called,bind_tc_ok]
  simp only [spec_ok,StepMeaning]
  exact ⟨by scalar_tac,meaning⟩

theorem vertical_step_spec (a : History.HistoryArray) (mode : Std.Usize)
    (scales : Scales) (self : Tensor) (time : Std.Usize)
    (hm : mode.val < 7) (within : time.val < 2) :
    free_surface.complete_work.poloidal.tensor.add_viscous_loop.body a mode 2#usize 2#usize scales self time ⦃
      StepMeaning self time (ViscousTable.row time (fun n =>
        (natValue scales.viscous:ℝ)*viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ 2 2
          ⟨time.val,by omega⟩ n)) ⦄ := by
  have inside : time < 2#usize := by scalar_tac
  have two_stopped : ¬(2#usize:Std.Usize) < 2#usize := by decide
  have row_read := Input.array_index a 3#usize (by decide)
  have entry_read := Input.array_index (arrayGet a (⟨(3#usize).val,by decide⟩:Fin 4)) time within
  unfold free_surface.complete_work.poloidal.tensor.add_viscous_loop.body
  simp only [if_pos inside,if_neg two_stopped,↓reduceIte]
  by_cases zero_mode : mode=0#usize
  · rw [if_pos zero_mode,row_read,bind_tc_ok,entry_read,bind_tc_ok]
    refine mut_spec _ _ (fun state => tensorValue state=tensorValue self+
      coordinate time 1#usize
        ((signedValue (arrayGet (arrayGet a ⟨(3#usize).val,by decide⟩) ⟨time.val,within⟩):ℝ)*
          (((-4)#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
      (insert_viscous_spec _ _ _ _ (-4)#i64 scales (by omega) (by decide) (by scalar_tac))
      (by intro error state; change True; trivial) ?_
    intro first first_meaning
    dsimp only
    rw [bind_tc_ok]
    refine mut_spec _ _ (fun state => tensorValue state=tensorValue first+
      coordinate time 2#usize
        ((signedValue (arrayGet (arrayGet a ⟨(3#usize).val,by decide⟩) ⟨time.val,within⟩):ℝ)*
          ((6#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
      (insert_viscous_spec _ _ _ _ 6#i64 scales (by omega) (by decide) (by scalar_tac))
      (by intro error state; change True; trivial) ?_
    intro second second_meaning
    apply advance_spec self second time _ within
    rw [second_meaning,first_meaning]
    have mode_fin : (⟨mode.val,hm⟩:Fin 7)=0 := by
      apply Fin.ext
      have value := congrArg UScalar.val zero_mode
      simpa using value
    rw [ViscousTable.vertical_row (historyValue a) ⟨mode.val,hm⟩ time within (natValue scales.viscous:ℝ)]
    simp only [mode_fin,↓reduceIte]
    funext t n
    norm_num [coordinate,historyValue,affineValue,arrayGet,Pi.add_apply]
    split_ifs <;> first | omega | ring
  · rw [if_neg zero_mode]
    apply advance_spec self self time _ within
    have mode_fin : (⟨mode.val,hm⟩:Fin 7)≠0 := by
      intro same
      apply zero_mode
      apply UScalar.eq_of_val_eq
      have value := congrArg Fin.val same
      simpa using value
    rw [ViscousTable.vertical_row (historyValue a) ⟨mode.val,hm⟩ time within (natValue scales.viscous:ℝ)]
    simp [mode_fin]

private theorem word_zero_iff_fin_zero {n : ℕ} [NeZero n] (word : Std.Usize)
    (within : word.val < n) : word=0#usize ↔ (⟨word.val,within⟩:Fin n)=0 := by
  constructor
  · intro same
    apply Fin.ext
    have value := congrArg UScalar.val same
    simpa using value
  · intro same
    apply UScalar.eq_of_val_eq
    have value := congrArg Fin.val same
    simpa using value

theorem mixed_step_spec (a : History.HistoryArray) (mode h : Std.Usize)
    (scales : Scales) (self : Tensor) (time : Std.Usize)
    (hm : mode.val < 7) (hh : h.val < 2) (within : time.val < 2) :
    free_surface.complete_work.poloidal.tensor.add_viscous_loop.body a mode h 2#usize scales self time ⦃
      StepMeaning self time (ViscousTable.row time (fun n =>
        (natValue scales.viscous:ℝ)*viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨h.val,by omega⟩ 2
          ⟨time.val,by omega⟩ n)) ⦄ := by
  have inside : time < 2#usize := by scalar_tac
  have horizontal : h < 2#usize := by scalar_tac
  have not_vertical : h≠2#usize := by scalar_tac
  have two_stopped : ¬(2#usize:Std.Usize) < 2#usize := by decide
  have row_read := Input.array_index a 3#usize (by decide)
  have entry_read := Input.array_index (arrayGet a (⟨(3#usize).val,by decide⟩:Fin 4)) time within
  unfold free_surface.complete_work.poloidal.tensor.add_viscous_loop.body
  simp only [if_pos inside,if_pos horizontal,if_neg two_stopped,if_neg not_vertical,bind_tc_ok]
  refine branch_spec _ _ _ _ (BaseAmplitude.base_amplitude_spec a mode h time hm (by omega) within)
    (by intro error; change True; trivial) ?_
  intro base base_meaning
  refine mut_spec _ _ (fun state => tensorValue state=tensorValue self+
    coordinate time 0#usize ((signedValue base:ℝ)*((1#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
    (insert_viscous_spec _ _ _ _ 1#i64 scales (by omega) (by decide) (by scalar_tac))
    (by intro error state; change True; trivial) ?_
  intro first first_meaning
  dsimp only
  have no_extra (not_special : ¬((⟨mode.val,hm⟩:Fin 7)=0 ∧ (⟨h.val,hh⟩:Fin 2)=0)) :
      tensorValue first=tensorValue self+ViscousTable.row time (fun n =>
        (natValue scales.viscous:ℝ)*viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨h.val,by omega⟩ 2
          ⟨time.val,by omega⟩ n) := by
    rw [first_meaning,ViscousTable.mixed_row (historyValue a) ⟨mode.val,hm⟩ ⟨h.val,hh⟩ time within (natValue scales.viscous:ℝ)]
    simp only [if_neg not_special,add_zero]
    funext t n
    norm_num [coordinate,Pi.add_apply]
    rw [base_meaning]
    split_ifs <;> first | omega | ring
  by_cases zero_mode : mode=0#usize
  · rw [if_pos zero_mode]
    by_cases zero_h : h=0#usize
    · rw [if_pos zero_h,row_read,bind_tc_ok,entry_read,bind_tc_ok]
      refine mut_spec _ _ (fun state => tensorValue state=tensorValue first+
        coordinate time 0#usize
          ((signedValue (arrayGet (arrayGet a ⟨(3#usize).val,by decide⟩) ⟨time.val,within⟩):ℝ)*
            ((2#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
        (insert_viscous_spec _ _ _ _ 2#i64 scales (by omega) (by decide) (by scalar_tac))
        (by intro error state; change True; trivial) ?_
      intro extra1 extra1_meaning
      dsimp only
      rw [bind_tc_ok]
      refine mut_spec _ _ (fun state => tensorValue state=tensorValue extra1+
        coordinate time 1#usize
          ((signedValue (arrayGet (arrayGet a ⟨(3#usize).val,by decide⟩) ⟨time.val,within⟩):ℝ)*
            (((-6)#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
        (insert_viscous_spec _ _ _ _ (-6)#i64 scales (by omega) (by decide) (by scalar_tac))
        (by intro error state; change True; trivial) ?_
      intro extra2 extra2_meaning
      dsimp only
      rw [bind_tc_ok]
      refine mut_spec _ _ (fun state => tensorValue state=tensorValue extra2+
        coordinate time 2#usize
          ((signedValue (arrayGet (arrayGet a ⟨(3#usize).val,by decide⟩) ⟨time.val,within⟩):ℝ)*
            ((1#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
        (insert_viscous_spec _ _ _ _ 1#i64 scales (by omega) (by decide) (by scalar_tac))
        (by intro error state; change True; trivial) ?_
      intro extra3 extra3_meaning
      dsimp only
      rw [bind_tc_ok]
      refine mut_spec _ _ (fun state => tensorValue state=tensorValue extra3+
        coordinate time 3#usize
          ((signedValue (arrayGet (arrayGet a ⟨(3#usize).val,by decide⟩) ⟨time.val,within⟩):ℝ)*
            (((-1)#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
        (insert_viscous_spec _ _ _ _ (-1)#i64 scales (by omega) (by decide) (by scalar_tac))
        (by intro error state; change True; trivial) ?_
      intro extra4 extra4_meaning
      dsimp only
      apply advance_spec self extra4 time _ within
      rw [extra4_meaning,extra3_meaning,extra2_meaning,extra1_meaning,first_meaning,ViscousTable.mixed_row (historyValue a) ⟨mode.val,hm⟩ ⟨h.val,hh⟩ time within (natValue scales.viscous:ℝ)]
      have mode_fin := (word_zero_iff_fin_zero mode hm).mp zero_mode
      have h_fin := (word_zero_iff_fin_zero h hh).mp zero_h
      simp only [mode_fin,h_fin,and_self,↓reduceIte]
      funext t n
      norm_num [coordinate,Pi.add_apply]
      rw [base_meaning,mode_fin]
      norm_num [historyValue,affineValue,arrayGet]
      split_ifs <;> first | omega | ring
    · rw [if_neg zero_h]
      apply advance_spec self first time _ within
      apply no_extra
      intro special
      exact zero_h ((word_zero_iff_fin_zero h hh).mpr special.2)
  · rw [if_neg zero_mode]
    apply advance_spec self first time _ within
    apply no_extra
    intro special
    exact zero_mode ((word_zero_iff_fin_zero mode hm).mpr special.1)

theorem horizontal_step_spec (a : History.HistoryArray) (mode i j : Std.Usize)
    (scales : Scales) (self : Tensor) (time : Std.Usize)
    (hm : mode.val < 7) (hi : i.val < 2) (hj : j.val < 2) (within : time.val < 2) :
    free_surface.complete_work.poloidal.tensor.add_viscous_loop.body a mode i j scales self time ⦃
      StepMeaning self time (ViscousTable.row time (fun n =>
        (natValue scales.viscous:ℝ)*viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
          ⟨time.val,by omega⟩ n)) ⦄ := by
  have inside : time < 2#usize := by scalar_tac
  have horizontal_i : i < 2#usize := by scalar_tac
  have horizontal_j : j < 2#usize := by scalar_tac
  let wave_row := arrayGet free_surface.complete_work.poloidal.WAVES ⟨mode.val,hm⟩
  let wi := arrayGet wave_row ⟨i.val,hi⟩
  let wj := arrayGet wave_row ⟨j.val,hj⟩
  let wi64 := core.convert.num.FromI64I32.from wi
  let wj64 := core.convert.num.FromI64I32.from wj
  have wi_value : wi64.val=Navier.Semantics.FreeSurfacePoloidalTriadConvection.wave ⟨mode.val,hm⟩ ⟨i.val,hi⟩ := by
    rw [core.convert.num.FromI64I32.from_val_eq]
    exact Getters.generated_wavevectors_physical ⟨mode.val,hm⟩ ⟨i.val,hi⟩
  have wj_value : wj64.val=Navier.Semantics.FreeSurfacePoloidalTriadConvection.wave ⟨mode.val,hm⟩ ⟨j.val,hj⟩ := by
    rw [core.convert.num.FromI64I32.from_val_eq]
    exact Getters.generated_wavevectors_physical ⟨mode.val,hm⟩ ⟨j.val,hj⟩
  have wi_not_minimum : wi64≠IScalar.min .I64 := by
    change (core.convert.num.FromI64I32.from wi).val≠IScalar.min .I64
    rw [core.convert.num.FromI64I32.from_val_eq]
    have bounds := wi.hBounds
    scalar_tac
  have wj_not_minimum : wj64≠IScalar.min .I64 := by
    change (core.convert.num.FromI64I32.from wj).val≠IScalar.min .I64
    rw [core.convert.num.FromI64I32.from_val_eq]
    have bounds := wj.hBounds
    scalar_tac
  have wave_read := Input.array_index free_surface.complete_work.poloidal.WAVES mode hm
  have wi_read := Input.array_index wave_row i hi
  have wj_read := Input.array_index wave_row j hj
  have row_read := Input.array_index a 3#usize (by decide)
  have entry_read := Input.array_index (arrayGet a (⟨(3#usize).val,by decide⟩:Fin 4)) time within
  unfold free_surface.complete_work.poloidal.tensor.add_viscous_loop.body
  rw [if_pos inside,if_pos horizontal_i,if_pos horizontal_j]
  refine branch_spec _ _ _ _ (BaseAmplitude.base_amplitude_spec a mode i time hm (by omega) within)
    (by intro error; change True; trivial) ?_
  intro base_i base_i_meaning
  dsimp only
  rw [wave_read,bind_tc_ok,wj_read,bind_tc_ok]
  change (do
    let reply ← free_surface.complete_work.poloidal.scale base_i wj64 .Tensor
    let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
    _) ⦃ _ ⦄
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ wj64 wj_not_minimum .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled_i scaled_i_meaning
  refine branch_spec _ _ _ _ (BaseAmplitude.base_amplitude_spec a mode j time hm (by omega) within)
    (by intro error; change True; trivial) ?_
  intro base_j base_j_meaning
  dsimp only
  rw [wi_read,bind_tc_ok]
  change (do
    let reply ← free_surface.complete_work.poloidal.scale base_j wi64 .Tensor
    let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
    _) ⦃ _ ⦄
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ wi64 wi_not_minimum .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled_j scaled_j_meaning
  refine branch_spec _ _ _ _ (Kernel.add_spec scaled_i scaled_j .Tensor)
    (by intro error; change True; trivial) ?_
  intro total total_meaning
  have total_value : (signedValue total:ℝ)=
      (Navier.Semantics.FreeSurfacePoloidalTriadConvection.wave ⟨mode.val,hm⟩ ⟨j.val,hj⟩:ℝ)*
        baseAmplitude (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,by omega⟩ ⟨time.val,within⟩+
      (Navier.Semantics.FreeSurfacePoloidalTriadConvection.wave ⟨mode.val,hm⟩ ⟨i.val,hi⟩:ℝ)*
        baseAmplitude (historyValue a) ⟨mode.val,hm⟩ ⟨j.val,by omega⟩ ⟨time.val,within⟩ := by
    rw [total_meaning.2,scaled_i_meaning.2,scaled_j_meaning.2,wj_value,wi_value]
    push_cast
    rw [base_i_meaning,base_j_meaning]
    ring
  refine mut_spec _ _ (fun state => tensorValue state=tensorValue self+
    coordinate time 1#usize ((signedValue total:ℝ)*((1#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
    (insert_viscous_spec _ _ _ _ 1#i64 scales (by omega) (by decide) (by scalar_tac))
    (by intro error state; change True; trivial) ?_
  intro first first_meaning
  dsimp only
  have no_extra (not_special : ¬((⟨mode.val,hm⟩:Fin 7)=0 ∧ (⟨i.val,hi⟩:Fin 2)=0 ∧ (⟨j.val,hj⟩:Fin 2)=0)) :
      tensorValue first=tensorValue self+ViscousTable.row time (fun n =>
        (natValue scales.viscous:ℝ)*viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
          ⟨time.val,by omega⟩ n) := by
    rw [first_meaning,ViscousTable.horizontal_row (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩ time within (natValue scales.viscous:ℝ)]
    simp only [if_neg not_special,add_zero]
    funext t n
    norm_num [coordinate,Pi.add_apply]
    rw [total_value]
    split_ifs <;> first | omega | ring
  by_cases zero_mode : mode=0#usize
  · rw [if_pos zero_mode]
    by_cases zero_i : i=0#usize
    · rw [if_pos zero_i]
      by_cases zero_j : j=0#usize
      · rw [if_pos zero_j,row_read,bind_tc_ok,entry_read,bind_tc_ok]
        refine mut_spec _ _ (fun state => tensorValue state=tensorValue first+
          coordinate time 1#usize
            ((signedValue (arrayGet (arrayGet a ⟨(3#usize).val,by decide⟩) ⟨time.val,within⟩):ℝ)*
              ((4#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
          (insert_viscous_spec _ _ _ _ 4#i64 scales (by omega) (by decide) (by scalar_tac))
          (by intro error state; change True; trivial) ?_
        intro extra1 extra1_meaning
        dsimp only
        rw [bind_tc_ok]
        refine mut_spec _ _ (fun state => tensorValue state=tensorValue extra1+
          coordinate time 2#usize
            ((signedValue (arrayGet (arrayGet a ⟨(3#usize).val,by decide⟩) ⟨time.val,within⟩):ℝ)*
              (((-6)#i64:Std.I64).val:ℝ)*(natValue scales.viscous:ℝ))) _
          (insert_viscous_spec _ _ _ _ (-6)#i64 scales (by omega) (by decide) (by scalar_tac))
          (by intro error state; change True; trivial) ?_
        intro extra2 extra2_meaning
        dsimp only
        apply advance_spec self extra2 time _ within
        rw [extra2_meaning,extra1_meaning,first_meaning,ViscousTable.horizontal_row (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩ time within (natValue scales.viscous:ℝ)]
        have mode_fin := (word_zero_iff_fin_zero mode hm).mp zero_mode
        have i_fin := (word_zero_iff_fin_zero i hi).mp zero_i
        have j_fin := (word_zero_iff_fin_zero j hj).mp zero_j
        simp only [mode_fin,i_fin,j_fin,and_self,↓reduceIte]
        funext t n
        norm_num [coordinate,Pi.add_apply]
        rw [total_value,mode_fin]
        simp only [i_fin,j_fin]
        norm_num [historyValue,affineValue,arrayGet]
        split_ifs <;> first | omega | ring
      · rw [if_neg zero_j]
        apply advance_spec self first time _ within
        apply no_extra
        intro special
        exact zero_j ((word_zero_iff_fin_zero j hj).mpr special.2.2)
    · rw [if_neg zero_i]
      apply advance_spec self first time _ within
      apply no_extra
      intro special
      exact zero_i ((word_zero_iff_fin_zero i hi).mpr special.2.1)
  · rw [if_neg zero_mode]
    apply advance_spec self first time _ within
    apply no_extra
    intro special
    exact zero_mode ((word_zero_iff_fin_zero mode hm).mpr special.1)

theorem swapped_mixed_call (a : History.HistoryArray) (mode h : Std.Usize)
    (scales : Scales) (self : Tensor) (time : Std.Usize)
    (hh : h.val < 2) (within : time.val < 2) :
    free_surface.complete_work.poloidal.tensor.add_viscous_loop.body a mode 2#usize h scales self time=
    free_surface.complete_work.poloidal.tensor.add_viscous_loop.body a mode h 2#usize scales self time := by
  have inside : time < 2#usize := by scalar_tac
  have horizontal : h < 2#usize := by scalar_tac
  have not_vertical : h≠2#usize := by scalar_tac
  have two_stopped : ¬(2#usize:Std.Usize) < 2#usize := by decide
  unfold free_surface.complete_work.poloidal.tensor.add_viscous_loop.body
  simp only [if_pos inside,if_pos horizontal,if_neg two_stopped,if_neg not_vertical,↓reduceIte,bind_tc_ok]

theorem swapped_mixed_step_spec (a : History.HistoryArray) (mode h : Std.Usize)
    (scales : Scales) (self : Tensor) (time : Std.Usize)
    (hm : mode.val < 7) (hh : h.val < 2) (within : time.val < 2) :
    free_surface.complete_work.poloidal.tensor.add_viscous_loop.body a mode 2#usize h scales self time ⦃
      StepMeaning self time (ViscousTable.row time (fun n =>
        (natValue scales.viscous:ℝ)*viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ 2 ⟨h.val,by omega⟩
          ⟨time.val,by omega⟩ n)) ⦄ := by
  rw [swapped_mixed_call a mode h scales self time hh within,
    ViscousTable.viscous_symmetric (historyValue a) ⟨mode.val,hm⟩ 2 ⟨h.val,by omega⟩]
  exact mixed_step_spec a mode h scales self time hm hh within

theorem step_spec (a : History.HistoryArray) (mode i j : Std.Usize)
    (scales : Scales) (self : Tensor) (time : Std.Usize)
    (hm : mode.val < 7) (hi : i.val < 3) (hj : j.val < 3) (within : time.val < 2) :
    free_surface.complete_work.poloidal.tensor.add_viscous_loop.body a mode i j scales self time ⦃
      StepMeaning self time (ViscousTable.row time (fun n =>
        (natValue scales.viscous:ℝ)*viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩
          ⟨time.val,by omega⟩ n)) ⦄ := by
  by_cases horizontal_i : i.val < 2
  · by_cases horizontal_j : j.val < 2
    · exact horizontal_step_spec a mode i j scales self time hm horizontal_i horizontal_j within
    · have j_two : j=2#usize := by apply UScalar.eq_of_val_eq; scalar_tac
      subst j
      have same : (⟨(2#usize).val,hj⟩:Fin 3)=2 := by apply Fin.ext; norm_num
      rw [same]
      exact mixed_step_spec a mode i scales self time hm horizontal_i within
  · have i_two : i=2#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    subst i
    have same_i : (⟨(2#usize).val,hi⟩:Fin 3)=2 := by apply Fin.ext; norm_num
    rw [same_i]
    by_cases horizontal_j : j.val < 2
    · exact swapped_mixed_step_spec a mode j scales self time hm horizontal_j within
    · have j_two : j=2#usize := by apply UScalar.eq_of_val_eq; scalar_tac
      subst j
      have same_j : (⟨(2#usize).val,hj⟩:Fin 3)=2 := by apply Fin.ext; norm_num
      rw [same_j]
      exact vertical_step_spec a mode scales self time hm within

end
end Navier.PoloidalCompleteWork.ViscousSteps
