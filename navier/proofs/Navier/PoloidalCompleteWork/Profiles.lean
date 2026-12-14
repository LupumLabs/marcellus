import Navier.PoloidalCompleteWork.ProfileTable

/-! The actual seven-mode acceleration constructor, connected coefficient by
coefficient to the accepted doubled physical acceleration table. -/
namespace Navier.PoloidalCompleteWork.Profiles
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays ProfileUpdates
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem mode_zero_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (R Q : ℕ) (scales : Scales) (scale_meaning : ScalesMeaning R Q scales) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate 0#usize scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) 0 c) reply ⦄ := by
  have a1 := Input.array_index a 1#usize (by decide)
  have a2 := Input.array_index a 2#usize (by decide)
  have r0 := Input.array_index rate 0#usize (by decide)
  have r3 := Input.array_index rate 3#usize (by decide)
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new
  rw [profiles_zero_call,bind_tc_ok]
  simp only [a1,a2,r0,r3,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro bc hbc
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue profilesZero+
    coordinate 0#usize 0#usize 1#usize
      ((signedValue (arrayGet rate (3:Fin 4)):ℝ)*(natValue scales.temporal:ℝ)*((4#i64:Std.I64).val:ℝ))) _
    (add_rate_spec _ 0#usize 1#usize _ 4#i64 scales
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out1 h1
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out1+
    coordinate 0#usize 0#usize 2#usize
      ((signedValue (arrayGet rate (3:Fin 4)):ℝ)*(natValue scales.temporal:ℝ)*(((-6)#i64:Std.I64).val:ℝ))) _
    (add_rate_spec _ 0#usize 2#usize _ (-6)#i64 scales
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out2 h2
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out2+
    coordinate 1#usize 0#usize 1#usize
      ((signedValue (arrayGet rate (0:Fin 4)):ℝ)*(natValue scales.temporal:ℝ)*((2#i64:Std.I64).val:ℝ))) _
    (add_rate_spec _ 1#usize 1#usize _ 2#i64 scales
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out3 h3
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out3+
    coordinate 2#usize 0#usize 2#usize
      ((signedValue (arrayGet rate (3:Fin 4)):ℝ)*(natValue scales.temporal:ℝ)*(((-2)#i64:Std.I64).val:ℝ))) _
    (add_rate_spec _ 2#usize 2#usize _ (-2)#i64 scales
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out4 h4
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out4+
    coordinate 2#usize 0#usize 3#usize
      ((signedValue (arrayGet rate (3:Fin 4)):ℝ)*(natValue scales.temporal:ℝ)*((2#i64:Std.I64).val:ℝ))) _
    (add_rate_spec _ 2#usize 3#usize _ 2#i64 scales
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out5 h5
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out5+
    productPrefix 0#usize 2#usize (quadraticValue bc) (((-8)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize bc (-8)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out6 h6
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out6+
    productPrefix 1#usize 2#usize (quadraticValue bc) ((2#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 2#usize bc 2#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out7 h7
  change profilesValue out7=_
  rw [h7,h6,h5,h4,h3,h2,h1,profiles_zero_value,hbc,
    scale_meaning.nonlinear,scale_meaning.temporal]
  simpa [ProfileTable.assembly,scaledProduct,historyValue,rateValue,affineValue,arrayGet,Nat.cast_pow,Pi.smul_def,smul_eq_mul]
    using ProfileTable.assembly_eq (R:ℝ) (Q:ℝ) (historyValue a) (rateValue rate) (0:Fin 7)

private theorem mode_one_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (R Q : ℕ) (scales : Scales) (scale_meaning : ScalesMeaning R Q scales) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate 1#usize scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) 1 c) reply ⦄ := by
  have a0 := Input.array_index a 0#usize (by decide)
  have a2 := Input.array_index a 2#usize (by decide)
  have a3 := Input.array_index a 3#usize (by decide)
  have r1 := Input.array_index rate 1#usize (by decide)
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new
  rw [profiles_zero_call,bind_tc_ok]
  simp only [a0,a2,a3,r1,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro ac hac
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro cd hcd
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue profilesZero+
    coordinate 0#usize 0#usize 1#usize
      ((signedValue (arrayGet rate (1:Fin 4)):ℝ)*(natValue scales.temporal:ℝ)*(((-4)#i64:Std.I64).val:ℝ))) _
    (add_rate_spec _ 0#usize 1#usize _ (-4)#i64 scales
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out1 h1
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out1+
    productPrefix 0#usize 2#usize (quadraticValue ac) ((4#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize ac 4#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out2 h2
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out2+
    productPrefix 0#usize 2#usize (quadraticValue cd) ((2#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize cd 2#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out3 h3
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out3+
    productPrefix 0#usize 3#usize (quadraticValue cd) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 3#usize cd (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out4 h4
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out4+
    productPrefix 1#usize 2#usize (quadraticValue ac) (((-4)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 2#usize ac (-4)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out5 h5
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out5+
    productPrefix 1#usize 2#usize (quadraticValue cd) (((-3)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 2#usize cd (-3)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out6 h6
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out6+
    productPrefix 1#usize 3#usize (quadraticValue cd) ((4#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 3#usize cd 4#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out7 h7
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out7+
    productPrefix 2#usize 3#usize (quadraticValue cd) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 2#usize 3#usize cd (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out8 h8
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out8+
    productPrefix 2#usize 4#usize (quadraticValue cd) ((2#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 2#usize 4#usize cd 2#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out9 h9
  change profilesValue out9=_
  rw [h9,h8,h7,h6,h5,h4,h3,h2,h1,profiles_zero_value,hac,hcd,scale_meaning.nonlinear,scale_meaning.temporal]
  simpa [ProfileTable.assembly,scaledProduct,historyValue,rateValue,affineValue,arrayGet,Nat.cast_pow,Pi.smul_def,smul_eq_mul]
    using ProfileTable.assembly_eq (R:ℝ) (Q:ℝ) (historyValue a) (rateValue rate) (1:Fin 7)

private theorem mode_two_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (R Q : ℕ) (scales : Scales) (scale_meaning : ScalesMeaning R Q scales) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate 2#usize scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) 2 c) reply ⦄ := by
  have a0 := Input.array_index a 0#usize (by decide)
  have a1 := Input.array_index a 1#usize (by decide)
  have a3 := Input.array_index a 3#usize (by decide)
  have r2 := Input.array_index rate 2#usize (by decide)
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new
  rw [profiles_zero_call,bind_tc_ok]
  simp only [a0,a1,a3,r2,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro ab hab
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro bd hbd
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue profilesZero+
    coordinate 0#usize 0#usize 1#usize
      ((signedValue (arrayGet rate (2:Fin 4)):ℝ)*(natValue scales.temporal:ℝ)*(((-4)#i64:Std.I64).val:ℝ))) _
    (add_rate_spec _ 0#usize 1#usize _ (-4)#i64 scales
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out1 h1
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out1+
    coordinate 1#usize 0#usize 1#usize
      ((signedValue (arrayGet rate (2:Fin 4)):ℝ)*(natValue scales.temporal:ℝ)*((2#i64:Std.I64).val:ℝ))) _
    (add_rate_spec _ 1#usize 1#usize _ 2#i64 scales
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out2 h2
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out2+
    productPrefix 0#usize 2#usize (quadraticValue ab) (((-4)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize ab (-4)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out3 h3
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out3+
    productPrefix 0#usize 2#usize (quadraticValue bd) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize bd (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out4 h4
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out4+
    productPrefix 0#usize 3#usize (quadraticValue bd) ((4#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 3#usize bd 4#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out5 h5
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out5+
    productPrefix 1#usize 2#usize (quadraticValue ab) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 2#usize ab (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out6 h6
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out6+
    productPrefix 2#usize 3#usize (quadraticValue bd) ((2#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 2#usize 3#usize bd 2#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out7 h7
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out7+
    productPrefix 2#usize 4#usize (quadraticValue bd) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 2#usize 4#usize bd (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out8 h8
  change profilesValue out8=_
  rw [h8,h7,h6,h5,h4,h3,h2,h1,profiles_zero_value,hab,hbd,scale_meaning.nonlinear,scale_meaning.temporal]
  simpa [ProfileTable.assembly,scaledProduct,historyValue,rateValue,affineValue,arrayGet,Nat.cast_pow,Pi.smul_def,smul_eq_mul]
    using ProfileTable.assembly_eq (R:ℝ) (Q:ℝ) (historyValue a) (rateValue rate) (2:Fin 7)

private theorem mode_three_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (R Q : ℕ) (scales : Scales) (scale_meaning : ScalesMeaning R Q scales) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate 3#usize scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) 3 c) reply ⦄ := by
  have a0 := Input.array_index a 0#usize (by decide)
  have a1 := Input.array_index a 1#usize (by decide)
  have a3 := Input.array_index a 3#usize (by decide)
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new
  rw [profiles_zero_call,bind_tc_ok]
  simp only [a0,a1,a3,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro ab hab
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro bd hbd
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue profilesZero+
    productPrefix 0#usize 2#usize (quadraticValue ab) (((-4)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize ab (-4)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out1 h1
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out1+
    productPrefix 0#usize 2#usize (quadraticValue bd) ((2#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize bd 2#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out2 h2
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out2+
    productPrefix 0#usize 3#usize (quadraticValue bd) (((-4)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 3#usize bd (-4)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out3 h3
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out3+
    productPrefix 1#usize 2#usize (quadraticValue ab) ((2#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 2#usize ab 2#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out4 h4
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out4+
    productPrefix 2#usize 3#usize (quadraticValue bd) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 2#usize 3#usize bd (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out5 h5
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out5+
    productPrefix 2#usize 4#usize (quadraticValue bd) ((2#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 2#usize 4#usize bd 2#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out6 h6
  change profilesValue out6=_
  rw [h6,h5,h4,h3,h2,h1,profiles_zero_value,hab,hbd,scale_meaning.nonlinear]
  simpa [ProfileTable.assembly,scaledProduct,historyValue,rateValue,affineValue,arrayGet,Nat.cast_pow,Pi.smul_def,smul_eq_mul]
    using ProfileTable.assembly_eq (R:ℝ) (Q:ℝ) (historyValue a) (rateValue rate) (3:Fin 7)

private theorem mode_four_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (R Q : ℕ) (scales : Scales) (scale_meaning : ScalesMeaning R Q scales) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate 4#usize scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) 4 c) reply ⦄ := by
  have a0 := Input.array_index a 0#usize (by decide)
  have a2 := Input.array_index a 2#usize (by decide)
  have a3 := Input.array_index a 3#usize (by decide)
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new
  rw [profiles_zero_call,bind_tc_ok]
  simp only [a0,a2,a3,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro ac hac
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro cd hcd
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue profilesZero+
    productPrefix 0#usize 2#usize (quadraticValue ac) (((-4)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize ac (-4)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out1 h1
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out1+
    productPrefix 0#usize 2#usize (quadraticValue cd) (((-6)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize cd (-6)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out2 h2
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out2+
    productPrefix 0#usize 3#usize (quadraticValue cd) ((10#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 3#usize cd 10#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out3 h3
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out3+
    productPrefix 1#usize 2#usize (quadraticValue cd) ((1#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 2#usize cd 1#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out4 h4
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out4+
    productPrefix 1#usize 3#usize (quadraticValue cd) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 3#usize cd (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out5 h5
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out5+
    productPrefix 2#usize 3#usize (quadraticValue cd) ((2#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 2#usize 3#usize cd 2#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out6 h6
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out6+
    productPrefix 2#usize 4#usize (quadraticValue cd) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 2#usize 4#usize cd (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out7 h7
  change profilesValue out7=_
  rw [h7,h6,h5,h4,h3,h2,h1,profiles_zero_value,hac,hcd,scale_meaning.nonlinear]
  simpa [ProfileTable.assembly,scaledProduct,historyValue,rateValue,affineValue,arrayGet,Nat.cast_pow,Pi.smul_def,smul_eq_mul]
    using ProfileTable.assembly_eq (R:ℝ) (Q:ℝ) (historyValue a) (rateValue rate) (4:Fin 7)

private theorem mode_five_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (R Q : ℕ) (scales : Scales) (scale_meaning : ScalesMeaning R Q scales) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate 5#usize scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) 5 c) reply ⦄ := by
  have a1 := Input.array_index a 1#usize (by decide)
  have a2 := Input.array_index a 2#usize (by decide)
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new
  rw [profiles_zero_call,bind_tc_ok]
  simp only [a1,a2,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro bc hbc
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue profilesZero+
    productPrefix 1#usize 2#usize (quadraticValue bc) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 2#usize bc (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out1 h1
  change profilesValue out1=_
  rw [h1,profiles_zero_value,hbc,scale_meaning.nonlinear]
  simpa [ProfileTable.assembly,scaledProduct,historyValue,rateValue,affineValue,arrayGet,Nat.cast_pow,Pi.smul_def,smul_eq_mul]
    using ProfileTable.assembly_eq (R:ℝ) (Q:ℝ) (historyValue a) (rateValue rate) (5:Fin 7)

private theorem mode_six_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (R Q : ℕ) (scales : Scales) (scale_meaning : ScalesMeaning R Q scales) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate 6#usize scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) 6 c) reply ⦄ := by
  have a0 := Input.array_index a 0#usize (by decide)
  have a3 := Input.array_index a 3#usize (by decide)
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new
  rw [profiles_zero_call,bind_tc_ok]
  simp only [a0,a3,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro dd hdd
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ _) (by intro e; rfl) ?_
  intro ad had
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue profilesZero+
    productPrefix 0#usize 2#usize (quadraticValue dd) ((2#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 2#usize dd 2#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out1 h1
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out1+
    productPrefix 0#usize 3#usize (quadraticValue dd) (((-4)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 3#usize dd (-4)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out2 h2
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out2+
    productPrefix 0#usize 4#usize (quadraticValue dd) ((3#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 0#usize 4#usize dd 3#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out3 h3
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out3+
    productPrefix 1#usize 2#usize (quadraticValue ad) ((1#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 2#usize ad 1#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out4 h4
  refine mut_spec _ _ (fun state => profilesValue state=profilesValue out4+
    productPrefix 1#usize 3#usize (quadraticValue ad) (((-2)#i64:Std.I64).val:ℝ) 3) _
    (add_product_spec _ 1#usize 3#usize ad (-2)#i64
    (by decide) (by decide) (by scalar_tac)) (by intro e state; change True; trivial) ?_
  intro out5 h5
  change profilesValue out5=_
  rw [h5,h4,h3,h2,h1,profiles_zero_value,hdd,had,scale_meaning.nonlinear]
  simpa [ProfileTable.assembly,scaledProduct,historyValue,rateValue,affineValue,arrayGet,Nat.cast_pow,Pi.smul_def,smul_eq_mul]
    using ProfileTable.assembly_eq (R:ℝ) (Q:ℝ) (historyValue a) (rateValue rate) (6:Fin 7)

def modeWord (mode : Fin 7) : Std.Usize :=
  Usize.ofNatCore mode.val (by have within := mode.isLt; scalar_tac)

theorem mode_word_value (mode : Fin 7) : (modeWord mode).val=mode.val := by
  simp only [modeWord,Usize.ofNatCore,UScalar.ofNatCore_val_eq]

private theorem new_spec_fin (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (R Q : ℕ) (scales : Scales) (scale_meaning : ScalesMeaning R Q scales) (mode : Fin 7) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate (modeWord mode) scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) mode c) reply ⦄ := by
  fin_cases mode
  · have same : modeWord (0:Fin 7)=0#usize := by
      apply UScalar.eq_of_val_eq
      exact mode_word_value (0:Fin 7)
    change free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate (modeWord (0:Fin 7)) scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) (0:Fin 7) c) reply ⦄
    rw [same]
    exact mode_zero_spec a rate R Q scales scale_meaning
  · have same : modeWord (1:Fin 7)=1#usize := by
      apply UScalar.eq_of_val_eq
      exact mode_word_value (1:Fin 7)
    change free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate (modeWord (1:Fin 7)) scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) (1:Fin 7) c) reply ⦄
    rw [same]
    exact mode_one_spec a rate R Q scales scale_meaning
  · have same : modeWord (2:Fin 7)=2#usize := by
      apply UScalar.eq_of_val_eq
      exact mode_word_value (2:Fin 7)
    change free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate (modeWord (2:Fin 7)) scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) (2:Fin 7) c) reply ⦄
    rw [same]
    exact mode_two_spec a rate R Q scales scale_meaning
  · have same : modeWord (3:Fin 7)=3#usize := by
      apply UScalar.eq_of_val_eq
      exact mode_word_value (3:Fin 7)
    change free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate (modeWord (3:Fin 7)) scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) (3:Fin 7) c) reply ⦄
    rw [same]
    exact mode_three_spec a rate R Q scales scale_meaning
  · have same : modeWord (4:Fin 7)=4#usize := by
      apply UScalar.eq_of_val_eq
      exact mode_word_value (4:Fin 7)
    change free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate (modeWord (4:Fin 7)) scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) (4:Fin 7) c) reply ⦄
    rw [same]
    exact mode_four_spec a rate R Q scales scale_meaning
  · have same : modeWord (5:Fin 7)=5#usize := by
      apply UScalar.eq_of_val_eq
      exact mode_word_value (5:Fin 7)
    change free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate (modeWord (5:Fin 7)) scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) (5:Fin 7) c) reply ⦄
    rw [same]
    exact mode_five_spec a rate R Q scales scale_meaning
  · have same : modeWord (6:Fin 7)=6#usize := by
      apply UScalar.eq_of_val_eq
      exact mode_word_value (6:Fin 7)
    change free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate (modeWord (6:Fin 7)) scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) (6:Fin 7) c) reply ⦄
    rw [same]
    exact mode_six_spec a rate R Q scales scale_meaning

theorem new_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (R Q : ℕ) (scales : Scales) (scale_meaning : ScalesMeaning R Q scales)
    (mode : Std.Usize) (within : mode.val < 7) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.new a rate mode scales ⦃ reply =>
      ReplyMeaning (fun out => profilesValue out=
        fun c => accelerationProfile R Q (historyValue a) (rateValue rate) ⟨mode.val,within⟩ c) reply ⦄ := by
  have word_same : modeWord ⟨mode.val,within⟩=mode := by
    apply UScalar.eq_of_val_eq
    exact mode_word_value ⟨mode.val,within⟩
  simpa only [word_same] using new_spec_fin a rate R Q scales scale_meaning ⟨mode.val,within⟩

end
end Navier.PoloidalCompleteWork.Profiles
