import Navier.PoloidalCompleteWork.TensorArrays

/-! Exact mutable acceleration-profile updates. The admitted coordinate bounds
are precisely the emitted array bounds; arithmetic refusal remains permitted. -/
namespace Navier.PoloidalCompleteWork.ProfileUpdates
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def coordinate (component time depth : Std.Usize) (value : ℝ) : Fin 3 → AccelerationProfile :=
  fun c t n => if c.val=component.val ∧ t.val=time.val ∧ n.val=depth.val then value else 0

theorem insert_spec (self : Profiles) (component time depth : Std.Usize) (value : Signed)
    (hc : component.val < 3) (ht : time.val < 3) (hn : depth.val < 5) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.insert self component time depth value ⦃ out =>
      ReplyMeaning (fun _ => profilesValue out.2=profilesValue self+
        coordinate component time depth (signedValue value:ℝ)) out.1 ⦄ := by
  have cguard : ¬component≥3#usize := by scalar_tac
  have tguard : ¬time≥3#usize := by scalar_tac
  have nguard : ¬depth≥5#usize := by scalar_tac
  have readc := Input.array_index self.coefficients component hc
  have readt := Input.array_index (arrayGet self.coefficients ⟨component.val,hc⟩) time ht
  have readn := Input.array_index
    (arrayGet (arrayGet self.coefficients ⟨component.val,hc⟩) ⟨time.val,ht⟩) depth hn
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.insert
  rw [if_neg cguard,if_neg tguard,if_neg nguard,readc,bind_tc_ok,readt,bind_tc_ok,bind_tc_ok,readn,bind_tc_ok]
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists (Kernel.add_spec _ value .Acceleration)
  rw [called,bind_tc_ok]
  cases reply with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from,bind_tc_ok,spec_ok,ReplyMeaning]
  | Ok replacement =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    rw [index_mut self.coefficients component hc,bind_tc_ok]
    change (do
      let (row,back) ← Array.index_mut_usize (arrayGet self.coefficients ⟨component.val,hc⟩) time
      let updated ← Array.update row depth replacement
      ok ((.Ok () : core.result.Result Unit Refusal),
        (⟨self.coefficients.set component (back updated)⟩:Profiles))) ⦃ _ ⦄
    rw [index_mut (arrayGet self.coefficients ⟨component.val,hc⟩) time ht,bind_tc_ok]
    change (do
      let updated ← Array.update
        (arrayGet (arrayGet self.coefficients ⟨component.val,hc⟩) ⟨time.val,ht⟩) depth replacement
      ok ((.Ok () : core.result.Result Unit Refusal),
        (⟨self.coefficients.set component
          ((arrayGet self.coefficients ⟨component.val,hc⟩).set time updated)⟩:Profiles))) ⦃ _ ⦄
    rw [update (arrayGet (arrayGet self.coefficients ⟨component.val,hc⟩) ⟨time.val,ht⟩) depth hn replacement,
      bind_tc_ok]
    simp only [spec_ok,ReplyMeaning]
    funext c t n
    by_cases same_c : c.val=component.val
    · have c_eq : c=(⟨component.val,hc⟩:Fin 3) := Fin.ext same_c
      subst c
      by_cases same_t : t.val=time.val
      · have t_eq : t=(⟨time.val,ht⟩:Fin 3) := Fin.ext same_t
        subst t
        by_cases same_n : n.val=depth.val
        · have n_eq : n=(⟨depth.val,hn⟩:Fin 5) := Fin.ext same_n
          subst n
          simp only [profilesValue,profileArrayValue,get_set,↓reduceIte,Pi.add_apply,coordinate,and_self]
          have cast := congrArg (fun z : ℤ => (z:ℝ)) meaning.2
          simpa [profilesValue,profileArrayValue] using cast
        · simp [profilesValue,profileArrayValue,get_set,coordinate,same_n]
      · simp [profilesValue,profileArrayValue,get_set,coordinate,same_t]
    · simp [profilesValue,profileArrayValue,get_set,coordinate,same_c]

theorem add_rate_spec (self : Profiles) (component depth : Std.Usize) (value : Signed)
    (coefficient : Std.I64) (scales : Scales) (hc : component.val < 3) (hn : depth.val < 5)
    (not_minimum : coefficient≠IScalar.min .I64) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.add_rate
      self component depth value coefficient scales ⦃ out =>
      ReplyMeaning (fun _ => profilesValue out.2=profilesValue self+
        coordinate component 0#usize depth
          ((signedValue value:ℝ)*(natValue scales.temporal:ℝ)*(coefficient.val:ℝ))) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.add_rate
  rw [←bind_assoc_eq]
  refine branch_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .Acceleration)
    (by intro error; change True; trivial) ?_
  intro base hb
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ coefficient not_minimum .Acceleration)
    (by intro error; change True; trivial) ?_
  intro scaled hs
  have value_real : (signedValue scaled:ℝ)=
      (signedValue value:ℝ)*(natValue scales.temporal:ℝ)*(coefficient.val:ℝ) := by
    rw [hs.2,hb.2]
    push_cast
    rfl
  apply spec_mono (insert_spec self component 0#usize depth scaled hc (by decide) hn)
  intro out meaning
  rcases out with ⟨reply,current⟩
  cases reply with
  | Err error => trivial
  | Ok returned =>
    change profilesValue current=profilesValue self+coordinate component 0#usize depth (signedValue scaled:ℝ) at meaning
    simpa only [ReplyMeaning,value_real] using meaning

def productPrefix (component depth : Std.Usize) (value : Quadratic) (coefficient : ℝ)
    (count : ℕ) : Fin 3 → AccelerationProfile :=
  fun c t n => if c.val=component.val ∧ n.val=depth.val ∧ t.val < count
    then value t*coefficient else 0

theorem product_prefix_zero (component depth : Std.Usize) (value : Quadratic) (coefficient : ℝ) :
    productPrefix component depth value coefficient 0=0 := by
  funext c t n
  simp [productPrefix]

theorem product_prefix_step (component depth : Std.Usize) (value : Quadratic) (coefficient : ℝ)
    (time : Std.Usize) (within : time.val < 3) :
    productPrefix component depth value coefficient (time.val+1)=
      productPrefix component depth value coefficient time.val+
        coordinate component time depth (value ⟨time.val,within⟩*coefficient) := by
  funext c t n
  by_cases same_c : c.val=component.val
  · by_cases same_n : n.val=depth.val
    · by_cases earlier : t.val < time.val
      · have earlier_next : t.val < time.val+1 := by omega
        have not_now : ¬t.val=time.val := by omega
        simp [productPrefix,coordinate,same_c,same_n,earlier,earlier_next,not_now]
      · by_cases now : t.val=time.val
        · have same : t=(⟨time.val,within⟩:Fin 3) := Fin.ext now
          subst t
          simp [productPrefix,coordinate,same_c,same_n]
        · have not_yet : ¬t.val < time.val+1 := by omega
          simp [productPrefix,coordinate,same_c,same_n,earlier,now,not_yet]
    · simp [productPrefix,coordinate,same_c,same_n]
  · simp [productPrefix,coordinate,same_c]

theorem add_product_loop_spec (original current : Profiles) (component depth : Std.Usize)
    (value : Array Signed 3#usize) (coefficient : Std.I64) (time : Std.Usize)
    (hc : component.val < 3) (hn : depth.val < 5) (not_minimum : coefficient≠IScalar.min .I64)
    (bound : time.val≤3)
    (meaning : profilesValue current=profilesValue original+
      productPrefix component depth (quadraticValue value) (coefficient.val:ℝ) time.val) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.add_product_loop
      current component depth value coefficient time ⦃ out =>
      ReplyMeaning (fun _ => profilesValue out.2=profilesValue original+
        productPrefix component depth (quadraticValue value) (coefficient.val:ℝ) 3) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.add_product_loop
  apply loop.spec_decr_nat
    (measure := fun state : Profiles×Std.Usize => 3-state.2.val)
    (inv := fun state : Profiles×Std.Usize => state.2.val≤3 ∧
      profilesValue state.1=profilesValue original+
        productPrefix component depth (quadraticValue value) (coefficient.val:ℝ) state.2.val)
    (post := fun out => ReplyMeaning (fun _ => profilesValue out.2=profilesValue original+
      productPrefix component depth (quadraticValue value) (coefficient.val:ℝ) 3) out.1)
    (body := fun state =>
      free_surface.complete_work.poloidal.tensor.AccelerationProfiles.add_product_loop.body
        component depth value coefficient state.1 state.2)
    (x := (current,time))
  · intro state invariant
    rcases state with ⟨working,count⟩
    rcases invariant with ⟨inside,current_meaning⟩
    change count.val≤3 at inside
    change profilesValue working=profilesValue original+
      productPrefix component depth (quadraticValue value) (coefficient.val:ℝ) count.val at current_meaning
    unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.add_product_loop.body
    by_cases within : count.val < 3
    · have admitted : count < 3#usize := by scalar_tac
      rw [if_pos admitted,Input.array_index value count within,bind_tc_ok]
      obtain ⟨reply,called,scaled_meaning⟩ := spec_imp_exists
        (Kernel.scale_spec _ coefficient not_minimum .Acceleration)
      rw [called,bind_tc_ok]
      cases reply with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from,bind_tc_ok,spec_ok,ReplyMeaning]
      | Ok scaled =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
        obtain ⟨⟨inserted,updated⟩,insert_call,insert_meaning⟩ := spec_imp_exists
          (insert_spec working component count depth scaled hc within hn)
        rw [insert_call,bind_tc_ok]
        cases inserted with
        | Err error =>
          change (ok (ControlFlow.done ((.Err error : core.result.Result Unit Refusal),updated)) :
            Result (ControlFlow (Profiles×Std.Usize) ((core.result.Result Unit Refusal)×Profiles))) ⦃ _ ⦄
          simp only [spec_ok,ReplyMeaning]
        | Ok returned =>
          cases returned
          change (do let next ← count+1#usize
                     ok (ControlFlow.cont (updated,next))) ⦃ _ ⦄
          obtain ⟨next,advanced,next_value⟩ := spec_imp_exists
            (Std.Usize.add_spec (x:=count) (y:=1#usize) (by scalar_tac))
          have next_count : next.val=count.val+1 := by scalar_tac
          rw [advanced,bind_tc_ok]
          simp only [spec_ok]
          refine ⟨⟨by omega,?_⟩,by omega⟩
          change profilesValue updated=profilesValue working+
            coordinate component count depth (signedValue scaled:ℝ) at insert_meaning
          have scalar_value : (signedValue scaled:ℝ)=
              quadraticValue value ⟨count.val,within⟩*(coefficient.val:ℝ) := by
            rw [scaled_meaning.2]
            push_cast
            rfl
          rw [insert_meaning,current_meaning,scalar_value,next_count,product_prefix_step]
          exact add_assoc _ _ _
    · have stopped : ¬count < 3#usize := by scalar_tac
      have at_end : count.val=3 := by omega
      simp only [if_neg stopped,spec_ok,ReplyMeaning]
      simpa only [at_end] using current_meaning
  · exact ⟨bound,meaning⟩

theorem add_product_spec (self : Profiles) (component depth : Std.Usize)
    (value : Array Signed 3#usize) (coefficient : Std.I64)
    (hc : component.val < 3) (hn : depth.val < 5) (not_minimum : coefficient≠IScalar.min .I64) :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.add_product
      self component depth value coefficient ⦃ out =>
      ReplyMeaning (fun _ => profilesValue out.2=profilesValue self+
        productPrefix component depth (quadraticValue value) (coefficient.val:ℝ) 3) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.add_product
  exact add_product_loop_spec self self component depth value coefficient 0#usize hc hn not_minimum
    (by decide) (by simp [product_prefix_zero])

end
end Navier.PoloidalCompleteWork.ProfileUpdates
