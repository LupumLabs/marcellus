import Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentCalls

/-! Successful-return meanings for the actual emitted moment loops. Refusal
or outer failure grants no moment. The local arithmetic semantics parameter
must be discharged by actual Context proofs in final source composition.
-/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.Moments

open WordMeaning SharedArithmetic MomentCalls
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

theorem time_coefficient_loop_successful (ops : Semantics) (ctx : Context) (value : TimeValues)
    (t : Usize) (ht : t.val<3) (coefficient : Integer 16#usize) (u : Usize)
    (hu : u.val≤3) (out : Integer 16#usize) (next : Context)
    (actual : polynomial.time_square_coefficient_loop ctx value t coefficient u=ok (.Ok out,next)) :
    intDenote out=intDenote coefficient+tail (timeTerm value ⟨t.val,ht⟩) u.val := by
  let f := timeTerm value ⟨t.val,ht⟩
  let goal := intDenote coefficient+tail f u.val
  let inv := fun state : Context × Integer 16#usize × Usize =>
    state.2.2.val≤3 ∧ intDenote state.2.1+tail f state.2.2.val=goal
  let post := fun returned : core.result.Result (Integer 16#usize) Refusal × Context =>
    ∀ output final,returned=(.Ok output,final) → intDenote output=goal
  unfold polynomial.time_square_coefficient_loop at actual
  have checked : post (.Ok out,next) := LoopFacts.successful
    (fun (context,word,index) => polynomial.time_square_coefficient_loop.body value t context word index)
    inv (fun state => 3-state.2.2.val) post
    (by
      rintro ⟨context,word,index⟩ ⟨context1,word1,index1⟩ ⟨within,identity⟩ called
      obtain ⟨active,advanced,changed⟩ := time_coefficient_body ops context value t ht word index
        (.cont (context1,word1,index1)) called
      refine ⟨⟨?_,?_⟩,?_⟩
      · change index1.val≤3
        omega
      · change intDenote word1+tail f index1.val=goal
        change intDenote word1=intDenote word+f ⟨index.val,active⟩ at changed
        rw [advanced,changed,add_assoc,← tail_step f index.val active]
        exact identity
      · change 3-index1.val<3-index.val
        omega)
    (by
      rintro ⟨context,word,index⟩ returned ⟨within,identity⟩ called output final same
      subst returned
      obtain ⟨finished,rfl⟩ := time_coefficient_body ops context value t ht word index
        (.done (.Ok output,final)) called
      simpa only [tail_end f index.val finished,add_zero] using identity)
    (ctx,coefficient,u) ⟨hu,rfl⟩ (.Ok out,next) actual
  exact checked out next rfl

theorem time_coefficient_successful (ops : Semantics) (ctx : Context) (value : TimeValues)
    (t : Usize) (ht : t.val<3) (out : Integer 16#usize) (next : Context)
    (actual : polynomial.time_square_coefficient ctx value t=ok (.Ok out,next)) :
    intDenote out=∑ u,timeInteger value u*(timeWord ⟨t.val,ht⟩ u).val := by
  have h := time_coefficient_loop_successful ops ctx value t ht
    (free_surface.response.residual.arithmetic.Integer.ZERO 16#usize) t ht.le out next actual
  rw [ops.zero,zero_add] at h
  rw [tail_full] at h
  · exact h
  · intro u hu
    simp only [timeTerm,time_below ⟨t.val,ht⟩ u hu,Nat.cast_zero,mul_zero]

theorem spatial_coefficient_loop_successful (ops : Semantics) (ctx : Context) (value : Row 160#usize)
    (k : Usize) (hk : k.val<10) (coefficient : Integer 160#usize) (i : Usize)
    (hi : i.val≤10) (out : Integer 160#usize) (next : Context)
    (actual : polynomial.spatial_coefficient_loop ctx coefficient value k i=ok (.Ok (),next,out)) :
    intDenote out=intDenote coefficient+tail (spaceTerm value ⟨k.val,hk⟩) i.val := by
  let f := spaceTerm value ⟨k.val,hk⟩
  let goal := intDenote coefficient+tail f i.val
  let inv := fun state : Context × Integer 160#usize × Usize =>
    state.2.2.val≤10 ∧ intDenote state.2.1+tail f state.2.2.val=goal
  let post := fun returned : core.result.Result Unit Refusal × Context × Integer 160#usize =>
    ∀ output final,returned=(.Ok (),final,output) → intDenote output=goal
  unfold polynomial.spatial_coefficient_loop at actual
  have checked : post (.Ok (),next,out) := LoopFacts.successful
    (fun (context,word,index) => polynomial.spatial_coefficient_loop.body value k context word index)
    inv (fun state => 10-state.2.2.val) post
    (by
      rintro ⟨context,word,index⟩ ⟨context1,word1,index1⟩ ⟨within,identity⟩ called
      obtain ⟨active,advanced,changed⟩ := spatial_coefficient_body ops context value k hk word index
        (.cont (context1,word1,index1)) called
      refine ⟨⟨?_,?_⟩,?_⟩
      · change index1.val≤10
        omega
      · change intDenote word1+tail f index1.val=goal
        change intDenote word1=intDenote word+f ⟨index.val,active⟩ at changed
        rw [advanced,changed,add_assoc,← tail_step f index.val active]
        exact identity
      · change 10-index1.val<10-index.val
        omega)
    (by
      rintro ⟨context,word,index⟩ returned ⟨within,identity⟩ called output final same
      subst returned
      obtain ⟨finished,rfl⟩ := spatial_coefficient_body ops context value k hk word index
        (.done (.Ok (),final,output)) called
      simpa only [tail_end f index.val finished,add_zero] using identity)
    (ctx,coefficient,i) ⟨hi,rfl⟩ (.Ok (),next,out) actual
  exact checked out next rfl

theorem spatial_coefficient_successful (ops : Semantics) (ctx : Context) (value : Row 160#usize)
    (k : Usize) (hk : k.val<10) (coefficient out : Integer 160#usize) (next : Context)
    (actual : polynomial.spatial_coefficient ctx coefficient value k=ok (.Ok (),next,out)) :
    intDenote out=intDenote coefficient+∑ i,rowInteger value i*(spaceWord ⟨k.val,hk⟩ i).val := by
  have h := spatial_coefficient_loop_successful ops ctx value k hk coefficient k hk.le out next actual
  rw [tail_full] at h
  · exact h
  · intro i hi
    simp only [spaceTerm,space_below ⟨k.val,hk⟩ i hi,Nat.cast_zero,mul_zero]

theorem tensor_time_coefficient_loop_successful (ops : Semantics) (ctx : Context) (value : Flux)
    (t k : Usize) (ht : t.val<3) (hk : k.val<10) (coefficient : Integer 160#usize) (u : Usize)
    (hu : u.val≤3) (out : Integer 160#usize) (next : Context)
    (actual : polynomial.square_time_coefficient_loop ctx value t k coefficient u=ok (.Ok out,next)) :
    intDenote out=intDenote coefficient+tail (tensorTimeTerm value ⟨t.val,ht⟩ ⟨k.val,hk⟩) u.val := by
  let f := tensorTimeTerm value ⟨t.val,ht⟩ ⟨k.val,hk⟩
  let goal := intDenote coefficient+tail f u.val
  let inv := fun state : Context × Integer 160#usize × Usize =>
    state.2.2.val≤3 ∧ intDenote state.2.1+tail f state.2.2.val=goal
  let post := fun returned : core.result.Result (Integer 160#usize) Refusal × Context =>
    ∀ output final,returned=(.Ok output,final) → intDenote output=goal
  unfold polynomial.square_time_coefficient_loop at actual
  have checked : post (.Ok out,next) := LoopFacts.successful
    (fun (context,word,index) => polynomial.square_time_coefficient_loop.body value t k context word index)
    inv (fun state => 3-state.2.2.val) post
    (by
      rintro ⟨context,word,index⟩ ⟨context1,word1,index1⟩ ⟨within,identity⟩ called
      obtain ⟨active,advanced,changed⟩ := tensor_time_coefficient_body ops context value t k ht hk word index
        (.cont (context1,word1,index1)) called
      refine ⟨⟨?_,?_⟩,?_⟩
      · change index1.val≤3
        omega
      · change intDenote word1+tail f index1.val=goal
        change intDenote word1=intDenote word+f ⟨index.val,active⟩ at changed
        rw [advanced,changed,add_assoc,← tail_step f index.val active]
        exact identity
      · change 3-index1.val<3-index.val
        omega)
    (by
      rintro ⟨context,word,index⟩ returned ⟨within,identity⟩ called output final same
      subst returned
      obtain ⟨finished,rfl⟩ := tensor_time_coefficient_body ops context value t k ht hk word index
        (.done (.Ok output,final)) called
      simpa only [tail_end f index.val finished,add_zero] using identity)
    (ctx,coefficient,u) ⟨hu,rfl⟩ (.Ok out,next) actual
  exact checked out next rfl

theorem tensor_time_coefficient_successful (ops : Semantics) (ctx : Context) (value : Flux)
    (t k : Usize) (ht : t.val<3) (hk : k.val<10) (out : Integer 160#usize) (next : Context)
    (actual : polynomial.square_time_coefficient ctx value t k=ok (.Ok out,next)) :
    intDenote out=∑ u,tensorInteger value u ⟨k.val,hk⟩*(timeWord ⟨t.val,ht⟩ u).val := by
  have h := tensor_time_coefficient_loop_successful ops ctx value t k ht hk
    (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize) t ht.le out next actual
  rw [ops.zero,zero_add] at h
  rw [tail_full] at h
  · exact h
  · intro u hu
    simp only [tensorTimeTerm,time_below ⟨t.val,ht⟩ u hu,Nat.cast_zero,mul_zero]

theorem magnitude_loop_successful {n : ℕ}
    (body : Context → Integer 160#usize → Usize →
      Result (ControlFlow (Context × Integer 160#usize × Usize)
        (core.result.Result (Register 160#usize) Refusal × Context)))
    (f : Fin n → ℤ)
    (step : ∀ ctx sum i flow,body ctx sum i=ok flow → MagnitudeStep f sum i flow)
    (ctx : Context) (sum : Integer 160#usize) (i : Usize) (hi : i.val≤ n)
    (nonnegative : 0 ≤ intDenote sum+tail f i.val) (out : Register 160#usize) (next : Context)
    (actual : loop (fun (c,s,j) => body c s j) (ctx,sum,i)=ok (.Ok out,next)) :
    (natDenote out : ℤ)=intDenote sum+tail f i.val := by
  let goal := intDenote sum+tail f i.val
  let inv := fun state : Context × Integer 160#usize × Usize =>
    state.2.2.val≤ n ∧ intDenote state.2.1+tail f state.2.2.val=goal
  let post := fun returned : core.result.Result (Register 160#usize) Refusal × Context =>
    ∀ output final,returned=(.Ok output,final) → (natDenote output : ℤ)=goal
  have checked : post (.Ok out,next) := LoopFacts.successful
    (fun (c,s,j) => body c s j) inv (fun state => n-state.2.2.val) post
    (by
      rintro ⟨context,word,index⟩ ⟨context1,word1,index1⟩ ⟨within,identity⟩ called
      obtain ⟨active,advanced,changed⟩ := step context word index (.cont (context1,word1,index1)) called
      refine ⟨⟨?_,?_⟩,?_⟩
      · change index1.val≤ n
        omega
      · change intDenote word1+tail f index1.val=goal
        rw [advanced,changed,add_assoc,← tail_step f index.val active]
        exact identity
      · change n-index1.val< n-index.val
        omega)
    (by
      rintro ⟨context,word,index⟩ returned ⟨within,identity⟩ called output final same
      subst returned
      obtain ⟨finished,rfl⟩ := step context word index (.done (.Ok output,final)) called
      have meaning : intDenote word=goal := by
        simpa only [tail_end f index.val finished,add_zero] using identity
      rw [nonneg_magnitude word (by rw [meaning]; exact nonnegative),meaning])
    (ctx,sum,i) ⟨hi,rfl⟩ (.Ok out,next) actual
  exact checked out next rfl

theorem sum_loop_successful {n : ℕ}
    (body : Context → Integer 160#usize → Usize →
      Result (ControlFlow (Context × Integer 160#usize × Usize)
        (core.result.Result Unit Refusal × Context × Integer 160#usize)))
    (f : Fin n → ℤ)
    (step : ∀ ctx sum i flow,body ctx sum i=ok flow → SumStep f sum i flow)
    (ctx : Context) (sum : Integer 160#usize) (i : Usize) (hi : i.val≤ n)
    (out : Integer 160#usize) (next : Context)
    (actual : loop (fun (c,s,j) => body c s j) (ctx,sum,i)=ok (.Ok (),next,out)) :
    intDenote out=intDenote sum+tail f i.val := by
  let goal := intDenote sum+tail f i.val
  let inv := fun state : Context × Integer 160#usize × Usize =>
    state.2.2.val≤ n ∧ intDenote state.2.1+tail f state.2.2.val=goal
  let post := fun returned : core.result.Result Unit Refusal × Context × Integer 160#usize =>
    ∀ output final,returned=(.Ok (),final,output) → intDenote output=goal
  have checked : post (.Ok (),next,out) := LoopFacts.successful
    (fun (c,s,j) => body c s j) inv (fun state => n-state.2.2.val) post
    (by
      rintro ⟨context,word,index⟩ ⟨context1,word1,index1⟩ ⟨within,identity⟩ called
      obtain ⟨active,advanced,changed⟩ := step context word index (.cont (context1,word1,index1)) called
      refine ⟨⟨?_,?_⟩,?_⟩
      · change index1.val≤ n
        omega
      · change intDenote word1+tail f index1.val=goal
        rw [advanced,changed,add_assoc,← tail_step f index.val active]
        exact identity
      · change n-index1.val< n-index.val
        omega)
    (by
      rintro ⟨context,word,index⟩ returned ⟨within,identity⟩ called output final same
      subst returned
      obtain ⟨finished,rfl⟩ := step context word index (.done (.Ok (),final,output)) called
      simpa only [tail_end f index.val finished,add_zero] using identity)
    (ctx,sum,i) ⟨hi,rfl⟩ (.Ok (),next,out) actual
  exact checked out next rfl

def timeCoefficient (value : TimeValues) (t : Fin 3) : ℤ :=
  ∑ u,timeInteger value u*(timeWord t u).val

def timeSquareTerm (value : TimeValues) (t : Fin 3) : ℤ :=
  (15/(2*t.val+1) : ℕ)*(timeCoefficient value t)^2

theorem time_square_body (ops : Semantics) (ctx : Context) (value : TimeValues)
    (sum : Integer 160#usize) (t : Usize)
    (flow : ControlFlow (Context × Integer 160#usize × Usize)
      (core.result.Result (Register 160#usize) Refusal × Context))
    (actual : polynomial.time_square_loop.body value ctx sum t=ok flow) :
    MagnitudeStep (timeSquareTerm value) sum t flow := by
  unfold polynomial.time_square_loop.body at actual
  by_cases active : t<3#usize
  · have ht : t.val<3 := by scalar_tac
    rw [if_pos active] at actual
    cases coefficientCall : polynomial.time_square_coefficient ctx value t with
    | fail error => simp only [coefficientCall,bind_tc_fail] at actual; cases actual
    | div => simp only [coefficientCall,bind_tc_div] at actual; cases actual
    | ok pair =>
      rcases pair with ⟨returned,ctx1⟩
      cases returned with
      | Err error =>
        simp only [coefficientCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        trivial
      | Ok coefficient =>
        have meaningCoefficient := time_coefficient_successful ops ctx value t ht coefficient ctx1 coefficientCall
        simp only [coefficientCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch] at actual
        cases squareCall : arithmetic.Context.mul_nat 160#usize ctx1 coefficient.magnitude coefficient.magnitude with
        | fail error => simp [squareCall] at actual
        | div => simp [squareCall] at actual
        | ok pair =>
          rcases pair with ⟨returned,ctx2⟩
          cases returned with
          | Err error =>
            simp only [squareCall,bind_tc_ok,uncurry_apply_pair,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            cases actual
            trivial
          | Ok squared =>
            have meaningSquare := ops.mul_nat 160#usize ctx1 coefficient.magnitude coefficient.magnitude squared ctx2 squareCall
            simp only [squareCall,bind_tc_ok,uncurry_apply_pair] at actual
            rw [time_weight_then _ t ht] at actual
            cases weightCall : arithmetic.Context.word_nat ctx2 squared (timeWeightWord ⟨t.val,ht⟩) with
            | fail error => simp [weightCall] at actual
            | div => simp [weightCall] at actual
            | ok pair =>
              rcases pair with ⟨returned,ctx3⟩
              cases returned with
              | Err error =>
                simp only [weightCall,bind_tc_ok,uncurry_apply_pair,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                cases actual
                trivial
              | Ok weighted =>
                have meaningWeight := ops.word_nat ctx2 squared _ weighted ctx3 weightCall
                simp only [weightCall,bind_tc_ok,uncurry_apply_pair] at actual
                cases signedCall : free_surface.response.residual.arithmetic.Integer.signed weighted false with
                | fail error => simp [signedCall] at actual
                | div => simp [signedCall] at actual
                | ok term =>
                  have meaningSigned := ops.signed weighted false term signedCall
                  simp only [signedCall,bind_tc_ok] at actual
                  cases addCall : arithmetic.Context.add ctx3 sum term with
                  | fail error => simp [addCall] at actual
                  | div => simp [addCall] at actual
                  | ok pair =>
                    rcases pair with ⟨returned,ctx4⟩
                    cases returned with
                    | Err error =>
                      simp only [addCall,bind_tc_ok,uncurry_apply_pair,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                      cases actual
                      trivial
                    | Ok output =>
                      have meaningAdd := ops.add ctx3 sum term output ctx4 addCall
                      simp only [addCall,bind_tc_ok,uncurry_apply_pair] at actual
                      obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
                        (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
                      have nextVal : next.val=t.val+1 := by scalar_tac
                      rw [advanced,bind_tc_ok] at actual
                      cases actual
                      refine ⟨ht,nextVal,?_⟩
                      change intDenote output=intDenote sum+timeSquareTerm value ⟨t.val,ht⟩
                      rw [meaningAdd,meaningSigned,meaningWeight,meaningSquare]
                      push_cast
                      rw [← pow_two,magnitude_square,meaningCoefficient]
                      change intDenote sum+(timeCoefficient value ⟨t.val,ht⟩)^2*(15/(2*t.val+1) : ℕ)=
                        intDenote sum+(15/(2*t.val+1) : ℕ)*(timeCoefficient value ⟨t.val,ht⟩)^2
                      ring
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

theorem time_square_successful (ops : Semantics) (ctx : Context) (value : TimeValues)
    (out : Register 160#usize) (next : Context)
    (actual : polynomial.time_square ctx value=ok (.Ok out,next)) :
    (natDenote out : ℚ)=ChartMoments.timeSquare (timeRational value) := by
  have nonnegative : 0 ≤ (intDenote (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize)+
      tail (timeSquareTerm value) 0) := by
    rw [ops.zero,zero_add,tail_zero]
    exact Finset.sum_nonneg (fun t _ => mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _))
  have meaning := magnitude_loop_successful
    (fun c s t => polynomial.time_square_loop.body value c s t) (timeSquareTerm value)
    (fun c s t flow called => time_square_body ops c value s t flow called)
    ctx (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize) 0#usize
    (by decide) nonnegative out next actual
  rw [ops.zero,zero_add] at meaning
  change (natDenote out : ℤ)=tail (timeSquareTerm value) 0 at meaning
  have full : (natDenote out : ℤ)=∑ t,timeSquareTerm value t := meaning.trans (tail_zero _)
  have rational : (natDenote out : ℚ)=∑ t,(timeSquareTerm value t : ℚ) := by exact_mod_cast full
  calc
    _=∑ t,(timeSquareTerm value t : ℚ) := rational
    _=ChartMoments.timeSquare (timeRational value) := by
      unfold ChartMoments.timeSquare
      apply Finset.sum_congr rfl
      intro t _
      simp only [timeSquareTerm,timeCoefficient,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sum]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      have word : ((timeWord t u).val : ℚ)=(TensorMoments.temporalTable t u : ℚ) := by
        exact_mod_cast time_word_int t u
      simp only [word,timeRational]
      ring

def ScanStep {n : ℕ} (f : Fin n → ℤ) (nonzero : Bool) (i : Usize)
    (flow : ControlFlow (Bool × Usize) Bool) : Prop :=
  match flow with
  | .cont (next,index) => ∃ hi : i.val< n,index.val=i.val+1 ∧
      (next=false → nonzero=false ∧ f ⟨i.val,hi⟩=0)
  | .done output => n ≤ i.val ∧ output=nonzero

theorem scan_loop_false {n : ℕ} (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (f : Fin n → ℤ)
    (step : ∀ nonzero i flow,body nonzero i=ok flow → ScanStep f nonzero i flow)
    (nonzero : Bool) (actual : loop (fun (b,i) => body b i) (nonzero,0#usize)=ok false) :
    nonzero=false ∧ ∀ j,f j=0 := by
  let inv := fun state : Bool × Usize => state.2.val≤ n ∧
    (state.1=false → nonzero=false ∧ ∀ j,j.val< state.2.val → f j=0)
  let post := fun output : Bool => output=false → nonzero=false ∧ ∀ j,f j=0
  have checked : post false := LoopFacts.successful
    (fun (b,i) => body b i) inv (fun state => n-state.2.val) post
    (by
      rintro ⟨before,index⟩ ⟨after,index1⟩ ⟨within,zero⟩ called
      obtain ⟨active,advanced,changed⟩ := step before index (.cont (after,index1)) called
      refine ⟨⟨?_,?_⟩,?_⟩
      · change index1.val≤ n
        omega
      · intro hafter
        obtain ⟨hbefore,current⟩ := changed hafter
        obtain ⟨initial,previous⟩ := zero hbefore
        refine ⟨initial,?_⟩
        intro j hj
        have hj' : j.val< index1.val := hj
        by_cases earlier : j.val< index.val
        · exact previous j earlier
        · have same : j=⟨index.val,active⟩ := Fin.ext (by change j.val=index.val; omega)
          simpa only [same] using current
      · change n-index1.val< n-index.val
        omega)
    (by
      rintro ⟨before,index⟩ output ⟨within,zero⟩ called outputFalse
      obtain ⟨finished,same⟩ := step before index (.done output) called
      obtain ⟨initial,previous⟩ := zero (same.symm.trans outputFalse)
      refine ⟨initial,?_⟩
      intro j
      exact previous j (by change j.val< index.val; have := j.isLt; omega))
    (nonzero,0#usize) ⟨by change 0≤ n; omega,by intro h; exact ⟨h,by intro j hj; change j.val<0 at hj; omega⟩⟩
    false actual
  exact checked rfl

theorem coefficient_nonzero_false (ops : Semantics) (value : Integer 160#usize)
    (actual : polynomial.square_coefficient_nonzero value=ok false) : intDenote value=0 := by
  unfold polynomial.square_coefficient_nonzero at actual
  obtain ⟨empty,called,remaining⟩ := ResultFacts.bind_success _ _ _ actual
  have emptyTrue : empty=true := by
    cases empty with
    | false => cases remaining
    | true => rfl
  have magnitudeZero := (ops.is_zero value.magnitude empty called).mp emptyTrue
  change (if value.negative then -(natDenote value.magnitude : ℤ) else (natDenote value.magnitude : ℤ))=0
  simp only [magnitudeZero,Nat.cast_zero,neg_zero,ite_self]

theorem nonzero_row_body (ops : Semantics) (value : Flux) (t : Usize) (ht : t.val<3)
    (nonzero : Bool) (i : Usize) (flow : ControlFlow (Bool × Usize) Bool)
    (actual : polynomial.square_nonzero_loop0_loop0.body value t nonzero i=ok flow) :
    ScanStep (fun j => tensorInteger value ⟨t.val,ht⟩ j) nonzero i flow := by
  unfold polynomial.square_nonzero_loop0_loop0.body at actual
  by_cases active : i<10#usize
  · have hi : i.val<10 := by scalar_tac
    rw [if_pos active,Navier.FreeSurfaceResponseDetailSource.ArrayFacts.entry_call value t ht,
      bind_tc_ok,Navier.FreeSurfaceResponseDetailSource.ArrayFacts.entry_call
        (Navier.FreeSurfaceResponseDetailSource.ArrayFacts.entry value ⟨t.val,ht⟩) i hi,
      bind_tc_ok] at actual
    obtain ⟨current,called,remaining⟩ := ResultFacts.bind_success _ _ _ actual
    obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val=i.val+1 := by scalar_tac
    rw [advanced,bind_tc_ok] at remaining
    cases remaining
    refine ⟨hi,nextVal,?_⟩
    intro falseFlag
    have both : nonzero=false ∧ current=false := by cases nonzero <;> cases current <;> simp_all
    refine ⟨both.1,?_⟩
    exact coefficient_nonzero_false ops _ (by simpa only [both.2] using called)
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

theorem nonzero_row_false (ops : Semantics) (value : Flux) (nonzero : Bool) (t : Usize)
    (ht : t.val<3)
    (actual : polynomial.square_nonzero_loop0_loop0 value nonzero t 0#usize=ok false) :
    nonzero=false ∧ ∀ j,tensorInteger value ⟨t.val,ht⟩ j=0 := by
  exact scan_loop_false (fun b i => polynomial.square_nonzero_loop0_loop0.body value t b i)
    (fun j => tensorInteger value ⟨t.val,ht⟩ j)
    (fun b i flow called => nonzero_row_body ops value t ht b i flow called) nonzero actual

theorem nonzero_outer_false (ops : Semantics) (value : Flux)
    (actual : polynomial.square_nonzero value=ok false) : ∀ t i,tensorInteger value t i=0 := by
  let inv := fun state : Bool × Usize => state.2.val≤3 ∧
    (state.1=false → ∀ t,t.val< state.2.val → ∀ i,tensorInteger value t i=0)
  let post := fun output : Bool => output=false → ∀ t i,tensorInteger value t i=0
  have checked : post false := LoopFacts.successful
    (fun (b,t) => polynomial.square_nonzero_loop0.body value b t)
    inv (fun state => 3-state.2.val) post
    (by
      rintro ⟨before,t⟩ ⟨after,t1⟩ ⟨within,zero⟩ called
      change polynomial.square_nonzero_loop0.body value before t=ok (.cont (after,t1)) at called
      unfold polynomial.square_nonzero_loop0.body at called
      by_cases active : t<3#usize
      · have ht : t.val<3 := by scalar_tac
        rw [if_pos active] at called
        obtain ⟨middle,rowCall,remaining⟩ := ResultFacts.bind_success _ _ _ called
        obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
        have nextVal : next.val=t.val+1 := by scalar_tac
        rw [advanced,bind_tc_ok] at remaining
        cases remaining
        refine ⟨⟨?_,?_⟩,?_⟩
        · change t1.val≤3
          omega
        · intro falseFlag
          change after=false at falseFlag
          obtain ⟨beforeFalse,current⟩ := nonzero_row_false ops value before t ht
            (by simpa only [falseFlag] using rowCall)
          intro u hu i
          have hu' : u.val< t1.val := hu
          by_cases earlier : u.val< t.val
          · exact zero beforeFalse u earlier i
          · have same : u=⟨t.val,ht⟩ := Fin.ext (by change u.val=t.val; omega)
            simpa only [same] using current i
        · change 3-t1.val<3-t.val
          omega
      · simp only [if_neg active] at called
        cases called)
    (by
      rintro ⟨before,t⟩ output ⟨within,zero⟩ called falseFlag
      change polynomial.square_nonzero_loop0.body value before t=ok (.done output) at called
      unfold polynomial.square_nonzero_loop0.body at called
      by_cases active : t<3#usize
      · have ht : t.val<3 := by scalar_tac
        rw [if_pos active] at called
        obtain ⟨middle,rowCall,remaining⟩ := ResultFacts.bind_success _ _ _ called
        obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
        rw [advanced,bind_tc_ok] at remaining
        cases remaining
      · rw [if_neg active] at called
        cases called
        intro u i
        exact zero falseFlag u (by have := u.isLt; scalar_tac) i)
    (false,0#usize) ⟨by change 0≤3; omega,by intro h t ht; change t.val<0 at ht; omega⟩
    false actual
  exact checked rfl

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts

def spatialCoefficient (value : Row 160#usize) (k : Fin 10) : ℤ :=
  ∑ i,rowInteger value i*(spaceWord k i).val

def SpatialRowStep (value out : Row 160#usize) (k : Usize)
    (flow : ControlFlow (Context × Row 160#usize × Usize)
      (core.result.Result Unit Refusal × Context × Row 160#usize)) : Prop :=
  match flow with
  | .cont (_,next,index) => ∃ _hk : k.val<10,index.val=k.val+1 ∧
      ∀ j,rowInteger next j=rowInteger out j+
        (if j.val=k.val then spatialCoefficient value j else 0)
  | .done (.Err _,_,_) => True
  | .done (.Ok (),_,output) => 10 ≤ k.val ∧ output=out

theorem spatial_row_body (ops : Semantics) (ctx : Context) (value out : Row 160#usize)
    (k : Usize) (flow : ControlFlow (Context × Row 160#usize × Usize)
      (core.result.Result Unit Refusal × Context × Row 160#usize))
    (actual : polynomial.spatial_row_loop.body value ctx out k=ok flow) :
    SpatialRowStep value out k flow := by
  unfold polynomial.spatial_row_loop.body at actual
  by_cases active : k<10#usize
  · have hk : k.val<10 := by scalar_tac
    obtain ⟨⟨old,back⟩,borrowed,oldValue,backEq⟩ := spec_imp_exists
      (Array.index_mut_usize_spec out k (by simpa only [Array.length,out.property,show (10#usize : Usize).val=10 from rfl] using hk))
    have oldEq : old=entry out ⟨k.val,hk⟩ := oldValue
    subst back
    rw [if_pos active,borrowed,bind_tc_ok,uncurry_apply_pair] at actual
    cases coefficientCall : polynomial.spatial_coefficient ctx old value k with
    | fail error => simp only [coefficientCall,bind_tc_fail] at actual; cases actual
    | div => simp only [coefficientCall,bind_tc_div] at actual; cases actual
    | ok triple =>
      rcases triple with ⟨returned,ctx1,output⟩
      cases returned with
      | Err error =>
        simp only [coefficientCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        trivial
      | Ok resultUnit =>
        cases resultUnit
        have meaning := spatial_coefficient_successful ops ctx value k hk old output ctx1 coefficientCall
        simp only [coefficientCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have nextVal : next.val=k.val+1 := by scalar_tac
        rw [advanced,bind_tc_ok] at actual
        cases actual
        refine ⟨hk,nextVal,?_⟩
        intro j
        change intDenote (entry (out.set k output) j)=rowInteger out j+
          (if j.val=k.val then spatialCoefficient value j else 0)
        rw [entry_set]
        by_cases same : j.val=k.val
        · rw [if_pos same,if_pos same]
          have sameIndex : j=⟨k.val,hk⟩ := Fin.ext same
          subst j
          simpa only [oldEq,rowInteger,spatialCoefficient] using meaning
        · rw [if_neg same,if_neg same,add_zero]
          rfl
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

theorem spatial_row_successful (ops : Semantics) (ctx : Context)
    (initial value out : Row 160#usize) (next : Context)
    (actual : polynomial.spatial_row ctx initial value=ok (.Ok (),next,out)) :
    ∀ k,rowInteger out k=rowInteger initial k+spatialCoefficient value k := by
  let inv := fun state : Context × Row 160#usize × Usize => state.2.2.val≤10 ∧
    ∀ j,rowInteger state.2.1 j=rowInteger initial j+
      (if j.val< state.2.2.val then spatialCoefficient value j else 0)
  let post := fun returned : core.result.Result Unit Refusal × Context × Row 160#usize =>
    ∀ output final,returned=(.Ok (),final,output) →
      ∀ j,rowInteger output j=rowInteger initial j+spatialCoefficient value j
  have checked : post (.Ok (),next,out) := LoopFacts.successful
    (fun (c,a,k) => polynomial.spatial_row_loop.body value c a k)
    inv (fun state => 10-state.2.2.val) post
    (by
      rintro ⟨context,array,index⟩ ⟨context1,array1,index1⟩ ⟨within,meaning⟩ called
      obtain ⟨active,advanced,changed⟩ := spatial_row_body ops context value array index
        (.cont (context1,array1,index1)) called
      refine ⟨⟨?_,?_⟩,?_⟩
      · change index1.val≤10
        omega
      · intro j
        change rowInteger array1 j=rowInteger initial j+
          (if j.val< index1.val then spatialCoefficient value j else 0)
        rw [changed j,meaning j]
        by_cases same : j.val=index.val
        · have before : ¬j.val< index.val := by omega
          have after : j.val< index1.val := by omega
          simp only [if_pos same,if_neg before,if_pos after,add_zero]
        · by_cases before : j.val< index.val
          · have after : j.val< index1.val := by omega
            simp only [if_pos before,if_neg same,if_pos after,add_zero]
          · have after : ¬j.val< index1.val := by omega
            simp only [if_neg before,if_neg same,if_neg after,add_zero]
      · change 10-index1.val<10-index.val
        omega)
    (by
      rintro ⟨context,array,index⟩ returned ⟨within,meaning⟩ called output final same
      subst returned
      obtain ⟨finished,rfl⟩ := spatial_row_body ops context value array index
        (.done (.Ok (),final,output)) called
      intro j
      have previous := meaning j
      change rowInteger output j=rowInteger initial j+
        (if j.val< index.val then spatialCoefficient value j else 0) at previous
      simpa only [if_pos (by have := j.isLt; omega : j.val< index.val)] using previous)
    (ctx,initial,0#usize)
    ⟨by change 0≤10; omega,by intro j; change _=_+(if j.val<0 then _ else _); simp only [Nat.not_lt_zero,if_false,add_zero]⟩
    (.Ok (),next,out) actual
  exact checked out next rfl

def spatialTransformInteger (value : Flux) (t : Fin 3) (k : Fin 10) : ℤ :=
  spatialCoefficient (entry value t) k

def SpatialTensorStep (value out : Flux) (t : Usize)
    (flow : ControlFlow (Context × Flux × Usize)
      (core.result.Result Flux Refusal × Context)) : Prop :=
  match flow with
  | .cont (_,next,index) => ∃ _ht : t.val<3,index.val=t.val+1 ∧
      ∀ u k,tensorInteger next u k=tensorInteger out u k+
        (if u.val=t.val then spatialTransformInteger value u k else 0)
  | .done (.Err _,_) => True
  | .done (.Ok output,_) => 3 ≤ t.val ∧ output=out

theorem spatial_tensor_body (ops : Semantics) (ctx : Context) (value out : Flux)
    (t : Usize) (flow : ControlFlow (Context × Flux × Usize)
      (core.result.Result Flux Refusal × Context))
    (actual : polynomial.square_spatial_loop.body value ctx out t=ok flow) :
    SpatialTensorStep value out t flow := by
  unfold polynomial.square_spatial_loop.body at actual
  by_cases active : t<3#usize
  · have ht : t.val<3 := by scalar_tac
    obtain ⟨⟨old,back⟩,borrowed,oldValue,backEq⟩ := spec_imp_exists
      (Array.index_mut_usize_spec out t (by simpa only [Array.length,out.property,show (3#usize : Usize).val=3 from rfl] using ht))
    have oldEq : old=entry out ⟨t.val,ht⟩ := oldValue
    subst back
    rw [if_pos active,borrowed,bind_tc_ok,uncurry_apply_pair,entry_call value t ht,bind_tc_ok] at actual
    cases rowCall : polynomial.spatial_row ctx old (entry value ⟨t.val,ht⟩) with
    | fail error => simp only [rowCall,bind_tc_fail] at actual; cases actual
    | div => simp only [rowCall,bind_tc_div] at actual; cases actual
    | ok triple =>
      rcases triple with ⟨returned,ctx1,output⟩
      cases returned with
      | Err error =>
        simp only [rowCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        trivial
      | Ok resultUnit =>
        cases resultUnit
        have meaning := spatial_row_successful ops ctx old (entry value ⟨t.val,ht⟩) output ctx1 rowCall
        simp only [rowCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
        have nextVal : next.val=t.val+1 := by scalar_tac
        rw [advanced,bind_tc_ok] at actual
        cases actual
        refine ⟨ht,nextVal,?_⟩
        intro u k
        change rowInteger (entry (out.set t output) u) k=tensorInteger out u k+
          (if u.val=t.val then spatialTransformInteger value u k else 0)
        rw [entry_set]
        by_cases same : u.val=t.val
        · rw [if_pos same,if_pos same]
          have sameIndex : u=⟨t.val,ht⟩ := Fin.ext same
          subst u
          simpa only [oldEq,tensorInteger,spatialTransformInteger] using meaning k
        · rw [if_neg same,if_neg same,add_zero]
          rfl
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

theorem spatial_tensor_loop_successful (ops : Semantics) (ctx : Context)
    (initial value out : Flux) (next : Context)
    (actual : polynomial.square_spatial_loop ctx value initial 0#usize=ok (.Ok out,next)) :
    ∀ t k,tensorInteger out t k=tensorInteger initial t k+spatialTransformInteger value t k := by
  let inv := fun state : Context × Flux × Usize => state.2.2.val≤3 ∧
    ∀ u k,tensorInteger state.2.1 u k=tensorInteger initial u k+
      (if u.val< state.2.2.val then spatialTransformInteger value u k else 0)
  let post := fun returned : core.result.Result Flux Refusal × Context =>
    ∀ output final,returned=(.Ok output,final) →
      ∀ u k,tensorInteger output u k=tensorInteger initial u k+spatialTransformInteger value u k
  have checked : post (.Ok out,next) := LoopFacts.successful
    (fun (c,a,t) => polynomial.square_spatial_loop.body value c a t)
    inv (fun state => 3-state.2.2.val) post
    (by
      rintro ⟨context,array,index⟩ ⟨context1,array1,index1⟩ ⟨within,meaning⟩ called
      obtain ⟨active,advanced,changed⟩ := spatial_tensor_body ops context value array index
        (.cont (context1,array1,index1)) called
      refine ⟨⟨?_,?_⟩,?_⟩
      · change index1.val≤3
        omega
      · intro u k
        change tensorInteger array1 u k=tensorInteger initial u k+
          (if u.val< index1.val then spatialTransformInteger value u k else 0)
        rw [changed u k,meaning u k]
        by_cases same : u.val=index.val
        · have before : ¬u.val< index.val := by omega
          have after : u.val< index1.val := by omega
          simp only [if_pos same,if_neg before,if_pos after,add_zero]
        · by_cases before : u.val< index.val
          · have after : u.val< index1.val := by omega
            simp only [if_pos before,if_neg same,if_pos after,add_zero]
          · have after : ¬u.val< index1.val := by omega
            simp only [if_neg before,if_neg same,if_neg after,add_zero]
      · change 3-index1.val<3-index.val
        omega)
    (by
      rintro ⟨context,array,index⟩ returned ⟨within,meaning⟩ called output final same
      subst returned
      obtain ⟨finished,rfl⟩ := spatial_tensor_body ops context value array index
        (.done (.Ok output,final)) called
      intro u k
      have previous := meaning u k
      change tensorInteger output u k=tensorInteger initial u k+
        (if u.val< index.val then spatialTransformInteger value u k else 0) at previous
      simpa only [if_pos (by have := u.isLt; omega : u.val< index.val)] using previous)
    (ctx,initial,0#usize)
    ⟨by change 0≤3; omega,by intro u k; change _=_+(if u.val<0 then _ else _); simp only [Nat.not_lt_zero,if_false,add_zero]⟩
    (.Ok out,next) actual
  exact checked out next rfl

def fluxZero : Flux := Array.repeat 3#usize
  (Array.repeat 10#usize (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize))

theorem flux_zero_call : polynomial.flux_zero=ok fluxZero := by
  unfold polynomial.flux_zero fluxZero free_surface.response.residual.arithmetic.Integer.ZERO reference.Register.ZERO
  rfl

theorem flux_zero_meaning (ops : Semantics) (t : Fin 3) (k : Fin 10) : tensorInteger fluxZero t k=0 := by
  change intDenote (entry (entry fluxZero t) k)=0
  simp only [fluxZero,entry_repeat,ops.zero]

theorem spatial_tensor_successful (ops : Semantics) (ctx : Context) (value out : Flux) (next : Context)
    (actual : polynomial.square_spatial ctx value=ok (.Ok out,next)) :
    ∀ t k,tensorInteger out t k=spatialTransformInteger value t k := by
  unfold polynomial.square_spatial at actual
  rw [flux_zero_call,bind_tc_ok] at actual
  have meaning := spatial_tensor_loop_successful ops ctx fluxZero value out next actual
  intro t k
  simpa only [flux_zero_meaning ops,zero_add] using meaning t k

def tensorTimeCoefficient (spatial : Flux) (t : Fin 3) (k : Fin 10) : ℤ :=
  ∑ u,tensorInteger spatial u k*(timeWord t u).val

def tensorSquareTerm (element : Fin 9) (spatial : Flux) (t : Fin 3) (k : Fin 10) : ℤ :=
  (squareWeightWord element t k).val*(tensorTimeCoefficient spatial t k)^2

theorem tensor_square_row_body (ops : Semantics) (ctx : Context) (spatial : Flux)
    (element t : Usize) (he : element.val<9) (ht : t.val<3)
    (sum : Integer 160#usize) (k : Usize)
    (flow : ControlFlow (Context × Integer 160#usize × Usize)
      (core.result.Result Unit Refusal × Context × Integer 160#usize))
    (actual : polynomial.square_time_row_loop.body spatial element t ctx sum k=ok flow) :
    SumStep (tensorSquareTerm ⟨element.val,he⟩ spatial ⟨t.val,ht⟩) sum k flow := by
  unfold polynomial.square_time_row_loop.body at actual
  by_cases active : k<10#usize
  · have hk : k.val<10 := by scalar_tac
    rw [if_pos active] at actual
    cases coefficientCall : polynomial.square_time_coefficient ctx spatial t k with
    | fail error => simp only [coefficientCall,bind_tc_fail] at actual; cases actual
    | div => simp only [coefficientCall,bind_tc_div] at actual; cases actual
    | ok pair =>
      rcases pair with ⟨returned,ctx1⟩
      cases returned with
      | Err error =>
        simp only [coefficientCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        trivial
      | Ok coefficient =>
        have meaningCoefficient := tensor_time_coefficient_successful ops ctx spatial t k ht hk coefficient ctx1 coefficientCall
        simp only [coefficientCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch] at actual
        cases squareCall : arithmetic.Context.mul_nat 160#usize ctx1 coefficient.magnitude coefficient.magnitude with
        | fail error => simp [squareCall] at actual
        | div => simp [squareCall] at actual
        | ok pair =>
          rcases pair with ⟨returned,ctx2⟩
          cases returned with
          | Err error =>
            simp only [squareCall,bind_tc_ok,uncurry_apply_pair,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            cases actual
            trivial
          | Ok squared =>
            have meaningSquare := ops.mul_nat 160#usize ctx1 coefficient.magnitude coefficient.magnitude squared ctx2 squareCall
            simp only [squareCall,bind_tc_ok,uncurry_apply_pair] at actual
            rw [square_weight_then _ element t k he ht hk] at actual
            cases weightCall : arithmetic.Context.word_nat ctx2 squared (squareWeightWord ⟨element.val,he⟩ ⟨t.val,ht⟩ ⟨k.val,hk⟩) with
            | fail error => simp [weightCall] at actual
            | div => simp [weightCall] at actual
            | ok pair =>
              rcases pair with ⟨returned,ctx3⟩
              cases returned with
              | Err error =>
                simp only [weightCall,bind_tc_ok,uncurry_apply_pair,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                cases actual
                trivial
              | Ok weighted =>
                have meaningWeight := ops.word_nat ctx2 squared _ weighted ctx3 weightCall
                simp only [weightCall,bind_tc_ok,uncurry_apply_pair] at actual
                cases signedCall : free_surface.response.residual.arithmetic.Integer.signed weighted false with
                | fail error => simp [signedCall] at actual
                | div => simp [signedCall] at actual
                | ok term =>
                  have meaningSigned := ops.signed weighted false term signedCall
                  simp only [signedCall,bind_tc_ok] at actual
                  cases addCall : arithmetic.Context.add ctx3 sum term with
                  | fail error => simp [addCall] at actual
                  | div => simp [addCall] at actual
                  | ok pair =>
                    rcases pair with ⟨returned,ctx4⟩
                    cases returned with
                    | Err error =>
                      simp only [addCall,bind_tc_ok,uncurry_apply_pair,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                      cases actual
                      trivial
                    | Ok output =>
                      have meaningAdd := ops.add ctx3 sum term output ctx4 addCall
                      simp only [addCall,bind_tc_ok,uncurry_apply_pair] at actual
                      obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
                        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
                      have nextVal : next.val=k.val+1 := by scalar_tac
                      rw [advanced,bind_tc_ok] at actual
                      cases actual
                      refine ⟨hk,nextVal,?_⟩
                      change intDenote output=intDenote sum+tensorSquareTerm ⟨element.val,he⟩ spatial ⟨t.val,ht⟩ ⟨k.val,hk⟩
                      rw [meaningAdd,meaningSigned,meaningWeight,meaningSquare]
                      push_cast
                      rw [← pow_two,magnitude_square,meaningCoefficient]
                      change intDenote sum+(tensorTimeCoefficient spatial ⟨t.val,ht⟩ ⟨k.val,hk⟩)^2*
                        (squareWeightWord ⟨element.val,he⟩ ⟨t.val,ht⟩ ⟨k.val,hk⟩).val=
                        intDenote sum+(squareWeightWord ⟨element.val,he⟩ ⟨t.val,ht⟩ ⟨k.val,hk⟩).val*
                          (tensorTimeCoefficient spatial ⟨t.val,ht⟩ ⟨k.val,hk⟩)^2
                      ring
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

theorem tensor_square_row_successful (ops : Semantics) (ctx : Context) (spatial : Flux)
    (element t : Usize) (he : element.val<9) (ht : t.val<3)
    (sum out : Integer 160#usize) (next : Context)
    (actual : polynomial.square_time_row ctx sum spatial element t=ok (.Ok (),next,out)) :
    intDenote out=intDenote sum+∑ k,tensorSquareTerm ⟨element.val,he⟩ spatial ⟨t.val,ht⟩ k := by
  have meaning := sum_loop_successful
    (fun c s k => polynomial.square_time_row_loop.body spatial element t c s k)
    (tensorSquareTerm ⟨element.val,he⟩ spatial ⟨t.val,ht⟩)
    (fun c s k flow called => tensor_square_row_body ops c spatial element t he ht s k flow called)
    ctx sum 0#usize (by decide) out next actual
  change intDenote out=intDenote sum+tail
    (tensorSquareTerm ⟨element.val,he⟩ spatial ⟨t.val,ht⟩) 0 at meaning
  exact meaning.trans (congrArg (fun z => intDenote sum+z) (tail_zero _))

def tensorSquareRow (element : Fin 9) (spatial : Flux) (t : Fin 3) : ℤ :=
  ∑ k,tensorSquareTerm element spatial t k

theorem tensor_square_body (ops : Semantics) (ctx : Context) (spatial : Flux)
    (element : Usize) (he : element.val<9) (sum : Integer 160#usize) (t : Usize)
    (flow : ControlFlow (Context × Integer 160#usize × Usize)
      (core.result.Result (Register 160#usize) Refusal × Context))
    (actual : polynomial.square_loop.body element spatial ctx sum t=ok flow) :
    MagnitudeStep (tensorSquareRow ⟨element.val,he⟩ spatial) sum t flow := by
  unfold polynomial.square_loop.body at actual
  by_cases active : t<3#usize
  · have ht : t.val<3 := by scalar_tac
    rw [if_pos active] at actual
    cases rowCall : polynomial.square_time_row ctx sum spatial element t with
    | fail error => simp only [rowCall,bind_tc_fail] at actual; cases actual
    | div => simp only [rowCall,bind_tc_div] at actual; cases actual
    | ok triple =>
      rcases triple with ⟨returned,ctx1,output⟩
      cases returned with
      | Err error =>
        simp only [rowCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        trivial
      | Ok resultUnit =>
        cases resultUnit
        have meaning := tensor_square_row_successful ops ctx spatial element t he ht sum output ctx1 rowCall
        simp only [rowCall,bind_tc_ok,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
        have nextVal : next.val=t.val+1 := by scalar_tac
        rw [advanced,bind_tc_ok] at actual
        cases actual
        exact ⟨ht,nextVal,meaning⟩
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

theorem tensor_square_loop_successful (ops : Semantics) (ctx : Context) (spatial : Flux)
    (element : Usize) (he : element.val<9) (out : Register 160#usize) (next : Context)
    (actual : polynomial.square_loop ctx element spatial
      (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize) 0#usize=ok (.Ok out,next)) :
    (natDenote out : ℤ)=∑ t,tensorSquareRow ⟨element.val,he⟩ spatial t := by
  have nonnegative : 0 ≤ (intDenote (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize)+
      tail (tensorSquareRow ⟨element.val,he⟩ spatial) 0) := by
    rw [ops.zero,zero_add,tail_zero]
    apply Finset.sum_nonneg
    intro t _
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)
  have meaning := magnitude_loop_successful
    (fun c s t => polynomial.square_loop.body element spatial c s t)
    (tensorSquareRow ⟨element.val,he⟩ spatial)
    (fun c s t flow called => tensor_square_body ops c spatial element he s t flow called)
    ctx (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize) 0#usize
    (by decide) nonnegative out next actual
  rw [ops.zero,zero_add] at meaning
  change (natDenote out : ℤ)=tail (tensorSquareRow ⟨element.val,he⟩ spatial) 0 at meaning
  exact meaning.trans (tail_zero _)

theorem tensor_coefficient_rational (ops : Semantics) (ctx : Context) (value spatial : Flux)
    (next : Context) (actual : polynomial.square_spatial ctx value=ok (.Ok spatial,next))
    (t : Fin 3) (k : Fin 10) :
    (tensorTimeCoefficient spatial t k : ℚ)=ChartMoments.nativeTransform
      (tensorRational value) (t,k) := by
  have spatialMeaning := spatial_tensor_successful ops ctx value spatial next actual
  simp only [tensorTimeCoefficient,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    ChartMoments.nativeTransform,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [spatialMeaning u k]
  simp only [spatialTransformInteger,spatialCoefficient,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have timeWordQ : ((timeWord t u).val : ℚ)=(TensorMoments.temporalTable t u : ℚ) := by
    exact_mod_cast time_word_int t u
  have spaceWordQ : ((spaceWord k i).val : ℚ)=(TensorMoments.spatialTable k i : ℚ) := by
    exact_mod_cast space_word_int k i
  simp only [timeWordQ,spaceWordQ,tensorRational,tensorInteger]
  ring

theorem tensor_square_rational (ops : Semantics) (ctx : Context) (value spatial : Flux)
    (middle : Context) (spatialCall : polynomial.square_spatial ctx value=ok (.Ok spatial,middle))
    (element : Usize) (he : element.val<9) (out : Register 160#usize) (next : Context)
    (actual : polynomial.square_loop middle element spatial
      (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize) 0#usize=ok (.Ok out,next)) :
    (natDenote out : ℚ)=(ChartMoments.widthWord ⟨element.val,he⟩ : ℚ)*
      ChartMoments.nativeSquare (tensorRational value) := by
  have full := tensor_square_loop_successful ops middle spatial element he out next actual
  have rational : (natDenote out : ℚ)=∑ t,(tensorSquareRow ⟨element.val,he⟩ spatial t : ℚ) := by
    exact_mod_cast full
  calc
    _=∑ t,(tensorSquareRow ⟨element.val,he⟩ spatial t : ℚ) := rational
    _=_ := by
      simp only [tensorSquareRow,tensorSquareTerm,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
        Int.cast_pow,ChartMoments.nativeSquare,Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro k _
      rw [tensor_coefficient_rational ops ctx value spatial middle spatialCall t k]
      change ((ChartMoments.widthWord ⟨element.val,he⟩*
        (ChartMoments.oddScale/((2*t.val+1)*(2*k.val+1))) : ℕ) : ℚ)*_=_
      push_cast
      ring

theorem square_successful (ops : Semantics) (ctx : Context) (value : Flux)
    (element : Usize) (he : element.val<9) (out : Register 160#usize) (next : Context)
    (actual : polynomial.square ctx value element=ok (.Ok out,next)) :
    (natDenote out : ℚ)=(ChartMoments.widthWord ⟨element.val,he⟩ : ℚ)*
      ChartMoments.nativeSquare (tensorRational value) := by
  unfold polynomial.square at actual
  obtain ⟨hasNonzero,scanCall,remaining⟩ := ResultFacts.bind_success _ _ _ actual
  cases hasNonzero with
  | false =>
    simp only [Bool.false_eq_true,if_false] at remaining
    have zero := nonzero_outer_false ops value scanCall
    cases remaining
    simp only [ops.register_zero,Nat.cast_zero,ChartMoments.nativeSquare,
      ChartMoments.nativeTransform,tensorRational,zero,Int.cast_zero,mul_zero,
      Finset.sum_const_zero,zero_pow (by decide : (2 : ℕ)≠0)]
  | true =>
    simp only [if_true] at remaining
    obtain ⟨⟨returned,middle⟩,spatialCall,tail⟩ := ResultFacts.bind_success _ _ _ remaining
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      cases tail
    | Ok spatial =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      exact tensor_square_rational ops ctx value spatial middle spatialCall element he out next tail


end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.Moments
