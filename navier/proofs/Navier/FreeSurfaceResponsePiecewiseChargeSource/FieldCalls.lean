import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionInterface
import Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentCalls

/-! Actual finite-call contacts and reusable induction for the emitted field
traversals. The operations structures are local development parameters; the
source owner discharges them from actual arithmetic before Producer use. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldCalls

open WordMeaning SharedArithmetic ReconstructionInterface
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev rational {N : Usize} (v : Integer N) : ℚ := (intDenote v : ℚ)

theorem add_rational (ops : Semantics) {N : Usize} (ctx : Context)
    (a b out : Integer N) (next : Context)
    (actual : arithmetic.Context.add ctx a b=ok (.Ok out,next)) :
    rational out=rational a+rational b := by exact_mod_cast ops.add ctx a b out next actual

theorem subtract_rational (ops : Semantics) {N : Usize} (ctx : Context)
    (a b out : Integer N) (next : Context)
    (actual : arithmetic.Context.subtract ctx a b=ok (.Ok out,next)) :
    rational out=rational a-rational b := by exact_mod_cast ops.subtract ctx a b out next actual

theorem scale_rational (ops : Semantics) {N : Usize} (ctx : Context)
    (a out : Integer N) (word : U64) (next : Context)
    (actual : arithmetic.Context.scale ctx a word=ok (.Ok out,next)) :
    rational out=rational a*(word.val : ℚ) := by
  have cast := congrArg (fun z : ℤ => (z : ℚ)) (ops.scale ctx a word out next actual)
  simpa only [Int.cast_mul,Int.cast_natCast] using cast

theorem signed_scale_rational (ops : Semantics) {N : Usize} (ctx : Context)
    (a out : Integer N) (word : I64) (next : Context)
    (actual : arithmetic.Context.signed_scale ctx a word=ok (.Ok out,next)) :
    rational out=rational a*(word.val : ℚ) := by exact_mod_cast ops.signed_scale ctx a word out next actual

theorem signed_magnitude_scale (ops : Semantics) {N O : Usize} (input : Integer N)
    (magnitude : Register O) (factor : ℕ) (out : Integer O)
    (meaning : natDenote magnitude=natDenote input.magnitude*factor)
    (actual : free_surface.response.residual.arithmetic.Integer.signed magnitude input.negative=ok out) :
    rational out=rational input*(factor : ℚ) := by
  have outputMeaning := ops.signed magnitude input.negative out actual
  have inputMeaning : intDenote input=
      (if input.negative then -(natDenote input.magnitude : ℤ) else (natDenote input.magnitude : ℤ)) := rfl
  have result : intDenote out=intDenote input*(factor : ℤ) := by
    rw [outputMeaning,inputMeaning,meaning,Nat.cast_mul]
    split_ifs <;> ring
  have cast := congrArg (fun z : ℤ => (z : ℚ)) result
  simpa only [Int.cast_mul,Int.cast_natCast] using cast

theorem shape_odd_call : polynomial.SHAPE_ODD=ok (590587200#u64) := by
  unfold polynomial.SHAPE_ODD
  rfl

theorem shape_shift_value : polynomial.SHAPE_SHIFT.val=91 := by
  unfold polynomial.SHAPE_SHIFT
  rfl

def timeValueZero : TimeValues := Array.repeat 3#usize
  (free_surface.response.residual.arithmetic.Integer.ZERO 16#usize)

def rawZero : Raw := Array.repeat 3#usize
  (Array.repeat 10#usize (free_surface.response.residual.arithmetic.Integer.ZERO 16#usize))

theorem row_zero_call : polynomial.row_zero=ok timeValueZero := by
  unfold polynomial.row_zero timeValueZero free_surface.response.residual.arithmetic.Integer.ZERO reference.Register.ZERO
  rfl

theorem raw_zero_call : polynomial.raw_zero=ok rawZero := by
  unfold polynomial.raw_zero rawZero free_surface.response.residual.arithmetic.Integer.ZERO reference.Register.ZERO
  rfl

theorem row_zero_meaning (ops : Semantics) (t : Fin 3) : timeRational timeValueZero t=0 := by
  simp only [timeRational,timeInteger,timeValueZero,entry_repeat,ops.zero,Int.cast_zero]

theorem raw_zero_meaning (ops : Semantics) (t : Fin 3) (i : Fin 10) : tensorRational rawZero (t,i)=0 := by
  simp only [tensorRational,tensorInteger,rowInteger,rawZero,entry_repeat,ops.zero,Int.cast_zero]

def temporalWord (node time : Fin 3) : I64 := entry (entry polynomial.TEMPORAL node) time

def temporalTable : Fin 3 → Fin 3 → ℤ := ![![2,-8,6],![0,9,-9],![0,-1,3]]

theorem temporal_word (node time : Fin 3) : (temporalWord node time).val=temporalTable node time := by
  fin_cases node <;> fin_cases time <;>
    simp only [temporalWord,polynomial.TEMPORAL,entry,temporalTable] <;> rfl

theorem temporal_interpolate (a : Fin 3 → ℚ) (t : Fin 3) :
    ∑ node,(temporalTable node t : ℚ)*a node=2*scalarPowers a t := by
  fin_cases t <;> norm_num [temporalTable,scalarPowers,TensorCell.interpolate,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;> ring

def remaining {n : ℕ} (f : Fin n → ℚ) (i : ℕ) : ℚ :=
  ∑ j,if i≤ j.val then f j else 0

theorem remaining_end {n : ℕ} (f : Fin n → ℚ) (i : ℕ) (h : n≤ i) : remaining f i=0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact if_neg (by have := j.isLt; omega)

theorem remaining_zero {n : ℕ} (f : Fin n → ℚ) : remaining f 0=∑ j,f j := by simp [remaining]

theorem remaining_step {n : ℕ} (f : Fin n → ℚ) (i : ℕ) (h : i< n) :
    remaining f i=f ⟨i,h⟩+remaining f (i+1) := by
  classical
  have point (j : Fin n) : (if i≤ j.val then f j else 0)=
      (if j=⟨i,h⟩ then f j else 0)+(if i+1≤ j.val then f j else 0) := by
    by_cases same : j=⟨i,h⟩
    · subst j
      simp
    · have ne : j.val≠i := by intro hj; exact same (Fin.ext hj)
      by_cases before : i≤ j.val <;> simp [same,before,show (i+1≤ j.val)↔i≤ j.val by omega]
  simp only [remaining,point,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

def ArrayOutput {A : Type} (result : core.result.Result A Refusal × Context) (out : A) : Prop :=
  ∃ next,result=(.Ok out,next)

def MutationOutput {A : Type} (result : core.result.Result Unit Refusal × Context × A) (out : A) : Prop :=
  ∃ next,result=(.Ok (),next,out)

def AddStep {A O J : Type} (read : A → J → ℚ) (accepted : O → A → Prop)
    {n : ℕ} (f : Fin n → J → ℚ) (start : ℕ) (out : A) (i : Usize)
    (flow : ControlFlow (Context × A × Usize) O) : Prop :=
  match flow with
  | .cont (_,next,index) => ∃ hi : i.val-start< n,start≤ i.val ∧ index.val=i.val+1 ∧
      ∀ q,read next q=read out q+f ⟨i.val-start,hi⟩ q
  | .done result => ∀ output,accepted result output → start+n≤ i.val ∧ output=out

theorem add_loop_successful {A O J : Type} (read : A → J → ℚ) (accepted : O → A → Prop)
    {n : ℕ} (f : Fin n → J → ℚ) (start : ℕ)
    (body : Context → A → Usize → Result (ControlFlow (Context × A × Usize) O))
    (step : ∀ ctx out i flow,body ctx out i=ok flow → AddStep read accepted f start out i flow)
    (ctx : Context) (initial out : A) (i : Usize) (hi : i.val=start) (result : O)
    (actual : loop (fun (c,a,j) => body c a j) (ctx,initial,i)=ok result)
    (success : accepted result out) : ∀ q,read out q=read initial q+∑ j,f j q := by
  let goal := fun q => read initial q+∑ j,f j q
  let inv := fun state : Context × A × Usize => start≤ state.2.2.val ∧ state.2.2.val≤ start+n ∧
    ∀ q,read state.2.1 q+remaining (fun j => f j q) (state.2.2.val-start)=goal q
  let post := fun result => ∀ output,accepted result output → ∀ q,read output q=goal q
  have checked : post result := LoopFacts.successful (fun (c,a,j) => body c a j)
    inv (fun state => start+n-state.2.2.val) post
    (by
      rintro ⟨context,array,index⟩ ⟨context1,array1,index1⟩ ⟨lower,upper,meaning⟩ called
      obtain ⟨active,lower',advanced,changed⟩ := step context array index (.cont (context1,array1,index1)) called
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · change start≤ index1.val
        omega
      · change index1.val≤ start+n
        omega
      · intro q
        change read array1 q+remaining (fun j => f j q) (index1.val-start)=goal q
        have nextOffset : index1.val-start=(index.val-start)+1 := by omega
        rw [changed q,nextOffset,add_assoc,← remaining_step (fun j => f j q) _ active]
        exact meaning q
      · change start+n-index1.val< start+n-index.val
        omega)
    (by
      rintro ⟨context,array,index⟩ result ⟨lower,upper,meaning⟩ called output success
      obtain ⟨finished,rfl⟩ := step context array index (.done result) called output success
      intro q
      have identity := meaning q
      change read output q+remaining (fun j => f j q) (index.val-start)=goal q at identity
      simpa only [remaining_end _ _ (by omega : n≤ index.val-start),add_zero] using identity)
    (ctx,initial,i) ⟨by change start≤ i.val; omega,by change i.val≤ start+n; omega,
      by intro q; change read initial q+remaining _ (i.val-start)=goal q; simp only [hi,Nat.sub_self,remaining_zero]; rfl⟩
    result actual
  exact checked out success

def seen {n : ℕ} {J : Type} (hits : Fin n → J → Prop) (q : J) (i : ℕ) : Prop :=
  ∃ j,j.val < i ∧ hits j q

theorem seen_zero {n : ℕ} {J : Type} (hits : Fin n → J → Prop) (q : J) : ¬seen hits q 0 := by
  rintro ⟨j,h,_⟩
  omega

theorem seen_step {n : ℕ} {J : Type} (hits : Fin n → J → Prop) (q : J) (i : ℕ) (hi : i < n) :
    seen hits q (i+1) ↔ hits ⟨i,hi⟩ q ∨ seen hits q i := by
  constructor
  · rintro ⟨j,hj,applies⟩
    by_cases same : j.val=i
    · left
      have eq : j=⟨i,hi⟩ := Fin.ext same
      simpa only [eq] using applies
    · exact Or.inr ⟨j,by omega,applies⟩
  · rintro (current | ⟨j,hj,applies⟩)
    · exact ⟨⟨i,hi⟩,by change i < i+1; omega,current⟩
    · exact ⟨j,by omega,applies⟩

theorem seen_full {n : ℕ} {J : Type} (hits : Fin n → J → Prop) (q : J) (i : ℕ) (hi : n ≤ i) :
    seen hits q i ↔ ∃ j,hits j q := by
  constructor
  · rintro ⟨j,_,applies⟩
    exact ⟨j,applies⟩
  · rintro ⟨j,applies⟩
    exact ⟨j,by have := j.isLt; omega,applies⟩

def WriteStep {A O J : Type} (read : A → J → ℚ) (accepted : O → A → Prop)
    {n : ℕ} (hits : Fin n → J → Prop) (target : J → ℚ) (start : ℕ) (out : A) (i : Usize)
    (flow : ControlFlow (Context × A × Usize) O) : Prop :=
  match flow with
  | .cont (_,next,index) => ∃ hi : i.val-start < n,start ≤ i.val ∧ index.val=i.val+1 ∧
      ∀ q,read next q=if hits ⟨i.val-start,hi⟩ q then target q else read out q
  | .done result => ∀ output,accepted result output → start+n ≤ i.val ∧ output=out

theorem write_loop_successful {A O J : Type} (read : A → J → ℚ) (accepted : O → A → Prop)
    {n : ℕ} (hits : Fin n → J → Prop) (target : J → ℚ) (start : ℕ)
    (body : Context → A → Usize → Result (ControlFlow (Context × A × Usize) O))
    (step : ∀ ctx out i flow,body ctx out i=ok flow → WriteStep read accepted hits target start out i flow)
    (ctx : Context) (initial out : A) (i : Usize) (hi : i.val=start) (result : O)
    (actual : loop (fun (c,a,j) => body c a j) (ctx,initial,i)=ok result)
    (success : accepted result out) :
    ∀ q,read out q=if ∃ j,hits j q then target q else read initial q := by
  classical
  let inv := fun state : Context × A × Usize => start ≤ state.2.2.val ∧ state.2.2.val ≤ start+n ∧
    ∀ q,read state.2.1 q=if seen hits q (state.2.2.val-start) then target q else read initial q
  let post := fun result => ∀ output,accepted result output →
    ∀ q,read output q=if ∃ j,hits j q then target q else read initial q
  have checked : post result := LoopFacts.successful (fun (c,a,j) => body c a j)
    inv (fun state => start+n-state.2.2.val) post
    (by
      rintro ⟨context,array,index⟩ ⟨context1,array1,index1⟩ ⟨lower,upper,meaning⟩ called
      obtain ⟨active,lower',advanced,changed⟩ := step context array index (.cont (context1,array1,index1)) called
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · change start ≤ index1.val
        omega
      · change index1.val ≤ start+n
        omega
      · intro q
        change read array1 q=if seen hits q (index1.val-start) then target q else read initial q
        have nextOffset : index1.val-start=(index.val-start)+1 := by omega
        rw [changed q,nextOffset,seen_step _ _ _ active]
        by_cases current : hits ⟨index.val-start,active⟩ q
        · rw [if_pos current,if_pos (Or.inl current)]
        · rw [if_neg current,meaning q]
          simp only [current,false_or]
      · change start+n-index1.val < start+n-index.val
        omega)
    (by
      rintro ⟨context,array,index⟩ result ⟨lower,upper,meaning⟩ called output success
      obtain ⟨finished,rfl⟩ := step context array index (.done result) called output success
      intro q
      have identity := meaning q
      change read output q=(if seen hits q (index.val-start) then target q else read initial q) at identity
      simpa only [seen_full _ _ _ (by omega : n ≤ index.val-start)] using identity)
    (ctx,initial,i) ⟨by change start ≤ i.val; omega,by change i.val ≤ start+n; omega,
      by intro q; change read initial q=(if seen hits q (i.val-start) then _ else _);
         simp only [hi,Nat.sub_self,if_neg (seen_zero _ _)]⟩
    result actual
  exact checked out success

theorem row_coefficient {N : Usize} (value : Row N) (i : Fin 10) :
    (rowPolynomial value).coeff i.val=rowRational value i := by
  classical
  simp only [rowPolynomial,Polynomial.finsetSum_coeff]
  calc
    _=∑ j : Fin 10,if j=i then rowRational value j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases same : j=i
      · subst j
        simp only [Polynomial.coeff_monomial]
      · have ne : j.val≠i.val := by intro h; exact same (Fin.ext h)
        simp only [Polynomial.coeff_monomial,if_neg ne,if_neg same]
    _=_ := by simp

theorem row_coefficient_outside {N : Usize} (value : Row N) (i : ℕ) (hi : 10 ≤ i) :
    (rowPolynomial value).coeff i=0 := by
  simp only [rowPolynomial,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  simp only [Polynomial.coeff_monomial,if_neg (by have := j.isLt; omega : j.val≠i)]

theorem row_polynomial_ext {N O : Usize} (a : Row N) (b : Row O)
    (same : ∀ i,rowRational a i=rowRational b i) : rowPolynomial a=rowPolynomial b := by
  unfold rowPolynomial
  apply Finset.sum_congr rfl
  intro i _
  rw [same i]

theorem row_polynomial_zero {N : Usize} (a : Row N) (zero : ∀ i,rowRational a i=0) :
    rowPolynomial a=0 := by
  simp only [rowPolynomial,zero,map_zero,Finset.sum_const_zero]

theorem row_polynomial_add_scaled {N O P : Usize} (a : Row N) (b : Row O) (out : Row P) (r : ℚ)
    (same : ∀ i,rowRational out i=rowRational a i+r*rowRational b i) :
    rowPolynomial out=rowPolynomial a+Polynomial.C r*rowPolynomial b := by
  simp only [rowPolynomial,same,map_add,Finset.sum_add_distrib,Finset.mul_sum,
    Polynomial.C_mul_monomial]

theorem index_mut_call {T : Type} {size : Usize} (values : Array T size)
    (index : Usize) (inside : index.val < size.val) :
    Array.index_mut_usize values index=ok (entry values ⟨index.val,inside⟩,
      fun updated => values.set index updated) := by
  obtain ⟨⟨old,back⟩,called,oldValue,backEq⟩ := spec_imp_exists
    (Array.index_mut_usize_spec values index (by simpa only [Array.length,values.property] using inside))
  have oldEq : old=entry values ⟨index.val,inside⟩ := oldValue
  simpa only [oldEq,backEq] using called

theorem tensor_set_row {N : Usize} (values : Tensor N) (index : Usize) (updated : Row N)
    (q : Fin 3 × Fin 10) :
    tensorRational (values.set index updated) q=
      if q.1.val=index.val then rowRational updated q.2 else tensorRational values q := by
  simp only [tensorRational,tensorInteger,rowInteger,entry_set]
  split_ifs <;> rfl

theorem tensor_set_cell {N : Usize} (values : Tensor N) (time space : Usize)
    (ht : time.val < 3) (updated : Integer N) (q : Fin 3 × Fin 10) :
    tensorRational (values.set time ((entry values ⟨time.val,ht⟩).set space updated)) q=
      if q.1.val=time.val ∧ q.2.val=space.val then rational updated else tensorRational values q := by
  rw [tensor_set_row]
  by_cases sameTime : q.1.val=time.val
  · have sameIndex : q.1=⟨time.val,ht⟩ := Fin.ext sameTime
    rw [if_pos sameTime]
    change rational (entry ((entry values ⟨time.val,ht⟩).set space updated) q.2)=_
    rw [entry_set]
    by_cases sameSpace : q.2.val=space.val
    · rw [if_pos sameSpace,if_pos ⟨sameTime,sameSpace⟩]
    · rw [if_neg sameSpace,if_neg (by tauto)]
      simp only [tensorRational,tensorInteger,rowInteger,sameIndex]
  · rw [if_neg sameTime,if_neg (by tauto)]

theorem add_loop_from_successful {A O J : Type} (read : A → J → ℚ) (accepted : O → A → Prop)
    {n : ℕ} (f : Fin n → J → ℚ) (start : ℕ)
    (body : Context → A → Usize → Result (ControlFlow (Context × A × Usize) O))
    (step : ∀ ctx out i flow,start ≤ i.val → body ctx out i=ok flow → AddStep read accepted f start out i flow)
    (ctx : Context) (initial out : A) (i : Usize) (hi : i.val=start) (result : O)
    (actual : loop (fun (c,a,j) => body c a j) (ctx,initial,i)=ok result)
    (success : accepted result out) : ∀ q,read out q=read initial q+∑ j,f j q := by
  let goal := fun q => read initial q+∑ j,f j q
  let inv := fun state : Context × A × Usize => start≤ state.2.2.val ∧ state.2.2.val≤ start+n ∧
    ∀ q,read state.2.1 q+remaining (fun j => f j q) (state.2.2.val-start)=goal q
  let post := fun result => ∀ output,accepted result output → ∀ q,read output q=goal q
  have checked : post result := LoopFacts.successful (fun (c,a,j) => body c a j)
    inv (fun state => start+n-state.2.2.val) post
    (by
      rintro ⟨context,array,index⟩ ⟨context1,array1,index1⟩ ⟨lower,upper,meaning⟩ called
      obtain ⟨active,lower',advanced,changed⟩ := step context array index (.cont (context1,array1,index1)) (by exact lower) called
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · change start≤ index1.val
        omega
      · change index1.val≤ start+n
        omega
      · intro q
        change read array1 q+remaining (fun j => f j q) (index1.val-start)=goal q
        have nextOffset : index1.val-start=(index.val-start)+1 := by omega
        rw [changed q,nextOffset,add_assoc,← remaining_step (fun j => f j q) _ active]
        exact meaning q
      · change start+n-index1.val< start+n-index.val
        omega)
    (by
      rintro ⟨context,array,index⟩ result ⟨lower,upper,meaning⟩ called output success
      obtain ⟨finished,rfl⟩ := step context array index (.done result) (by exact lower) called output success
      intro q
      have identity := meaning q
      change read output q+remaining (fun j => f j q) (index.val-start)=goal q at identity
      simpa only [remaining_end _ _ (by omega : n≤ index.val-start),add_zero] using identity)
    (ctx,initial,i) ⟨by change start≤ i.val; omega,by change i.val≤ start+n; omega,
      by intro q; change read initial q+remaining _ (i.val-start)=goal q; simp only [hi,Nat.sub_self,remaining_zero]; rfl⟩
    result actual
  exact checked out success

theorem write_loop_from_successful {A O J : Type} (read : A → J → ℚ) (accepted : O → A → Prop)
    {n : ℕ} (hits : Fin n → J → Prop) (target : J → ℚ) (start : ℕ)
    (body : Context → A → Usize → Result (ControlFlow (Context × A × Usize) O))
    (step : ∀ ctx out i flow,start ≤ i.val → body ctx out i=ok flow → WriteStep read accepted hits target start out i flow)
    (ctx : Context) (initial out : A) (i : Usize) (hi : i.val=start) (result : O)
    (actual : loop (fun (c,a,j) => body c a j) (ctx,initial,i)=ok result)
    (success : accepted result out) :
    ∀ q,read out q=if ∃ j,hits j q then target q else read initial q := by
  classical
  let inv := fun state : Context × A × Usize => start ≤ state.2.2.val ∧ state.2.2.val ≤ start+n ∧
    ∀ q,read state.2.1 q=if seen hits q (state.2.2.val-start) then target q else read initial q
  let post := fun result => ∀ output,accepted result output →
    ∀ q,read output q=if ∃ j,hits j q then target q else read initial q
  have checked : post result := LoopFacts.successful (fun (c,a,j) => body c a j)
    inv (fun state => start+n-state.2.2.val) post
    (by
      rintro ⟨context,array,index⟩ ⟨context1,array1,index1⟩ ⟨lower,upper,meaning⟩ called
      obtain ⟨active,lower',advanced,changed⟩ := step context array index (.cont (context1,array1,index1)) (by exact lower) called
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · change start ≤ index1.val
        omega
      · change index1.val ≤ start+n
        omega
      · intro q
        change read array1 q=if seen hits q (index1.val-start) then target q else read initial q
        have nextOffset : index1.val-start=(index.val-start)+1 := by omega
        rw [changed q,nextOffset,seen_step _ _ _ active]
        by_cases current : hits ⟨index.val-start,active⟩ q
        · rw [if_pos current,if_pos (Or.inl current)]
        · rw [if_neg current,meaning q]
          simp only [current,false_or]
      · change start+n-index1.val < start+n-index.val
        omega)
    (by
      rintro ⟨context,array,index⟩ result ⟨lower,upper,meaning⟩ called output success
      obtain ⟨finished,rfl⟩ := step context array index (.done result) (by exact lower) called output success
      intro q
      have identity := meaning q
      change read output q=(if seen hits q (index.val-start) then target q else read initial q) at identity
      simpa only [seen_full _ _ _ (by omega : n ≤ index.val-start)] using identity)
    (ctx,initial,i) ⟨by change start ≤ i.val; omega,by change i.val ≤ start+n; omega,
      by intro q; change read initial q=(if seen hits q (i.val-start) then _ else _);
         simp only [hi,Nat.sub_self,if_neg (seen_zero _ _)]⟩
    result actual
  exact checked out success

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldCalls
