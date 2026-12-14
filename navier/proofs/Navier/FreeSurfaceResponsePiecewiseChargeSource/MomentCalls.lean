import Navier.FreeSurfaceResponsePiecewiseChargeSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts
import Navier.FreeSurface.PiecewiseCharge.ChartMoments

/-! Actual emitted moment-call steps and literal table meanings. Arithmetic
semantics is an explicit development parameter; the final source owner proves
it from the emitted Context operations, rather than supplying a certificate.
-/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentCalls

open WordMeaning SharedArithmetic
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def timeWord (t u : Fin 3) : U64 := entry (entry polynomial.TIME t) u
def spaceWord (k i : Fin 10) : U64 := entry (entry polynomial.SPACE k) i

def nodes : Array U64 10#usize := Array.make 10#usize
  [0#u64,1048576#u64,4194304#u64,16777216#u64,67108864#u64,
    4227858432#u64,4278190080#u64,4290772992#u64,4293918720#u64,4294967296#u64]

theorem nodes_call : free_surface.response.piecewise_flow.DepthDescriptorV1.NODES_Q32=ok nodes := by
  unfold free_surface.response.piecewise_flow.DepthDescriptorV1.NODES_Q32
  rfl

theorem nodes_value (i : Fin 10) : (entry nodes i).val=nodesQ32 i := by
  fin_cases i <;> simp only [nodes,nodesQ32,entry] <;> rfl

theorem time_word (t u : Fin 3) : (timeWord t u).val=(TensorMoments.temporalTable t u).toNat := by
  fin_cases t <;> fin_cases u <;>
    simp only [timeWord,polynomial.TIME,entry,TensorMoments.temporalTable] <;> rfl

theorem space_word (k i : Fin 10) : (spaceWord k i).val=(TensorMoments.spatialTable k i).toNat := by
  fin_cases k <;> fin_cases i <;>
    simp only [spaceWord,polynomial.SPACE,entry,TensorMoments.spatialTable] <;> rfl

theorem time_word_int (t u : Fin 3) : ((timeWord t u).val : ℤ)=TensorMoments.temporalTable t u := by
  rw [time_word]
  fin_cases t <;> fin_cases u <;> norm_num [TensorMoments.temporalTable]

theorem space_word_int (k i : Fin 10) : ((spaceWord k i).val : ℤ)=TensorMoments.spatialTable k i := by
  rw [space_word]
  fin_cases k <;> fin_cases i <;> norm_num [TensorMoments.spatialTable]

theorem magnitude_square {N : Usize} (v : Integer N) :
    (natDenote v.magnitude : ℤ)^2=(intDenote v)^2 := by
  change _=(if v.negative then -(natDenote v.magnitude : ℤ) else (natDenote v.magnitude : ℤ))^2
  cases v.negative <;> simp

theorem nonneg_magnitude {N : Usize} (v : Integer N) (h : 0 ≤ intDenote v) :
    (natDenote v.magnitude : ℤ)=intDenote v := by
  change (natDenote v.magnitude : ℤ)=(if v.negative then -(natDenote v.magnitude : ℤ) else (natDenote v.magnitude : ℤ))
  change 0 ≤ (if v.negative then -(natDenote v.magnitude : ℤ) else (natDenote v.magnitude : ℤ)) at h
  cases sign : v.negative with
  | false => simp only [Bool.false_eq_true, if_false]
  | true =>
    simp only [sign, if_true] at h ⊢
    have nonnegative : (0 : ℤ) ≤ natDenote v.magnitude := Int.natCast_nonneg _
    omega

def tail {N : ℕ} (f : Fin N → ℤ) (start : ℕ) : ℤ := ∑ j,if start≤j.val then f j else 0

theorem tail_end {N : ℕ} (f : Fin N → ℤ) (start : ℕ) (h : N≤start) : tail f start=0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact if_neg (by have := j.isLt; omega)

theorem tail_step {N : ℕ} (f : Fin N → ℤ) (start : ℕ) (h : start<N) :
    tail f start=f ⟨start,h⟩+tail f (start+1) := by
  classical
  have point (j : Fin N) : (if start≤j.val then f j else 0)=
      (if j=⟨start,h⟩ then f j else 0)+(if start+1≤j.val then f j else 0) := by
    by_cases same : j=⟨start,h⟩
    · subst j
      simp
    · have ne : j.val≠start := by intro hj; exact same (Fin.ext hj)
      by_cases before : start≤j.val <;> simp [same,before,show (start+1≤j.val)↔start≤j.val by omega]
  simp only [tail,point,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem tail_zero {N : ℕ} (f : Fin N → ℤ) : tail f 0=∑ j,f j := by simp [tail]

def indexWord {n : ℕ} (i : Fin n) (bounded : n ≤ 100) : Usize :=
  Usize.ofNatCore i.val (by have := i.isLt; scalar_tac)

theorem width_bound (e : Fin 9) : ChartMoments.widthWord e ≤ 4294967296 := by
  fin_cases e <;> decide

def widthWord (e : Fin 9) : U64 :=
  U64.ofNatCore (ChartMoments.widthWord e) (by have := width_bound e; scalar_tac)

set_option backward.isDefEq.respectTransparency false in
theorem width_call (e : Usize) (he : e.val<9) :
    polynomial.width e=ok (widthWord ⟨e.val,he⟩) := by
  let index : Fin 9 := ⟨e.val,he⟩
  obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
    (Usize.add_spec (x := e) (y := 1#usize) (by scalar_tac))
  have nextVal : next.val=e.val+1 := by scalar_tac
  have hn : next.val<10 := by omega
  have nextIndex : (⟨next.val,hn⟩ : Fin 10)=index.succ := Fin.ext nextVal
  have ordered : (entry nodes ⟨e.val,by change e.val<10; omega⟩).val ≤
      (entry nodes ⟨next.val,hn⟩).val := by
    rw [nodes_value,nodes_value,nextIndex]
    exact (t9.increasing (by change e.val<e.val+1; omega : index.castSucc < index.succ)).le
  obtain ⟨difference,subtracted,differenceValue,_⟩ := spec_imp_exists
    (U64.sub_spec (x := entry nodes ⟨next.val,hn⟩)
      (y := entry nodes ⟨e.val,by change e.val<10; omega⟩)
      (by scalar_tac))
  unfold polynomial.width
  rw [nodes_call,bind_tc_ok,advanced,bind_tc_ok,entry_call nodes next hn,bind_tc_ok,
    entry_call nodes e (by change e.val<10; omega),bind_tc_ok,subtracted]
  congr 1
  apply UScalar.eq_imp
  change difference.val=ChartMoments.widthWord index
  rw [differenceValue,nodes_value,nodes_value,nextIndex]
  rfl

def timeWeightWord (t : Fin 3) : U64 :=
  U64.ofNatCore (15/(2*t.val+1)) (by have := Nat.div_le_self 15 (2*t.val+1); scalar_tac)

theorem time_weight_then {T : Type} (next : U64 → Result T) (t : Usize) (ht : t.val<3) :
    (do
      let i ← 2#usize*t
      let j ← i+1#usize
      let k ← lift (UScalar.cast .U64 j)
      let weight ← 15#u64/k
      next weight)=next (timeWeightWord ⟨t.val,ht⟩) := by
  obtain ⟨twice,multiplied,twiceValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := t) (by scalar_tac))
  obtain ⟨denominator,added,denominatorValue⟩ := spec_imp_exists
    (Usize.add_spec (x := twice) (y := 1#usize) (by scalar_tac))
  have denominatorVal : denominator.val=2*t.val+1 := by scalar_tac
  have converted : (UScalar.cast .U64 denominator).val=denominator.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U64 denominator (by scalar_tac)
  obtain ⟨weight,divided,weightValue⟩ := spec_imp_exists
    (U64.div_spec (x := 15#u64) (y := UScalar.cast .U64 denominator)
      (by rw [converted,denominatorVal]; omega))
  have same : weight=timeWeightWord ⟨t.val,ht⟩ := UScalar.eq_imp _ _ (by
    change weight.val=15/(2*t.val+1)
    rw [weightValue,converted,denominatorVal]
    rfl)
  rw [multiplied,bind_tc_ok,added,bind_tc_ok]
  simp only [lift,bind_tc_ok]
  rw [divided,bind_tc_ok,same]

def squareWeightWord (e : Fin 9) (t : Fin 3) (k : Fin 10) : U64 :=
  U64.ofNatCore
    (ChartMoments.widthWord e*(ChartMoments.oddScale/((2*t.val+1)*(2*k.val+1)))) (by
      have hw := width_bound e
      have hd := Nat.div_le_self ChartMoments.oddScale ((2*t.val+1)*(2*k.val+1))
      have hb := Nat.mul_le_mul hw hd
      norm_num [ChartMoments.oddScale] at hb
      change ChartMoments.widthWord e*(218243025/((2*t.val+1)*(2*k.val+1))) < 18446744073709551616
      omega)

theorem square_weight_then {T : Type} (next : U64 → Result T) (e t k : Usize)
    (he : e.val<9) (ht : t.val<3) (hk : k.val<10) :
    (do
      let w ← polynomial.width e
      let i ← 2#usize*t
      let j ← i+1#usize
      let l ← 2#usize*k
      let m ← l+1#usize
      let n ← j*m
      let p ← lift (UScalar.cast .U64 n)
      let q ← polynomial.ODD_SCALE/p
      let weight ← w*q
      next weight)=next (squareWeightWord ⟨e.val,he⟩ ⟨t.val,ht⟩ ⟨k.val,hk⟩) := by
  obtain ⟨twiceT,mulT,twiceTValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := t) (by scalar_tac))
  obtain ⟨oddT,addT,oddTValue⟩ := spec_imp_exists
    (Usize.add_spec (x := twiceT) (y := 1#usize) (by scalar_tac))
  obtain ⟨twiceK,mulK,twiceKValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := k) (by scalar_tac))
  obtain ⟨oddK,addK,oddKValue⟩ := spec_imp_exists
    (Usize.add_spec (x := twiceK) (y := 1#usize) (by scalar_tac))
  have oddTBound : oddT.val≤5 := by scalar_tac
  have oddKBound : oddK.val≤19 := by scalar_tac
  have productBound := Nat.mul_le_mul oddTBound oddKBound
  obtain ⟨denominator,mulDen,denominatorValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := oddT) (y := oddK) (by scalar_tac))
  have denVal : denominator.val=(2*t.val+1)*(2*k.val+1) := by
    rw [denominatorValue,oddTValue,oddKValue,twiceTValue,twiceKValue]
    rfl
  have denBound : denominator.val≤95 := by rw [denominatorValue]; exact productBound
  have converted : (UScalar.cast .U64 denominator).val=denominator.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U64 denominator (by scalar_tac)
  obtain ⟨quotient,divided,quotientValue⟩ := spec_imp_exists
    (U64.div_spec (x := polynomial.ODD_SCALE) (y := UScalar.cast .U64 denominator)
      (by rw [converted,denVal]; positivity))
  have quotientVal : quotient.val=ChartMoments.oddScale/((2*t.val+1)*(2*k.val+1)) := by
    rw [quotientValue,converted,denVal]
    unfold polynomial.ODD_SCALE
    rfl
  have quotientBound : quotient.val≤218243025 := by
    rw [quotientVal]
    exact Nat.div_le_self _ _
  have hw := width_bound ⟨e.val,he⟩
  have productBound := Nat.mul_le_mul hw quotientBound
  obtain ⟨weight,multiplied,weightValue⟩ := spec_imp_exists
    (U64.mul_spec (x := widthWord ⟨e.val,he⟩) (y := quotient) (by
      change ChartMoments.widthWord ⟨e.val,he⟩*quotient.val ≤ _
      scalar_tac))
  have same : weight=squareWeightWord ⟨e.val,he⟩ ⟨t.val,ht⟩ ⟨k.val,hk⟩ :=
    UScalar.eq_imp _ _ (by
      change weight.val=ChartMoments.widthWord ⟨e.val,he⟩*
        (ChartMoments.oddScale/((2*t.val+1)*(2*k.val+1)))
      rw [weightValue,quotientVal]
      rfl)
  rw [width_call e he,bind_tc_ok,mulT,bind_tc_ok,addT,bind_tc_ok,mulK,bind_tc_ok,
    addK,bind_tc_ok,mulDen,bind_tc_ok]
  simp only [lift,bind_tc_ok]
  rw [divided,bind_tc_ok,multiplied,bind_tc_ok,same]

def timeTerm (value : TimeValues) (t u : Fin 3) : ℤ :=
  timeInteger value u*(timeWord t u).val

def CoefficientStep (value : TimeValues) (t : Fin 3) (coefficient : Integer 16#usize)
    (u : Usize) (flow : ControlFlow (Context × Integer 16#usize × Usize)
      (core.result.Result (Integer 16#usize) Refusal × Context)) : Prop :=
  match flow with
  | .cont (_,next,index) => ∃ hu : u.val<3,index.val=u.val+1 ∧
      intDenote next=intDenote coefficient+timeTerm value t ⟨u.val,hu⟩
  | .done (.Err _,_) => True
  | .done (.Ok output,_) => 3 ≤ u.val ∧ output=coefficient

set_option backward.isDefEq.respectTransparency false in
theorem time_coefficient_body (ops : Semantics) (ctx : Context) (value : TimeValues)
    (t : Usize) (ht : t.val<3) (coefficient : Integer 16#usize) (u : Usize)
    (flow : ControlFlow (Context × Integer 16#usize × Usize)
      (core.result.Result (Integer 16#usize) Refusal × Context))
    (actual : polynomial.time_square_coefficient_loop.body value t ctx coefficient u=ok flow) :
    CoefficientStep value ⟨t.val,ht⟩ coefficient u flow := by
  unfold polynomial.time_square_coefficient_loop.body at actual
  by_cases active : u<3#usize
  · have hu : u.val<3 := by scalar_tac
    rw [if_pos active,entry_call value u hu,bind_tc_ok,
      entry_call polynomial.TIME t ht,bind_tc_ok,
      entry_call (entry polynomial.TIME ⟨t.val,ht⟩) u hu,bind_tc_ok] at actual
    cases scaled : arithmetic.Context.scale ctx (entry value ⟨u.val,hu⟩)
        (timeWord ⟨t.val,ht⟩ ⟨u.val,hu⟩) with
    | fail error =>
      simp only [timeWord] at scaled
      simp only [scaled,bind_tc_fail] at actual
      cases actual
    | div =>
      simp only [timeWord] at scaled
      simp only [scaled,bind_tc_div] at actual
      cases actual
    | ok pair =>
      rcases pair with ⟨returned,ctx1⟩
      cases returned with
      | Err error =>
        simp only [timeWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        trivial
      | Ok term =>
        have meaningScale := ops.scale ctx _ _ term ctx1 scaled
        simp only [timeWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        cases added : arithmetic.Context.add ctx1 coefficient term with
        | fail error => simp [added] at actual
        | div => simp [added] at actual
        | ok pair =>
          rcases pair with ⟨returned,ctx2⟩
          cases returned with
          | Err error =>
            simp only [added,bind_tc_ok,uncurry_apply_pair,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            cases actual
            trivial
          | Ok output =>
            have meaningAdd := ops.add ctx1 coefficient term output ctx2 added
            simp only [added,bind_tc_ok,uncurry_apply_pair] at actual
            obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := u) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val=u.val+1 := by scalar_tac
            rw [advanced,bind_tc_ok] at actual
            cases actual
            refine ⟨hu,nextVal,?_⟩
            rw [meaningAdd,meaningScale]
            rfl
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

theorem time_below (t u : Fin 3) (h : u.val<t.val) : (timeWord t u).val=0 := by
  rw [time_word]
  fin_cases t <;> fin_cases u <;> simp_all [TensorMoments.temporalTable]

theorem space_below (k i : Fin 10) (h : i.val<k.val) : (spaceWord k i).val=0 := by
  rw [space_word]
  fin_cases k <;> fin_cases i <;> simp_all [TensorMoments.spatialTable]

theorem tail_full {N : ℕ} (f : Fin N → ℤ) (start : ℕ)
    (lower : ∀ j,j.val<start → f j=0) : tail f start=∑ j,f j := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases visited : start≤j.val
  · exact if_pos visited
  · rw [if_neg visited,lower j (by omega)]

def spaceTerm (value : Row 160#usize) (k i : Fin 10) : ℤ :=
  rowInteger value i*(spaceWord k i).val

def SpatialCoefficientStep (value : Row 160#usize) (k : Fin 10) (coefficient : Integer 160#usize)
    (i : Usize) (flow : ControlFlow (Context × Integer 160#usize × Usize)
      (core.result.Result Unit Refusal × Context × Integer 160#usize)) : Prop :=
  match flow with
  | .cont (_,next,index) => ∃ hi : i.val<10,index.val=i.val+1 ∧
      intDenote next=intDenote coefficient+spaceTerm value k ⟨i.val,hi⟩
  | .done (.Err _,_,_) => True
  | .done (.Ok (),_,output) => 10 ≤ i.val ∧ output=coefficient

set_option backward.isDefEq.respectTransparency false in
theorem spatial_coefficient_body (ops : Semantics) (ctx : Context) (value : Row 160#usize)
    (k : Usize) (hk : k.val<10) (coefficient : Integer 160#usize) (i : Usize)
    (flow : ControlFlow (Context × Integer 160#usize × Usize)
      (core.result.Result Unit Refusal × Context × Integer 160#usize))
    (actual : polynomial.spatial_coefficient_loop.body value k ctx coefficient i=ok flow) :
    SpatialCoefficientStep value ⟨k.val,hk⟩ coefficient i flow := by
  unfold polynomial.spatial_coefficient_loop.body at actual
  by_cases active : i<10#usize
  · have hi : i.val<10 := by scalar_tac
    rw [if_pos active,entry_call value i hi,bind_tc_ok,
      entry_call polynomial.SPACE k hk,bind_tc_ok,
      entry_call (entry polynomial.SPACE ⟨k.val,hk⟩) i hi,bind_tc_ok] at actual
    cases scaled : arithmetic.Context.scale ctx (entry value ⟨i.val,hi⟩)
        (spaceWord ⟨k.val,hk⟩ ⟨i.val,hi⟩) with
    | fail error =>
      simp only [spaceWord] at scaled
      simp only [scaled,bind_tc_fail] at actual
      cases actual
    | div =>
      simp only [spaceWord] at scaled
      simp only [scaled,bind_tc_div] at actual
      cases actual
    | ok pair =>
      rcases pair with ⟨returned,ctx1⟩
      cases returned with
      | Err error =>
        simp only [spaceWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        trivial
      | Ok term =>
        have meaningScale := ops.scale ctx _ _ term ctx1 scaled
        simp only [spaceWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        cases added : arithmetic.Context.add ctx1 coefficient term with
        | fail error => simp [added] at actual
        | div => simp [added] at actual
        | ok pair =>
          rcases pair with ⟨returned,ctx2⟩
          cases returned with
          | Err error =>
            simp only [added,bind_tc_ok,uncurry_apply_pair,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            cases actual
            trivial
          | Ok output =>
            have meaningAdd := ops.add ctx1 coefficient term output ctx2 added
            simp only [added,bind_tc_ok,uncurry_apply_pair] at actual
            obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val=i.val+1 := by scalar_tac
            rw [advanced,bind_tc_ok] at actual
            cases actual
            refine ⟨hi,nextVal,?_⟩
            rw [meaningAdd,meaningScale]
            rfl
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

def tensorTimeTerm (value : Flux) (t : Fin 3) (k : Fin 10) (u : Fin 3) : ℤ :=
  tensorInteger value u k*(timeWord t u).val

def MagnitudeStep {n : ℕ} (f : Fin n → ℤ) (sum : Integer 160#usize) (i : Usize)
    (flow : ControlFlow (Context × Integer 160#usize × Usize)
      (core.result.Result (Register 160#usize) Refusal × Context)) : Prop :=
  match flow with
  | .cont (_,next,index) => ∃ hi : i.val<n,index.val=i.val+1 ∧
      intDenote next=intDenote sum+f ⟨i.val,hi⟩
  | .done (.Err _,_) => True
  | .done (.Ok output,_) => n ≤ i.val ∧ output=sum.magnitude

def SumStep {n : ℕ} (f : Fin n → ℤ) (sum : Integer 160#usize) (i : Usize)
    (flow : ControlFlow (Context × Integer 160#usize × Usize)
      (core.result.Result Unit Refusal × Context × Integer 160#usize)) : Prop :=
  match flow with
  | .cont (_,next,index) => ∃ hi : i.val<n,index.val=i.val+1 ∧
      intDenote next=intDenote sum+f ⟨i.val,hi⟩
  | .done (.Err _,_,_) => True
  | .done (.Ok (),_,output) => n ≤ i.val ∧ output=sum

def TensorTimeCoefficientStep (value : Flux) (t : Fin 3) (k : Fin 10)
    (coefficient : Integer 160#usize) (u : Usize)
    (flow : ControlFlow (Context × Integer 160#usize × Usize)
      (core.result.Result (Integer 160#usize) Refusal × Context)) : Prop :=
  match flow with
  | .cont (_,next,index) => ∃ hu : u.val<3,index.val=u.val+1 ∧
      intDenote next=intDenote coefficient+tensorTimeTerm value t k ⟨u.val,hu⟩
  | .done (.Err _,_) => True
  | .done (.Ok output,_) => 3 ≤ u.val ∧ output=coefficient

set_option backward.isDefEq.respectTransparency false in
theorem tensor_time_coefficient_body (ops : Semantics) (ctx : Context) (value : Flux)
    (t k : Usize) (ht : t.val<3) (hk : k.val<10) (coefficient : Integer 160#usize) (u : Usize)
    (flow : ControlFlow (Context × Integer 160#usize × Usize)
      (core.result.Result (Integer 160#usize) Refusal × Context))
    (actual : polynomial.square_time_coefficient_loop.body value t k ctx coefficient u=ok flow) :
    TensorTimeCoefficientStep value ⟨t.val,ht⟩ ⟨k.val,hk⟩ coefficient u flow := by
  unfold polynomial.square_time_coefficient_loop.body at actual
  by_cases active : u<3#usize
  · have hu : u.val<3 := by scalar_tac
    rw [if_pos active,entry_call value u hu,bind_tc_ok,
      entry_call (entry value ⟨u.val,hu⟩) k hk,bind_tc_ok,
      entry_call polynomial.TIME t ht,bind_tc_ok,
      entry_call (entry polynomial.TIME ⟨t.val,ht⟩) u hu,bind_tc_ok] at actual
    cases scaled : arithmetic.Context.scale ctx (entry (entry value ⟨u.val,hu⟩) ⟨k.val,hk⟩)
        (timeWord ⟨t.val,ht⟩ ⟨u.val,hu⟩) with
    | fail error =>
      simp only [timeWord] at scaled
      simp only [scaled,bind_tc_fail] at actual
      cases actual
    | div =>
      simp only [timeWord] at scaled
      simp only [scaled,bind_tc_div] at actual
      cases actual
    | ok pair =>
      rcases pair with ⟨returned,ctx1⟩
      cases returned with
      | Err error =>
        simp only [timeWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        trivial
      | Ok term =>
        have meaningScale := ops.scale ctx _ _ term ctx1 scaled
        simp only [timeWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        cases added : arithmetic.Context.add ctx1 coefficient term with
        | fail error => simp [added] at actual
        | div => simp [added] at actual
        | ok pair =>
          rcases pair with ⟨returned,ctx2⟩
          cases returned with
          | Err error =>
            simp only [added,bind_tc_ok,uncurry_apply_pair,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            cases actual
            trivial
          | Ok output =>
            have meaningAdd := ops.add ctx1 coefficient term output ctx2 added
            simp only [added,bind_tc_ok,uncurry_apply_pair] at actual
            obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := u) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val=u.val+1 := by scalar_tac
            rw [advanced,bind_tc_ok] at actual
            cases actual
            refine ⟨hu,nextVal,?_⟩
            rw [meaningAdd,meaningScale]
            rfl
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentCalls
