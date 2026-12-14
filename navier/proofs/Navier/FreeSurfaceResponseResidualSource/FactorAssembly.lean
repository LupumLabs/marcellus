import Navier.FreeSurfaceResponseResidualSource.FunsParts.Factors
import Navier.FreeSurfaceResponseResidualSource.RegisterProduct
import Navier.FreeSurfaceResponseResidualSource.RegisterOps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Natural equations of the actual factor assembly calls. A Capacity return
grants no value equation. Stored inputs carry no physical interpretation here. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.FactorAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual.assembly

abbrev Capacity := free_surface.response.residual.arithmetic.Capacity
abbrev Register := NavierArithmeticSource.reference.Register

def Meaning {α : Type} (property : α → Prop) (returned : core.result.Result α Capacity) : Prop :=
  match returned with | .Err _ => True | .Ok output => property output

def arrayAt {α : Type} {N : Usize} (words : Array α N) (index : Fin N.val) : α :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

private theorem array_read {α : Type} {N : Usize} (words : Array α N) (index : Usize)
    (inside : index.val < N.val) :
    Array.index_usize words index = ok (arrayAt words ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by simpa using inside))
  have exact_value : read = arrayAt words ⟨index.val, inside⟩ := same
  simpa only [exact_value] using called

def inputRegister (inputs : Inputs) (index : Fin 8) : Register 4#usize :=
  arrayAt inputs.values ⟨index.val, by have := index.isLt; scalar_tac⟩

def inputValue (inputs : Inputs) (index : Fin 8) : Nat := denote (inputRegister inputs index)

def powerValue (powers : Array U8 8#usize) (index : Fin 8) : U8 :=
  arrayAt powers ⟨index.val, by have := index.isLt; scalar_tac⟩

private theorem input_read (inputs : Inputs) (index : Usize) (inside : index.val < 8) :
    Array.index_usize inputs.values index = ok (inputRegister inputs ⟨index.val, inside⟩) := by
  exact array_read inputs.values index (by scalar_tac)

private theorem power_read (powers : Array U8 8#usize) (index : Usize) (inside : index.val < 8) :
    Array.index_usize powers index = ok (powerValue powers ⟨index.val, inside⟩) := by
  exact array_read powers index (by scalar_tac)

def monomial (inputs : Inputs) (powers : Array U8 8#usize) : Nat :=
  ∏ index : Fin 8, inputValue inputs index ^ (powerValue powers index).val

private def monomialPrefix (inputs : Inputs) (powers : Array U8 8#usize) (count : Nat) : Nat :=
  ∏ index ∈ Finset.range count,
    if inside : index < 8 then
      inputValue inputs ⟨index, inside⟩ ^ (powerValue powers ⟨index, inside⟩).val
    else 1

private theorem monomial_succ (inputs : Inputs) (powers : Array U8 8#usize)
    (index : Nat) (inside : index < 8) :
    monomialPrefix inputs powers (index+1) = monomialPrefix inputs powers index *
      inputValue inputs ⟨index, inside⟩ ^ (powerValue powers ⟨index, inside⟩).val := by
  simp only [monomialPrefix, Finset.prod_range_succ, dif_pos inside]

private theorem monomial_full (inputs : Inputs) (powers : Array U8 8#usize) :
    monomialPrefix inputs powers 8 = monomial inputs powers := by
  unfold monomialPrefix monomial
  rw [Finset.prod_range]
  congr 1
  funext index
  simp only [dif_pos index.isLt]

private theorem natural_spec (N : Usize) (coefficient : U64) :
    free_surface.response.residual.arithmetic.natural N coefficient
      ⦃ returned => Meaning (fun output => denote output = coefficient.val) returned ⦄ := by
  have zero := Navier.SourceProofs.Tolerance.value_repeat_zero (N := N) N.val (Nat.le_refl _)
  unfold free_surface.response.residual.arithmetic.natural
  by_cases empty : N = 0#usize
  · rw [if_pos empty]
    by_cases nonzero : coefficient != 0#u64
    · simp only [if_pos nonzero, spec_ok, Meaning]
    · have same : coefficient = 0#u64 := by scalar_tac
      simp only [if_neg nonzero, reference.Register.from_limbs, bind_tc_ok, spec_ok, Meaning]
      simpa only [denote, same, show (0#u64 : U64).val = 0 from rfl] using zero
  · rw [if_neg empty]
    have inside : (0#usize : Usize).val < N.val := by scalar_tac
    obtain ⟨updated, called, same⟩ := spec_imp_exists
      (Array.update_spec (Array.repeat N 0#u64) 0#usize coefficient (by scalar_tac))
    subst updated
    rw [called, bind_tc_ok, reference.Register.from_limbs, bind_tc_ok, spec_ok]
    change value ((Array.repeat N 0#u64).set 0#usize coefficient).val N.val = coefficient.val
    have update := array_set_value (Array.repeat N 0#u64) 0#usize coefficient inside
    have fresh : arrayLimb (Array.repeat N 0#u64) ⟨(0#usize : Usize).val, inside⟩ = 0#u64 :=
      zero_suffix_repeat _ (by omega)
    rw [fresh, zero] at update
    simpa only [show (0#usize : Usize).val = 0 from rfl,
      show (0#u64 : U64).val = 0 from rfl, zero_mul, pow_zero, mul_one, add_zero, zero_add] using update

private theorem multiply_repeated_loop_spec {N : Usize} (initial : Register N)
    (value : Register 4#usize) (count : U8) :
    multiply_repeated_loop initial value count 0#u8
      ⦃ returned => Meaning (fun output => denote output = denote initial*denote value^count.val) returned ⦄ := by
  unfold multiply_repeated_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => count.val-index.val)
    (inv := fun (current, index) => index.val ≤ count.val ∧
      denote current = denote initial*denote value^index.val)
    (post := fun returned => Meaning
      (fun output => denote output = denote initial*denote value^count.val) returned)
    (body := fun (current, index) => multiply_repeated_loop.body value count current index)
    (x := (initial, 0#u8))
  · rintro ⟨current, index⟩ ⟨within, arithmetic⟩
    dsimp only
    by_cases active : index.val < count.val
    · have guard : index < count := by scalar_tac
      obtain ⟨returned, called, equation⟩ := spec_imp_exists
        (RegisterProduct.multiply_spec N current value)
      simp only [multiply_repeated_loop.body, if_pos guard, called, bind_tc_ok]
      cases returned with
      | Err error => trivial
      | Ok output =>
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (U8.add_spec (x := index) (y := 1#u8) (by scalar_tac))
        have next_count : next.val = index.val+1 := by scalar_tac
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, advanced, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        change denote output = denote current*denote value at equation
        rw [equation, arithmetic, next_count, pow_succ]
        ring
    · have guard : ¬index < count := by scalar_tac
      have last : index.val = count.val := by omega
      simp only [multiply_repeated_loop.body, if_neg guard, spec_ok, Meaning]
      simpa only [last] using arithmetic
  · exact ⟨by scalar_tac, by simp⟩

theorem multiply_repeated_spec {N : Usize} (accumulator : Register N)
    (value : Register 4#usize) (count : U8) :
    multiply_repeated accumulator value count
      ⦃ returned => Meaning (fun output => denote output = denote accumulator*denote value^count.val) returned ⦄ := by
  unfold multiply_repeated
  by_cases over : count > 19#u8
  · simp only [if_pos over, spec_ok, Meaning]
  · rw [if_neg over]
    exact multiply_repeated_loop_spec accumulator value count

theorem multiply_repeated_successful {N : Usize} (accumulator : Register N)
    (value : Register 4#usize) (count : U8) (output : Register N)
    (actual : multiply_repeated accumulator value count = ok (.Ok output)) :
    denote output = denote accumulator*denote value^count.val := by
  have specification := multiply_repeated_spec accumulator value count
  simpa only [actual, spec_ok, Meaning] using specification

private theorem factor_loop_spec {N : Usize} (inputs : Inputs) (powers : Array U8 8#usize)
    (coefficient : Nat) (initial : Register N) (initial_exact : denote initial = coefficient) :
    factor_loop inputs powers initial 0#usize
      ⦃ returned => Meaning (fun output => denote output = coefficient*monomial inputs powers) returned ⦄ := by
  unfold factor_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 8-index.val)
    (inv := fun (current, index) => index.val ≤ 8 ∧
      denote current = coefficient*monomialPrefix inputs powers index.val)
    (post := fun returned => Meaning
      (fun output => denote output = coefficient*monomial inputs powers) returned)
    (body := fun (current, index) => factor_loop.body inputs powers current index)
    (x := (initial, 0#usize))
  · rintro ⟨current, index⟩ ⟨within, arithmetic⟩
    dsimp only
    by_cases active : index.val < 8
    · have guard : index < 8#usize := by scalar_tac
      obtain ⟨returned, called, equation⟩ := spec_imp_exists
        (multiply_repeated_spec current (inputRegister inputs ⟨index.val, active⟩)
          (powerValue powers ⟨index.val, active⟩))
      simp only [factor_loop.body, if_pos guard, input_read inputs index active,
        power_read powers index active, called, bind_tc_ok]
      cases returned with
      | Err error => trivial
      | Ok output =>
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = index.val+1 := by scalar_tac
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, advanced, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        change denote output = denote current *
          inputValue inputs ⟨index.val, active⟩^(powerValue powers ⟨index.val, active⟩).val at equation
        rw [equation, arithmetic, next_count, monomial_succ inputs powers index.val active]
        ring
    · have guard : ¬index < 8#usize := by scalar_tac
      have last : index.val = 8 := by omega
      simp only [factor_loop.body, if_neg guard, spec_ok, Meaning]
      simpa only [last, monomial_full] using arithmetic
  · exact ⟨by scalar_tac, by simpa only [show (0#usize : Usize).val = 0 from rfl,
      monomialPrefix, Finset.range_zero, Finset.prod_empty, mul_one] using initial_exact⟩

theorem factor_spec (N : Usize) (inputs : Inputs) (powers : Array U8 8#usize) (coefficient : U64) :
    factor N inputs powers coefficient
      ⦃ returned => Meaning (fun output => denote output = coefficient.val*monomial inputs powers) returned ⦄ := by
  obtain ⟨returned, called, equation⟩ := spec_imp_exists (natural_spec N coefficient)
  rw [factor, called, bind_tc_ok]
  cases returned with
  | Err error => trivial
  | Ok initial =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact factor_loop_spec inputs powers coefficient.val initial equation

theorem factor_successful (N : Usize) (inputs : Inputs) (powers : Array U8 8#usize)
    (coefficient : U64) (output : Register N)
    (actual : factor N inputs powers coefficient = ok (.Ok output)) :
    denote output = coefficient.val*monomial inputs powers := by
  have specification := factor_spec N inputs powers coefficient
  simpa only [actual, spec_ok, Meaning] using specification

private theorem monomial_make (inputs : Inputs) (e0 e1 e2 e3 e4 e5 e6 e7 : U8) :
    monomial inputs (Array.make 8#usize [e0,e1,e2,e3,e4,e5,e6,e7]) =
      inputValue inputs 0^e0.val * inputValue inputs 1^e1.val *
        inputValue inputs 2^e2.val * inputValue inputs 3^e3.val *
        inputValue inputs 4^e4.val * inputValue inputs 5^e5.val *
        inputValue inputs 6^e6.val * inputValue inputs 7^e7.val := by
  simp [monomial, Fin.prod_univ_succ, powerValue, arrayAt, Array.make]
  ring

private def wordValue (words : Array U64 7#usize) (index : Fin 7) : U64 :=
  arrayAt words ⟨index.val, by have := index.isLt; scalar_tac⟩

private def wordProduct (words : Array U64 7#usize) : Nat :=
  ∏ index : Fin 7, (wordValue words index).val

private def wordPrefix (words : Array U64 7#usize) (count : Nat) : Nat :=
  ∏ index ∈ Finset.range count,
    if inside : index < 7 then (wordValue words ⟨index,inside⟩).val else 1

private theorem word_succ (words : Array U64 7#usize) (index : Nat) (inside : index < 7) :
    wordPrefix words (index+1) = wordPrefix words index * (wordValue words ⟨index,inside⟩).val := by
  simp only [wordPrefix, Finset.prod_range_succ, dif_pos inside]

private theorem word_full (words : Array U64 7#usize) : wordPrefix words 7 = wordProduct words := by
  unfold wordPrefix wordProduct
  rw [Finset.prod_range]
  congr 1
  funext index
  simp only [dif_pos index.isLt]

private theorem denominator_loop_spec (initial : Register 160#usize) (words : Array U64 7#usize) :
    denominator_loop initial words 0#usize
      ⦃ returned => Meaning (fun output => denote output = denote initial*wordProduct words) returned ⦄ := by
  unfold denominator_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 7-index.val)
    (inv := fun (current, index) => index.val ≤ 7 ∧
      denote current = denote initial*wordPrefix words index.val)
    (post := fun returned => Meaning (fun output => denote output = denote initial*wordProduct words) returned)
    (body := fun (current, index) => denominator_loop.body words current index)
    (x := (initial,0#usize))
  · rintro ⟨current,index⟩ ⟨within,arithmetic⟩
    dsimp only
    by_cases active : index.val < 7
    · have guard : index < 7#usize := by scalar_tac
      have read : Array.index_usize words index = ok (wordValue words ⟨index.val,active⟩) :=
        array_read words index (by scalar_tac)
      obtain ⟨returned,called,equation⟩ := spec_imp_exists
        (RegisterOps.mul_word_spec current (wordValue words ⟨index.val,active⟩))
      simp only [denominator_loop.body,if_pos guard,read,called,bind_tc_ok]
      cases returned with
      | Err error => trivial
      | Ok output =>
        obtain ⟨next,advanced,next_value⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = index.val+1 := by scalar_tac
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,advanced,spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        change denote output = denote current*(wordValue words ⟨index.val,active⟩).val at equation
        rw [equation,arithmetic,next_count,word_succ words index.val active]
        ring
    · have guard : ¬index < 7#usize := by scalar_tac
      have last : index.val = 7 := by omega
      simp only [denominator_loop.body,if_neg guard,spec_ok,Meaning]
      simpa only [last,word_full] using arithmetic
  · exact ⟨by scalar_tac,by simp [wordPrefix]⟩

def denominatorValue (inputs : Inputs) : Nat :=
  40*inputValue inputs 0^3*inputValue inputs 2*inputValue inputs 5^2*
    inputValue inputs 6*inputValue inputs 7^19*5040^2*27720^4*321253732800

theorem denominator_spec (inputs : Inputs) :
    denominator inputs ⦃ returned => Meaning (fun output => denote output = denominatorValue inputs) returned ⦄ := by
  obtain ⟨returned,called,equation⟩ := spec_imp_exists
    (factor_spec 160#usize inputs
      (Array.make 8#usize [3#u8,0#u8,1#u8,0#u8,0#u8,2#u8,1#u8,19#u8]) 40#u64)
  rw [denominator,called,bind_tc_ok]
  cases returned with
  | Err error => trivial
  | Ok initial =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    apply WP.spec_mono (denominator_loop_spec initial _)
    intro result meaning
    cases result with
    | Err error => trivial
    | Ok output =>
      change denote output = denominatorValue inputs
      change denote output = denote initial*wordProduct _ at meaning
      change denote initial = _ at equation
      rw [meaning,equation]
      rw [monomial_make]
      norm_num [wordProduct,wordValue,arrayAt,Array.make,
        Fin.prod_univ_succ,L,P,MOMENT,denominatorValue]
      ring

theorem denominator_successful (inputs : Inputs) (output : Register 160#usize)
    (actual : denominator inputs = ok (.Ok output)) : denote output = denominatorValue inputs := by
  have specification := denominator_spec inputs
  simpa only [actual,spec_ok,Meaning] using specification

def poloidalValue (inputs : Inputs) (m : U64) (index : Fin 7) : Nat :=
  match index.val with
  | 0 => m.val*inputValue inputs 0^4*inputValue inputs 1*inputValue inputs 5^2*inputValue inputs 7^3
  | 1 => 27720*inputValue inputs 0^2*inputValue inputs 1*inputValue inputs 7^7
  | 2 => 4*m.val*27720*inputValue inputs 0^2*inputValue inputs 2*inputValue inputs 5^2*
      inputValue inputs 6*inputValue inputs 7^4
  | 3 => 27720^2*inputValue inputs 2*inputValue inputs 6*inputValue inputs 7^4
  | 4 => m.val*inputValue inputs 0^2*inputValue inputs 2*inputValue inputs 5^2*inputValue inputs 6
  | 5 => m.val*27720^2*inputValue inputs 0^3*inputValue inputs 5^2*inputValue inputs 6*inputValue inputs 7
  | _ => 27720^2*inputValue inputs 0^2*inputValue inputs 5*inputValue inputs 6*inputValue inputs 7^6

def transverseValue (inputs : Inputs) (m : U64) (index : Fin 4) : Nat :=
  match index.val with
  | 0 => m.val*inputValue inputs 0^2*inputValue inputs 1*inputValue inputs 5^2*inputValue inputs 7^3
  | 1 => m.val*27720*inputValue inputs 2*inputValue inputs 5^2*inputValue inputs 6*inputValue inputs 7^4
  | 2 => m.val^2*inputValue inputs 0^2*inputValue inputs 2*inputValue inputs 5^4*inputValue inputs 6
  | _ => 27720*inputValue inputs 0*inputValue inputs 5*inputValue inputs 6*inputValue inputs 7^5

def poloidalRegister (output : Factors) (index : Fin 7) : Register 64#usize :=
  arrayAt output.p ⟨index.val,by have := index.isLt; scalar_tac⟩

def transverseRegister (output : Factors) (index : Fin 4) : Register 64#usize :=
  arrayAt output.t ⟨index.val,by have := index.isLt; scalar_tac⟩

structure FactorsMeaning (inputs : Inputs) (m : U64) (output : Factors) : Prop where
  mode : m.val = 1 ∨ m.val = 4 ∨ m.val = 5
  p : ∀ index : Fin 7, denote (poloidalRegister output index) = poloidalValue inputs m index
  t : ∀ index : Fin 4, denote (transverseRegister output index) = transverseValue inputs m index
  s4 : denote output.s4 = inputValue inputs 7^4
  a : denote output.a = m.val*inputValue inputs 0^2*inputValue inputs 5^2
  k : denote output.k = inputValue inputs 1*inputValue inputs 3*inputValue inputs 7 +
    inputValue inputs 4*m.val*inputValue inputs 5^2
  s3 : denote output.s3 = inputValue inputs 7^3
  charge_p : denote output.charge_p = (4*inputValue inputs 7^4 +
    m.val*inputValue inputs 0^2*inputValue inputs 5^2)*(20/m.val)
  charge_t : denote output.charge_t = 2*(20/m.val)*27720^2*inputValue inputs 0^2*inputValue inputs 7^6
  charge_k : denote output.charge_k =
    40*inputValue inputs 0^3*inputValue inputs 2*inputValue inputs 5^2*inputValue inputs 7^13*
      (inputValue inputs 1*inputValue inputs 3*inputValue inputs 7 +
        inputValue inputs 4*m.val*inputValue inputs 5^2)*27720^4

macro "factor_capacity " specification:term " as " output:ident " with " equation:ident : tactic => do
  let bindOutput : Lean.TSyntax `Lean.binderIdent :=
    ⟨Lean.Syntax.node .none `Lean.binderIdent #[output.raw]⟩
  `(tactic|
    first
    | obtain ⟨returned,called,$equation⟩ := spec_imp_exists $specification
      rw [called,bind_tc_ok]
      cases returned
      case Err error =>
        simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
        trivial
      clear called
      rename_i $bindOutput
      simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok])

theorem factors_spec (inputs : Inputs) (m : U64) :
    factors inputs m ⦃ returned => Meaning (FactorsMeaning inputs m) returned ⦄ := by
  unfold factors
  split_ifs with first fourth fifth
  · trivial
  all_goals
    have allowed : m.val = 1 ∨ m.val = 4 ∨ m.val = 5 := by scalar_tac
    have positive : m.val ≠ 0 := by omega
    have small : m.val ≤ 5 := by omega
    have p_value : (P : U64).val = 27720 := by rw [P]; rfl
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [0#u8,1#u8,0#u8,1#u8,0#u8,0#u8,0#u8,1#u8]) 1#u64) as k0 with hk0
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [0#u8,0#u8,0#u8,0#u8,1#u8,2#u8,0#u8,0#u8]) m) as k1 with hk1
    factor_capacity (RegisterOps.add_spec k0 k1) as k with hk
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,4#u8]) 4#u64) as s4four with hs4four
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [2#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8]) m) as a with ha
    factor_capacity (RegisterOps.add_spec s4four a) as sum with hsum
    obtain ⟨quotient,divided,hquotient⟩ := spec_imp_exists
      (U64.div_spec (x := 20#u64) (y := m) positive)
    have quotient_small : quotient.val ≤ 20 := by
      rw [hquotient]
      exact Nat.div_le_self 20 m.val
    rw [divided,bind_tc_ok]
    factor_capacity (RegisterOps.mul_word_spec sum quotient) as chargep with hchargep
    obtain ⟨twice,multiplied,htwice⟩ := spec_imp_exists
      (U64.mul_spec (x := 2#u64) (y := quotient) (by scalar_tac))
    rw [multiplied,bind_tc_ok]
    obtain ⟨onceP,multiplied,honceP⟩ := spec_imp_exists
      (U64.mul_spec (x := twice) (y := P) (by scalar_tac))
    rw [multiplied,bind_tc_ok]
    obtain ⟨twiceP,multiplied,htwiceP⟩ := spec_imp_exists
      (U64.mul_spec (x := onceP) (y := P) (by scalar_tac))
    rw [multiplied,bind_tc_ok]
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [2#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,6#u8]) twiceP) as charget with hcharget
    factor_capacity (factor_spec 128#usize inputs
      (Array.make 8#usize [3#u8,0#u8,1#u8,0#u8,0#u8,2#u8,0#u8,13#u8]) 40#u64) as chargebase with hchargebase
    factor_capacity (RegisterProduct.multiply_spec 128#usize chargebase k) as chargeproduct with hchargeproduct
    obtain ⟨pp,multiplied,hpp⟩ := spec_imp_exists
      (U64.mul_spec (x := P) (y := P) (by scalar_tac))
    rw [multiplied,bind_tc_ok]
    factor_capacity (RegisterOps.mul_word_spec chargeproduct pp) as chargeone with hchargeone
    factor_capacity (RegisterOps.mul_word_spec chargeone pp) as chargek with hchargek
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [4#u8,1#u8,0#u8,0#u8,0#u8,2#u8,0#u8,3#u8]) m) as p0 with hp0
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [2#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,7#u8]) P) as p1 with hp1
    obtain ⟨fourM,multiplied,hfourM⟩ := spec_imp_exists
      (U64.mul_spec (x := 4#u64) (y := m) (by scalar_tac))
    rw [multiplied,bind_tc_ok]
    obtain ⟨fourMP,multiplied,hfourMP⟩ := spec_imp_exists
      (U64.mul_spec (x := fourM) (y := P) (by scalar_tac))
    rw [multiplied,bind_tc_ok]
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [2#u8,0#u8,1#u8,0#u8,0#u8,2#u8,1#u8,4#u8]) fourMP) as p2 with hp2
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,1#u8,4#u8]) pp) as p3 with hp3
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [2#u8,0#u8,1#u8,0#u8,0#u8,2#u8,1#u8,0#u8]) m) as p4 with hp4
    obtain ⟨mP,multiplied,hmP⟩ := spec_imp_exists
      (U64.mul_spec (x := m) (y := P) (by scalar_tac))
    rw [multiplied,bind_tc_ok]
    obtain ⟨mPP,multiplied,hmPP⟩ := spec_imp_exists
      (U64.mul_spec (x := mP) (y := P) (by scalar_tac))
    rw [multiplied,bind_tc_ok]
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [3#u8,0#u8,0#u8,0#u8,0#u8,2#u8,1#u8,1#u8]) mPP) as p5 with hp5
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [2#u8,0#u8,0#u8,0#u8,0#u8,1#u8,1#u8,6#u8]) pp) as p6 with hp6
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [2#u8,1#u8,0#u8,0#u8,0#u8,2#u8,0#u8,3#u8]) m) as t0 with ht0
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [0#u8,0#u8,1#u8,0#u8,0#u8,2#u8,1#u8,4#u8]) mP) as t1 with ht1
    obtain ⟨mm,multiplied,hmm⟩ := spec_imp_exists
      (U64.mul_spec (x := m) (y := m) (by
        rcases allowed with h | h | h <;> rw [h] <;> scalar_tac))
    rw [multiplied,bind_tc_ok]
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [2#u8,0#u8,1#u8,0#u8,0#u8,4#u8,1#u8,0#u8]) mm) as t2 with ht2
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [1#u8,0#u8,0#u8,0#u8,0#u8,1#u8,1#u8,5#u8]) P) as t3 with ht3
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,4#u8]) 1#u64) as s4 with hs4
    factor_capacity (factor_spec 64#usize inputs
      (Array.make 8#usize [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,3#u8]) 1#u64) as s3 with hs3
    simp only [spec_ok,Meaning]
    dsimp only [Meaning,RegisterOps.Meaning,RegisterProduct.ProductMeaning] at *
    norm_num [monomial_make,P] at *
    refine ⟨allowed,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro index
      fin_cases index <;>
        simp_all [poloidalRegister,arrayAt,Array.make,poloidalValue] <;> ring
    · intro index
      fin_cases index <;>
        simp_all [transverseRegister,arrayAt,Array.make,transverseValue] <;> ring
    all_goals simp_all <;> ring

theorem factors_successful (inputs : Inputs) (m : U64) (output : Factors)
    (actual : factors inputs m = ok (.Ok output)) : FactorsMeaning inputs m output := by
  have specification := factors_spec inputs m
  simpa only [actual,spec_ok,Meaning] using specification

end
end Navier.FreeSurfaceResponseResidualSource.FactorAssembly
