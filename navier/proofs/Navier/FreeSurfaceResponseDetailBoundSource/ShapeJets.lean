import Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic
import Navier.FreeSurfaceResponseDetailBoundSource.LoopFacts
import Navier.FreeSurfaceResponseDetailBoundSource.ScaledShape
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts
import Mathlib.Data.Nat.Factorial.Basic

/-! Exact scaled derivatives from the emitted coefficient and accumulation
loops. Every component equation follows an actual successful source call. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseDetailBoundSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseDetailBoundSource.ShapeJets

open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponse
open SharedArithmetic ResultFacts
open free_surface.response.observation_bound
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩
local instance : NeZero (9#usize).val := ⟨by decide⟩

/-- The nine registers produced by the actual monomial preparation. -/
def MonomialsMeaning (monomials : Array (reference.Register 160#usize) 9#usize)
    (Z S : ℝ) : Prop :=
  ∀ p : Fin 9, (natDenote (entry monomials p) : ℝ) = Z ^ p.val * S ^ (8 - p.val)

private def term (i : Fin 8) (d : ℕ) (Z S : ℝ) (p : ℕ) : ℝ :=
  5040 * ((poloidal i).polynomial.coeff p : ℝ) * (p.descFactorial d : ℝ) *
    Z ^ (p - d) * S ^ (8 - (p - d))

private def jetPrefix (i : Fin 8) (d : ℕ) (Z S : ℝ) (count : ℕ) : ℝ :=
  ∑ p ∈ Finset.range count, if d ≤ p then term i d Z S p else 0

private theorem prefix_start (i : Fin 8) (d : ℕ) (Z S : ℝ) :
    jetPrefix i d Z S d = 0 := by
  unfold jetPrefix
  apply Finset.sum_eq_zero
  intro p inside
  have before : p < d := Finset.mem_range.mp inside
  simp only [if_neg (by omega : ¬ d ≤ p)]

private theorem prefix_step (i : Fin 8) (d p : ℕ) (Z S : ℝ) (ordered : d ≤ p) :
    jetPrefix i d Z S (p + 1) = jetPrefix i d Z S p + term i d Z S p := by
  simp only [jetPrefix, Finset.sum_range_succ, if_pos ordered]

private theorem prefix_end (i : Fin 8) (d : ℕ) (Z S : ℝ) :
    jetPrefix i d Z S 10 = ScaledShape.scaledJet i d Z S := by
  unfold jetPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

private theorem falling_bound (power count : ℕ) (power_bound : power ≤ 9)
    (count_bound : count ≤ 3) : power.descFactorial count ≤ 729 := by
  calc
    power.descFactorial count ≤ power ^ count := Nat.descFactorial_le_pow _ _
    _ ≤ 9 ^ count := Nat.pow_le_pow_left power_bound count
    _ ≤ 9 ^ 3 := Nat.pow_le_pow_right (by decide) count_bound
    _ = 729 := by norm_num

/-- Exact falling-factorial multiplication in the actual emitted inner loop. -/
theorem factor_loop_spec (derivative power : Usize) (initial : U64)
    (_derivative_bound : derivative.val ≤ 3) (power_bound : power.val ≤ 9)
    (_ordered : derivative.val ≤ power.val) (initial_bound : initial.val ≤ 5040) :
    kernel.shape_jet_loop0_loop0 derivative power initial 0#usize ⦃ output =>
      output.val = initial.val * power.val.descFactorial derivative.val ⦄ := by
  unfold kernel.shape_jet_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, count) => derivative.val - count.val)
    (inv := fun (factor, count) => count.val ≤ derivative.val ∧
      factor.val = initial.val * power.val.descFactorial count.val)
    (post := fun output => output.val = initial.val * power.val.descFactorial derivative.val)
    (body := fun (factor, count) => kernel.shape_jet_loop0_loop0.body derivative power factor count)
    (x := (initial, 0#usize))
  · rintro ⟨factor, count⟩ ⟨within, exact_factor⟩
    dsimp only
    unfold kernel.shape_jet_loop0_loop0.body
    by_cases active : count.val < derivative.val
    · have active' : count < derivative := by scalar_tac
      have factor_bound : factor.val ≤ 3674160 := by
        rw [exact_factor]
        exact Nat.mul_le_mul initial_bound (falling_bound _ _ power_bound (by omega))
      obtain ⟨difference, difference_call, difference_value⟩ := spec_imp_exists
        (Usize.sub_spec (x := power) (y := count) (by scalar_tac))
      have exact_difference : difference.val = power.val - count.val := by scalar_tac
      let multiplier := UScalar.cast .U64 difference
      have multiplier_value : multiplier.val = difference.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .U64 difference (by scalar_tac)
      have multiplier_bound : multiplier.val ≤ 9 := by scalar_tac
      obtain ⟨next_factor, multiply_call, multiply_value⟩ := spec_imp_exists
        (U64.mul_spec (x := factor) (y := multiplier) (by scalar_tac))
      obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
        (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
      have exact_next : next.val = count.val + 1 := by scalar_tac
      rw [if_pos active', difference_call, bind_tc_ok]
      simp only [lift, bind_tc_ok]
      change (do let product ← factor * multiplier
                 let after ← count + 1#usize
                 ok (ControlFlow.cont (product, after))) ⦃ _ ⦄
      rw [multiply_call, bind_tc_ok, next_call, bind_tc_ok]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [multiply_value, multiplier_value, exact_difference, exact_factor, exact_next,
        Nat.descFactorial_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm (power.val.descFactorial count.val)]
    · have inactive : ¬ count < derivative := by scalar_tac
      have complete : count.val = derivative.val := by omega
      rw [if_neg inactive, spec_ok]
      simpa only [complete] using exact_factor
  · exact ⟨by scalar_tac, by simp⟩

theorem factor_loop_successful (derivative power : Usize) (initial output : U64)
    (derivative_bound : derivative.val ≤ 3) (power_bound : power.val ≤ 9)
    (ordered : derivative.val ≤ power.val) (initial_bound : initial.val ≤ 5040)
    (actual : kernel.shape_jet_loop0_loop0 derivative power initial 0#usize = ok output) :
    output.val = initial.val * power.val.descFactorial derivative.val := by
  have specification := factor_loop_spec derivative power initial derivative_bound power_bound ordered initial_bound
  simpa only [actual, spec_ok] using specification

/-- Charon emits two scopes for the same derivative loop. Their bodies agree. -/
theorem factor_loop_call (derivative power : Usize) (factor : U64) (count : Usize) :
    kernel.shape_jet_loop1_loop0 derivative power factor count =
      kernel.shape_jet_loop0_loop0 derivative power factor count := by
  unfold kernel.shape_jet_loop1_loop0 kernel.shape_jet_loop0_loop0
  rfl

theorem shape_body_call (index derivative : Usize)
    (monomials : Array (reference.Register 160#usize) 9#usize)
    (jet : Integer 160#usize) (power : Usize) :
    kernel.shape_jet_loop1.body index derivative monomials jet power =
      kernel.shape_jet_loop0.body index derivative monomials jet power := by
  simp only [kernel.shape_jet_loop1.body, kernel.shape_jet_loop0.body, factor_loop_call]

theorem shape_loop_call (index derivative : Usize)
    (monomials : Array (reference.Register 160#usize) 9#usize)
    (jet : Integer 160#usize) (power : Usize) :
    kernel.shape_jet_loop1 index derivative monomials jet power =
      kernel.shape_jet_loop0 index derivative monomials jet power := by
  unfold kernel.shape_jet_loop1 kernel.shape_jet_loop0
  have same : (fun (state : Integer 160#usize × Usize) =>
      kernel.shape_jet_loop1.body index derivative monomials state.1 state.2) =
      (fun state => kernel.shape_jet_loop0.body index derivative monomials state.1 state.2) :=
    funext fun state => shape_body_call index derivative monomials state.1 state.2
  rw [same]

private def coefficientMagnitude (coefficient : I64) : Result (Bool × U64) :=
  if coefficient < 0#i64 then do
    let opposite ← -. coefficient
    ok (true, IScalar.hcast .U64 opposite)
  else ok (false, IScalar.hcast .U64 coefficient)

private theorem scalar_negate_successful (input output : I64)
    (actual : (-. input) = ok output) : output.val = -input.val := by
  have specification := IScalar.tryMk_eq .I64 (-input.val)
  change IScalar.tryMk .I64 (-input.val) = ok output at actual
  rw [actual] at specification
  exact specification.1

private theorem coefficientMagnitude_successful (coefficient : I64) (negative : Bool)
    (magnitude : U64) (actual : coefficientMagnitude coefficient = ok (negative, magnitude)) :
    (if negative then -(magnitude.val : ℤ) else (magnitude.val : ℤ)) = coefficient.val := by
  unfold coefficientMagnitude at actual
  by_cases sign : coefficient < 0#i64
  · rw [if_pos sign] at actual
    obtain ⟨opposite, opposite_call, actual⟩ := bind_success (-. coefficient) _ _ actual
    cases actual
    have opposite_value := scalar_negate_successful coefficient opposite opposite_call
    have converted : ((IScalar.hcast .U64 opposite).val : ℤ) = opposite.val :=
      IScalar.hcast_inBounds_spec .U64 opposite (by scalar_tac)
    change -((IScalar.hcast .U64 opposite).val : ℤ) = coefficient.val
    rw [converted, opposite_value]
    omega
  · rw [if_neg sign] at actual
    cases actual
    change ((IScalar.hcast .U64 coefficient).val : ℤ) = coefficient.val
    exact IScalar.hcast_inBounds_spec .U64 coefficient (by scalar_tac)

private theorem signed_product (negative : Bool) (a b n : ℕ) (coefficient : ℤ)
    (sign : (if negative then -(n : ℤ) else (n : ℤ)) = coefficient) :
    (if negative then -((a * b * n : ℕ) : ℤ) else ((a * b * n : ℕ) : ℤ)) =
      (a : ℤ) * (b : ℤ) * coefficient := by
  cases negative with
  | false =>
    change (n : ℤ) = coefficient at sign
    change ((a * b * n : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) * coefficient
    simpa only [Nat.cast_mul] using congrArg (fun value : ℤ => (a : ℤ) * (b : ℤ) * value) sign
  | true =>
    change -(n : ℤ) = coefficient at sign
    change -((a * b * n : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) * coefficient
    calc
      -((a * b * n : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) * -(n : ℤ) := by
        simp only [Nat.cast_mul]
        ring
      _ = (a : ℤ) * (b : ℤ) * coefficient :=
        congrArg (fun value : ℤ => (a : ℤ) * (b : ℤ) * value) sign

private abbrev JetState := Integer 160#usize × Usize
private abbrev JetResult := core.result.Result (Integer 160#usize) Capacity
private abbrev JetFlow := ControlFlow JetState JetResult

local macro "extract_checked_flow " first:term " as " value:ident ", " called:ident
    " at " actual:ident " refusing " refuses:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input, rfl⟩
       | Err error =>
         exfalso
         apply ($refuses error)
         simpa! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] using Eq.symm $actual
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

private theorem active_step_successful (index derivative power : Usize) (i : Fin 8)
    (same_index : i.val = index.val)
    (monomials : Array (reference.Register 160#usize) 9#usize) (Z S : ℝ)
    (monomials_exact : MonomialsMeaning monomials Z S)
    (jet : Integer 160#usize) (_derivative_lower : 1 ≤ derivative.val)
    (derivative_upper : derivative.val ≤ 3) (ordered : derivative.val ≤ power.val)
    (power_upper : power.val ≤ 9) (flow : JetFlow)
    (not_refused : ∀ error, flow ≠ .done (.Err error))
    (actual : kernel.shape_jet_loop0.body index derivative monomials jet power = ok flow) :
    ∃ output next, flow = .cont (output, next) ∧ next.val = power.val + 1 ∧
      (intDenote output : ℝ) = (intDenote jet : ℝ) + term i derivative.val Z S power.val := by
  unfold kernel.shape_jet_loop0.body at actual
  have active : power ≤ 9#usize := by scalar_tac
  rw [if_pos active] at actual
  obtain ⟨coefficient_option, lookup_call, actual⟩ :=
    bind_success (free_surface.response.basis.poloidal_coefficient index power) _ _ actual
  extract_checked_flow
    (NavierFreeSurfaceResponseDetailBoundSource.core.option.Option.ok_or coefficient_option ())
    as coefficient, coefficient_call at actual refusing not_refused
  have some_coefficient := ok_or_success coefficient_option () coefficient coefficient_call
  rw [some_coefficient] at lookup_call
  have old_lookup := lookup_call
  rw [SharedArithmetic.coefficient_call] at old_lookup
  obtain ⟨j, j_index, _, _, _, coefficient_meaning⟩ :=
    ScaledShape.coefficient_integral_successful index power coefficient old_lookup
  have same : j = i := Fin.ext (j_index.trans same_index.symm)
  subst j
  let denominator := core.convert.num.FromU64U16.from coefficient.denominator
  have denominator_value : denominator.val = coefficient.denominator.val :=
    core.convert.num.FromU64U16.from_val_eq coefficient.denominator
  simp only [lift, bind_tc_ok] at actual
  by_cases zero : denominator = 0#u64
  · rw [if_pos zero] at actual
    exact False.elim (not_refused () (by simpa only [Result.ok.injEq] using actual.symm))
  · rw [if_neg zero] at actual
    obtain ⟨remainder, _, actual⟩ :=
      bind_success (kernel.BASIS_DENOMINATOR % denominator) _ _ actual
    by_cases bad_remainder : remainder != 0#u64
    · rw [if_pos bad_remainder] at actual
      exact False.elim (not_refused () (by simpa only [Result.ok.injEq] using actual.symm))
    · rw [if_neg bad_remainder] at actual
      obtain ⟨factor, factor_call, factor_value⟩ := spec_imp_exists
        (U64.div_spec kernel.BASIS_DENOMINATOR (y := denominator) (by scalar_tac))
      have basis_value : kernel.BASIS_DENOMINATOR.val = 5040 := by
        unfold kernel.BASIS_DENOMINATOR
        rfl
      have exact_factor : factor.val = 5040 / coefficient.denominator.val := by
        simpa only [basis_value, denominator_value] using factor_value
      have factor_bound : factor.val ≤ 5040 := by
        rw [exact_factor]
        exact Nat.div_le_self _ _
      rw [factor_call, bind_tc_ok] at actual
      obtain ⟨factor1, factor1_call, factor1_value⟩ := spec_imp_exists
        (factor_loop_spec derivative power factor derivative_upper power_upper ordered factor_bound)
      rw [factor1_call, bind_tc_ok] at actual
      obtain ⟨sign_pair, sign_call, actual⟩ :=
        bind_success (coefficientMagnitude coefficient.numerator) _ _ actual
      rcases sign_pair with ⟨negative, numerator⟩
      dsimp! only at actual
      have sign := coefficientMagnitude_successful coefficient.numerator negative numerator sign_call
      obtain ⟨difference, difference_call, difference_value⟩ := spec_imp_exists
        (Usize.sub_spec (x := power) (y := derivative) (by scalar_tac))
      have exact_difference : difference.val = power.val - derivative.val := by scalar_tac
      have monomial_inside : difference.val < (9#usize : Usize).val := by scalar_tac
      let monomial := entry monomials ⟨difference.val, monomial_inside⟩
      erw [difference_call, bind_tc_ok,
        entry_call monomials difference monomial_inside, bind_tc_ok] at actual
      extract_checked_flow (mul_word monomial factor1)
        as first, first_call at actual refusing not_refused
      extract_checked_flow (mul_word first numerator)
        as magnitude, magnitude_call at actual refusing not_refused
      obtain ⟨summand, summand_call, actual⟩ :=
        bind_success (Integer.signed magnitude negative) _ _ actual
      extract_checked_flow (Integer.add jet summand)
        as output, output_call at actual refusing not_refused
      obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
        (Usize.add_spec (x := power) (y := 1#usize) (by scalar_tac))
      have exact_next : next.val = power.val + 1 := by scalar_tac
      rw [next_call, bind_tc_ok] at actual
      have first_value := mul_word_successful monomial first factor1 first_call
      have magnitude_value := mul_word_successful first magnitude numerator magnitude_call
      have summand_sign := (signed_successful magnitude negative summand summand_call).1
      have summand_integer : intDenote summand =
          (natDenote monomial : ℤ) * (factor1.val : ℤ) * coefficient.numerator.val := by
        rw [summand_sign, magnitude_value, first_value]
        exact signed_product negative (natDenote monomial) factor1.val numerator.val coefficient.numerator.val sign
      have monomial_real := monomials_exact ⟨difference.val, by scalar_tac⟩
      change (natDenote monomial : ℝ) = Z ^ difference.val * S ^ (8 - difference.val) at monomial_real
      have summand_real : (intDenote summand : ℝ) = term i derivative.val Z S power.val := by
        rw [summand_integer]
        push_cast
        rw [factor1_value, Nat.cast_mul, exact_factor, monomial_real, exact_difference]
        calc
          (Z ^ (power.val - derivative.val) * S ^ (8 - (power.val - derivative.val))) *
              (((5040 / coefficient.denominator.val : ℕ) : ℝ) *
                (power.val.descFactorial derivative.val : ℝ)) * (coefficient.numerator.val : ℝ) =
              (((5040 / coefficient.denominator.val : ℕ) : ℝ) * (coefficient.numerator.val : ℝ)) *
                (power.val.descFactorial derivative.val : ℝ) *
                Z ^ (power.val - derivative.val) * S ^ (8 - (power.val - derivative.val)) := by ring
          _ = term i derivative.val Z S power.val := by
            rw [coefficient_meaning]
            rfl
      refine ⟨output, next, (Result.ok.inj actual).symm, exact_next, ?_⟩
      have output_value := signed_add_successful jet summand output output_call
      rw [output_value]
      push_cast
      rw [summand_real]

private theorem shape_loop_meaning (index derivative : Usize) (i : Fin 8)
    (same_index : i.val = index.val)
    (monomials : Array (reference.Register 160#usize) 9#usize) (Z S : ℝ)
    (monomials_exact : MonomialsMeaning monomials Z S)
    (derivative_lower : 1 ≤ derivative.val) (derivative_upper : derivative.val ≤ 3)
    (initial : Integer 160#usize) (start : Usize)
    (start_order : derivative.val ≤ start.val) (start_bound : start.val ≤ 10)
    (start_value : (intDenote initial : ℝ) = jetPrefix i derivative.val Z S start.val)
    (returned : JetResult)
    (actual : kernel.shape_jet_loop0 index derivative monomials initial start = ok returned) :
    SignedArithmetic.Meaning
      (fun output => (intDenote output : ℝ) = jetPrefix i derivative.val Z S 10) returned := by
  unfold kernel.shape_jet_loop0 at actual
  refine LoopFacts.successful
    (fun (jet, power) => kernel.shape_jet_loop0.body index derivative monomials jet power)
    (fun (jet, power) => derivative.val ≤ power.val ∧ power.val ≤ 10 ∧
      (intDenote jet : ℝ) = jetPrefix i derivative.val Z S power.val)
    (fun (_, power) => 10 - power.val)
    (fun result => SignedArithmetic.Meaning
      (fun output => (intDenote output : ℝ) = jetPrefix i derivative.val Z S 10) result)
    ?_ ?_ (initial, start) ⟨start_order, start_bound, start_value⟩ returned actual
  · rintro ⟨jet, power⟩ ⟨output, next⟩ ⟨ordered, bounded, equation⟩ called
    have active : power.val ≤ 9 := by
      by_contra inactive
      have inactive' : ¬ power ≤ 9#usize := by scalar_tac
      simp only [kernel.shape_jet_loop0.body, if_neg inactive'] at called
      cases called
    obtain ⟨out, after, same, advance, update⟩ :=
      active_step_successful index derivative power i same_index monomials Z S monomials_exact
        jet derivative_lower derivative_upper ordered active (.cont (output, next))
        (by intro error impossible; cases impossible) called
    cases same
    dsimp only
    refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
    rw [update, advance, prefix_step i derivative.val power.val Z S ordered, equation]
  · rintro ⟨jet, power⟩ result ⟨ordered, bounded, equation⟩ called
    cases result with
    | Err error => trivial
    | Ok output =>
      by_cases active : power.val ≤ 9
      · obtain ⟨out, after, impossible, _, _⟩ :=
          active_step_successful index derivative power i same_index monomials Z S monomials_exact
            jet derivative_lower derivative_upper ordered active (.done (.Ok output))
            (by intro error impossible; cases impossible) called
        cases impossible
      · have inactive : ¬ power ≤ 9#usize := by scalar_tac
        simp only [kernel.shape_jet_loop0.body, if_neg inactive] at called
        cases called
        have complete : power.val = 10 := by omega
        change (intDenote jet : ℝ) = jetPrefix i derivative.val Z S 10
        simpa only [complete] using equation

private theorem shape_loop_base_successful (index derivative : Usize)
    (monomials : Array (reference.Register 160#usize) 9#usize) (Z S : ℝ)
    (output : Integer 160#usize) (index_bound : index.val < 8)
    (derivative_lower : 1 ≤ derivative.val) (derivative_upper : derivative.val ≤ 3)
    (monomials_exact : MonomialsMeaning monomials Z S)
    (actual : kernel.shape_jet_loop0 index derivative monomials (Integer.ZERO 160#usize) derivative =
      ok (.Ok output)) :
    (intDenote output : ℝ) = ScaledShape.scaledJet ⟨index.val, index_bound⟩ derivative.val Z S := by
  have initial : (intDenote (Integer.ZERO 160#usize) : ℝ) =
      jetPrefix ⟨index.val, index_bound⟩ derivative.val Z S derivative.val := by
    rw [zero_value, prefix_start]
    norm_num
  have result := shape_loop_meaning index derivative ⟨index.val, index_bound⟩ rfl
    monomials Z S monomials_exact derivative_lower derivative_upper (Integer.ZERO 160#usize) derivative
    (Nat.le_refl _) (by omega) initial (.Ok output) actual
  change (intDenote output : ℝ) = jetPrefix ⟨index.val, index_bound⟩ derivative.val Z S 10 at result
  rw [prefix_end] at result
  exact result

/-- A successful emitted derivative call is the exact homogeneous polynomial
jet, for either derivative supported by the source. -/
theorem shape_jet_successful (index derivative : Usize)
    (monomials : Array (reference.Register 160#usize) 9#usize) (Z S : ℝ)
    (output : Integer 160#usize) (index_bound : index.val < 8)
    (derivative_valid : derivative.val = 1 ∨ derivative.val = 3)
    (monomials_exact : MonomialsMeaning monomials Z S)
    (actual : kernel.shape_jet index derivative monomials = ok (.Ok output)) :
    (intDenote output : ℝ) = ScaledShape.scaledJet ⟨index.val, index_bound⟩ derivative.val Z S := by
  by_cases one : derivative = 1#usize
  · have flag : (derivative != 1#usize) = false := by simp [one]
    simp only [kernel.shape_jet, flag, Bool.false_eq_true, ↓reduceIte, shape_loop_call] at actual
    exact shape_loop_base_successful index derivative monomials Z S output index_bound
      (by rw [one]; decide) (by rw [one]; decide) monomials_exact actual
  · have three : derivative = 3#usize := by
      apply UScalar.eq_imp
      rcases derivative_valid with first | third
      · exact False.elim (one (UScalar.eq_imp _ _ first))
      · exact third
    have first_flag : (derivative != 1#usize) = true := by simp [one]
    have third_flag : (derivative != 3#usize) = false := by simp [three]
    simp only [kernel.shape_jet, first_flag, third_flag, Bool.false_eq_true, ↓reduceIte] at actual
    exact shape_loop_base_successful index derivative monomials Z S output index_bound
      (by rw [three]; decide) (by rw [three]; decide) monomials_exact actual

local macro "extract_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

/-- Both array entries come from the source's actual derivative calls. -/
theorem shape_jets_successful (index : Usize)
    (monomials : Array (reference.Register 160#usize) 9#usize) (Z S : ℝ)
    (output : Array (Integer 160#usize) 2#usize) (index_bound : index.val < 8)
    (monomials_exact : MonomialsMeaning monomials Z S)
    (actual : kernel.shape_jets index monomials = ok (.Ok output)) :
    (intDenote (entry output 0) : ℝ) = ScaledShape.scaledJet ⟨index.val, index_bound⟩ 1 Z S ∧
      (intDenote (entry output 1) : ℝ) = ScaledShape.scaledJet ⟨index.val, index_bound⟩ 3 Z S := by
  unfold kernel.shape_jets at actual
  extract_checked (kernel.shape_jet index 1#usize monomials) as first, first_call at actual
  extract_checked (kernel.shape_jet index 3#usize monomials) as third, third_call at actual
  cases actual
  have first_exact := shape_jet_successful index 1#usize monomials Z S first index_bound
    (by decide) monomials_exact first_call
  have third_exact := shape_jet_successful index 3#usize monomials Z S third index_bound
    (by decide) monomials_exact third_call
  constructor
  · simpa only [entry, Array.make,
      show (0 : Fin (2#usize).val).val = 0 from rfl,
      show (1#usize : Usize).val = 1 from rfl, List.getElem_cons_zero] using first_exact
  · simpa only [entry, Array.make,
      show (1 : Fin (2#usize).val).val = 1 from rfl,
      show (3#usize : Usize).val = 3 from rfl,
      List.getElem_cons_succ, List.getElem_cons_zero] using third_exact

end
end Navier.FreeSurfaceResponseDetailBoundSource.ShapeJets
