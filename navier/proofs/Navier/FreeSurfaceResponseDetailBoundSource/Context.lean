import Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic
import Navier.FreeSurfaceResponseDetailBoundSource.ResultFacts
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts
import Navier.FreeSurfaceResponseSource.Admission

/-! Consequences of the actual emitted context validator. These predicates
record validation only; discarded-word authenticity requires Capture.packet. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.FreeSurfaceResponseDetailBoundSource.Context

open NavierFreeSurfaceResponseDetailBoundSource
open free_surface.response.observation_bound
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSource.Admission
open Navier.FreeSurfaceResponse (PositiveWord wordValue)
open Navier.Semantics.BinaryEncoding
open ResultFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem array_eq_spec {T : Type} {N : Usize} (equality : core.cmp.PartialEq T T)
    (sound : ∀ x y, equality.ne x y ⦃ b => b ↔ x ≠ y ⦄)
    (left right : Array T N) :
    core.array.equality.PartialEqArray.eq equality left right ⦃ b => b ↔ left = right ⦄ := by
  have slices : left.to_slice = right.to_slice ↔ left = right := by
    constructor
    · intro same
      apply Subtype.ext
      exact congrArg (fun values : Slice T => values.val) same
    · rintro rfl
      rfl
  have specification := core.slice.cmp.PartialEqSlice.eq_homo_spec equality
    left.to_slice right.to_slice sound
  simpa only [core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq, Array.length_to_slice, Array.val_to_slice,
    Array.length, left.property, right.property, slices] using specification

theorem array_ne_spec {T : Type} {N : Usize} (equality : core.cmp.PartialEq T T)
    (sound : ∀ x y, equality.ne x y ⦃ b => b ↔ x ≠ y ⦄)
    (left right : Array T N) :
    core.array.equality.PartialEqArray.ne equality left right ⦃ b => b ↔ left ≠ right ⦄ := by
  unfold core.array.equality.PartialEqArray.ne
  apply spec_bind (array_eq_spec equality sound left right)
  intro b meaning
  cases b <;> simp_all [spec_ok]

theorem scalar_u64_ne (x y : U64) : core.cmp.PartialEqU64.ne x y ⦃ b => b ↔ x ≠ y ⦄ := by
  change ok (decide (x ≠ y)) ⦃ b => b ↔ x ≠ y ⦄
  simp only [spec_ok, decide_eq_true_eq]

theorem scalar_i32_ne (x y : I32) : core.cmp.PartialEqI32.ne x y ⦃ b => b ↔ x ≠ y ⦄ := by
  change ok (decide (x ≠ y)) ⦃ b => b ↔ x ≠ y ⦄
  simp only [spec_ok, decide_eq_true_eq]

theorem scalar_i16_ne (x y : I16) : core.cmp.PartialEqI16.ne x y ⦃ b => b ↔ x ≠ y ⦄ := by
  change ok (decide (x ≠ y)) ⦃ b => b ↔ x ≠ y ⦄
  simp only [spec_ok, decide_eq_true_eq]

theorem scalar_u8_ne (x y : U8) : core.cmp.PartialEqU8.ne x y ⦃ b => b ↔ x ≠ y ⦄ := by
  change ok (decide (x ≠ y)) ⦃ b => b ↔ x ≠ y ⦄
  simp only [spec_ok, decide_eq_true_eq]

theorem scalar_usize_ne (x y : Usize) : core.cmp.PartialEqUsize.ne x y ⦃ b => b ↔ x ≠ y ⦄ := by
  change ok (decide (x ≠ y)) ⦃ b => b ↔ x ≠ y ⦄
  simp only [spec_ok, decide_eq_true_eq]

theorem array_ne_false {T : Type} {N : Usize} (equality : core.cmp.PartialEq T T)
    (sound : ∀ x y, equality.ne x y ⦃ b => b ↔ x ≠ y ⦄)
    (left right : Array T N)
    (actual : core.array.equality.PartialEqArray.ne equality left right = ok false) : left = right := by
  have specification := array_ne_spec equality sound left right
  simp only [actual, spec_ok, Bool.false_eq_true, false_iff, not_not] at specification
  exact specification

theorem array_eq_true {T : Type} {N : Usize} (equality : core.cmp.PartialEq T T)
    (sound : ∀ x y, equality.ne x y ⦃ b => b ↔ x ≠ y ⦄)
    (left right : Array T N)
    (actual : core.array.equality.PartialEqArray.eq equality left right = ok true) : left = right := by
  have specification := array_eq_spec equality sound left right
  simpa only [actual, spec_ok, Bool.true_eq, true_iff] using specification

theorem accept_success (first next : Result Bool)
    (actual : (do let b ← first; if b then next else ok false) = ok true) :
    first = ok true ∧ next = ok true := by
  cases first with
  | ok b => cases b <;> simp_all
  | fail e => simp_all
  | div => simp_all

theorem reject_success (first next : Result Bool)
    (actual : (do let b ← first; if b then ok false else next) = ok true) :
    first = ok false ∧ next = ok true := by
  cases first with
  | ok b => cases b <;> simp_all
  | fail e => simp_all
  | div => simp_all

theorem guard_success (condition : Prop) [Decidable condition] (next : Result Bool)
    (actual : (if condition then ok false else next) = ok true) :
    ¬condition ∧ next = ok true := by
  by_cases rejected : condition <;> simp_all

theorem require_success (condition : Prop) [Decidable condition] (next : Result Bool)
    (actual : (if condition then next else ok false) = ok true) :
    condition ∧ next = ok true := by
  by_cases accepted : condition <;> simp_all

theorem temporal_eq_successful (left right : free_surface.response.words.TemporalDescriptor)
    (actual : free_surface.response.words.TemporalDescriptor.Insts.CoreCmpPartialEqTemporalDescriptor.eq
      left right = ok true) : left = right := by
  unfold free_surface.response.words.TemporalDescriptor.Insts.CoreCmpPartialEqTemporalDescriptor.eq at actual
  obtain ⟨scale, actual⟩ := require_success _ _ actual
  obtain ⟨denominator, actual⟩ := require_success _ _ actual
  obtain ⟨stages, actual⟩ := require_success _ _ actual
  obtain ⟨matrixCall, actual⟩ := accept_success _ _ actual
  obtain ⟨sourceCall, weightsCall⟩ := accept_success _ _ actual
  have matrix := array_eq_true
    (Array.Insts.CoreCmpPartialEqArray 2#usize core.cmp.PartialEqI16)
    (fun x y => by
      change core.array.equality.PartialEqArray.ne core.cmp.PartialEqI16 x y ⦃ b => b ↔ x ≠ y ⦄
      exact array_ne_spec _ scalar_i16_ne x y)
    left.matrix right.matrix matrixCall
  have source := array_eq_true _ scalar_i16_ne _ _ sourceCall
  have weights := array_eq_true _ scalar_u8_ne _ _ weightsCall
  cases left
  cases right
  simp_all

def TemporalMeaning (descriptor : free_surface.response.words.TemporalDescriptor) : Prop :=
  descriptor = Navier.FreeSurfaceResponseSource.Capture.descriptor .BackwardEuler ∨
  descriptor = Navier.FreeSurfaceResponseSource.Capture.descriptor .RadauIIA

theorem valid_temporal_successful (descriptor : free_surface.response.words.TemporalDescriptor)
    (actual : kernel.valid_temporal descriptor = ok true) : TemporalMeaning descriptor := by
  simp only [kernel.valid_temporal, SharedArithmetic.descriptor_call,
    Navier.FreeSurfaceResponseSource.Capture.descriptor_call, bind_tc_ok] at actual
  obtain ⟨b, called, tail⟩ := bind_success _ _ _ actual
  cases b with
  | true => exact Or.inl (temporal_eq_successful _ _ called)
  | false =>
    simp only [Bool.false_eq_true, reduceIte] at tail
    exact Or.inr (temporal_eq_successful _ _ tail)

def OrderMeaning (order : Array Usize 2#usize) : Prop :=
  2 ≤ (entry order ⟨0, by decide⟩).val ∧
  (entry order ⟨0, by decide⟩).val ≤ 8 ∧
  1 ≤ (entry order ⟨1, by decide⟩).val ∧
  (entry order ⟨1, by decide⟩).val ≤ 8

theorem valid_order_successful (order : Array Usize 2#usize)
    (actual : kernel.valid_order order = ok true) : OrderMeaning order := by
  rw [kernel.valid_order, entry_call order 0#usize (by decide), bind_tc_ok] at actual
  split at actual
  · rename_i lower
    split at actual
    · rename_i upper
      rw [entry_call order 1#usize (by decide), bind_tc_ok] at actual
      split at actual
      · rename_i lower1
        have upper1 := Result.ok.inj actual
        simp only [Bool.decide_iff] at upper1
        unfold OrderMeaning
        unfold free_surface.response.MAX_VERTICAL at *
        scalar_tac
      · cases actual
    · cases actual
  · cases actual

theorem positive_parameters_spec (bits : Array U64 6#usize) :
    kernel.positive_parameters bits ⦃ b => b = true → AdmittedPrefix bits 6 ⦄ := by
  unfold kernel.positive_parameters kernel.positive_parameters_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => 6-i.val)
    (inv := fun i : Usize => i.val ≤ 6 ∧ AdmittedPrefix bits i.val)
    (post := fun b : Bool => b = true → AdmittedPrefix bits 6)
    (body := kernel.positive_parameters_loop.body bits)
    (x := 0#usize)
  · intro i invariant
    obtain ⟨bounded, prior⟩ := invariant
    by_cases inside : i.val < 6
    · have condition : i < 6#usize := by scalar_tac
      let word := Navier.FreeSurfaceResponseSource.Capture.arrayAt bits ⟨i.val, inside⟩
      have read : Array.index_usize bits i = ok word :=
        Navier.FreeSurfaceResponseSource.Capture.read_array bits i inside
      obtain ⟨sign, signCall, signValue, _⟩ := spec_imp_exists
        (U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
      have signDiv : sign.val = word.val / 2^63 := by
        simpa only [Nat.shiftRight_eq_div_pow, show (63#i32).toNat = 63 from rfl] using signValue
      by_cases signZero : sign = 0#u64
      · have signFlag : (sign != 0#u64) = false := by simp [signZero]
        by_cases wordZero : word = 0#u64
        · simp! only [kernel.positive_parameters_loop.body, if_pos condition, read, signCall,
            bind_tc_ok, signFlag, Bool.false_eq_true, reduceIte, if_pos wordZero, spec_ok]
          intro impossible
          cases impossible
        · obtain ⟨exponent, exponentCall, exponentValue, _⟩ := spec_imp_exists
            (U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
          have exponentDiv : exponent.val = word.val / 2^52 := by
            simpa only [Nat.shiftRight_eq_div_pow, show (52#i32).toNat = 52 from rfl] using exponentValue
          let masked := exponent &&& 2047#u64
          have maskedMod : masked.val = word.val / 2^52 % 2048 := by
            simp only [masked, UScalar.val_and, exponentDiv]
            exact Nat.and_two_pow_sub_one_eq_mod _ 11
          by_cases nonfinite : masked = 2047#u64
          all_goals dsimp only [masked] at nonfinite
          · simp! only [kernel.positive_parameters_loop.body, if_pos condition, read, signCall,
              bind_tc_ok, signFlag, Bool.false_eq_true, reduceIte, if_neg wordZero,
              exponentCall, lift, if_pos nonfinite, spec_ok]
            intro impossible
            cases impossible
          · have good : PositiveWord word.val := by
              refine ⟨?_, ?_, ?_⟩
              · have zeroDiv : word.val / 2^63 = 0 := by scalar_tac
                have bound := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2^63)).1
                  (show word.val / 2^63 < 1 by omega)
                simpa only [one_mul] using bound
              · scalar_tac
              · intro bad
                have same : masked = 2047#u64 := by scalar_tac
                exact nonfinite same
            obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val = i.val+1 := by scalar_tac
            simp! only [kernel.positive_parameters_loop.body, if_pos condition, read, signCall,
              bind_tc_ok, signFlag, Bool.false_eq_true, reduceIte, if_neg wordZero,
              exponentCall, lift, if_neg nonfinite, nextCall, spec_ok]
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro j visited bound
            by_cases earlier : j < i.val
            · exact prior j earlier bound
            · have same : j = i.val := by omega
              subst j
              exact good
      · have signFlag : (sign != 0#u64) = true := by simp [signZero]
        simp! only [kernel.positive_parameters_loop.body, if_pos condition, read, signCall,
          bind_tc_ok, signFlag, reduceIte, spec_ok]
        intro impossible
        cases impossible
    · have condition : ¬i < 6#usize := by scalar_tac
      have last : i.val = 6 := by omega
      simp! only [kernel.positive_parameters_loop.body, if_neg condition, spec_ok]
      exact fun _ => last ▸ prior
  · change (0 : ℕ) ≤ 6 ∧ AdmittedPrefix bits 0
    exact ⟨by decide, fun _ impossible _ => by omega⟩

theorem positive_parameters_successful (bits : Array U64 6#usize)
    (actual : kernel.positive_parameters bits = ok true) : AdmittedPrefix bits 6 := by
  have specification := positive_parameters_spec bits
  have meaning : true = true → AdmittedPrefix bits 6 := by
    simpa only [actual, spec_ok] using specification
  exact meaning rfl

def SurvivorAt (transfer : free_surface.response.detail.DetailTransferWords) (sector : Fin 2) : Prop :=
  (entry transfer.source_surviving sector).val ≤ (entry transfer.previous.order sector).val ∧
  (entry transfer.source_surviving sector).val ≤ (entry transfer.source_order sector).val ∧
  (entry transfer.target_surviving sector).val =
    min (entry transfer.source_surviving sector).val (entry transfer.target_order sector).val

def SurvivingPrefix (transfer : free_surface.response.detail.DetailTransferWords) (count : ℕ) : Prop :=
  ∀ j, j < count → (bound : j < 2) → SurvivorAt transfer ⟨j, bound⟩

theorem valid_survivors_spec (transfer : free_surface.response.detail.DetailTransferWords) :
    kernel.valid_survivors transfer ⦃ b => b = true → ∀ sector, SurvivorAt transfer sector ⦄ := by
  unfold kernel.valid_survivors kernel.valid_survivors_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => 2-i.val)
    (inv := fun i : Usize => i.val ≤ 2 ∧ SurvivingPrefix transfer i.val)
    (post := fun b : Bool => b = true → ∀ sector, SurvivorAt transfer sector)
    (body := kernel.valid_survivors_loop.body transfer)
    (x := 0#usize)
  · intro i invariant
    obtain ⟨bounded, prior⟩ := invariant
    by_cases inside : i.val < 2
    · have condition : i < 2#usize := by scalar_tac
      let sector : Fin 2 := ⟨i.val, inside⟩
      let source := entry transfer.source_surviving sector
      let previous := entry transfer.previous.order sector
      let original := entry transfer.source_order sector
      let target := entry transfer.target_order sector
      let kept := entry transfer.target_surviving sector
      have sourceCall := entry_call transfer.source_surviving i inside
      have previousCall := entry_call transfer.previous.order i inside
      have originalCall := entry_call transfer.source_order i inside
      have targetCall := entry_call transfer.target_order i inside
      have keptCall := entry_call transfer.target_surviving i inside
      unfold kernel.valid_survivors_loop.body
      rw [if_pos condition, sourceCall, bind_tc_ok, previousCall, bind_tc_ok]
      by_cases previousBad : source > previous
      · erw [if_pos previousBad]
        simp only [spec_ok]
        intro impossible
        cases impossible
      · erw [if_neg previousBad, originalCall, bind_tc_ok]
        by_cases originalBad : source > original
        · erw [if_pos originalBad]
          simp only [spec_ok]
          intro impossible
          cases impossible
        · erw [if_neg originalBad, keptCall, bind_tc_ok, targetCall, bind_tc_ok]
          obtain ⟨minimum, minCall, minValue⟩ := spec_imp_exists
            (core.cmp.Ord.min.trait_default_Usize.spec source target)
          have minVal : minimum.val = min source.val target.val := by
            rw [minValue]
            exact core.cmp.impls.OrdUsize.min_val source target
          erw [minCall, bind_tc_ok]
          by_cases keptBad : kept != minimum
          · erw [if_pos keptBad]
            simp only [spec_ok]
            intro impossible
            cases impossible
          · have good : SurvivorAt transfer sector := by
              unfold SurvivorAt
              change source.val ≤ previous.val ∧ source.val ≤ original.val ∧
                kept.val = min source.val target.val
              scalar_tac
            obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val = i.val+1 := by scalar_tac
            erw [if_neg keptBad, nextCall, bind_tc_ok]
            simp only [spec_ok]
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro j visited bound
            by_cases earlier : j < i.val
            · exact prior j earlier bound
            · have same : j = i.val := by omega
              subst j
              exact good
    · have condition : ¬i < 2#usize := by scalar_tac
      have last : i.val = 2 := by omega
      simp! only [kernel.valid_survivors_loop.body, if_neg condition, spec_ok]
      intro _ sector
      exact prior sector.val (by omega) sector.isLt
  · change (0 : ℕ) ≤ 2 ∧ SurvivingPrefix transfer 0
    exact ⟨by decide, fun _ impossible _ => by omega⟩

theorem valid_survivors_successful (transfer : free_surface.response.detail.DetailTransferWords)
    (actual : kernel.valid_survivors transfer = ok true) : ∀ sector, SurvivorAt transfer sector := by
  have specification := valid_survivors_spec transfer
  have meaning : true = true → ∀ sector, SurvivorAt transfer sector := by
    simpa only [actual, spec_ok] using specification
  exact meaning rfl

theorem depth_admission (bits : U64) (returned : DetailDepth)
    (actual : DetailDepth.from_bits bits = ok (.Ok returned)) :
    returned.bits = bits ∧ bits.val % 2^63 ≤ 4607182418800017408 ∧
      (bits.val / 2^63 = 0 ∨ bits.val % 2^63 = 0) := by
  let magnitude := bits &&& 9223372036854775807#u64
  have magnitudeValue : magnitude.val = bits.val % 2^63 := by
    simp only [magnitude, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have finish (made : (ok (.Ok ({ bits } : DetailDepth)) :
      Result (core.result.Result DetailDepth DetailPressureRefusal)) = ok (.Ok returned))
      (bound : magnitude.val ≤ 4607182418800017408)
      (sign : bits.val / 2^63 = 0 ∨ magnitude.val = 0) :
      returned.bits = bits ∧ bits.val % 2^63 ≤ 4607182418800017408 ∧
        (bits.val / 2^63 = 0 ∨ bits.val % 2^63 = 0) := by
    have same : ({ bits } : DetailDepth) = returned := core.result.Result.Ok.inj (Result.ok.inj made)
    rw [← same]
    exact ⟨rfl, magnitudeValue ▸ bound, by simpa only [magnitudeValue] using sign⟩
  unfold DetailDepth.from_bits at actual
  simp only [lift, bind_tc_ok] at actual
  by_cases far : magnitude > 4607182418800017408#u64
  · dsimp only [magnitude] at far
    simp only [if_pos far] at actual
    cases actual
  · have bound : magnitude.val ≤ 4607182418800017408 := by scalar_tac
    dsimp only [magnitude] at far
    rw [if_neg far] at actual
    obtain ⟨sign, signCall, signValue, _⟩ := spec_imp_exists
      (U64.ShiftRight_IScalar_spec bits 63#i32 (by decide) (by decide))
    have signDiv : sign.val = bits.val / 2^63 := by
      simpa only [Nat.shiftRight_eq_div_pow, show (63#i32).toNat = 63 from rfl] using signValue
    rw [signCall, bind_tc_ok] at actual
    by_cases signZero : sign = 0#u64
    · have flag : (sign != 0#u64) = false := by simp [signZero]
      simp only [flag, Bool.false_eq_true, reduceIte] at actual
      exact finish actual bound (Or.inl (by scalar_tac))
    · have flag : (sign != 0#u64) = true := by simp [signZero]
      simp only [flag, reduceIte] at actual
      by_cases magnitudeZero : magnitude = 0#u64
      · have flagZero : (magnitude != 0#u64) = false := by simp [magnitudeZero]
        dsimp only [magnitude] at flagZero
        simp only [flagZero, Bool.false_eq_true, reduceIte] at actual
        exact finish actual bound (Or.inr (by scalar_tac))
      · have flagNonzero : (magnitude != 0#u64) = true := by simp [magnitudeZero]
        dsimp only [magnitude] at flagNonzero
        simp only [flagNonzero, reduceIte] at actual
        cases actual

theorem depth_values (bits : U64)
    (magnitudeBound : bits.val % 2^63 ≤ 4607182418800017408)
    (signAllowed : bits.val / 2^63 = 0 ∨ bits.val % 2^63 = 0) :
    bits.val / 2^52 % 2048 ≠ 2047 ∧
      0 ≤ wordValue bits.val ∧ wordValue bits.val ≤ 1 := by
  have finite : bits.val / 2^52 % 2048 ≠ 2047 := by
    norm_num at magnitudeBound ⊢
    omega
  refine ⟨finite, ?_⟩
  have decodedOne : decode .binary64 4607182418800017408 = some (2^1074) := by
    set_option exponentiation.threshold 2048 in decide
  have finiteMagnitude : bits.val % 2^63 < Format.binary64.infinity := by
    norm_num [Format.infinity, Format.maxScale, Format.hidden, Format.fractionBits]
    omega
  obtain ⟨units, decoded⟩ : ∃ units, decode .binary64 (bits.val % 2^63) = some units := by
    simp only [decode, if_pos finiteMagnitude]
    exact ⟨_, rfl⟩
  have unitsBound : units ≤ 2^1074 := by
    by_cases same : bits.val % 2^63 = 4607182418800017408
    · rw [same, decodedOne] at decoded
      exact le_of_eq (Option.some.inj decoded).symm
    · exact Nat.le_of_lt (Navier.Semantics.BinaryEncoding.decode_strict_mono
        decoded decodedOne (by omega))
  rw [wordValue, decoded]
  rcases signAllowed with signZero | magnitudeZero
  · simp only [if_pos signZero]
    constructor
    · positivity
    · apply (div_le_one (by positivity : (0 : ℝ) < 2^1074)).2
      exact_mod_cast unitsBound
  · have unitsZero : units = 0 := by
      rw [magnitudeZero] at decoded
      have zero : Navier.Semantics.BinaryEncoding.decode .binary64 0 = some 0 := rfl
      rw [zero] at decoded
      exact (Option.some.inj decoded).symm
    simp only [unitsZero, Nat.cast_zero, zero_div, neg_zero, ite_self, le_refl, zero_le_one, and_self]

theorem depth_ext {left right : DetailDepth} (same : left.bits = right.bits) : left = right := by
  cases left
  cases right
  cases same
  rfl

structure ContextMeaning (words : DetailPressureWords) : Prop where
  mode_bound : words.mode.val < 3
  phase_bound : words.phase.val < 2
  parameters : words.successor.«parameters» = words.transfer.previous.«parameters»
  selected_wave_call : Array.index_usize free_surface.response.WAVES words.mode =
    ok words.transfer.previous.integer_wave
  successor_wave : words.successor.integer_wave = words.transfer.previous.integer_wave
  previous_phase : words.transfer.previous.phase = words.phase
  successor_phase : words.successor.phase = words.phase
  temporal_previous : TemporalMeaning words.transfer.previous.temporal
  temporal_successor : TemporalMeaning words.successor.temporal
  previous_order : OrderMeaning words.transfer.previous.order
  source_order : OrderMeaning words.transfer.source_order
  target_order : OrderMeaning words.transfer.target_order
  source_surviving_order : OrderMeaning words.transfer.source_surviving
  target_surviving_order : OrderMeaning words.transfer.target_surviving
  successor_order : words.successor.order = words.transfer.target_order
  successor_start : words.successor.start = words.transfer.endpoint_time
  successor_poloidal : words.successor.source_poloidal = words.transfer.retained_poloidal
  successor_transverse : words.successor.source_transverse = words.transfer.retained_transverse
  successor_height : words.successor.source_height = words.transfer.retained_height
  survivors : ∀ sector, SurvivorAt words.transfer sector
  positive_parameters : AdmittedPrefix words.transfer.previous.«parameters» 6
  depth_call : DetailDepth.from_bits words.depth.bits = ok (.Ok words.depth)
  depth_magnitude : words.depth.bits.val % 2^63 ≤ 4607182418800017408
  depth_sign : words.depth.bits.val / 2^63 = 0 ∨ words.depth.bits.val % 2^63 = 0
  depth_finite : words.depth.bits.val / 2^52 % 2048 ≠ 2047
  depth_nonnegative : 0 ≤ wordValue words.depth.bits.val
  depth_le_one : wordValue words.depth.bits.val ≤ 1

theorem successful (words : DetailPressureWords)
    (actual : kernel.valid_context words = ok true) : ContextMeaning words := by
  unfold kernel.valid_context at actual
  obtain ⟨mode, actual⟩ := guard_success _ _ actual
  obtain ⟨phase, actual⟩ := guard_success _ _ actual
  obtain ⟨parametersCall, actual⟩ := reject_success _ _ actual
  have parameters := array_ne_false _ scalar_u64_ne _ _ parametersCall
  obtain ⟨wave, waveCall, actual⟩ := bind_success _ _ _ actual
  obtain ⟨previousWaveCall, actual⟩ := reject_success _ _ actual
  have previousWave := array_ne_false _ scalar_i32_ne _ _ previousWaveCall
  obtain ⟨successorWaveCall, actual⟩ := reject_success _ _ actual
  have successorWave := array_ne_false _ scalar_i32_ne _ _ successorWaveCall
  obtain ⟨previousPhase, actual⟩ := guard_success _ _ actual
  obtain ⟨successorPhase, actual⟩ := guard_success _ _ actual
  obtain ⟨previousTemporalCall, actual⟩ := accept_success _ _ actual
  obtain ⟨successorTemporalCall, actual⟩ := accept_success _ _ actual
  obtain ⟨previousOrderCall, actual⟩ := accept_success _ _ actual
  obtain ⟨sourceOrderCall, actual⟩ := accept_success _ _ actual
  obtain ⟨targetOrderCall, actual⟩ := accept_success _ _ actual
  obtain ⟨sourceSurvivingCall, actual⟩ := accept_success _ _ actual
  obtain ⟨targetSurvivingCall, actual⟩ := accept_success _ _ actual
  obtain ⟨successorOrderCall, actual⟩ := reject_success _ _ actual
  have successorOrder := array_ne_false _ scalar_usize_ne _ _ successorOrderCall
  obtain ⟨start, actual⟩ := guard_success _ _ actual
  obtain ⟨poloidalCall, actual⟩ := reject_success _ _ actual
  have poloidal := array_ne_false _ scalar_u64_ne _ _ poloidalCall
  obtain ⟨transverseCall, actual⟩ := reject_success _ _ actual
  have transverse := array_ne_false _ scalar_u64_ne _ _ transverseCall
  obtain ⟨height, actual⟩ := guard_success _ _ actual
  obtain ⟨survivorsCall, actual⟩ := accept_success _ _ actual
  obtain ⟨positiveCall, actual⟩ := accept_success _ _ actual
  obtain ⟨depthResult, depthCall, depthOk⟩ := bind_success _ _ _ actual
  cases depthResult with
  | Err error => simp only [core.result.Result.is_ok] at depthOk; cases depthOk
  | Ok returned =>
    obtain ⟨sameBits, magnitude, sign⟩ := depth_admission _ returned depthCall
    have same : returned = words.depth := depth_ext sameBits
    rw [same] at depthCall
    obtain ⟨finite, nonnegative, upper⟩ := depth_values words.depth.bits magnitude sign
    refine {
      mode_bound := ?_
      phase_bound := ?_
      parameters := parameters.symm
      selected_wave_call := ?_
      successor_wave := successorWave
      previous_phase := ?_
      successor_phase := ?_
      temporal_previous := valid_temporal_successful _ previousTemporalCall
      temporal_successor := valid_temporal_successful _ successorTemporalCall
      previous_order := valid_order_successful _ previousOrderCall
      source_order := valid_order_successful _ sourceOrderCall
      target_order := valid_order_successful _ targetOrderCall
      source_surviving_order := valid_order_successful _ sourceSurvivingCall
      target_surviving_order := valid_order_successful _ targetSurvivingCall
      successor_order := successorOrder
      successor_start := ?_
      successor_poloidal := poloidal
      successor_transverse := transverse
      successor_height := ?_
      survivors := valid_survivors_successful _ survivorsCall
      positive_parameters := positive_parameters_successful _ positiveCall
      depth_call := depthCall
      depth_magnitude := magnitude
      depth_sign := sign
      depth_finite := finite
      depth_nonnegative := nonnegative
      depth_le_one := upper }
    · unfold free_surface.response.MODES at mode
      scalar_tac
    · scalar_tac
    · simpa only [← previousWave] using waveCall
    · simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using previousPhase
    · simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using successorPhase
    · simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using start
    · simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using height

end Navier.FreeSurfaceResponseDetailBoundSource.Context
