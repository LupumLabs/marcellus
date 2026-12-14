import Navier.FreeSurface.Admission

/-! Exact box faces, joint norms, and ordered refusals of the emitted admission calls. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface.Admission

namespace Navier.FreeSurface.AdmissionRegressions

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

def uniformRatios (n d : Std.U32) : Ratios :=
  let row := Array.make 2#usize [n, d]
  Array.make 5#usize [row, row, row, row, row]

private theorem uniform_admitted (n d : Std.U32)
    (bounds : 0 < n.val ∧ 0 < d.val ∧ n.val < 2 ^ 24 ∧ d.val < 2 ^ 24 ∧
      199 * d.val ≤ 200 * n.val ∧ 200 * n.val ≤ 201 * d.val) :
    RatiosAdmitted (uniformRatios n d) := by
  intro index inside
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simpa [RatioAdmitted, numerator, denominator, ratioWord, uniformRatios, Array.make] using bounds

private theorem uniform_rejected (n d : Std.U32)
    (outside : ¬(0 < n.val ∧ 0 < d.val ∧ n.val < 2 ^ 24 ∧ d.val < 2 ^ 24 ∧
      199 * d.val ≤ 200 * n.val ∧ 200 * n.val ≤ 201 * d.val)) :
    ¬RatiosAdmitted (uniformRatios n d) := by
  intro admitted
  exact outside (by simpa [RatioAdmitted, numerator, denominator, ratioWord, uniformRatios, Array.make]
    using (admitted 0 (by decide)))

theorem ratios_lower_face :
    ∃ returned, free_surface.profile.Parameters24.new (uniformRatios 199#u32 200#u32) = ok (.Ok returned) ∧
      ParametersMeaning (uniformRatios 199#u32 200#u32) returned :=
  parameters_total _ (uniform_admitted _ _ (by norm_num))

theorem ratios_upper_face :
    ∃ returned, free_surface.profile.Parameters24.new (uniformRatios 201#u32 200#u32) = ok (.Ok returned) ∧
      ParametersMeaning (uniformRatios 201#u32 200#u32) returned :=
  parameters_total _ (uniform_admitted _ _ (by norm_num))

theorem ratios_unreduced_preserved :
    ∃ returned, free_surface.profile.Parameters24.new (uniformRatios 398#u32 400#u32) = ok (.Ok returned) ∧
      free_surface.profile.Parameters24.ratios returned = ok (uniformRatios 398#u32 400#u32) := by
  obtain ⟨returned, called, _⟩ := parameters_total (uniformRatios 398#u32 400#u32)
    (uniform_admitted _ _ (by norm_num))
  exact ⟨returned, called, ratios_of_success _ returned called⟩

theorem ratios_largest_words :
    ∃ returned, free_surface.profile.Parameters24.new (uniformRatios 16777215#u32 16777215#u32) = ok (.Ok returned) ∧
      ParametersMeaning (uniformRatios 16777215#u32 16777215#u32) returned :=
  parameters_total _ (uniform_admitted _ _ (by norm_num))

theorem ratios_zero_numerator :
    free_surface.profile.Parameters24.new (uniformRatios 0#u32 1#u32) = ok (.Err .Parameter) :=
  parameters_refuses _ (uniform_rejected _ _ (by norm_num))

theorem ratios_zero_denominator :
    free_surface.profile.Parameters24.new (uniformRatios 1#u32 0#u32) = ok (.Err .Parameter) :=
  parameters_refuses _ (uniform_rejected _ _ (by norm_num))

theorem ratios_below_box :
    free_surface.profile.Parameters24.new (uniformRatios 198#u32 200#u32) = ok (.Err .Parameter) :=
  parameters_refuses _ (uniform_rejected _ _ (by norm_num))

theorem ratios_above_box :
    free_surface.profile.Parameters24.new (uniformRatios 202#u32 200#u32) = ok (.Err .Parameter) :=
  parameters_refuses _ (uniform_rejected _ _ (by norm_num))

theorem ratios_24_bit_excess :
    free_surface.profile.Parameters24.new (uniformRatios 16777216#u32 16777216#u32) = ok (.Err .Parameter) :=
  parameters_refuses _ (uniform_rejected _ _ (by norm_num))

theorem ratios_full_width_refuses_normally :
    free_surface.profile.Parameters24.new (uniformRatios 4294967295#u32 4294967295#u32) = ok (.Err .Parameter) :=
  parameters_refuses _ (uniform_rejected _ _ (by norm_num))

def packetBytes (contents : Nat → Std.U8) : Slice Std.U8 :=
  ⟨List.ofFn (fun index : Fin 128 => contents index.val), by simp; scalar_tac⟩

private theorem packet_byte (contents : Nat → Std.U8) (index : Nat) (inside : index < 128) :
    byteWord (packetBytes contents) index = contents index := by
  unfold byteWord packetBytes
  rw [getElem!_pos _ index (by simpa using inside)]
  simp only [List.getElem_ofFn]

def frame (payload : Nat → Std.U8) (event : Std.U8) (index : Nat) : Std.U8 :=
  if index < 8 then magicWords.val[index]!
  else if index = 10 then 1#u8
  else if index = 11 then event
  else if index < 12 then 0#u8 else payload index

def packet (payload : Nat → Std.U8) (event : Std.U8 := 0#u8) : Slice Std.U8 :=
  packetBytes (frame payload event)

def zeroPhase : free_surface.Q44Phase := ⟨Array.make 2#usize [0#u64, 0#u64]⟩

private theorem packet_size (payload : Nat → Std.U8) (event : Std.U8) :
    (packet payload event).val.length = 128 := by simp [packet, packetBytes]

private theorem packet_header (payload : Nat → Std.U8) (event : Std.U8) :
    HeaderAdmitted (packet payload event) := by
  constructor
  · intro index inside
    rw [packet, packet_byte _ _ (by omega), frame, if_pos inside]
  · norm_num [packet, packet_byte, frame]

private theorem packet_sequence (payload : Nat → Std.U8) (event : Std.U8) :
    littleEndian (packet payload event) 8 2 = 0 := by
  norm_num [littleEndian, Finset.sum_range_succ, packet, packet_byte, frame]

private theorem packet_event (payload : Nat → Std.U8) (event : Std.U8) :
    byteWord (packet payload event) 11 = event := by
  norm_num [packet, packet_byte, frame]

private theorem packet_reserved (payload : Nat → Std.U8) (event : Std.U8)
    (clean : ∀ index, 44 ≤ index → index < 128 → payload index = 0#u8) :
    ReservedAdmitted (packet payload event) := by
  intro index lower upper
  rw [packet, packet_byte _ _ upper]
  simp only [frame, if_neg (by omega : ¬index < 8), if_neg (by omega : index ≠ 10),
    if_neg (by omega : index ≠ 11), if_neg (by omega : ¬index < 12)]
  exact clean index lower upper

private theorem packet_admitted (payload : Nat → Std.U8) (event : Std.U8)
    (event_ok : event.val ≤ 1)
    (reserved_ok : ∀ index, 44 ≤ index → index < 128 → payload index = 0#u8)
    (continuous : Continuous (packet payload event) zeroPhase)
    (start_ok : AmplitudeAdmitted (startPhase (packet payload event)))
    (end_ok : AmplitudeAdmitted (endPhase (packet payload event)))
    (slew_ok : SlewAdmitted (startPhase (packet payload event)) (endPhase (packet payload event))) :
    PacketAdmitted (packet payload event) 0#u16 zeroPhase := by
  exact ⟨packet_size _ _, packet_header _ _, packet_sequence _ _,
    by simpa only [packet_event] using event_ok,
    packet_reserved _ _ reserved_ok, continuous, start_ok, end_ok, slew_ok, True.intro⟩

def zeroPayload (_ : Nat) : Std.U8 := 0#u8

private theorem zero_continuous (event : Std.U8) : Continuous (packet zeroPayload event) zeroPhase := by
  constructor <;> apply UScalar.eq_of_val_eq <;>
    norm_num [phaseWord, startPhase, zeroPhase, Array.make, wordLE_value, littleEndian,
      Finset.sum_range_succ, packet, packet_byte, frame, zeroPayload]

private theorem zero_start_amplitude (event : Std.U8) :
    AmplitudeAdmitted (startPhase (packet zeroPayload event)) := by
  norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, startPhase, Word.wordValue, Array.make,
    wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, zeroPayload]

private theorem zero_end_amplitude (event : Std.U8) :
    AmplitudeAdmitted (endPhase (packet zeroPayload event)) := by
  norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, endPhase, Word.wordValue, Array.make,
    wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, zeroPayload]

private theorem zero_slew (event : Std.U8) :
    SlewAdmitted (startPhase (packet zeroPayload event)) (endPhase (packet zeroPayload event)) := by
  norm_num [SlewAdmitted, differenceNormSquared, phaseWord, startPhase, endPhase, Word.wordValue, Array.make,
    wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, zeroPayload]

theorem zero_packet :
    ∃ piece, free_surface.packet.admit (packet zeroPayload) 0#u16 zeroPhase = ok (.Ok piece) ∧
      PieceMeaning (packet zeroPayload) piece ∧ piece.swap = false := by
  obtain ⟨piece, called, meaning⟩ := admit_total (packet zeroPayload) 0#u16 zeroPhase
    (packet_admitted _ _ (by norm_num) (by intros; rfl) (zero_continuous _) (zero_start_amplitude _)
      (zero_end_amplitude _) (zero_slew _))
  exact ⟨piece, called, meaning, by simpa [packet_event] using meaning.2.2⟩

theorem swapped_zero_packet :
    ∃ piece, free_surface.packet.admit (packet zeroPayload 1#u8) 0#u16 zeroPhase = ok (.Ok piece) ∧
      PieceMeaning (packet zeroPayload 1#u8) piece ∧ piece.swap = true := by
  obtain ⟨piece, called, meaning⟩ := admit_total (packet zeroPayload 1#u8) 0#u16 zeroPhase
    (packet_admitted _ _ (by norm_num) (by intros; rfl) (zero_continuous _) (zero_start_amplitude _)
      (zero_end_amplitude _) (zero_slew _))
  exact ⟨piece, called, meaning, by simpa only [packet_event, decide_true] using meaning.2.2⟩

def endPayload (low middle high secondMiddle secondHigh : Std.U8) (index : Nat) : Std.U8 :=
  if index = 28 then low else if index = 31 then middle else if index = 32 then high
  else if index = 39 then secondMiddle else if index = 40 then secondHigh else 0#u8

private theorem end_reserved (a b c d e : Std.U8) :
    ∀ index, 44 ≤ index → index < 128 → endPayload a b c d e index = 0#u8 := by
  intros index lower _
  simp [endPayload, show index ≠ 28 by omega, show index ≠ 31 by omega,
    show index ≠ 32 by omega, show index ≠ 39 by omega, show index ≠ 40 by omega]

private theorem end_continuous (a b c d e event : Std.U8) :
    Continuous (packet (endPayload a b c d e) event) zeroPhase := by
  constructor <;> apply UScalar.eq_of_val_eq <;>
    norm_num [phaseWord, startPhase, zeroPhase, Array.make, wordLE_value, littleEndian,
      Finset.sum_range_succ, packet, packet_byte, frame, endPayload]

private theorem end_start_amplitude (a b c d e event : Std.U8) :
    AmplitudeAdmitted (startPhase (packet (endPayload a b c d e) event)) := by
  norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, startPhase, Word.wordValue, Array.make,
    wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]

private theorem norm_refusal (payload : Nat → Std.U8) (error : free_surface.Error)
    (reserved_ok : ∀ index, 44 ≤ index → index < 128 → payload index = 0#u8)
    (continuous : Continuous (packet payload) zeroPhase)
    (failure : FirstFailure
      [(AmplitudeAdmitted (startPhase (packet payload)), .Amplitude),
        (AmplitudeAdmitted (endPhase (packet payload)), .Amplitude),
        (SlewAdmitted (startPhase (packet payload)) (endPhase (packet payload)), .Slew)] error) :
    free_surface.packet.admit (packet payload) 0#u16 zeroPhase = ok (.Err error) := by
  apply admit_refuses
  exact Or.inr ⟨packet_size _ _, Or.inr ⟨packet_header _ _, Or.inr ⟨packet_sequence _ _,
    Or.inr ⟨by norm_num [packet_event], Or.inr ⟨packet_reserved _ _ reserved_ok,
      Or.inr ⟨continuous, failure⟩⟩⟩⟩⟩⟩

theorem packet_slew_boundary :
    ∃ piece, free_surface.packet.admit (packet (endPayload 0#u8 8#u8 0#u8 0#u8 0#u8))
      0#u16 zeroPhase = ok (.Ok piece) ∧
      PieceMeaning (packet (endPayload 0#u8 8#u8 0#u8 0#u8 0#u8)) piece := by
  apply admit_total
  apply packet_admitted _ _ (by norm_num) (end_reserved _ _ _ _ _) (end_continuous _ _ _ _ _ _)
    (end_start_amplitude _ _ _ _ _ _)
  · norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, endPhase, Word.wordValue, Array.make,
      wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]
  · norm_num [SlewAdmitted, differenceNormSquared, phaseWord, startPhase, endPhase, Word.wordValue, Array.make,
      wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]

theorem packet_slew_one_excess :
    free_surface.packet.admit (packet (endPayload 1#u8 8#u8 0#u8 0#u8 0#u8)) 0#u16 zeroPhase =
      ok (.Err .Slew) := by
  apply norm_refusal _ _ (end_reserved _ _ _ _ _) (end_continuous _ _ _ _ _ _)
  apply Or.inr
  refine ⟨end_start_amplitude _ _ _ _ _ _, Or.inr ⟨?_, Or.inl ⟨?_, rfl⟩⟩⟩
  · norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, endPhase, Word.wordValue, Array.make,
      wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]
  · norm_num [SlewAdmitted, differenceNormSquared, phaseWord, startPhase, endPhase, Word.wordValue, Array.make,
      wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]

theorem packet_joint_slew_refuses :
    free_surface.packet.admit (packet (endPayload 0#u8 8#u8 0#u8 8#u8 0#u8)) 0#u16 zeroPhase =
      ok (.Err .Slew) := by
  apply norm_refusal _ _ (end_reserved _ _ _ _ _) (end_continuous _ _ _ _ _ _)
  apply Or.inr
  refine ⟨end_start_amplitude _ _ _ _ _ _, Or.inr ⟨?_, Or.inl ⟨?_, rfl⟩⟩⟩
  · norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, endPhase, Word.wordValue, Array.make,
      wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]
  · norm_num [SlewAdmitted, differenceNormSquared, phaseWord, startPhase, endPhase, Word.wordValue, Array.make,
      wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]

theorem packet_joint_amplitude_refuses :
    free_surface.packet.admit (packet (endPayload 0#u8 128#u8 11#u8 128#u8 11#u8)) 0#u16 zeroPhase =
      ok (.Err .Amplitude) := by
  apply norm_refusal _ _ (end_reserved _ _ _ _ _) (end_continuous _ _ _ _ _ _)
  apply Or.inr
  refine ⟨end_start_amplitude _ _ _ _ _ _, Or.inl ⟨?_, rfl⟩⟩
  norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, endPhase, Word.wordValue, Array.make,
    wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]

theorem packet_amplitude_one_excess :
    free_surface.packet.admit (packet (endPayload 1#u8 128#u8 11#u8 0#u8 0#u8)) 0#u16 zeroPhase =
      ok (.Err .Amplitude) := by
  apply norm_refusal _ _ (end_reserved _ _ _ _ _) (end_continuous _ _ _ _ _ _)
  apply Or.inr
  refine ⟨end_start_amplitude _ _ _ _ _ _, Or.inl ⟨?_, rfl⟩⟩
  norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, endPhase, Word.wordValue, Array.make,
    wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]

theorem packet_empty_size_refusal :
    free_surface.packet.admit ⟨[], by decide⟩ 1#u16 zeroPhase = ok (.Err .PacketSize) := by
  apply admit_refuses
  exact Or.inl ⟨by decide, rfl⟩

theorem packet_oversize_refusal :
    free_surface.packet.admit ⟨List.replicate 129 0#u8, by simp; scalar_tac⟩ 0#u16 zeroPhase =
      ok (.Err .PacketSize) := by
  apply admit_refuses
  exact Or.inl ⟨by simp, rfl⟩

theorem header_before_sequence :
    free_surface.packet.admit (packetBytes zeroPayload) 1#u16 zeroPhase = ok (.Err .Header) := by
  apply admit_refuses
  apply Or.inr
  refine ⟨by simp [packetBytes], Or.inl ⟨?_, rfl⟩⟩
  intro header
  have first := header.1 0 (by decide)
  norm_num [packet_byte, zeroPayload, magicWords, Array.make] at first

theorem sequence_before_event :
    free_surface.packet.admit (packet zeroPayload 2#u8) 1#u16 zeroPhase = ok (.Err .Sequence) := by
  apply admit_refuses
  exact Or.inr ⟨packet_size _ _, Or.inr ⟨packet_header _ _,
    Or.inl ⟨by rw [packet_sequence]; decide, rfl⟩⟩⟩

def reservedAndStart (index : Nat) : Std.U8 := if index = 44 ∨ index = 12 then 1#u8 else 0#u8

private theorem reserved_bad (event : Std.U8) : ¬ReservedAdmitted (packet reservedAndStart event) := by
  intro admitted
  have byte := admitted 44 (by decide) (by decide)
  norm_num [packet, packet_byte, frame, reservedAndStart] at byte

private theorem continuity_bad (event : Std.U8) : ¬Continuous (packet reservedAndStart event) zeroPhase := by
  intro continuous
  have first := UScalar.val_eq_of_eq continuous.1
  norm_num [phaseWord, startPhase, zeroPhase, Array.make, wordLE_value, littleEndian,
    Finset.sum_range_succ, packet, packet_byte, frame, reservedAndStart] at first

theorem event_before_reserved :
    free_surface.packet.admit (packet reservedAndStart 2#u8) 0#u16 zeroPhase = ok (.Err .EventEncoding) ∧
      ¬ReservedAdmitted (packet reservedAndStart 2#u8) := by
  refine ⟨?_, reserved_bad _⟩
  apply admit_refuses
  exact Or.inr ⟨packet_size _ _, Or.inr ⟨packet_header _ _, Or.inr ⟨packet_sequence _ _,
    Or.inl ⟨by norm_num [packet_event], rfl⟩⟩⟩⟩

theorem reserved_before_continuity :
    free_surface.packet.admit (packet reservedAndStart) 0#u16 zeroPhase = ok (.Err .Reserved) ∧
      ¬Continuous (packet reservedAndStart) zeroPhase := by
  refine ⟨?_, continuity_bad _⟩
  apply admit_refuses
  exact Or.inr ⟨packet_size _ _, Or.inr ⟨packet_header _ _, Or.inr ⟨packet_sequence _ _,
    Or.inr ⟨by norm_num [packet_event], Or.inl ⟨reserved_bad _, rfl⟩⟩⟩⟩⟩

def discontinuous (index : Nat) : Std.U8 := if index = 12 then 1#u8 else 0#u8

theorem continuity_refusal :
    free_surface.packet.admit (packet discontinuous) 0#u16 zeroPhase = ok (.Err .Continuity) := by
  apply admit_refuses
  refine Or.inr ⟨packet_size _ _, Or.inr ⟨packet_header _ _, Or.inr ⟨packet_sequence _ _,
    Or.inr ⟨by norm_num [packet_event], Or.inr ⟨packet_reserved _ _ ?_, Or.inl ⟨?_, rfl⟩⟩⟩⟩⟩⟩
  · intro index lower _
    simp [discontinuous, show index ≠ 12 by omega]
  · intro continuous
    have first := UScalar.val_eq_of_eq continuous.1
    norm_num [phaseWord, startPhase, zeroPhase, Array.make, wordLE_value, littleEndian,
      Finset.sum_range_succ, packet, packet_byte, frame, discontinuous] at first

theorem amplitude_limit_returns :
    free_surface.packet.amplitude (endPhase (packet (endPayload 0#u8 128#u8 11#u8 0#u8 0#u8))) =
      ok (.Ok ()) := by
  obtain ⟨reply, called, meaning⟩ := amplitude_exact
    (endPhase (packet (endPayload 0#u8 128#u8 11#u8 0#u8 0#u8)))
  cases reply with
  | Ok _ignored => exact called
  | Err error =>
    exfalso
    apply meaning.2
    norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, endPhase, Word.wordValue, Array.make,
      wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, endPayload]

def negativeLimit (index : Nat) : Std.U8 := if index = 35 then 128#u8 else 0#u8

theorem packet_negative_limit_refuses_normally :
    free_surface.packet.admit (packet negativeLimit) 0#u16 zeroPhase = ok (.Err .Amplitude) := by
  apply norm_refusal
  · intro index lower _
    simp [negativeLimit, show index ≠ 35 by omega]
  · constructor <;> apply UScalar.eq_of_val_eq <;>
      norm_num [phaseWord, startPhase, zeroPhase, Array.make, wordLE_value, littleEndian,
        Finset.sum_range_succ, packet, packet_byte, frame, negativeLimit]
  · apply Or.inr
    refine ⟨?_, Or.inl ⟨?_, rfl⟩⟩
    · norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, startPhase, Word.wordValue, Array.make,
        wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, negativeLimit]
    · norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, endPhase, Word.wordValue, Array.make,
        wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, negativeLimit]

def negativeOne (index : Nat) : Std.U8 := if 28 ≤ index ∧ index < 36 then 255#u8 else 0#u8

theorem packet_negative_one_returns :
    ∃ piece, free_surface.packet.admit (packet negativeOne) 0#u16 zeroPhase = ok (.Ok piece) ∧
      Word.wordValue (phaseWord piece.force_end 0) = -1 := by
  have admitted : PacketAdmitted (packet negativeOne) 0#u16 zeroPhase := by
    apply packet_admitted _ _ (by norm_num)
    · intro index lower _
      simp [negativeOne, show ¬(28 ≤ index ∧ index < 36) by omega]
    · constructor <;> apply UScalar.eq_of_val_eq <;>
        norm_num [phaseWord, startPhase, zeroPhase, Array.make, wordLE_value, littleEndian,
          Finset.sum_range_succ, packet, packet_byte, frame, negativeOne]
    · norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, startPhase, Word.wordValue, Array.make,
        wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, negativeOne]
    · norm_num [AmplitudeAdmitted, phaseNormSquared, phaseWord, endPhase, Word.wordValue, Array.make,
        wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, negativeOne]
    · norm_num [SlewAdmitted, differenceNormSquared, phaseWord, startPhase, endPhase, Word.wordValue, Array.make,
        wordLE_value, littleEndian, Finset.sum_range_succ, packet, packet_byte, frame, negativeOne]
  obtain ⟨piece, called, meaning⟩ := admit_total _ _ _ admitted
  refine ⟨piece, called, ?_⟩
  rw [meaning.2.1]
  norm_num [phaseWord, endPhase, Word.wordValue, Array.make, wordLE_value, littleEndian,
    Finset.sum_range_succ, packet, packet_byte, frame, negativeOne]

end Navier.FreeSurface.AdmissionRegressions
