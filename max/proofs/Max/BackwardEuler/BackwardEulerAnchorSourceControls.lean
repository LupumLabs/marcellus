import Max.BackwardEuler.BackwardEulerWindowCapture

/-! # Captured replay at the same half cutoff with a 66-bit target denominator -/

namespace Max.BackwardEulerAnchorSourceControls

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowCapture (windowAdmitted)

set_option autoImplicit false

private def zero : Ratio := ⟨0#u128, 1#u128⟩
private def one : Ratio := ⟨1#u128, 1#u128⟩
private def half : Ratio := ⟨1#u128, 2#u128⟩

private def signed (n d : U128) (negative : Bool := false) : SignedRatio :=
  ⟨negative, ⟨n, d⟩⟩

private def exactFit : anchors.AnchorCertificate where
  degrees := ⟨[1#u64], by scalar_tac⟩
  nodes := ⟨[half, one], by scalar_tac⟩
  mix := ⟨[one, zero, zero, one], by scalar_tac⟩
  fitted := ⟨[signed 1#u128 1#u128, signed 1#u128 1#u128,
    signed 1#u128 2#u128, signed 1#u128 1#u128], by scalar_tac⟩
  inverse := ⟨[signed 2#u128 1#u128, signed 2#u128 1#u128 true,
    signed 1#u128 1#u128 true, signed 2#u128 1#u128], by scalar_tac⟩
  radius := ⟨1#u128, 36893488147419103232#u128⟩
  precision := 1#u32
  taylor_order := 1#u32

private def perturbedPure : anchors.AnchorCertificate := {
  exactFit with
  fitted := ⟨[signed 1#u128 1#u128, signed 1#u128 1#u128,
    signed 18446744073709551615#u128 36893488147419103232#u128,
    signed 1#u128 1#u128], by scalar_tac⟩
  inverse := ⟨[signed 36893488147419103232#u128 18446744073709551617#u128,
    signed 36893488147419103232#u128 18446744073709551617#u128 true,
    signed 18446744073709551615#u128 18446744073709551617#u128 true,
    signed 36893488147419103232#u128 18446744073709551617#u128], by scalar_tac⟩
  radius := ⟨1#u128, 18446744073709551616#u128⟩
  precision := 2#u32
}

private def perturbedMixed : anchors.AnchorCertificate := {
  perturbedPure with
  mix := ⟨[one, half, zero, half], by scalar_tac⟩
  fitted := ⟨[signed 1#u128 1#u128, signed 1#u128 1#u128,
    signed 18446744073709551615#u128 36893488147419103232#u128,
    signed 3#u128 4#u128], by scalar_tac⟩
  inverse := ⟨[signed 27670116110564327424#u128 9223372036854775809#u128,
    signed 36893488147419103232#u128 9223372036854775809#u128 true,
    signed 18446744073709551615#u128 9223372036854775809#u128 true,
    signed 36893488147419103232#u128 9223372036854775809#u128], by scalar_tac⟩
}

private def gamma : Fraction := ⟨18446744073709551615#u128, 18446744073709551617#u128⟩
private def span : Fraction := ⟨1#u128, 1#u128⟩

private abbrev Checked (α : Type) := core.result.Result α MaxBackwardEulerWindowSource.euler_word.window.Error

private def accepted {α : Type} : Result (Checked α) → Bool
  | .ok (.Ok _) => true
  | _ => false

private def invalid : Result (Checked Unit) → Bool
  | .ok (.Err .InvalidCertificate) => true
  | _ => false

private def squaredOverflows (cert : anchors.AnchorCertificate) : Bool :=
  match Fraction.new cert.radius with
  | .ok (some radius) =>
    match radius.mul radius with
    | .ok none => true
    | _ => false
  | _ => false

-- At span and Taylor order one the cutoff is 1/2, and the target has denominator 2^65.
#guard match anchors.target gamma 1#u64 with
  | .ok (some target) => target.numerator == 18446744073709551617#u128 &&
    target.denominator == 36893488147419103232#u128
  | _ => false

#guard squaredOverflows exactFit && accepted (anchors.check_zero_error exactFit) &&
  accepted (anchors.check_anchors gamma span exactFit)

#guard invalid (anchors.check_anchors span span { exactFit with radius := half })

-- The narrower exact record reaches the square-free route after the quarter-square refuses.
#guard
  let cert := { exactFit with radius := ⟨1#u128, 18446744073709551615#u128⟩ }
  let gamma : Fraction := ⟨1#u128, 3#u128⟩
  match Fraction.new cert.radius with
  | .ok (some radius) =>
    match radius.mul radius with
    | .ok (some squared) =>
      match squared.div ⟨4#u128, 1#u128⟩ with
      | .ok none => accepted (anchors.check_facets gamma squared cert) &&
        accepted (anchors.check_anchors gamma span cert)
      | _ => false
    | _ => false
  | _ => false

private def linearReplay (cert : anchors.AnchorCertificate) : Bool :=
  match Fraction.new cert.radius with
  | .ok (some radius) =>
    squaredOverflows cert && invalid (anchors.check_zero_error cert) &&
      accepted (anchors.check_linear_facets gamma radius cert) &&
      accepted (anchors.check_linear_displacements radius cert) &&
      accepted (anchors.check_anchors gamma span cert)
  | _ => false

#guard linearReplay perturbedPure && linearReplay perturbedMixed

private def degreeSixtyFive : anchors.AnchorCertificate := {
  exactFit with
  degrees := ⟨[65#u64], by scalar_tac⟩
  mix := ⟨[⟨2#u128, 36893488147419103232#u128⟩, zero,
    ⟨36893488147419103230#u128, 36893488147419103232#u128⟩, one], by scalar_tac⟩
  fitted := ⟨[signed 1#u128 1#u128, signed 1#u128 1#u128,
    signed 147573952589676412921#u128 147573952589676412928#u128,
    signed 1#u128 1#u128], by scalar_tac⟩
  inverse := ⟨[signed 147573952589676412928#u128 7#u128,
    signed 147573952589676412928#u128 7#u128 true,
    signed 147573952589676412921#u128 7#u128 true,
    signed 147573952589676412928#u128 7#u128], by scalar_tac⟩
  radius := ⟨1#u128, 73786976294838206464#u128⟩
  precision := 2#u32
}

private def gammaSixtyFive : Fraction := ⟨1#u128, 2398076729582241710015#u128⟩

#guard match anchors.target gammaSixtyFive 65#u64 with
  | .ok (some target) => target.numerator == 36893488147419103231#u128 &&
    target.denominator == 36893488147419103232#u128
  | _ => false

#guard match anchors.node_bounds degreeSixtyFive 65#u64 with
  | .ok (.Ok bounds) =>
    match anchors.mixed_bounds degreeSixtyFive 0#usize bounds with
    | .ok (.Ok (lower, upper)) =>
      lower.numerator == 18446744073709551615#u128 &&
      lower.denominator == 18446744073709551616#u128 &&
      upper.numerator == 73786976294838206461#u128 &&
      upper.denominator == 73786976294838206464#u128
    | _ => false
  | _ => false

#guard squaredOverflows degreeSixtyFive && invalid (anchors.check_zero_error degreeSixtyFive) &&
  accepted (anchors.check_anchors gammaSixtyFive span degreeSixtyFive)

private def publicWord : MaxBackwardEulerWordSource.euler_word.Word where
  initial := ⟨⟨[0#i64], by scalar_tac⟩, 1#u32⟩
  steps := ⟨[⟨4294967295#u32, ⟨4294967294#u32, 4294967295#u32⟩, 1#u32⟩], by scalar_tac⟩
  generators := ⟨[4294967296#i64], by scalar_tac⟩
  endpoints := ⟨[0#i64], by scalar_tac⟩

private def frame : SpectralFrame :=
  ⟨⟨4294967296#u128, 4294967295#u128⟩, ⟨[1#u64], by scalar_tac⟩, ⟨[1#i32], by scalar_tac⟩⟩

private def publicReplay (cert : anchors.AnchorCertificate) : Bool :=
  match MaxBackwardEulerWordSource.euler_word.verify publicWord with
  | .ok (.Ok admitted) =>
    accepted (verify_anchors (windowAdmitted admitted) 0#usize
      ⟨4294967295#u128, 4294967296#u128⟩ frame cert)
  | _ => false

-- The packed step has gamma (D²-1)/D², with D = 2^32-1, and the same cutoff.
#guard publicReplay exactFit

private def publicPerturbed : anchors.AnchorCertificate :=
  let s := 18446744065119617025#u128
  let sMinusOne := 18446744065119617024#u128
  let m := 36893488130239234049#u128
  { exactFit with
    fitted := ⟨[signed 1#u128 1#u128, signed 1#u128 1#u128, signed sMinusOne m,
      signed 1#u128 1#u128], by scalar_tac⟩
    inverse := ⟨[signed m s, signed m s true, signed sMinusOne s true, signed m s], by scalar_tac⟩
    radius := ⟨1#u128, m⟩ }

#guard squaredOverflows publicPerturbed && invalid (anchors.check_zero_error publicPerturbed) &&
  publicReplay publicPerturbed

end Max.BackwardEulerAnchorSourceControls
