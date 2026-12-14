import Navier.UnitSignCapture.Correctness
import Navier.UnitSignCapture.Bracket
import Navier.UnitSignCapture.Weighted

/-! The control polynomials, run through the emitted verifier and refuters. -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result NavierUnitSignCapture

private def claimTag : kernel.UnitSignClaim → Nat
  | .Nonnegative => 0
  | .Positive => 1
  | .FirstContact => 2

/-- Accepted with a token naming the requested claim and the checked slice. -/
private def accepts (claim : kernel.UnitSignClaim) (p : Slice I128)
    (cert : kernel.UnitSignCertificate) : Bool :=
  match kernel.verify_unit_sign claim p cert with
  | ok (.Ok proof) => claimTag proof.claim == claimTag claim &&
      proof.polynomial.val.map (·.val) == p.val.map (·.val)
  | _ => false

/-- Refuted with a witness naming the claim, the point and the refuted slice. -/
private def refutes (claim : kernel.UnitSignClaim) (p : Slice I128) (num den : U64) : Bool :=
  match kernel.refute_unit_sign claim p ⟨num, den⟩ with
  | ok (.Ok w) => claimTag w.claim == claimTag claim && w.point.numerator == num &&
      w.point.denominator == den && w.polynomial.val.map (·.val) == p.val.map (·.val)
  | _ => false

private def noViolation (claim : kernel.UnitSignClaim) (p : Slice I128) (num den : U64) :
    Bool :=
  match kernel.refute_unit_sign claim p ⟨num, den⟩ with
  | ok (.Err .NoViolation) => true
  | _ => false

private def identityAt (claim : kernel.UnitSignClaim) (p : Slice I128)
    (cert : kernel.UnitSignCertificate) (k : Nat) : Bool :=
  match kernel.verify_unit_sign claim p cert with
  | ok (.Err (.Identity coefficient)) => coefficient.val == k
  | _ => false

private def cert (scale : U64) (left right : Usize) (root factor : Slice I128)
    (leaves : Slice kernel.DyadicLeaf) : kernel.UnitSignCertificate :=
  ⟨scale, left, right, root, factor, leaves⟩

private def one : Slice I128 := ⟨[1#i128], by scalar_tac⟩
private def six : Slice I128 := ⟨[6#i128], by scalar_tac⟩
private def three : Slice I128 := ⟨[3#i128], by scalar_tac⟩
private def empty : Slice I128 := ⟨[], by scalar_tac⟩
private def rate : Slice I128 := ⟨[0#i128, 6#i128, (-6)#i128], by scalar_tac⟩
private def double : Slice I128 := ⟨[3#i128, (-12)#i128, 12#i128], by scalar_tac⟩
private def halfRoot : Slice I128 := ⟨[(-1)#i128, 2#i128], by scalar_tac⟩
private def trapRate : Slice I128 := ⟨[0#i128, (-1)#i128, 3#i128, (-2)#i128], by scalar_tac⟩
private def trapState : Slice I128 := ⟨[8#i128, 0#i128, (-25)#i128, 18#i128,
    (-1)#i128], by scalar_tac⟩
private def trapFactor : Slice I128 := ⟨[8#i128, 16#i128, (-1)#i128], by scalar_tac⟩
private def gapOne : Slice I128 := ⟨[2#i128, 0#i128, (-3)#i128, 1#i128], by scalar_tac⟩
private def gapOneFactor : Slice I128 := ⟨[2#i128, 2#i128, (-1)#i128], by scalar_tac⟩
private def gapTwo : Slice I128 := ⟨[7#i128, 0#i128, (-21)#i128, 14#i128], by scalar_tac⟩
private def gapTwoFactor : Slice I128 := ⟨[7#i128, 14#i128], by scalar_tac⟩
private def plateau : Slice I128 := ⟨[1#i128, 0#i128, (-3)#i128, 2#i128], by scalar_tac⟩
private def third : Slice I128 := ⟨[1#i128, (-6)#i128, 9#i128], by scalar_tac⟩
private def thirdRoot : Slice I128 := ⟨[(-1)#i128, 3#i128], by scalar_tac⟩
private def diagonal : Slice I128 := ⟨[1#i128, 0#i128, (-4)#i128, 0#i128, 4#i128], by scalar_tac⟩
private def diagonalRoot : Slice I128 := ⟨[(-1)#i128, 0#i128, 2#i128], by scalar_tac⟩
private def falling : Slice I128 := ⟨[1#i128, (-3)#i128, 2#i128], by scalar_tac⟩
private def whole : Slice kernel.DyadicLeaf := ⟨[⟨0#u32, 0#u64⟩], by scalar_tac⟩
private def quarters : Slice kernel.DyadicLeaf := ⟨[⟨2#u32, 0#u64⟩, ⟨2#u32, 1#u64⟩,
    ⟨2#u32, 2#u64⟩, ⟨2#u32, 3#u64⟩], by scalar_tac⟩

-- Rate 6u(1 − u): α = β = 1, h = 6.
#guard accepts .Nonnegative rate (cert 1#u64 1#usize 1#usize one six whole)

-- Rate 3(2u − 1)²: s = 2u − 1, h = 3; with a constant root the factor vanishes at 1/2.
#guard accepts .Nonnegative double (cert 1#u64 0#usize 0#usize halfRoot three whole)
#guard match kernel.verify_unit_sign .Nonnegative double
    (cert 1#u64 0#usize 0#usize one double quarters) with
  | ok (.Err (.LeafSign leaf _)) => leaf.val == 1
  | _ => false

-- Trap rate −u(1 − u)(1 − 2u), cleared: refuted at 1/4, both endpoint values zero.
#guard refutes .Nonnegative trapRate 1#u64 4#u64
#guard noViolation .Nonnegative trapRate 0#u64 1#u64
#guard noViolation .Nonnegative trapRate 1#u64 1#u64

-- Trap state (1 − u)²(8 + 16u − u²), eight times (1 − u)²(1 + 2u − u²/8). On these integer
-- numerators the multiplier is one; k = 8 breaks the identity at the constant term.
#guard accepts .Nonnegative trapState (cert 1#u64 0#usize 2#usize one trapFactor whole)
#guard identityAt .Nonnegative trapState (cert 8#u64 0#usize 2#usize one trapFactor whole) 0

-- Final prefix gaps (1 − u)(2 + 2u − u²) and 7(1 − u)²(1 + 2u), cleared.
#guard accepts .FirstContact gapOne (cert 1#u64 0#usize 1#usize one gapOneFactor whole)
#guard accepts .FirstContact gapTwo (cert 1#u64 0#usize 2#usize one gapTwoFactor whole)
#guard noViolation .FirstContact gapOne 1#u64 1#u64

-- Early plateau 1 − 3u² + 2u³ vanishes at 1; the zero gap is no first contact.
#guard refutes .Positive plateau 1#u64 1#u64
#guard identityAt .FirstContact empty (cert 1#u64 0#usize 1#usize one one whole) 0
#guard refutes .FirstContact empty 0#u64 1#u64

-- (1 − u)(1 − 2u) has controls 1, −1, 0 on [0, 1]; the right end is checked first.
#guard match kernel.verify_unit_sign .Nonnegative falling
    (cert 1#u64 0#usize 0#usize one falling whole) with
  | ok (.Err (.LeafSign leaf coefficient)) => leaf.val == 0 && coefficient.val == 2
  | _ => false

-- Double zeros (3u − 1)² and (2u² − 1)² with their roots.
#guard accepts .Nonnegative third (cert 1#u64 0#usize 0#usize thirdRoot one whole)
#guard accepts .Nonnegative diagonal (cert 1#u64 0#usize 0#usize diagonalRoot one whole)

-- 4^k (3u − 1)² + 1, k = 1..8, on the adaptive leaves of the untrusted producer.
private def near1 : Slice I128 := ⟨[5#i128, (-24)#i128, 36#i128], by scalar_tac⟩
private def nearLeaves1 : Slice kernel.DyadicLeaf := ⟨[⟨2#u32, 0#u64⟩, ⟨2#u32, 1#u64⟩,
    ⟨1#u32, 1#u64⟩], by scalar_tac⟩
#guard accepts .Positive near1 (cert 1#u64 0#usize 0#usize one near1 nearLeaves1)
private def near2 : Slice I128 := ⟨[17#i128, (-96)#i128, 144#i128], by scalar_tac⟩
private def nearLeaves2 : Slice kernel.DyadicLeaf := ⟨[⟨2#u32, 0#u64⟩, ⟨3#u32, 2#u64⟩,
    ⟨3#u32, 3#u64⟩, ⟨1#u32, 1#u64⟩], by scalar_tac⟩
#guard accepts .Positive near2 (cert 1#u64 0#usize 0#usize one near2 nearLeaves2)
private def near3 : Slice I128 := ⟨[65#i128, (-384)#i128, 576#i128], by scalar_tac⟩
private def nearLeaves3 : Slice kernel.DyadicLeaf := ⟨[⟨2#u32, 0#u64⟩, ⟨4#u32, 4#u64⟩,
    ⟨4#u32, 5#u64⟩, ⟨3#u32, 3#u64⟩, ⟨1#u32, 1#u64⟩], by scalar_tac⟩
#guard accepts .Positive near3 (cert 1#u64 0#usize 0#usize one near3 nearLeaves3)
private def near4 : Slice I128 := ⟨[257#i128, (-1536)#i128, 2304#i128], by scalar_tac⟩
private def nearLeaves4 : Slice kernel.DyadicLeaf := ⟨[⟨2#u32, 0#u64⟩, ⟨4#u32, 4#u64⟩,
    ⟨5#u32, 10#u64⟩, ⟨5#u32, 11#u64⟩, ⟨3#u32, 3#u64⟩, ⟨1#u32, 1#u64⟩], by scalar_tac⟩
#guard accepts .Positive near4 (cert 1#u64 0#usize 0#usize one near4 nearLeaves4)
private def near5 : Slice I128 := ⟨[1025#i128, (-6144)#i128, 9216#i128], by scalar_tac⟩
private def nearLeaves5 : Slice kernel.DyadicLeaf := ⟨[⟨2#u32, 0#u64⟩, ⟨4#u32, 4#u64⟩,
    ⟨6#u32, 20#u64⟩, ⟨6#u32, 21#u64⟩, ⟨5#u32, 11#u64⟩, ⟨3#u32, 3#u64⟩,
    ⟨1#u32, 1#u64⟩], by scalar_tac⟩
#guard accepts .Positive near5 (cert 1#u64 0#usize 0#usize one near5 nearLeaves5)
private def near6 : Slice I128 := ⟨[4097#i128, (-24576)#i128, 36864#i128], by scalar_tac⟩
private def nearLeaves6 : Slice kernel.DyadicLeaf := ⟨[⟨2#u32, 0#u64⟩, ⟨4#u32, 4#u64⟩,
    ⟨6#u32, 20#u64⟩, ⟨7#u32, 42#u64⟩, ⟨7#u32, 43#u64⟩, ⟨5#u32, 11#u64⟩, ⟨3#u32, 3#u64⟩,
    ⟨1#u32, 1#u64⟩], by scalar_tac⟩
#guard accepts .Positive near6 (cert 1#u64 0#usize 0#usize one near6 nearLeaves6)
private def near7 : Slice I128 := ⟨[16385#i128, (-98304)#i128, 147456#i128], by scalar_tac⟩
private def nearLeaves7 : Slice kernel.DyadicLeaf := ⟨[⟨2#u32, 0#u64⟩, ⟨4#u32, 4#u64⟩,
    ⟨6#u32, 20#u64⟩, ⟨8#u32, 84#u64⟩, ⟨8#u32, 85#u64⟩, ⟨7#u32, 43#u64⟩, ⟨5#u32, 11#u64⟩,
    ⟨3#u32, 3#u64⟩, ⟨1#u32, 1#u64⟩], by scalar_tac⟩
#guard accepts .Positive near7 (cert 1#u64 0#usize 0#usize one near7 nearLeaves7)
private def near8 : Slice I128 := ⟨[65537#i128, (-393216)#i128, 589824#i128], by scalar_tac⟩
private def nearLeaves8 : Slice kernel.DyadicLeaf := ⟨[⟨2#u32, 0#u64⟩, ⟨4#u32, 4#u64⟩,
    ⟨6#u32, 20#u64⟩, ⟨8#u32, 84#u64⟩, ⟨9#u32, 170#u64⟩, ⟨9#u32, 171#u64⟩, ⟨7#u32, 43#u64⟩,
    ⟨5#u32, 11#u64⟩, ⟨3#u32, 3#u64⟩, ⟨1#u32, 1#u64⟩], by scalar_tac⟩
#guard accepts .Positive near8 (cert 1#u64 0#usize 0#usize one near8 nearLeaves8)

-- (8u − 5)(8u − 7) is negative on (5/8, 7/8). With the exponent 2^(D(n − i)) of
-- 2^(Dn) h(a + v / 2^D) both halves would pass; the emitted leaf test refuses the right one.
private def shifted : Slice I128 := ⟨[35#i128, (-96)#i128, 64#i128], by scalar_tac⟩
private def halves : Slice kernel.DyadicLeaf := ⟨[⟨1#u32, 0#u64⟩, ⟨1#u32, 1#u64⟩], by scalar_tac⟩
#guard match kernel.verify_unit_sign .Positive shifted
    (cert 1#u64 0#usize 0#usize one shifted halves) with
  | ok (.Err (.LeafSign leaf coefficient)) => leaf.val == 1 && coefficient.val == 1
  | _ => false

private def bracketTag : kernel.UnitBracketClaim → Nat
  | .Positive => 1
  | .FirstContact => 2

/-- Refuted by a bracket, with a token naming the claim, the ends and the refuted slice. -/
private def brackets (claim : kernel.UnitBracketClaim) (p : Slice I128)
    (evidence : kernel.UnitSignBracket) : Bool :=
  match kernel.refute_unit_sign_bracket claim p evidence with
  | ok (.Ok w) => bracketTag w.claim == bracketTag claim &&
      w.low.numerator == evidence.low.numerator &&
      w.low.denominator == evidence.low.denominator &&
      w.high.numerator == evidence.high.numerator &&
      w.high.denominator == evidence.high.denominator &&
      w.polynomial.val.map (·.val) == p.val.map (·.val)
  | _ => false

private def ends (scale : U64) (f g : Slice I128) (na da nb db : U64) : kernel.UnitSignBracket :=
  ⟨scale, f, g, ⟨na, da⟩, ⟨nb, db⟩⟩

private def shiftedLow : Slice I128 := ⟨[(-5)#i128, 8#i128], by scalar_tac⟩
private def shiftedHigh : Slice I128 := ⟨[(-7)#i128, 8#i128], by scalar_tac⟩

-- (2u² − 1)² is positive at every rational; its divisor 2u² − 1 brackets √2 / 2 on [0, 1].
#guard brackets .Positive diagonal (ends 1#u64 diagonalRoot diagonalRoot 0#u64 1#u64 1#u64 1#u64)
#guard brackets .FirstContact diagonal
  (ends 1#u64 diagonalRoot diagonalRoot 0#u64 1#u64 1#u64 1#u64)
#guard match kernel.refute_unit_sign_bracket .Positive diagonal
    (ends 1#u64 diagonalRoot diagonalRoot 3#u64 4#u64 1#u64 1#u64) with
  | ok (.Err .SameSign) => true
  | _ => false
#guard match kernel.refute_unit_sign_bracket .Positive diagonal
    (ends 1#u64 diagonalRoot diagonalRoot 1#u64 2#u64 2#u64 4#u64) with
  | ok (.Err .Order) => true
  | _ => false
#guard match kernel.refute_unit_sign_bracket .Positive diagonal
    (ends 2#u64 diagonalRoot diagonalRoot 0#u64 1#u64 1#u64 1#u64) with
  | ok (.Err (.Identity coefficient)) => coefficient.val == 0
  | _ => false

-- The same polynomial (8u − 5)(8u − 7), bracketed by 8u − 5 on [1/2, 3/4].
#guard brackets .Positive shifted (ends 1#u64 shiftedLow shiftedHigh 1#u64 2#u64 3#u64 4#u64)

/-- Accepted by the weighted verifier, with a token naming the claim and the checked slice. -/
private def weightedAccepts (claim : kernel.UnitSignClaim) (p : Slice I128)
    (cert : kernel.UnitWeightedCertificate) : Bool :=
  match kernel.verify_weighted_unit_sign claim p cert with
  | ok (.Ok proof) => claimTag proof.claim == claimTag claim &&
      proof.polynomial.val.map (·.val) == p.val.map (·.val)
  | _ => false

private def zeroWords : Array I128 33#usize := Array.repeat 33#usize 0#i128
private def thirdSquare : Array I128 33#usize :=
  (zeroWords.set 0#usize (-1)#i128).set 1#usize 3#i128
private def nearTerms : Slice kernel.UnitSquareTerm :=
  ⟨[⟨.One, 65536#i128, thirdSquare⟩], by scalar_tac⟩
private def noTerms : Slice kernel.UnitSquareTerm := ⟨[], by scalar_tac⟩
private def endpoint : Slice I128 := ⟨[0#i128, 1#i128, (-2)#i128, 1#i128], by scalar_tac⟩
private def minusOne : Slice I128 := ⟨[(-1)#i128], by scalar_tac⟩
private def wrapSquare : Array I128 33#usize := zeroWords.set 0#usize 18446744073709551617#i128
private def wrapTerms : Slice kernel.UnitSquareTerm :=
  ⟨[⟨.One, 18446744073709551615#i128, wrapSquare⟩], by scalar_tac⟩

-- 4^8 (3u − 1)² + 1 with E = 1 and the one square 3u − 1 of weight 4^8, against ten leaves.
#guard weightedAccepts .Positive near8 ⟨1#i128, 0#usize, 0#usize, one, 1#i128, nearTerms⟩
#guard match kernel.verify_weighted_unit_sign .Positive near8
    ⟨1#i128, 0#usize, 0#usize, one, 0#i128, nearTerms⟩ with
  | ok (.Err .Offset) => true
  | _ => false

-- u (1 − u)² by its wrapper alone, with E = 1 and no square.
#guard weightedAccepts .Nonnegative endpoint ⟨1#i128, 1#usize, 2#usize, one, 1#i128, noTerms⟩

-- A zero S is refused on every claim; the zero polynomial is certified by S = 1, E = 0.
private def zeroRoot : Slice I128 := ⟨[0#i128, 0#i128], by scalar_tac⟩
#guard [(kernel.UnitSignClaim.Nonnegative, 0#usize), (.Positive, 0#usize),
    (.FirstContact, 1#usize)].all fun (claim, beta) =>
  [empty, zeroRoot].all fun root =>
    match kernel.verify_weighted_unit_sign claim empty
        ⟨5#i128, 0#usize, beta, root, 7#i128, noTerms⟩ with
    | ok (.Err (.ClaimShape .Root)) => true
    | _ => false
#guard weightedAccepts .Nonnegative empty ⟨5#i128, 0#usize, 0#usize, one, 0#i128, noTerms⟩
-- A zero S beyond the coefficient cap meets the cap, not the zero scan.
private def longZero : Slice I128 := ⟨List.replicate 34 0#i128, by simp; scalar_tac⟩
#guard match kernel.verify_weighted_unit_sign .Nonnegative empty
    ⟨5#i128, 0#usize, 0#usize, longZero, 0#i128, noTerms⟩ with
  | ok (.Err (.DegreeCap .Root)) => true
  | _ => false

-- The wrapping attack: p = −1, E = 2^64 and (2^64 − 1)(2^64 + 1)². Its right side
-- 2^192 + 2^128 − 1 is congruent to −1 modulo 2^128, so a wrapping 128-bit verifier would
-- accept; the wide word holds it exactly and the identity fails at the constant term.
#guard (18446744073709551617 ^ 2 * 18446744073709551615 + 18446744073709551616) % 2 ^ 128 ==
  2 ^ 128 - 1
#guard match kernel.verify_weighted_unit_sign .Nonnegative minusOne
    ⟨1#i128, 0#usize, 0#usize, one, 18446744073709551616#i128, wrapTerms⟩ with
  | ok (.Err (.Identity coefficient)) => coefficient.val == 0
  | _ => false

end Navier.UnitSignCapture
