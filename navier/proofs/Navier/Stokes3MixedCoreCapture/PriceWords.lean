import Batteries.Data.Nat.Basic

/-! Integer formulas for the admitted fixed-fixture Q40 price words. -/

namespace Navier.MixedCorePriceWords

abbrev Vec := Int × Int × Int

def add (a b : Vec) : Vec := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def neg (a : Vec) : Vec := (-a.1, -a.2.1, -a.2.2)

def wave (a : Vec) : Vec := (15 * a.1, 10 * a.2.1, 6 * a.2.2)

def dot (a b : Vec) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def ceilDiv (numerator denominator : Int) : Int :=
  (numerator + denominator - 1) / denominator

def ceilRoot (n : Int) : Int :=
  let f : Int := Int.ofNat n.toNat.sqrt
  if f ^ 2 < n then f + 1 else f

def projectedWord (input source : Vec) : Int :=
  let q := dot input input
  let gram := dot source source * q - (dot source input) ^ 2
  ceilRoot (ceilDiv (gram * 2 ^ 32) q)

def sincWords (a n d : Int) : Int × Int :=
  let num := d * 100000
  let den := Int.ofNat a.natAbs * n * 314159
  if den ≤ num then (1, 1) else (num, den)

def termWord (input source amplitude : Vec) : Int :=
  let shifted := add input source
  let output := wave shifted
  let q := dot output output
  if q = 0 then 0 else
    let p := projectedWord (wave input) (wave source)
    let y := sincWords shifted.2.1 4 15
    let z := sincWords shifted.2.2 6 25
    let magnitude := Int.ofNat (dot output amplitude).natAbs
    let numerator := ((48 * y.1 * z.1) * magnitude) * (p * 2 ^ 40)
    let denominator := (25 * y.2 * z.2 * 400) * (q * 2 ^ 16)
    ceilDiv numerator denominator

def pairWord (input source amplitude : Vec) : Int :=
  termWord input (neg source) amplitude + termWord input source amplitude

def mixedWord (input : Vec) : Int :=
  (pairWord input (1, 1, 1) (20, -60, 50) +
    pairWord input (1, -1, 2) (10, 45, 25)) +
  pairWord input (2, 1, -1) (8, -12, 20)

end Navier.MixedCorePriceWords
