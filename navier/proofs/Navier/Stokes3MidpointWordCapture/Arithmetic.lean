import Navier.Stokes3SignedNormalCapture.WeightArithmetic
import Navier.Stokes3PiPilot.Smoke

/-! The exact loss of the original modular Q64 floor and its wrapped sums. -/

namespace Navier.Stokes3MidpointWordCapture

open Aeneas Aeneas.Std Result
open NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row (word)
open Navier.Stokes3PiPilot (word_modular_floor)
open Navier.Stokes3SignedNormalCapture (RoundedTurn)

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

noncomputable section

/-- After removing whole turns, the decoded word is below the exact turn by
strictly fewer than `units` steps of the Q64 lattice. -/
def Displaced (units : ℕ) (w : U64) (turn : ℝ) : Prop :=
  ∃ wraps : ℤ, 0 ≤ turn - (wraps : ℝ) - (w.val : ℝ) / 2 ^ 64 ∧
    turn - (wraps : ℝ) - (w.val : ℝ) / 2 ^ 64 < (units : ℝ) / 2 ^ 64


/-- A successful native floor loses less than one Q64 unit, including for a
negative integer multiplier and a negative unwrapped input turn. -/
theorem word_displaced (k : I128) (n d : U64) (positive : 0 < d.val)
    {out : U64} (actual : word k n d = ok out) :
    Displaced 1 out ((k.val : ℝ) * (n.val : ℝ) / (d.val : ℝ)) := by
  let divisor := (d.val : ℤ)
  let remainder := (k.val % divisor).toNat
  let product := remainder * n.val
  let residue := product % d.val
  let wraps := (k.val / divisor) * (n.val : ℤ) + ((product / d.val : ℕ) : ℤ)
  obtain ⟨w, called, value⟩ := word_modular_floor k n d positive
  have same := Result.ok.inj (called.symm.trans actual)
  subst w
  change out.val = residue * 2 ^ 64 / d.val at value
  have K : (remainder : ℤ) + divisor * (k.val / divisor) = k.val := by
    rw [show (remainder : ℤ) = k.val % divisor from Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by dsimp [divisor]; omega))]
    exact Int.emod_add_mul_ediv _ _
  have R : (residue : ℤ) + divisor * ((product / d.val : ℕ) : ℤ) = (remainder : ℤ) * (n.val : ℤ) := by
    have division := Nat.mod_add_div product d.val
    change residue + d.val * (product / d.val) = remainder * n.val at division
    have integerDivision := congrArg (fun size : ℕ => (size : ℤ)) division
    simpa only [divisor, Int.natCast_add, Int.natCast_mul] using integerDivision
  have integerValue : k.val * (n.val : ℤ) = divisor * wraps + (residue : ℤ) := by
    unfold wraps
    calc
      _ = ((remainder : ℤ) + divisor * (k.val / divisor)) * (n.val : ℤ) := by rw [K]
      _ = divisor * ((k.val / divisor) * (n.val : ℤ)) + (remainder : ℤ) * (n.val : ℤ) := by ring
      _ = _ := by rw [← R]; ring
  have realValue : (k.val : ℝ) * (n.val : ℝ) = (d.val : ℝ) * (wraps : ℝ) + (residue : ℝ) := by
    exact_mod_cast integerValue
  have dPositive : 0 < (d.val : ℝ) := by exact_mod_cast positive
  have periodPositive : (0 : ℝ) < 2 ^ 64 := by positivity
  have reduced : (k.val : ℝ) * (n.val : ℝ) / (d.val : ℝ) - (wraps : ℝ) =
      (residue : ℝ) / (d.val : ℝ) := by
    rw [realValue, add_div, mul_comm (d.val : ℝ), mul_div_cancel_right₀ _ dPositive.ne']
    ring
  have low : out.val * d.val ≤ residue * 2 ^ 64 := by
    rw [value]
    exact Nat.div_mul_le_self _ _
  have high : residue * 2 ^ 64 < (out.val + 1) * d.val := by
    apply (Nat.div_lt_iff_lt_mul positive).mp
    rw [← value]
    exact Nat.lt_succ_self _
  have lowReal : (out.val : ℝ) / 2 ^ 64 ≤ (residue : ℝ) / (d.val : ℝ) :=
    (div_le_div_iff₀ periodPositive dPositive).2 (by exact_mod_cast low)
  have highReal : (residue : ℝ) / (d.val : ℝ) < ((out.val : ℝ) + 1) / 2 ^ 64 :=
    (div_lt_div_iff₀ dPositive periodPositive).2 (by exact_mod_cast high)
  rw [add_div] at highReal
  exact ⟨wraps, by rw [reduced]; exact sub_nonneg.mpr lowReal,
    by rw [reduced, Nat.cast_one]; linarith⟩

/-- The native wrapping addition contributes a whole turn and introduces no
new Q64 displacement. -/
theorem displaced_add {a b : ℕ} {x y : U64} {tx ty : ℝ}
    (left : Displaced a x tx) (right : Displaced b y ty) :
    Displaced (a + b) (core.num.U64.wrapping_add x y) (tx + ty) := by
  obtain ⟨qx, loX, hiX⟩ := left
  obtain ⟨qy, loY, hiY⟩ := right
  let winding := (x.val + y.val) / 2 ^ 64
  have partition : (core.num.U64.wrapping_add x y).val + (2 : ℕ) ^ 64 * winding = x.val + y.val := by
    rw [core.num.U64.wrapping_add_val_eq, UScalar.size_UScalarTyU64,
      show U64.size = (2 : ℕ) ^ 64 by norm_num [U64.size, U64.numBits, UScalarTy.numBits]]
    exact Nat.mod_add_div _ _
  have castPartition : ((core.num.U64.wrapping_add x y).val : ℝ) + (2 : ℝ) ^ 64 * winding =
      (x.val : ℝ) + y.val := by exact_mod_cast partition
  have wordSum : ((core.num.U64.wrapping_add x y).val : ℝ) / 2 ^ 64 =
      (x.val : ℝ) / 2 ^ 64 + (y.val : ℝ) / 2 ^ 64 - (winding : ℝ) := by
    apply (div_eq_iff (by positivity : (2 : ℝ)^64 ≠ 0)).2
    rw [sub_mul, add_mul, div_mul_cancel₀ _ (by positivity : (2 : ℝ)^64 ≠ 0),
      div_mul_cancel₀ _ (by positivity : (2 : ℝ)^64 ≠ 0)]
    linarith
  refine ⟨qx + qy + (winding : ℤ), ?_⟩
  have combine : tx + ty - ((qx + qy + (winding : ℤ) : ℤ) : ℝ) -
      ((core.num.U64.wrapping_add x y).val : ℝ) / 2 ^ 64 =
      (tx - (qx : ℝ) - (x.val : ℝ) / 2 ^ 64) + (ty - (qy : ℝ) - (y.val : ℝ) / 2 ^ 64) := by
    rw [wordSum]
    push_cast
    ring
  rw [combine, Nat.cast_add, add_div]
  exact ⟨add_nonneg loX loY, add_lt_add hiX hiY⟩

/-- A five-floor midpoint and a three-floor original turn fit the existing
cosine enclosure's eight-step budget. -/
theorem midpoint_plus_original {midpoint original : U64} {physicalTurn rawTurn : ℝ}
    (physical : Displaced 5 midpoint physicalTurn) (raw : Displaced 3 original rawTurn) :
    RoundedTurn (core.num.U64.wrapping_add midpoint original) (physicalTurn + rawTurn) := by
  obtain ⟨wraps, low, high⟩ := displaced_add physical raw
  exact ⟨wraps, by rw [abs_of_nonneg low]; exact high.le⟩

/-- The three actual once-rounded phase words use the original primary seed
turns. The raw-phase caller must supply their exact wrapping join. -/
theorem primary_phase_from_words (x y z : I32) (a b c original : U64)
    (first : word (core.convert.num.FromI128I32.from x) 1#u64 7#u64 = ok a)
    (second : word (core.convert.num.FromI128I32.from y) 2#u64 9#u64 = ok b)
    (third : word (core.convert.num.FromI128I32.from z) 3#u64 11#u64 = ok c)
    (joined : original = core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) c) :
    Displaced 3 original ((x.val : ℝ) * (1 / 7) + (y.val : ℝ) * (2 / 9) + (z.val : ℝ) * (3 / 11)) := by
  have ha := word_displaced _ _ _ (by decide : 0 < (7#u64).val) first
  have hb := word_displaced _ _ _ (by decide : 0 < (9#u64).val) second
  have hc := word_displaced _ _ _ (by decide : 0 < (11#u64).val) third
  rw [joined]
  simpa only [core.convert.num.FromI128I32.from_val_eq, mul_div_assoc,
    show (1#u64).val = 1 by decide, show (2#u64).val = 2 by decide, show (3#u64).val = 3 by decide,
    show (7#u64).val = 7 by decide, show (9#u64).val = 9 by decide, show (11#u64).val = 11 by decide,
    Nat.cast_one, Nat.cast_ofNat] using displaced_add (displaced_add ha hb) hc

end
end Navier.Stokes3MidpointWordCapture

/-- info: 'Navier.Stokes3MidpointWordCapture.word_displaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.word_displaced

/-- info: 'Navier.Stokes3MidpointWordCapture.displaced_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.displaced_add

/-- info: 'Navier.Stokes3MidpointWordCapture.midpoint_plus_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.midpoint_plus_original

/-- info: 'Navier.Stokes3MidpointWordCapture.primary_phase_from_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.primary_phase_from_words
