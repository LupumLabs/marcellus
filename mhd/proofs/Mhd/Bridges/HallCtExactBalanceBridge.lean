import Mhd.Bridges.HallCtExactBalanceScalar
import Mhd.Hall.ExactBalanceSolverModel

/-! Correspondence between the Hall-CT modular replay and the signed energy defect. -/

namespace Mhd.HallCtExactBalanceBridge

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallCtExactBalance.hall_ct_energy_replay
open Mhd.HallCtExactBalanceScalar
open Mhd.Hall.ExactBalanceSolverModel
open scoped BigOperators

private theorem bind_ok_iff {α β : Type} {action : Result α}
    {next : α → Result β} {out : β} :
    (do let a ← action; next a) = .ok out ↔
      ∃ a, action = .ok a ∧ next a = .ok out := by
  cases action <;> simp

private theorem add_val {x y z : I64} (h : x + y = Result.ok z) :
    z.val = x.val + y.val := by
  have hs := IScalar.add_equiv x y
  rw [h] at hs
  exact hs.2.1

private theorem sub_val {x y z : I64} (h : x - y = Result.ok z) :
    z.val = x.val - y.val := by
  have hs := IScalar.sub_equiv x y
  rw [h] at hs
  exact hs.2.1

private theorem mul_val {x y z : I64} (h : x * y = Result.ok z) :
    z.val = x.val * y.val := by
  change IScalar.mul x y = .ok z at h
  have hs := IScalar.mul_equiv x y
  rw [h] at hs
  exact hs.2.2.1

private theorem widened_val (x : I32) : (IScalar.cast .I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I64 x (by decide)

private theorem bound_fits_spec {base bound hx hy hz : I32}
    (h : kernel.bound_fits base bound hx hy hz = .ok true) :
    base.val ≤ 0 ∧ 2 - 11 * base.val + 3 * (hx.val + hy.val + hz.val) + bound.val ≤ 128 := by
  simp only [kernel.bound_fits, lift, bind_tc_ok, bind_ok_iff] at h
  obtain ⟨_, hxy, _, hvol, _, hp, _, hshift, _, hcube, _, hsc, _, htotal, h⟩ := h
  split at h
  · rename_i hbase
    refine ⟨hbase, ?_⟩
    simp only [ok.injEq, decide_eq_true_eq] at h
    have hupper := show _ ≤ (128 : ℤ) from h
    rwa [add_val htotal, add_val hsc, mul_val hcube, sub_val hshift, mul_val hp,
      add_val hvol, add_val hxy, widened_val, widened_val, widened_val, widened_val, widened_val]
      at hupper
  · simp at h

private theorem accept_spec {r : U128} {base bound hx hy hz : I32}
    (h : kernel.accept r base bound hx hy hz = .ok true) :
    r = 0#u128 ∧ base.val ≤ 0 ∧
      2 - 11 * base.val + 3 * (hx.val + hy.val + hz.val) + bound.val ≤ 128 := by
  unfold kernel.accept at h
  split at h
  · exact ⟨‹r = 0#u128›, bound_fits_spec h⟩
  · simp at h

private theorem lift128_two : lift128 2#u128 = 2 := by
  change ((2 : ℕ) : Mod128) = 2
  norm_num

/-- The adapter calls these leaves with the aligned words for one site and axis.
The backward indices and four signed curls are those used in the energy ledger. -/
def replayAxis {n : ℕ} (x : Inputs U128 n) (one : U128) (q : Fin n) (a : Axis) :
    Result U128 := do
  let j := jAxis a
  let k := kAxis a
  let v2 ← kernel.volume_squared (x.spacing 0) (x.spacing 1) (x.spacing 2)
  let ohmic ← kernel.ohmic_scale one x.timestep x.resistivity
  let ha ← kernel.square (x.spacing a)
  let hj ← kernel.square (x.spacing j)
  let hk ← kernel.square (x.spacing k)
  let dj ← kernel.backward_jump (x.before q k) (x.after q k)
    (x.before (x.backward q j) k) (x.after (x.backward q j) k)
  let dk ← kernel.backward_jump (x.before q j) (x.after q j)
    (x.before (x.backward q k) j) (x.after (x.backward q k) j)
  kernel.axis_residue ⟨one, v2, x.timestep, ohmic, ha, hj, hk⟩
    ⟨x.before q a, x.after q a,
      (x.external q a 0, x.external q a 1, x.external q a 2, x.external q a 3), dj, dk⟩

private theorem replayAxis_spec {n : ℕ} (x : Inputs U128 n) (one : U128) (q : Fin n) (a : Axis) :
    ∃ r, replayAxis x one q a = .ok r ∧
      lift128 r = axisResidue (x.map lift128) (lift128 one) q a := by
  unfold replayAxis kernel.axis_residue kernel.ohmic_term kernel.work_term
    kernel.volume_squared kernel.square kernel.ohmic_scale kernel.backward_jump
  refine ⟨_, rfl, ?_⟩
  simp only [lift128_wrapping_add, lift128_wrapping_sub, lift128_wrapping_mul, lift128_two]
  simp only [axisResidue, workTerm, ohmicTerm, Inputs.map, midpointSum, externalCurl, volume,
    Fin.sum_univ_four, pow_two]
  ring

private theorem add_residue_spec (sum term : U128) :
    ∃ r, kernel.add_residue sum term = .ok r ∧ lift128 r = lift128 sum + lift128 term := by
  exact ⟨_, rfl, lift128_wrapping_add _ _⟩

/-- The complete site-major accumulation uses the three axes of every site once. -/
def replaySites {n : ℕ} (x : Inputs U128 n) (one : U128) :
    List (Fin n) → U128 → Result U128
  | [], sum => .ok sum
  | q :: qs, sum => do
    let r0 ← replayAxis x one q 0
    let s0 ← kernel.add_residue sum r0
    let r1 ← replayAxis x one q 1
    let s1 ← kernel.add_residue s0 r1
    let r2 ← replayAxis x one q 2
    let s2 ← kernel.add_residue s1 r2
    replaySites x one qs s2

private theorem replaySites_spec {n : ℕ} (x : Inputs U128 n) (one : U128)
    (sites : List (Fin n)) (sum : U128) :
    ∃ r, replaySites x one sites sum = .ok r ∧ lift128 r = lift128 sum +
      (sites.map (fun q => ∑ a, axisResidue (x.map lift128) (lift128 one) q a)).sum := by
  induction sites generalizing sum with
  | nil => exact ⟨sum, rfl, by simp⟩
  | cons q qs ih =>
    obtain ⟨r0, e0, h0⟩ := replayAxis_spec x one q 0
    obtain ⟨r1, e1, h1⟩ := replayAxis_spec x one q 1
    obtain ⟨r2, e2, h2⟩ := replayAxis_spec x one q 2
    obtain ⟨s0, es0, hs0⟩ := add_residue_spec sum r0
    obtain ⟨s1, es1, hs1⟩ := add_residue_spec s0 r1
    obtain ⟨s2, es2, hs2⟩ := add_residue_spec s1 r2
    obtain ⟨r, er, hr⟩ := ih s2
    refine ⟨r, ?_, ?_⟩
    · simp only [replaySites, e0, e1, e2, es0, es1, es2, er, bind_tc_ok]
    · simp only [hr, hs2, hs1, hs0, h2, h1, h0, List.map_cons, List.sum_cons,
        Fin.sum_univ_three, add_assoc]

def replayAll {n : ℕ} (x : Inputs U128 n) (one : U128) : Result U128 :=
  replaySites x one (List.ofFn id) 0#u128

theorem replayAll_spec {n : ℕ} {x : Inputs U128 n} {one r : U128}
    (h : replayAll x one = .ok r) :
    lift128 r = Mhd.Hall.ExactBalanceSolverModel.residue (x.map lift128) (lift128 one) := by
  obtain ⟨r', hr', hr⟩ := replaySites_spec x one (List.ofFn id) 0#u128
  rw [replayAll, hr'] at h
  cases h
  simpa [List.map_ofFn, List.sum_ofFn, Mhd.Hall.ExactBalanceSolverModel.residue, lift128_zero] using hr


/-- The word read by the replay comes from decoding and aligning the actual binary64 bits. -/
def AlignedWord (base : I32) (bits : U64) (word : U128) : Prop :=
  ∃ d, scalar.decode bits = .ok (some d) ∧ scalar.residue d base = .ok (some word)

/-- The adapter traverses the same endpoint, geometry, and external-curl inputs as the energy
reducer. The backward lookup is retained from the same periodic model. -/
structure AlignedInputs {n : ℕ} (base : I32) (bits : Inputs U64 n)
    (words : Inputs U128 n) : Prop where
  spacing : ∀ a, AlignedWord base (bits.spacing a) (words.spacing a)
  before : ∀ q a, AlignedWord base (bits.before q a) (words.before q a)
  after : ∀ q a, AlignedWord base (bits.after q a) (words.after q a)
  external : ∀ q a i, AlignedWord base (bits.external q a i) (words.external q a i)
  timestep : AlignedWord base bits.timestep words.timestep
  resistivity : AlignedWord base bits.resistivity words.resistivity
  backward : words.backward = bits.backward

private theorem grid_integer_exists {base : I32} {bits : U64} {word : U128}
    (h : AlignedWord base bits word) :
    ∃ z : ℤ, binary64Value bits = (z : ℝ) * (2 : ℝ) ^ base.val ∧ lift128 word = (z : Mod128) := by
  obtain ⟨_, hd, hr⟩ := h
  obtain ⟨z, hval, hword⟩ := residue_spec hr
  exact ⟨z, (decode_spec hd).2.symm.trans hval, hword⟩

private noncomputable def gridInteger {base : I32} {bits : U64} {word : U128}
    (h : AlignedWord base bits word) : ℤ := Classical.choose (grid_integer_exists h)

private theorem gridInteger_value {base : I32} {bits : U64} {word : U128}
    (hbase : base.val ≤ 0) (h : AlignedWord base bits word) :
    (gridInteger h : ℝ) / (inverseQuantum base.val : ℝ) = binary64Value bits := by
  have hval := (Classical.choose_spec (grid_integer_exists h)).1
  change binary64Value bits = (gridInteger h : ℝ) * (2 : ℝ) ^ base.val at hval
  rw [inverseQuantum_cast hbase, zpow_neg, div_eq_mul_inv, inv_inv, ← hval]

private theorem gridInteger_word {base : I32} {bits : U64} {word : U128}
    (h : AlignedWord base bits word) :
    (gridInteger h : Mod128) = lift128 word :=
  (Classical.choose_spec (grid_integer_exists h)).2.symm

private noncomputable def gridInputs {n : ℕ} {base : I32} {bits : Inputs U64 n}
    {words : Inputs U128 n} (h : AlignedInputs base bits words) : Inputs ℤ n where
  spacing a := gridInteger (h.spacing a)
  before q a := gridInteger (h.before q a)
  after q a := gridInteger (h.after q a)
  external q a i := gridInteger (h.external q a i)
  timestep := gridInteger h.timestep
  resistivity := gridInteger h.resistivity
  backward := bits.backward

private theorem gridInputs_physical {n : ℕ} {base : I32} {bits : Inputs U64 n}
    {words : Inputs U128 n} (hbase : base.val ≤ 0) (h : AlignedInputs base bits words) :
    physical (α := ℝ) (gridInputs h) (inverseQuantum base.val) = bits.map binary64Value := by
  rw [physical_eq_map]
  unfold Inputs.map gridInputs
  congr
  · funext a; exact gridInteger_value hbase (h.spacing a)
  · funext q a; exact gridInteger_value hbase (h.before q a)
  · funext q a; exact gridInteger_value hbase (h.after q a)
  · funext q a i; exact gridInteger_value hbase (h.external q a i)
  · exact gridInteger_value hbase h.timestep
  · exact gridInteger_value hbase h.resistivity

private theorem gridInputs_words {n : ℕ} {base : I32} {bits : Inputs U64 n}
    {words : Inputs U128 n} (h : AlignedInputs base bits words) :
    (gridInputs h).map (Int.castRingHom Mod128) = words.map lift128 := by
  unfold Inputs.map gridInputs
  rw [← h.backward]
  congr
  · funext a; exact gridInteger_word (h.spacing a)
  · funext q a; exact gridInteger_word (h.before q a)
  · funext q a; exact gridInteger_word (h.after q a)
  · funext q a i; exact gridInteger_word (h.external q a i)
  · exact gridInteger_word h.timestep
  · exact gridInteger_word h.resistivity

private theorem one_on_grid {base : I32} {one : U128} (hbase : base.val ≤ 0)
    (h : scalar.residue ⟨1#i64, 0#i32⟩ base = .ok (some one)) :
    lift128 one = (inverseQuantum base.val : Mod128) := by
  obtain ⟨z, hval, hword⟩ := residue_spec h
  have hrepr : represented ⟨1#i64, 0#i32⟩ = 1 := by
    change ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (0 : ℤ) = 1
    norm_num
  have hQ : 0 < ((inverseQuantum base.val : ℤ) : ℝ) := by
    rw [inverseQuantum_cast hbase]
    exact zpow_pos (by norm_num) _
  have hz : (z : ℝ) = (inverseQuantum base.val : ℝ) := by
    calc
      (z : ℝ) = (z : ℝ) * (2 : ℝ) ^ base.val * (inverseQuantum base.val : ℝ) := by
        rw [inverseQuantum_cast hbase, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel,
          zpow_zero, mul_one]
      _ = (inverseQuantum base.val : ℝ) := by rw [← hval, hrepr, one_mul]
  rw [hword, show z = inverseQuantum base.val by exact_mod_cast hz]

/-- The fallback accepts the exact signed Hall-CT balance, using the outward enclosure
produced by the energy reducer for these same inputs. The dyadic enclosure is derived
from the solver's bound mantissa and binary power. -/
theorem solver_acceptance_implies_balance {n : ℕ} {base power enclosureUpper : I32}
    {mantissa : U64} {bits : Inputs U64 n} {words : Inputs U128 n}
    {one total : U128} {geometry : Axis → scalar.Dyadic} {geometryUpper : Axis → I32}
    {enclosure : scalar.Dyadic}
    (align : AlignedInputs base bits words)
    (hone : scalar.residue ⟨1#i64, 0#i32⟩ base = .ok (some one))
    (hgeometry : ∀ a, scalar.decode (bits.spacing a) = .ok (some (geometry a)))
    (hgeometryUpper : ∀ a, scalar.upper_exponent (geometry a) = .ok (some (geometryUpper a)))
    (hdecodeEnclosure : scalar.decode_scaled mantissa power = .ok (some enclosure))
    (henclosureUpper : scalar.upper_exponent enclosure = .ok (some enclosureUpper))
    (houtward : |defect (bits.map binary64Value)| ≤ binary64Value mantissa * (2 : ℝ) ^ power.val)
    (hreplay : replayAll words one = .ok total)
    (haccept : kernel.accept total base enclosureUpper (geometryUpper 0) (geometryUpper 1)
      (geometryUpper 2) = .ok true) :
    defect (bits.map binary64Value) = 0 := by
  obtain ⟨hzero, hbase, hbound⟩ := accept_spec haccept
  have hp := gridInputs_physical hbase align
  have hwords := gridInputs_words align
  have hsum := replayAll_spec hreplay
  rw [hzero, lift128_zero, ← hwords, one_on_grid hbase hone] at hsum
  rw [← hp]
  apply defect_eq_zero_of_dyadic_replay (gridInputs align) hbase
    (spacingUpper := fun a => (geometryUpper a).val)
    (enclosureUpper := enclosureUpper.val) (enclosure := represented enclosure)
  · intro a
    rw [hp]
    change 0 < binary64Value (bits.spacing a)
    rw [← (decode_spec (hgeometry a)).2]
    exact (upper_exponent_spec (hgeometryUpper a)).1
  · intro a
    rw [hp]
    change binary64Value (bits.spacing a) ≤ (2 : ℝ) ^ (geometryUpper a).val
    rw [← (decode_spec (hgeometry a)).2]
    exact (upper_exponent_spec (hgeometryUpper a)).2.le
  · simpa only [hp, (decode_scaled_spec hdecodeEnclosure).2] using houtward
  · exact (upper_exponent_spec henclosureUpper).2
  · exact hbound
  · exact hsum.symm

end Mhd.HallCtExactBalanceBridge
