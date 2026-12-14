import Navier.Stokes3Analytic.Observation.AbsolutePatchReplayRadix

/-! A successful captured replay of the complete endpoint groups encloses physical traction.
The producer supplies the correspondence of its exact rational encoding and fixed endpoints. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchReplayLink

open Aeneas Aeneas.Std Result NavierAbsolutePatchReplayCapture
open Navier.AbsolutePatchReplayCapture
open AbsolutePatchExpansion AbsolutePatchEnclosure AbsolutePatchReplayRadix
open scoped BigOperators

noncomputable section

local instance : DecidableEq Term := Classical.decEq _

def fiber (R : Reference) (G : Geometry) (k : Key) : Finset Term :=
  (terms R G).filter fun t => key R G t = k

/-- The exact rational encoding lists each nonzero term in a fiber once. Zeros may be dropped. -/
structure MergeInput (R : Reference) (G : Geometry) (j : Fin 3) (k : Key) where
  entries : List Term
  distinct : entries.Nodup
  fromFiber : entries.toFinset ⊆ fiber R G k
  covered : ∀ t ∈ fiber R G k, coefficient R G j t ≠ 0 → t ∈ entries
  denominator : ℕ
  positive : 0 < denominator
  width : ℕ
  digits : Fin entries.length → Fin width → ℤ
  columns : Fin width → SingleReplay
  encoding : ∀ i, (columns i).words = List.ofFn (fun t => digits t i)
  point : ∀ i, (columns i).group.lower.val = 1 ∧ (columns i).group.upper.val = 1
  exactScale : ∀ t, (readDigits (digits t) : ℝ) =
    (denominator : ℝ) * coefficient R G j (entries.get t)

theorem MergeInput.correct {R : Reference} {G : Geometry} {j : Fin 3} {k : Key}
    (input : MergeInput R G j k) :
    (readDigits (fun i => (input.columns i).output.1.val) : ℝ) =
      (input.denominator : ℝ) * groupCoefficient R G j k := by
  rw [merge_decodes input.digits input.columns input.encoding input.point _
    (fun i => coefficient R G j (input.entries.get i)) input.exactScale]
  congr 1
  have encode : (List.ofFn fun i : Fin input.entries.length =>
      coefficient R G j (input.entries.get i)) = input.entries.map (coefficient R G j) := by
    change List.ofFn (coefficient R G j ∘ input.entries.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [← List.sum_ofFn, encode, ← List.sum_toFinset _ input.distinct]
  exact Finset.sum_subset input.fromFiber fun t ht missing => by
    by_contra nonzero
    exact missing (List.mem_toFinset.mpr (input.covered t ht nonzero))

/-- The same-sign digits are those of the already merged numerator. Products get directed
Q48 endpoints only after the exact sum for the key has been reconstructed. -/
structure GroupInput (R : Reference) (G : Geometry) (j : Fin 3) (k : Key)
    (roundedLo roundedHi : ℤ) where
  merge : MergeInput R G j k
  width : ℕ
  digits : Fin width → ℤ
  calls : Fin width → SingleReplay
  merged : readDigits digits = readDigits (fun i => (merge.columns i).output.1.val)
  sign : (∀ i, 0 ≤ digits i) ∨ (∀ i, digits i ≤ 0)
  lo : ℤ
  hi : ℤ
  character : (lo : ℝ) ≤ 2 ^ 48 * value k ∧ 2 ^ 48 * value k ≤ (hi : ℝ)
  encoded : ∀ i, (calls i).words = [digits i]
  bounds : ∀ i, (calls i).group.lower.val = lo ∧ (calls i).group.upper.val = hi
  roundedLower : (roundedLo : ℝ) * merge.denominator ≤
    (readDigits (fun i => (calls i).output.1.val) : ℝ)
  roundedUpper : (readDigits (fun i => (calls i).output.2.val) : ℝ) ≤
    (roundedHi : ℝ) * merge.denominator

theorem GroupInput.correct {R : Reference} {G : Geometry} {j : Fin 3} {k : Key}
    {lo hi : ℤ} (input : GroupInput R G j k lo hi) :
    (lo : ℝ) / 2 ^ 48 ≤ groupCoefficient R G j k * value k ∧
      groupCoefficient R G j k * value k ≤ (hi : ℝ) / 2 ^ 48 := by
  exact product_decodes input.digits input.calls _ _ _ _ (by exact_mod_cast input.merge.positive)
    (by positivity) (by rw [input.merged, input.merge.correct]) input.lo input.hi lo hi
    input.character input.encoded input.bounds input.sign input.roundedLower input.roundedUpper

/-- The arithmetic path that skips evaluation of an exactly cancelled character. -/
theorem cancelled_of_replay {R : Reference} {G : Geometry} {j : Fin 3} {k : Key}
    (input : MergeInput R G j k)
    (zero : readDigits (fun i => (input.columns i).output.1.val) = 0) :
    groupCoefficient R G j k * value k = 0 := by
  have decoded := input.correct
  rw [zero, Int.cast_zero, eq_comm, mul_eq_zero] at decoded
  rcases decoded with zeroDen | cancelled
  · exact False.elim ((Nat.cast_ne_zero.mpr input.positive.ne') zeroDen)
  · rw [cancelled, zero_mul]

/-- One unit replay row per rounded group. The key order is immaterial to the
physical evaluation, but it cannot omit a live fiber or duplicate a key. -/
structure ComponentInput (R : Reference) (G : Geometry) (j : Fin 3) where
  keys : List Key
  distinct : keys.Nodup
  fromExpansion : keys.toFinset ⊆ groupKeys R G
  coverage : ∀ k ∈ groupKeys R G, groupCoefficient R G j k ≠ 0 → k ∈ keys
  lo : Key → ℤ
  hi : Key → ℤ
  groups : Slice replay.ReplayGroup
  terms : Slice replay.ReplayTerm
  output : I128 × I128
  unitGroups : ∀ group ∈ groups.val, group.terms.val = 1
  unitTerms : ∀ term ∈ terms.val, term.coefficient.val = 1
  lower : groups.val.map (fun group => group.lower.val) = keys.map lo
  upper : groups.val.map (fun group => group.upper.val) = keys.map hi
  leaf : ∀ k ∈ keys, Nonempty (GroupInput R G j k (lo k) (hi k)) ∨
    (∃ input : MergeInput R G j k,
      readDigits (fun i => (input.columns i).output.1.val) = 0 ∧ lo k = 0 ∧ hi k = 0)
  accepted : replay.replay terms groups = ok (some output)

theorem ComponentInput.enclosed {R : Reference} {G : Geometry} {j : Fin 3}
    (input : ComponentInput R G j) :
    (input.output.1.val : ℝ) / 2 ^ 48 ≤ (R.traction G j).re ∧
      (R.traction G j).re ≤ (input.output.2.val : ℝ) / 2 ^ 48 := by
  obtain ⟨lower, upper⟩ :=
    replay_unit_runs_accepted input.unitTerms input.unitGroups input.accepted
  rw [input.lower] at lower
  rw [input.upper] at upper
  have traction : (R.traction G j).re =
      ∑ k ∈ input.keys.toFinset, groupCoefficient R G j k * value k := by
    rw [traction_eq_grouped]
    symm
    refine Finset.sum_subset input.fromExpansion fun k hk missing => ?_
    have zero : groupCoefficient R G j k = 0 := by
      by_contra nonzero
      exact missing (List.mem_toFinset.mpr (input.coverage k hk nonzero))
    rw [zero, zero_mul]
  have bounds (k : Key) (hk : k ∈ input.keys.toFinset) :
      (input.lo k : ℝ) / 2 ^ 48 ≤ groupCoefficient R G j k * value k ∧
        groupCoefficient R G j k * value k ≤ (input.hi k : ℝ) / 2 ^ 48 := by
    rcases input.leaf k (List.mem_toFinset.mp hk) with leaf | ⟨merge, zero, lo, hi⟩
    · obtain ⟨group⟩ := leaf
      exact group.correct
    · simp [cancelled_of_replay merge zero, lo, hi]
  rw [traction, lower, upper, ← List.sum_toFinset _ input.distinct, ← List.sum_toFinset _ input.distinct,
    Int.cast_sum, Int.cast_sum, Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun k hk => (bounds k hk).1,
    Finset.sum_le_sum fun k hk => (bounds k hk).2⟩

theorem physical_of_replay (R : Reference) (G : Geometry) (j : Fin 3)
    (input : ComponentInput R G j) :
    let v := Physical.physicalTrue R.nu R.L (G.patch R.L) R.velocity
      (Pressure.pressure R.L R.velocity R.velocity + R.f)
    (input.output.1.val : ℝ) / 2 ^ 48 ≤ (v j).re ∧
      (v j).re ≤ (input.output.2.val : ℝ) / 2 ^ 48 := by
  simpa only [physical_eq_traction] using input.enclosed

/-- Use the existing Fourier traction difference bound in its complex Euclidean norm. -/
theorem target_of_replay (R : Reference) (G : Geometry) (input : ∀ j, ComponentInput R G j)
    (target : EuclideanSpace ℂ (Fin 3)) (radius : ℝ)
    (bridge : ‖target - R.traction G‖ ≤ radius) :
    let lo := fun j => ((input j).output.1.val : ℝ) / 2 ^ 48
    let hi := fun j => ((input j).output.2.val : ℝ) / 2 ^ 48
    ‖Reality.re target - midpoint lo hi‖ ≤ radius + Real.sqrt (radiusSquared lo hi) :=
  target_distance_le_of_complex_bridge R G _ _ (fun j => (input j).enclosed) target radius bridge

end

end Navier.Stokes3Analytic.Observation.AbsolutePatchReplayLink

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchReplayLink.physical_of_replay'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchReplayLink.physical_of_replay

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchReplayLink.target_of_replay'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchReplayLink.target_of_replay
