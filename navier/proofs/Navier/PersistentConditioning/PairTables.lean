import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.DeriveFintype

/-!
# Adaptive selection with identical pair tables

This control uses three prefix meshes and two terminal meshes. The four
requests observe the same material atom. The reported prefix selects both the
terminal partition and the accepting cell. Calibration is on the five fixed
coordinate meshes before any reports are observed.
-/

namespace Navier.PersistentConditioning.PairTables

open scoped BigOperators

/-- The three reports made before enabling detection. -/
structure Prefix where
  x1 : Bool
  x2 : Bool
  x3 : Bool
  deriving DecidableEq, Fintype

def Prefix.parity (p : Prefix) : Bool := Bool.xor p.x2 p.x3

/-- A vertex of the five-dimensional Boolean cube. -/
structure Atom where
  bits : Prefix
  z0 : Bool
  z1 : Bool
  deriving DecidableEq, Fintype

inductive Mesh where
  | x1 | x2 | x3 | z0 | z1
  deriving DecidableEq, Fintype

def Atom.cell (a : Atom) : Mesh → Bool
  | .x1 => a.bits.x1
  | .x2 => a.bits.x2
  | .x3 => a.bits.x3
  | .z0 => a.z0
  | .z1 => a.z1

inductive Request where
  | observe (mesh : Mesh)
  | detect (mesh : Mesh) (cell : Bool)

def Request.mesh : Request → Mesh
  | .observe mesh | .detect mesh _ => mesh

def Request.report (q : Request) (a : Atom) : Bool :=
  match q with
  | .observe mesh => a.cell mesh
  | .detect _ _ => false

def Request.detects (q : Request) (a : Atom) : Bool :=
  match q with
  | .observe _ => false
  | .detect mesh target => a.cell mesh == target

def prefixRequests : List Request := [.observe .x1, .observe .x2, .observe .x3]

def prefixReport (a : Atom) : Prefix :=
  ⟨prefixRequests[0].report a, prefixRequests[1].report a, prefixRequests[2].report a⟩

def terminalRequest (p : Prefix) : Request :=
  .detect (if p.x1 then .z1 else .z0) p.parity

def requests (a : Atom) : List Request := prefixRequests ++ [terminalRequest (prefixReport a)]

/-- Whether detection ever occurs by the fourth request. -/
def firstArrival (a : Atom) : Bool := (requests a).any (fun q => q.detects a)

theorem request_horizon (a : Atom) : (requests a).length = 4 := rfl

theorem terminal_mesh_selection (p : Prefix) :
    (terminalRequest p).mesh = if p.x1 then .z1 else .z0 := rfl

theorem terminal_report_constant (p : Prefix) (a : Atom) :
    (terminalRequest p).report a = false := rfl

theorem firstArrival_terminal (a : Atom) :
    firstArrival a = (terminalRequest (prefixReport a)).detects a := by
  simp [firstArrival, requests, prefixRequests, Request.detects]

/-- Four independent fair bits determine a sampled atom. -/
structure Seed where
  bits : Prefix
  spare : Bool
  deriving Fintype

inductive ParityCase where
  | plus | minus
  deriving DecidableEq, Fintype

/-- The plus law puts the parity in the selected terminal coordinate, and the
minus law puts its complement there. The other terminal coordinate is free. -/
def sample (bias : ParityCase) (s : Seed) : Atom :=
  let selected := match bias with
    | .plus => s.bits.parity
    | .minus => !s.bits.parity
  if s.bits.x1 then ⟨s.bits, s.spare, selected⟩ else ⟨s.bits, selected, s.spare⟩

private def recoverSeed (a : Atom) : Seed :=
  ⟨a.bits, if a.bits.x1 then a.z0 else a.z1⟩

theorem sample_injective (bias : ParityCase) : Function.Injective (sample bias) := by
  apply Function.LeftInverse.injective (g := recoverSeed)
  rintro ⟨⟨x1, x2, x3⟩, spare⟩
  cases x1 <;> rfl

theorem seed_card : Fintype.card Seed = 16 := by decide +kernel

theorem atom_card : Fintype.card Atom = 32 := by decide +kernel

theorem sample_support_card (bias : ParityCase) :
    (Finset.univ.image (sample bias)).card = 16 :=
  (Finset.card_image_of_injective _ (sample_injective bias)).trans seed_card

theorem sample_prefix (bias : ParityCase) (s : Seed) :
    prefixReport (sample bias s) = s.bits := by
  rcases s with ⟨⟨x1, x2, x3⟩, spare⟩
  cases x1 <;> rfl

theorem sample_firstArrival (bias : ParityCase) (s : Seed) :
    firstArrival (sample bias s) = decide (bias = .plus) := by
  rw [firstArrival_terminal, sample_prefix]
  rcases s with ⟨⟨x1, x2, x3⟩, spare⟩
  cases bias <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

/-- A rational probability law on the full cube of static atoms. -/
structure Law where
  weight : Atom → ℚ
  nonnegative : ∀ a, 0 ≤ weight a
  normalized : ∑ a, weight a = 1

def Law.mass (law : Law) (event : Atom → Bool) : ℚ :=
  ∑ a ∈ Finset.univ.filter (fun a => event a = true), law.weight a

theorem Law.mass_nonnegative (law : Law) (event : Atom → Bool) : 0 ≤ law.mass event :=
  Finset.sum_nonneg (fun a _ => law.nonnegative a)

theorem Law.mass_mono (law : Law) {event other : Atom → Bool}
    (included : ∀ a, event a = true → other a = true) : law.mass event ≤ law.mass other := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact included
  · exact fun a _ _ => law.nonnegative a

theorem Law.mass_le_one (law : Law) (event : Atom → Bool) : law.mass event ≤ 1 := by
  have leTotal := law.mass_mono (other := fun _ => true) (event := event) (fun _ _ => rfl)
  simpa [Law.mass, law.normalized] using leTotal

private def seedWeight (f : Seed → Atom) (a : Atom) : ℚ :=
  ((Finset.univ.filter fun s => f s = a).card : ℚ) / 16

private def seedCount (f : Seed → Atom) (event : Atom → Bool) : ℕ :=
  (Finset.univ.filter fun s => event (f s) = true).card

private theorem sum_seedWeight (f : Seed → Atom) (event : Atom → Bool) :
    (∑ a ∈ Finset.univ.filter (fun a => event a = true), seedWeight f a) =
      (seedCount f event : ℚ) / 16 := by
  simp only [seedWeight, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [seedCount]

private def Law.ofSeeds (f : Seed → Atom) : Law where
  weight := seedWeight f
  nonnegative := fun _ => div_nonneg (Nat.cast_nonneg _) (by decide +kernel)
  normalized := by
    simpa [seedCount, seed_card] using sum_seedWeight f (fun _ => true)

private theorem Law.mass_ofSeeds (f : Seed → Atom) (event : Atom → Bool) :
    (Law.ofSeeds f).mass event = (seedCount f event : ℚ) / 16 :=
  sum_seedWeight f event

def parityLaw (bias : ParityCase) : Law := Law.ofSeeds (sample bias)

theorem parityLaw_weight (bias : ParityCase) (a : Atom) :
    (parityLaw bias).weight a = if a ∈ Finset.univ.image (sample bias) then 1 / 16 else 0 := by
  by_cases support : a ∈ Finset.univ.image (sample bias)
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp support
    have fiber : (Finset.univ.filter fun t => sample bias t = sample bias s) = {s} := by
      ext t
      simp [(sample_injective bias).eq_iff]
    simp [support, parityLaw, Law.ofSeeds, seedWeight, fiber]
  · have fiber : (Finset.univ.filter fun s => sample bias s = a) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun s mem eq => support (Finset.mem_image.mpr ⟨s, mem, eq⟩)
    simp [support, parityLaw, Law.ofSeeds, seedWeight, fiber]

def Law.pairTable (law : Law) (i j : Mesh) (a b : Bool) : ℚ :=
  law.mass fun x => (x.cell i == a) && (x.cell j == b)

def expectedPairTable (i j : Mesh) (a b : Bool) : ℚ :=
  if i = j then (if a = b then 1 / 2 else 0) else 1 / 4

private theorem pair_counts : ∀ (bias : ParityCase) (i j : Mesh) (a b : Bool),
    seedCount (sample bias) (fun x => (x.cell i == a) && (x.cell j == b)) =
      if i = j then (if a = b then 8 else 0) else 4 := by
  decide +kernel

/-- Every ordered pair of meshes has the stated table, including both cells
and the impossible off-diagonal entries of a self-pair. -/
theorem parityLaw_pair_table (bias : ParityCase) :
    (parityLaw bias).pairTable = expectedPairTable := by
  funext i j a b
  rw [Law.pairTable, parityLaw, Law.mass_ofSeeds, pair_counts]
  unfold expectedPairTable
  by_cases hi : i = j
  · by_cases ha : a = b
    · simp only [hi, ha, if_true]
      decide +kernel
    · simp [hi, ha]
  · simp only [hi, if_false]
    decide +kernel

theorem complete_pair_tables_agree : (parityLaw .plus).pairTable = (parityLaw .minus).pairTable :=
  (parityLaw_pair_table .plus).trans (parityLaw_pair_table .minus).symm

/-- Two supported atoms share a cell of `z0` and occupy different cells of `z1`. -/
theorem terminal_partitions_distinct (bias : ParityCase) :
    ∃ s t : Seed, (sample bias s).cell .z0 = (sample bias t).cell .z0 ∧
      (sample bias s).cell .z1 ≠ (sample bias t).cell .z1 :=
  ⟨⟨⟨false, false, false⟩, false⟩, ⟨⟨false, false, false⟩, true⟩, rfl, Bool.false_ne_true⟩

/-- Exactly half the material has different labels under the two terminal meshes. -/
theorem terminal_mesh_disagreement_mass (bias : ParityCase) :
    (parityLaw bias).mass (fun a => a.cell .z0 != a.cell .z1) = 1 / 2 := by
  rw [parityLaw, Law.mass_ofSeeds]
  cases bias <;> decide +kernel

def prefixEvent (p : Prefix) (a : Atom) : Bool := decide (prefixReport a = p)

def prefixHitEvent (p : Prefix) (a : Atom) : Bool := prefixEvent p a && firstArrival a

def Law.conditionalHit (law : Law) (p : Prefix) : Option ℚ :=
  let report := law.mass (prefixEvent p)
  if 0 < report then some (law.mass (prefixHitEvent p) / report) else none

theorem Law.conditionalHit_bounds {law : Law} {p : Prefix} {value : ℚ}
    (answered : law.conditionalHit p = some value) : 0 ≤ value ∧ value ≤ 1 := by
  dsimp only [Law.conditionalHit] at answered
  split at answered
  · rename_i positive
    obtain rfl := Option.some.inj answered
    refine ⟨div_nonneg (law.mass_nonnegative _) positive.le, (div_le_iff₀ positive).mpr ?_⟩
    rw [one_mul]
    exact law.mass_mono (fun _ hit => (Bool.and_eq_true_iff.mp hit).1)
  · contradiction

private theorem prefix_count (bias : ParityCase) (p : Prefix) :
    seedCount (sample bias) (prefixEvent p) = 2 := by
  have seedPrefixes : ∀ p : Prefix,
      (Finset.univ.filter fun s : Seed => s.bits = p).card = 2 := by decide +kernel
  simpa only [seedCount, prefixEvent, sample_prefix, decide_eq_true_eq] using seedPrefixes p

theorem parityLaw_prefix_mass (bias : ParityCase) (p : Prefix) :
    (parityLaw bias).mass (prefixEvent p) = 1 / 8 := by
  rw [parityLaw, Law.mass_ofSeeds, prefix_count]
  decide +kernel

theorem parityLaw_hit_masses :
    (parityLaw .plus).mass firstArrival = 1 ∧ (parityLaw .minus).mass firstArrival = 0 := by
  constructor <;> simp [parityLaw, Law.mass_ofSeeds, seedCount, sample_firstArrival, seed_card]

theorem parityLaw_prefix_joint_hit_masses (p : Prefix) :
    (parityLaw .plus).mass (prefixHitEvent p) = 1 / 8 ∧
      (parityLaw .minus).mass (prefixHitEvent p) = 0 := by
  constructor
  · rw [← parityLaw_prefix_mass .plus p]
    simp [parityLaw, Law.mass_ofSeeds, seedCount, prefixHitEvent, sample_firstArrival]
  · simp [parityLaw, Law.mass_ofSeeds, seedCount, prefixHitEvent, sample_firstArrival]

theorem parityLaw_conditional_hits (p : Prefix) :
    (parityLaw .plus).conditionalHit p = some 1 ∧
      (parityLaw .minus).conditionalHit p = some 0 := by
  have positive : (0 : ℚ) < 1 / 8 := by decide +kernel
  obtain ⟨hitPlus, hitMinus⟩ := parityLaw_prefix_joint_hit_masses p
  simp only [Law.conditionalHit, parityLaw_prefix_mass, if_pos positive, hitPlus, hitMinus]
  decide +kernel

def hitValues : Set ℚ :=
  {q | ∃ law : Law, law.pairTable = expectedPairTable ∧ law.mass firstArrival = q}

def conditionalHitValues (p : Prefix) : Set ℚ :=
  {q | ∃ law : Law, law.pairTable = expectedPairTable ∧ law.conditionalHit p = some q}

/-- Both endpoints of the unconditional interval are feasible on the full cube. -/
theorem sharp_unconditional_interval : IsLeast hitValues 0 ∧ IsGreatest hitValues 1 := by
  refine ⟨⟨⟨parityLaw .minus, parityLaw_pair_table .minus, parityLaw_hit_masses.2⟩, ?_⟩,
    ⟨⟨parityLaw .plus, parityLaw_pair_table .plus, parityLaw_hit_masses.1⟩, ?_⟩⟩
  · rintro q ⟨law, _, rfl⟩
    exact law.mass_nonnegative firstArrival
  · rintro q ⟨law, _, rfl⟩
    exact law.mass_le_one firstArrival

/-- The same endpoints are attained at every full prefix of positive mass. -/
theorem sharp_conditional_interval (p : Prefix) :
    IsLeast (conditionalHitValues p) 0 ∧ IsGreatest (conditionalHitValues p) 1 := by
  refine ⟨⟨⟨parityLaw .minus, parityLaw_pair_table .minus, (parityLaw_conditional_hits p).2⟩, ?_⟩,
    ⟨⟨parityLaw .plus, parityLaw_pair_table .plus, (parityLaw_conditional_hits p).1⟩, ?_⟩⟩
  · rintro q ⟨law, _, answered⟩
    exact (Law.conditionalHit_bounds answered).1
  · rintro q ⟨law, _, answered⟩
    exact (Law.conditionalHit_bounds answered).2

end Navier.PersistentConditioning.PairTables
