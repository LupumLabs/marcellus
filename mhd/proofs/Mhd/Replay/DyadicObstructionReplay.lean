import Mhd.Replay.DyadicObstructionScan
import Mhd.LocalHeat.DyadicGraphObstruction

/-! A replay over word slices decodes to the finite oriented graph with those endpoints,
integer resistances, and signed impressed currents. The vertex count is the length of the
validated potential slice. The theorems start after Rust admits the tables and allocates
zeroed scratch. The sparse and dense sums agree because support keys are distinct and
omitted currents are zero. -/

namespace Mhd.DyadicObstructionReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.DyadicObstruction.dyadic_obstruction_replay.kernel
open Mhd.DyadicObstructionScan Mhd.DyadicObstructionArithmetic
open Mhd.LocalHeatAdjoint Mhd.MidpointGridObstruction Mhd.DyadicGraphObstruction
open Matrix
open scoped BigOperators

set_option autoImplicit false

structure Material (edges : Slice Edge) (vertices : ℕ) extends Endpoints edges vertices where
  positive : ∀ i < edges.length, 0 < (edgeAt edges i).resistance.val

/-- The integer resistance and signed source of each edge come from the same frozen slice. -/
def resistance (edges : Slice Edge) (e : Fin edges.length) : ℤ := (edgeAt edges e.val).resistance.val

def source (edges : Slice Edge) (e : Fin edges.length) : ℤ := (edgeAt edges e.val).source.val

def Material.graph {edges : Slice Edge} {vertices : ℕ} (g : Material edges vertices) :
    Graph (Fin vertices) (Fin edges.length) where
  tail e := ⟨(edgeAt edges e.val).tail.val, g.tail e.val e.isLt⟩
  head e := ⟨(edgeAt edges e.val).head.val, g.head e.val e.isLt⟩
  resistance e := (resistance edges e : ℝ)
  resistance_pos e := by
    unfold resistance
    exact_mod_cast g.positive e.val e.isLt

/-- The shape, material, canonicality, and initialization checks at the replay boundary. -/
structure Admitted (edges : Slice Edge) (support : Slice SupportedCurrent)
    (potential : Slice U32) (m : U32) (scratch : Slice U32) : Prop where
  material : Material edges potential.length
  support_shape : SupportShape support edges.length m.val
  potential_canonical : ∀ v < potential.length, (rowAt potential v).val < m.val
  odd : Odd m.val
  three_le : 3 ≤ m.val
  scratch_size : scratch.length = potential.length
  scratch_zero : ∀ v < scratch.length, (rowAt scratch v).val = 0

noncomputable def current (support : Slice SupportedCurrent) (m : U32) {n : ℕ}
    (e : Fin n) : ZMod m.val := (currentAt support e.val).val

def voltage (potential : Slice U32) (m : U32) (v : Fin potential.length) : ZMod m.val :=
  (rowAt potential v.val).val

private theorem sum_support {support : Slice SupportedCurrent} {n m : ℕ}
    (shape : SupportShape support n m) {R : Type*} [AddCommMonoid R]
    (f : ℕ → U32 → R) (zero : ∀ e, f e 0#u32 = 0) :
    ∑ e : Fin n, f e.val (currentAt support e.val) =
      ∑ j ∈ Finset.range support.length, f (supportAt support j).edge.val
        (supportAt support j).residue := by
  classical
  let key (j : ℕ) := (supportAt support j).edge.val
  let dense (e : ℕ) := f e (currentAt support e)
  let keys := (Finset.range support.length).image key
  have inside : keys ⊆ Finset.range n := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_range.mpr (shape.key j (Finset.mem_range.mp hj))
  have injective : Set.InjOn key (Finset.range support.length) := by
    intro a ha b hb same
    rcases lt_trichotomy a b with h | h | h
    · exact ((shape.sorted a b h (Finset.mem_range.mp hb)).ne same).elim
    · exact h
    · exact ((shape.sorted b a h (Finset.mem_range.mp ha)).ne same.symm).elim
  calc
    _ = ∑ e ∈ Finset.range n, dense e := Fin.sum_univ_eq_sum_range dense n
    _ = ∑ e ∈ keys, dense e := by
      refine (Finset.sum_subset inside ?_).symm
      intro e _ outside
      have absent : ¬ ∃ j : Fin support.length, (supportAt support j.val).edge.val = e := by
        rintro ⟨j, same⟩
        exact outside (Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, same⟩)
      exact (congrArg (f e) (currentAt_absent support e absent)).trans (zero e)
    _ = ∑ j ∈ Finset.range support.length, dense (key j) := Finset.sum_image injective
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg (f (key j)) (currentAt_present shape ⟨j, Finset.mem_range.mp hj⟩)

/-- Each returned charge sum is a row of the incidence matrix acting on the decoded current. -/
theorem incidence_current {edges : Slice Edge} {support : Slice SupportedCurrent} {vertices : ℕ}
    (g : Material edges vertices) (m : U32) (shape : SupportShape support edges.length m.val)
    (v : Fin vertices) :
    (DyadicGraphObstruction.incidence g.graph (ZMod m.val) *ᵥ current support m) v =
      charge edges support m v.val := by
  classical
  let f (i : ℕ) (y : U32) : ZMod m.val :=
    (if (edgeAt edges i).head.val = v.val then (y.val : ZMod m.val) else 0) -
      (if (edgeAt edges i).tail.val = v.val then (y.val : ZMod m.val) else 0)
  have zero (i : ℕ) : f i 0#u32 = 0 := by
    simp [f, show (0#u32 : U32).val = 0 by rfl]
  calc
    _ = ∑ e : Fin edges.length, f e.val (currentAt support e.val) := by
      simp only [mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro e _
      rw [incidence_apply]
      by_cases head : (edgeAt edges e.val).head.val = v.val <;>
        by_cases tail : (edgeAt edges e.val).tail.val = v.val <;>
        simp [Material.graph, Fin.ext_iff, head, tail, f, current]
    _ = _ := sum_support shape f zero

/-- The support sum with signed source words equals the full graph detection product. -/
theorem graph_detection {edges : Slice Edge} {support : Slice SupportedCurrent} (m : U32)
    (shape : SupportShape support edges.length m.val) :
    ∑ e : Fin edges.length, (resistance edges e : ZMod m.val) * current support m e *
        (source edges e : ZMod m.val) = detection edges support m := by
  let f (i : ℕ) (y : U32) : ZMod m.val :=
    ((edgeAt edges i).resistance.val : ZMod m.val) * y.val *
      ((edgeAt edges i).source.val : ZMod m.val)
  have zero (i : ℕ) : f i 0#u32 = 0 := by
    simp [f, show (0#u32 : U32).val = 0 by rfl]
  simpa only [f, current, resistance, source, Int.cast_natCast, detection, detectionTerm] using
    sum_support shape f zero

/-- The wrapper takes this branch when the drop scan passes, the accumulator finishes,
the charge scan passes, and the returned word is nonzero. -/
def Accepted (edges : Slice Edge) (support : Slice SupportedCurrent) (potential : Slice U32)
    (m : U32) (scratch : Slice U32) (w : U32) : Prop :=
  first_bad_drop edges support potential m = ok none ∧
    ∃ rows, accumulate edges support m scratch = ok (w, rows) ∧
      first_nonzero rows = ok none ∧ w.val ≠ 0

variable {edges : Slice Edge} {support : Slice SupportedCurrent} {potential scratch : Slice U32}
    {m : U32}

/-- The graph equations for the submitted words and the canonical signed product reported
by the checker. The product need only be nonzero, even when the modulus is composite. -/
structure CheckedCertificate (s : Admitted edges support potential m scratch) (w : U32) : Prop where
  conserved : DyadicGraphObstruction.incidence s.material.graph (ZMod m.val) *ᵥ current support m = 0
  drop : ∀ e, (resistance edges e : ZMod m.val) * current support m e =
    voltage potential m (s.material.graph.head e) - voltage potential m (s.material.graph.tail e)
  canonical : w.val < m.val
  product : (w.val : ZMod m.val) = ∑ e : Fin edges.length,
    (resistance edges e : ZMod m.val) * current support m e * (source edges e : ZMod m.val)
  detects : (w.val : ZMod m.val) ≠ 0

private theorem Admitted.modulus_pos (s : Admitted edges support potential m scratch) :
    0 < m.val := by
  have h := s.three_le
  omega

private theorem drops_iff (s : Admitted edges support potential m scratch) :
    first_bad_drop edges support potential m = ok none ↔
      ∀ e, (resistance edges e : ZMod m.val) * current support m e =
        voltage potential m (s.material.graph.head e) - voltage potential m (s.material.graph.tail e) := by
  rw [first_bad_drop_iff edges support potential m s.material.toEndpoints s.support_shape
    s.modulus_pos s.potential_canonical none]
  constructor
  · intro all e
    simpa only [DropAt, current, resistance, voltage, Material.graph, Int.cast_natCast] using
      all e.val e.isLt
  · intro all i hi
    simpa only [DropAt, current, resistance, voltage, Material.graph, Int.cast_natCast] using
      all ⟨i, hi⟩

private theorem charges_iff (s : Admitted edges support potential m scratch)
    {w : U32} {rows : Slice U32} (ledger : Accumulated edges support m scratch.length w rows) :
    first_nonzero rows = ok none ↔
      DyadicGraphObstruction.incidence s.material.graph (ZMod m.val) *ᵥ current support m = 0 := by
  have size : rows.length = potential.length := ledger.row_count.trans s.scratch_size
  have represented (v : Fin potential.length) : ((rowAt rows v.val).val : ZMod m.val) =
      (DyadicGraphObstruction.incidence s.material.graph (ZMod m.val) *ᵥ current support m) v :=
    (ledger.charge v.val (s.scratch_size.symm ▸ v.isLt)).trans
      (incidence_current s.material m s.support_shape v).symm
  rw [first_nonzero_iff rows none]
  constructor
  · intro zero
    funext v
    change (_ *ᵥ current support m) v = 0
    rw [← represented, zero v.val (size.symm ▸ v.isLt), Nat.cast_zero]
  · intro balanced v hv
    let i : Fin potential.length := ⟨v, size ▸ hv⟩
    exact (word_zero_iff (ledger.canonical v (ledger.row_count ▸ hv))).2
      ((represented i).trans (congrFun balanced i))

/-- On admitted slices, the three extracted runs accept a particular word exactly when
that word and the decoded graph satisfy all four modular checks and canonicality. -/
theorem accepted_iff (s : Admitted edges support potential m scratch) (w : U32) :
    Accepted edges support potential m scratch w ↔ CheckedCertificate s w := by
  have ends : Endpoints edges scratch.length := s.scratch_size.symm ▸ s.material.toEndpoints
  have ledgerSpec := accumulate_spec edges support m scratch ends s.support_shape
    s.modulus_pos s.scratch_zero
  have product := graph_detection m s.support_shape
  constructor
  · rintro ⟨drops, rows, ran, balanced, nonzero⟩
    rw [ran, spec_ok] at ledgerSpec
    exact ⟨(charges_iff s ledgerSpec).1 balanced, (drops_iff s).1 drops,
      ledgerSpec.detection_canonical, ledgerSpec.detection.trans product.symm,
      fun zero => nonzero ((word_zero_iff ledgerSpec.detection_canonical).2 zero)⟩
  · intro check
    obtain ⟨⟨actual, rows⟩, ran, ledger⟩ := spec_imp_exists ledgerSpec
    have same : actual = w := (word_eq_iff ledger.detection_canonical check.canonical).2
      ((ledger.detection.trans product.symm).trans check.product.symm)
    subst actual
    exact ⟨(drops_iff s).2 check.drop, rows, ran, (charges_iff s ledger).2 check.conserved,
      fun zero => check.detects ((word_zero_iff check.canonical).1 zero)⟩

/-- The accepted current and potential furnish the graph-native annihilator. -/
noncomputable def CheckedCertificate.annihilator {s : Admitted edges support potential m scratch}
    {w : U32} (c : CheckedCertificate s w) :
    Annihilator s.material.graph (resistance edges) m.val where
  odd := s.odd
  three_le := s.three_le
  resistance_eq _ := rfl
  current := current support m
  potential := voltage potential m
  conserved := c.conserved
  drop := c.drop

theorem CheckedCertificate.detection_eq {s : Admitted edges support potential m scratch}
    {w : U32} (c : CheckedCertificate s w) :
    c.annihilator.detection (source edges) = (w.val : ZMod m.val) := c.product.symm

/-- A successful replay excludes a zero-gap midpoint receipt at every dyadic resolution
for this very graph and its signed impressed currents. -/
theorem accepted_no_zero_gap (s : Admitted edges support potential m scratch) {w : U32}
    (run : Accepted edges support potential m scratch w) (k : ℕ) :
    ¬ ∃ z : Witness s.material.graph (s.material.graph.divergence (fun e => (source edges e : ℝ))),
      OnCurrentGrid ((2 : ℤ) ^ k) z.flow ∧ OnCurrentGrid ((2 : ℤ) ^ k) z.gradient ∧
        z.gapSq = 0 := by
  have c := (accepted_iff s w).1 run
  exact c.annihilator.no_zero_gap (source edges) (c.detection_eq ▸ c.detects) k

/-- info: 'Mhd.DyadicObstructionReplay.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_iff

/-- info: 'Mhd.DyadicObstructionReplay.accepted_no_zero_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_no_zero_gap

end Mhd.DyadicObstructionReplay
