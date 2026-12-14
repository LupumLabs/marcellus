import Navier.CyclicTail.PeakSeedReplay

/-!
# Sparse signed actions on a frame

Both actions inspect the same six shifts and three components. The adjoint
reverses each physical edge before gathering the signed coefficients. After
gathering this is the orbit-mass transpose, including at waves with zero
coordinates. Distinct sites referring to the same orbit are added separately.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse

open Five SquareSymmetry ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false

variable {ι : Type*} {F : Frame ι}

/-- Only hits on representatives are required. A spurious result for a
missing orbit contributes zero through the signed lookup. -/
structure Index (F : Frame ι) where
  find : (Fin 3 → ℕ) → Option ι
  hit : ∀ i, find (signature (F.rep i)) = some i

abbrev Slot := Fin 3 × Bool × Fin 3

def site (u : Key) (p : Slot) : Key := (neighbor u.1 p.1 p.2.1, p.2.2)

abbrev Entry := Key → Fin 3 → Bool → Fin 3 → ℚ

/-- Reverse a single physical edge, including its weight and component labels. -/
def reverseEntry (u : Key) (j : Fin 3) (s : Bool) (b : Fin 3) : ℚ :=
  Stencil.entry (neighbor u.1 j s, b) j (!s) u.2

def row (E : Entry) (u v : Key) : ℚ :=
  ∑ p : Slot, Stencil.lookup v (site u p) * E u p.1 p.2.1 p.2.2

theorem row_forward (u v : Key) : row Stencil.entry u v = Stencil.row u v := by
  simp only [row, Fintype.sum_prod_type, site, Stencil.row]

private theorem entry_pair (u : Key) (j : Fin 3) (s : Bool) (b : Fin 3) :
    (Stencil.entry u j s b : ℝ) + (reverseEntry u j s b : ℝ) =
      2 * ⟪symBlock u.1 j s (EuclideanSpace.single b 1),
        EuclideanSpace.single u.2 1⟫_ℝ := by
  simp only [reverseEntry, Stencil.entry_cast, block_inner, symBlock_inner, neighbor_reverse]
  ring

private theorem block_pair (u : Key) (j : Fin 3) (s : Bool) (y : Vec) :
    ∑ b, y b * ((Stencil.entry u j s b : ℝ) + (reverseEntry u j s b : ℝ)) =
      2 * (symBlock u.1 j s y) u.2 := by
  have hv : (symBlock u.1 j s y) u.2 =
      ⟪y, symBlock (neighbor u.1 j s) j (!s) (EuclideanSpace.single u.2 1)⟫_ℝ := by
    rw [← symBlock_adjoint, EuclideanSpace.inner_single_right]
    simp
  rw [hv, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [entry_pair, symBlock_adjoint]
  simp [EuclideanSpace.inner_single_left]
  ring

def gamma (u : Key) : ℚ := 3 * mult u.1

theorem gamma_cast (F : Frame ι) (i : ι) : (gamma (F.rep i) : ℝ) = F.gamma i := by
  simp [gamma, Frame.gamma]

/-- Reversal at a site implements the mass-weighted transpose on orbits. -/
theorem row_backward [Fintype ι] (F : Frame ι) (i j : ι) :
    row reverseEntry (F.rep i) (F.rep j) =
      gamma (F.rep j) * Stencil.row (F.rep j) (F.rep i) / gamma (F.rep i) := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_div, Rat.cast_mul, gamma_cast, gamma_cast, Stencil.row_cast, ← F.raw_adjoint]
  apply add_left_cancel (a := (Stencil.row (F.rep i) (F.rep j) : ℝ))
  have h : F.raw i j + F.readout (adjoint drift (F.atom j)) i =
      2 * (symDrift (F.atom j) (F.rep i).1) (F.rep i).2 := by
    simp only [Frame.raw, Frame.readout, symDrift, smul_apply, add_apply,
      lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
    ring
  conv_rhs => rw [Stencil.row_cast, h]
  simp only [Stencil.row, row, Fintype.sum_prod_type, site, Rat.cast_sum, Rat.cast_mul,
    Stencil.lookup_cast, ← Finset.sum_add_distrib, ← mul_add, block_pair,
    symDrift_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]

namespace Index

variable (D : Index F)

/-- A common candidate set, used only to describe the support of both rows.
The executable actions sum over slots so collisions preserve multiplicity. -/
def neighbors [DecidableEq ι] (i : ι) : Finset ι :=
  Finset.univ.biUnion fun p : Slot => (D.find (signature (site (F.rep i) p))).toFinset

theorem card_neighbors [DecidableEq ι] (i : ι) : (D.neighbors i).card ≤ 18 := by
  unfold neighbors
  refine (Finset.card_biUnion_le_card_mul _ _ 1 ?_).trans ?_
  · intro p _
    cases D.find (signature (site (F.rep i) p)) <;> simp
  · simp [Slot, Fintype.card_prod]

private theorem lookup_miss (v : Key) (j : ι)
    (h : D.find (signature v) ≠ some j) : Stencil.lookup (F.rep j) v = 0 := by
  dsimp only [Stencil.lookup]
  split
  · rename_i he
    exfalso
    apply h
    rw [← he, signature_moved, D.hit]
  · rfl

theorem row_off [DecidableEq ι] (E : Entry) (i j : ι) (h : j ∉ D.neighbors i) :
    row E (F.rep i) (F.rep j) = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [D.lookup_miss _ j ?_, zero_mul]
  exact fun he => h (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Option.mem_toFinset.mpr he⟩)

/-- Both directions vanish outside the same set, even when orbit masses differ. -/
theorem off [Fintype ι] [DecidableEq ι] (i j : ι) (h : j ∉ D.neighbors i) :
    Stencil.row (F.rep i) (F.rep j) = 0 ∧ Stencil.row (F.rep j) (F.rep i) = 0 := by
  refine ⟨(row_forward _ _).symm.trans (D.row_off Stencil.entry i j h), ?_⟩
  have hm := D.row_off reverseEntry i j h
  rw [row_backward] at hm
  have hn (k : ι) : gamma (F.rep k) ≠ 0 := by
    intro hz
    exact (F.gamma_pos k).ne' (by rw [← gamma_cast, hz, Rat.cast_zero])
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right (hn i))).resolve_left (hn j)

/-- Skip missing or zero inputs before evaluating the directed entry. -/
def term (E : Entry) (x : ι → ℚ) (i : ι) (p : Slot) : ℚ :=
  let u := F.rep i
  let v := site u p
  match D.find (signature v) with
  | none => 0
  | some j =>
    let c := x j
    if c = 0 then 0 else Stencil.lookup (F.rep j) v * E u p.1 p.2.1 p.2.2 * c

def sweep (E : Entry) (x : ι → ℚ) (i : ι) : ℚ := ∑ p, D.term E x i p

def forward (x : ι → ℚ) (i : ι) : ℚ := 19 / 20 * x i + 10 / 3 * D.sweep Stencil.entry x i

def backward (x : ι → ℚ) (i : ι) : ℚ := 19 / 20 * x i + 10 / 3 * D.sweep reverseEntry x i

variable [Fintype ι]

private theorem term_eq (E : Entry) (x : ι → ℚ) (i : ι) (p : Slot) :
    D.term E x i p = ∑ j, Stencil.lookup (F.rep j) (site (F.rep i) p) *
      E (F.rep i) p.1 p.2.1 p.2.2 * x j := by
  dsimp only [term]
  cases h : D.find (signature (site (F.rep i) p)) with
  | none =>
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [D.lookup_miss _ j (by simp [h]), zero_mul, zero_mul]
  | some j =>
    rw [Finset.sum_eq_single j]
    · by_cases hz : x j = 0 <;> simp [hz]
    · intro k _ hk
      rw [D.lookup_miss _ k (by simp [h, Ne.symm hk]), zero_mul, zero_mul]
    · simp

theorem sweep_eq (E : Entry) (x : ι → ℚ) (i : ι) :
    D.sweep E x i = ∑ j, row E (F.rep i) (F.rep j) * x j := by
  simp only [sweep, term_eq, row, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem forward_eq (x : ι → ℚ) (i : ι) :
    D.forward x i = 19 / 20 * x i + 10 / 3 * ∑ j, Stencil.row (F.rep i) (F.rep j) * x j := by
  simp only [forward, sweep_eq, row_forward]

theorem backward_eq (x : ι → ℚ) (i : ι) :
    D.backward x i = 19 / 20 * x i + 10 / 3 * ∑ j,
      gamma (F.rep j) * Stencil.row (F.rep j) (F.rep i) / gamma (F.rep i) * x j := by
  simp only [backward, sweep_eq, row_backward]

theorem forward_cast (x : ι → ℚ) :
    (fun i => (D.forward x i : ℝ)) = Frame.forward F.table (fun i => (x i : ℝ)) := by
  funext i
  simp [forward_eq, Frame.forward, Frame.table]

theorem backward_cast (x : ι → ℚ) :
    (fun i => (D.backward x i : ℝ)) = F.backward F.table (fun i => (x i : ℝ)) := by
  funext i
  simp [backward_eq, Frame.backward, Frame.table, gamma_cast]

/-- One shell past the input suffices for the complete lattice output. -/
theorem actions {R : ℕ} (cover : F.Covers (R + 1)) (x : ι → ℚ)
    (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0) :
    F.synth (fun i => (D.forward x i : ℝ)) = (-weightedGenerator) (F.synth fun i => (x i : ℝ)) ∧
    F.synth (fun i => (D.backward x i : ℝ)) =
      adjoint (-weightedGenerator) (F.synth fun i => (x i : ℝ)) := by
  rw [D.forward_cast, D.backward_cast]
  exact F.actions_of_table cover _ (fun i h => by simp [pad i h]) F.table (Stencil.row_cast F)

/-- The second application can reuse the same index on a frame with two extra shells. -/
theorem squares {R : ℕ} (cover : F.Covers (R + 2)) (x : ι → ℚ)
    (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0) :
    F.synth (fun i => (D.forward (D.forward x) i : ℝ)) =
      (-weightedGenerator) ((-weightedGenerator) (F.synth fun i => (x i : ℝ))) ∧
    F.synth (fun i => (D.backward (D.backward x) i : ℝ)) =
      adjoint (-weightedGenerator) (adjoint (-weightedGenerator) (F.synth fun i => (x i : ℝ))) := by
  rw [D.forward_cast, D.backward_cast, D.forward_cast, D.backward_cast]
  exact F.squares_of_table cover _ (fun i h => by simp [pad i h]) F.table (Stencil.row_cast F)

end Index

/-- Opposite shifts hit one orbit with opposite lookup signs. The reversed
entries also have opposite signs, so keeping only one hit loses half the sum. -/
theorem collision_counterexample :
    ∃ (F : Frame Bool) (D : Index F) (x : Bool → ℚ),
      Stencil.lookup (F.rep true) (site (F.rep false) (2, true, 0)) = 1 ∧
      Stencil.lookup (F.rep true) (site (F.rep false) (2, false, 0)) = -1 ∧
      D.term reverseEntry x false (2, true, 0) = 3 / 16 ∧
      D.term reverseEntry x false (2, false, 0) = 3 / 16 ∧
      D.sweep reverseEntry x false = 3 / 8 ∧ D.backward x false = 5 / 4 := by
  let F : Frame Bool := {
    rep i := if i then (![-4, -4, -1], 0) else (![-4, -4, 0], 0)
    outer := by decide
    parity := by unfold compatible; decide
    distinct := by unfold Function.Injective; decide }
  let D : Index F := {
    find σ := some (decide (σ 2 ≠ 0))
    hit := by unfold F; decide }
  refine ⟨F, D, fun j => if j then 1 else 0, ?_⟩
  unfold D F
  decide +kernel

end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.row_forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.row_forward

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.gamma_cast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.gamma_cast

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.row_backward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.row_backward

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.card_neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.card_neighbors

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.row_off' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.row_off

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.off' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.off

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.sweep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.sweep_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.forward_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.forward_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.backward_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.backward_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.forward_cast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.forward_cast

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.backward_cast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.backward_cast

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.actions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.actions

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.squares' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.squares

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.collision_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.collision_counterexample
