import Navier.CyclicTail.PeakSeedAdjoint
import Navier.CyclicTail.RelaxationCommutator

/-!
# Reconstructing the entire output from raw rows

A frame covers a cube if every compatible nonnegative wave with component
zero has a representative. Changing signs and rotating the component then
accounts for every site where a fixed vector can be nonzero. To evaluate B
or its adjoint on a zero-padded input, check coverage one shell past the
input support.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

open ContinuousLinearMap Five SquareSymmetry Symmetry

set_option autoImplicit false
noncomputable section

theorem same_signature {u v : Key} (h : signature u = signature v) :
    ∃ r e, moved r e u = v := by
  let r := v.2 - u.2
  let e : Sector := fun i => decide (u.1 i = v.1 (i + r))
  refine ⟨r, e, Prod.ext (funext fun j => ?_) (show u.2 + (v.2 - u.2) = v.2 by abel)⟩
  obtain ⟨i, hi⟩ := (Equiv.addRight r).surjective j
  change i + r = j at hi
  subst j
  have he := congrFun h (i - u.2)
  simp only [signature, sub_add_cancel, show i - u.2 + v.2 = i + r by unfold r; abel] at he
  change mode r e u.1 (i + r) = _
  rw [mode_coord]
  by_cases eq : u.1 i = v.1 (i + r)
  · simp [e, sign, eq]
  · simp [e, sign, eq]
    omega

private theorem moved_value {y : Lattice} (h : candidate y = y)
    (u : Key) (r : Fin 3) (e : Sector) :
    y (moved r e u).1 (moved r e u).2 = twist e u * y u.1 u.2 := by
  have hc := (fixed_iff_carried _).mp h r e
  simp only [moved, hc u.1, PiLp.smul_apply, smul_eq_mul, basis_coord, twist, mul_assoc]

private theorem compatible_of_ne {y : Lattice} (h : candidate y = y)
    (u : Key) (hy : y u.1 u.2 ≠ 0) : compatible u := by
  intro i hi
  have he : moved 0 (flip i) u = u := by
    refine Prod.ext (funext fun j => ?_) (add_zero u.2)
    by_cases hj : i = j
    · subst j
      simp [moved, mode, hi]
    · simp [moved, mode, flip, sign, hj]
  have ht := moved_value h u 0 (flip i)
  rw [he, twist_flip, hi, zero_add] at ht
  by_contra bad
  rw [if_neg bad, neg_one_mul] at ht
  exact hy (by linarith only [ht])

private theorem generator_deleted {y : Lattice} (h : deletedFixed y) :
    deletedFixed ((-weightedGenerator) y) ∧ deletedFixed (adjoint (-weightedGenerator) y) := by
  have hd := fixed_drift h.2
  simp only [deletedFixed, weightedGenerator, map_neg, map_sub, map_smul, adjoint_one,
    neg_apply, sub_apply, smul_apply, one_apply_eq_self, h.1, h.2, hd.1, hd.2,
    exterior_two_drift, exterior_two_adjoint_drift, and_self]

theorem generator_support {R : ℕ} {y : Lattice} (h : exterior R y = 0) :
    exterior (R + 1) ((-weightedGenerator) y) = 0 ∧
    exterior (R + 1) (adjoint (-weightedGenerator) y) = 0 := by
  have ha := amplitude_support 6 h
  have hy := exterior_eq_zero_of_le (Nat.le_succ R) h
  norm_num [atAmplitude, map_add, map_smul, adjoint_id, hy] at ha
  simp only [weightedGenerator, map_neg, map_sub, map_smul, adjoint_one,
    neg_apply, sub_apply, smul_apply, one_apply_eq_self, hy, ha.1, ha.2,
    smul_zero, sub_zero, neg_zero, and_self]

namespace Frame

variable {ι : Type*} (F : Frame ι) {R : ℕ}

/-- It suffices to test the nonnegative octant with component label zero.
The actual representatives may use any signs and labels. -/
def Covers (R : ℕ) : Prop :=
  ∀ k : Wave, (∀ i, 0 ≤ k i) → tail k → ¬outsideCube R k → compatible (k, 0) →
    ∃ i, signature (F.rep i) = signature (k, 0)

private theorem covered_site (cover : F.Covers R) {y : Lattice} (hy : deletedFixed y)
    (support : exterior R y = 0) (v : Key) (hne : y v.1 v.2 ≠ 0) :
    ∃ i r e, moved r e (F.rep i) = v := by
  let k : Wave := fun i => signature v i
  have hs : signature (k, 0) = signature v := by
    funext i
    simp only [signature, add_zero, k, Int.natAbs_natCast]
  obtain ⟨r, e, he⟩ := same_signature hs
  have hk : y k 0 ≠ 0 := by
    intro hz
    apply hne
    have hv := moved_value hy.2 (k, 0) r e
    simpa only [he, hz, mul_zero] using hv
  have ht : tail k := by
    by_contra bad
    have hm := congrArg (fun z : Lattice => z k) hy.1
    dsimp only at hm
    unfold tail at bad
    rw [exterior_apply, if_neg bad] at hm
    exact hk (by rw [← hm]; rfl)
  have hr : ¬outsideCube R k := by
    intro bad
    have hm := congrArg (fun z : Lattice => z k) support
    dsimp only at hm
    unfold outsideCube at bad
    rw [exterior_apply, if_pos bad] at hm
    exact hk (by rw [hm]; rfl)
  obtain ⟨i, hi⟩ := cover k (fun j => Int.natCast_nonneg _) ht hr
    (compatible_of_ne hy.2 (k, 0) hk)
  exact ⟨i, same_signature (hi.trans hs)⟩

theorem Covers.mono {N : ℕ} {F : Frame ι} (h : F.Covers N) (le : R ≤ N) : F.Covers R := by
  intro k hp ht hr hc
  apply h k hp ht _ hc
  rintro ⟨i, hi⟩
  exact hr ⟨i, le.trans_lt hi⟩

variable [Fintype ι]

theorem support_iff (x : ι → ℝ) :
    exterior R (F.synth x) = 0 ↔ ∀ i, outsideCube R (F.rep i).1 → x i = 0 := by
  refine ⟨?_, F.support_synth_of_zero x⟩
  intro h i hi
  have hm := congrArg (fun z : Lattice => z (F.rep i).1) h
  dsimp only at hm
  unfold outsideCube at hi
  rw [exterior_apply, if_pos hi] at hm
  rw [← F.synth_rep x i, hm]
  rfl

/-- Coverage plus support turns representative readout into an exact inverse.
The output may have zeros on additional orbits retained in the frame. -/
theorem synth_readout (cover : F.Covers R) {y : Lattice} (hy : deletedFixed y)
    (support : exterior R y = 0) : F.synth (F.readout y) = y := by
  have site (v : Key) : F.synth (F.readout y) v.1 v.2 = y v.1 v.2 := by
    by_cases h : ∃ i r e, moved r e (F.rep i) = v
    · obtain ⟨i, r, e, rfl⟩ := h
      rw [synth_moved, moved_value hy.2, readout]
    · have hn : y v.1 v.2 = 0 := by
        by_contra ne
        exact h (F.covered_site cover hy support v ne)
      exact (F.synth_off (F.readout y) v fun i r e he => h ⟨i, r, e, he⟩).trans hn.symm
  refine lp.ext (funext fun k => ?_)
  ext a
  exact site (k, a)

/-- A finite check of both raw rows suffices for both full-lattice actions.
The forward row uses drift. The backward row uses the weighted transpose. -/
theorem actions_of_rows (cover : F.Covers (R + 1)) (x : ι → ℝ)
    (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0) (a b : ι → ℝ)
    (ha : ∀ i, a i = forward F.raw x i) (hb : ∀ i, b i = F.backward F.raw x i) :
    F.synth a = (-weightedGenerator) (F.synth x) ∧
    F.synth b = adjoint (-weightedGenerator) (F.synth x) := by
  have hf := generator_deleted (F.deleted_synth x)
  have hs := generator_support (F.support_synth_of_zero x pad)
  rw [funext ha, funext hb, ← readout_forward, ← readout_backward]
  exact ⟨F.synth_readout cover hf.1 hs.1, F.synth_readout cover hf.2 hs.2⟩

/-- Once a table has been checked against the finite directed blocks, there
is no need to assemble a separate table for the adjoint. -/
theorem actions_of_table (cover : F.Covers (R + 1)) (x : ι → ℝ)
    (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0)
    (A : ι → ι → ℝ) (table : ∀ i j, A i j = F.raw i j) :
    F.synth (forward A x) = (-weightedGenerator) (F.synth x) ∧
    F.synth (F.backward A x) = adjoint (-weightedGenerator) (F.synth x) := by
  rw [show A = F.raw from funext fun i => funext (table i)]
  exact F.actions_of_rows cover x pad _ _ (fun _ => rfl) (fun _ => rfl)

theorem synth_add (x y : ι → ℝ) : F.synth (x + y) = F.synth x + F.synth y := by
  simp only [synth, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Full squared norms of both polynomial defects, including the outgoing shell.
Here `x` is the current coefficient and `z` is the next one. -/
theorem defect_mass (cover : F.Covers (R + 1)) (x z : ι → ℝ)
    (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0)
    (A : ι → ι → ℝ) (table : ∀ i j, A i j = F.raw i j) (c : ℝ) :
    ‖c • F.synth z + (-weightedGenerator) (F.synth x)‖ ^ 2 =
        F.mass (c • z + forward A x) ∧
    ‖c • F.synth z + adjoint (-weightedGenerator) (F.synth x)‖ ^ 2 =
        F.mass (c • z + F.backward A x) := by
  obtain ⟨ha, hb⟩ := F.actions_of_table cover x pad A table
  rw [← norm_synth_sq, ← norm_synth_sq, synth_add, synth_add, synth_smul, ha, hb]
  exact ⟨rfl, rfl⟩

/-- Two successive stencil applications need only two additional shells.
The first output's support follows from the lattice stencil itself. -/
theorem squares_of_table (cover : F.Covers (R + 2)) (x : ι → ℝ)
    (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0)
    (A : ι → ι → ℝ) (table : ∀ i j, A i j = F.raw i j) :
    F.synth (forward A (forward A x)) =
        (-weightedGenerator) ((-weightedGenerator) (F.synth x)) ∧
    F.synth (F.backward A (F.backward A x)) =
        adjoint (-weightedGenerator) (adjoint (-weightedGenerator) (F.synth x)) := by
  obtain ⟨ha, hb⟩ := F.actions_of_table (cover.mono (Nat.le_succ _)) x pad A table
  obtain ⟨sa, sb⟩ := generator_support (F.support_synth_of_zero x pad)
  rw [← ha, support_iff] at sa
  rw [← hb, support_iff] at sb
  rw [← ha, ← hb]
  exact ⟨(F.actions_of_table cover _ sa A table).1, (F.actions_of_table cover _ sb A table).2⟩

end Frame

/-- Explicit finite coverage test, with one key per signed orbit. -/
def cubeKeys (R : ℕ) : Finset Wave :=
  letI : DecidablePred (fun k : Wave => tail k ∧ compatible (k, 0)) := fun _ => by
    unfold compatible
    infer_instance
  (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (0 : ℤ) R)).filter
    (fun k => tail k ∧ compatible (k, 0))

private theorem mem_cubeKeys (R : ℕ) (k : Wave) :
    k ∈ cubeKeys R ↔ (∀ i, 0 ≤ k i) ∧ tail k ∧ ¬outsideCube R k ∧ compatible (k, 0) := by
  simp only [cubeKeys, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, outsideCube,
    not_exists]
  constructor
  · rintro ⟨hk, ht, hc⟩
    refine ⟨fun i => (hk i).1, ht, fun i => ?_, hc⟩
    have := hk i
    omega
  · rintro ⟨hk, ht, hr, hc⟩
    refine ⟨fun i => ⟨hk i, ?_⟩, ht, hc⟩
    have := hr i
    omega

theorem Frame.covers_iff {ι : Type*} (F : Frame ι) (R : ℕ) :
    F.Covers R ↔ ∀ k ∈ cubeKeys R, ∃ i, signature (F.rep i) = signature (k, 0) := by
  constructor
  · intro h k hk
    obtain ⟨hp, ht, hr, hc⟩ := (mem_cubeKeys _ _).mp hk
    exact h k hp ht hr hc
  · intro h k hp ht hr hc
    exact h k ((mem_cubeKeys _ _).mpr ⟨hp, ht, hr, hc⟩)

/-- A concrete complete frame for each radius. Other representative choices
can be checked by comparing signatures with these same finitely many waves. -/
def cubeFrame (R : ℕ) : Frame ↥(cubeKeys R) where
  rep i := (i.val, 0)
  outer i := ((mem_cubeKeys R i.val).mp i.property).2.1
  parity i := ((mem_cubeKeys R i.val).mp i.property).2.2.2
  distinct := by
    intro i j h
    refine Subtype.ext (funext fun a => ?_)
    have he := congrFun h a
    simp only [signature, add_zero] at he
    have hi := ((mem_cubeKeys R i.val).mp i.property).1 a
    have hj := ((mem_cubeKeys R j.val).mp j.property).1 a
    omega

theorem cubeFrame_covers (R : ℕ) : (cubeFrame R).Covers R := by
  rw [Frame.covers_iff]
  exact fun k hk => ⟨⟨k, hk⟩, rfl⟩

end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.Covers.mono' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.Covers.mono

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_readout' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_readout

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.actions_of_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.actions_of_rows

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.actions_of_table' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.actions_of_table

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_add

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.defect_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.defect_mass

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.squares_of_table' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.squares_of_table

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.covers_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.covers_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.cubeFrame_covers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.cubeFrame_covers

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.same_signature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.same_signature

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.generator_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.generator_support
