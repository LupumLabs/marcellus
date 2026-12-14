import Navier.CyclicTail.PeakSeedReplay

/-!
# Changes of representatives in a peak replay

The signature identifies a raw orbit. The sign carrying one representative
to the other is the rational stencil lookup. The same signed permutation
acts on the seed, the correction, and every polynomial coefficient. The
finite checks respect this change even on sparse frames. Halo coverage is
needed only to interpret these checks on the full lattice.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

open ContinuousLinearMap Five SquareSymmetry Symmetry
open scoped InnerProductSpace

set_option autoImplicit false

variable {ι κ : Type*} {F : Frame ι} {G : Frame κ} {R : ℕ}

/-- Matching representatives by signature allows different index types. -/
structure Gauge (F : Frame ι) (G : Frame κ) where
  idx : ι ≃ κ
  aligned : ∀ i, signature (G.rep (idx i)) = signature (F.rep i)

namespace Gauge

/-- The signs are computable directly from the two keys. -/
def factor (g : Gauge F G) (i : ι) : ℚ :=
  Stencil.lookup (F.rep i) (G.rep (g.idx i))

noncomputable section

/-- The matching is forced by distinctness, even for an empty frame. -/
def ofRange (h : Set.range (fun i => signature (F.rep i)) =
    Set.range (fun j => signature (G.rep j))) : Gauge F G where
  idx := (Equiv.ofInjective _ F.distinct).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective _ G.distinct).symm)
  aligned i := Equiv.apply_ofInjective_symm G.distinct
    (Equiv.setCongr h (Equiv.ofInjective _ F.distinct i))

variable (g : Gauge F G)

theorem factor_sq (i : ι) : g.factor i * g.factor i = 1 := by
  obtain ⟨_, e, _, hs⟩ := Stencil.transport (g.aligned i)
  apply Rat.cast_injective (α := ℝ)
  rw [factor, Rat.cast_mul, hs, twist_sq, Rat.cast_one]

private theorem cancel (i : ι) (a : ℝ) : g.factor i * (g.factor i * a) = a := by
  rw [← mul_assoc, ← Rat.cast_mul, g.factor_sq, Rat.cast_one, one_mul]

private theorem mult_signature (u : Key) :
    mult u.1 = ∏ i, if signature u i = 0 then 1 else 2 := by
  simp only [mult, signature, Int.natAbs_eq_zero]
  exact (Equiv.prod_comp (Equiv.addRight u.2) (fun i => if u.1 i = 0 then 1 else 2)).symm

theorem gamma (i : ι) : G.gamma (g.idx i) = F.gamma i := by
  rw [Frame.gamma, Frame.gamma, mult_signature, mult_signature, g.aligned]

include g in
theorem covers : G.Covers R ↔ F.Covers R := by
  constructor
  · intro h k hp ht hr hc
    obtain ⟨j, hj⟩ := h k hp ht hr hc
    obtain ⟨i, rfl⟩ := g.idx.surjective j
    exact ⟨i, (g.aligned i).symm.trans hj⟩
  · intro h k hp ht hr hc
    obtain ⟨i, hi⟩ := h k hp ht hr hc
    exact ⟨g.idx i, (g.aligned i).trans hi⟩

/-- A linear equivalence in raw coordinates. Each sign is its own inverse. -/
def coord : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ) where
  toFun x j := g.factor (g.idx.symm j) * x (g.idx.symm j)
  invFun y i := g.factor i * y (g.idx i)
  left_inv x := by funext i; simp only [Equiv.symm_apply_apply, g.cancel]
  right_inv y := by funext j; simp only [Equiv.apply_symm_apply, g.cancel]
  map_add' x y := by funext j; simp only [Pi.add_apply, mul_add]
  map_smul' a x := by funext j; simp [mul_left_comm]

theorem coord_apply (x : ι → ℝ) (i : ι) : g.coord x (g.idx i) = g.factor i * x i := by
  change (g.factor (g.idx.symm (g.idx i)) : ℝ) * x (g.idx.symm (g.idx i)) = _
  rw [Equiv.symm_apply_apply]

private theorem fixed_entry {y : Lattice} (hy : candidate y = y) (i : ι) :
    G.readout y (g.idx i) = g.factor i * F.readout y i := by
  obtain ⟨r, e, hit, hs⟩ := Stencil.transport (g.aligned i)
  have hc := (fixed_iff_carried _).mp hy r e
  rw [factor, hs, Frame.readout, Frame.readout, ← hit]
  simp only [moved, hc (F.rep i).1, PiLp.smul_apply, smul_eq_mul, basis_coord, twist, mul_assoc]

theorem readout {y : Lattice} (hy : candidate y = y) :
    G.readout y = g.coord (F.readout y) := by
  funext j
  obtain ⟨i, rfl⟩ := g.idx.surjective j
  rw [g.coord_apply, g.fixed_entry hy]

theorem atom (i : ι) : G.atom (g.idx i) = (g.factor i : ℝ) • F.atom i := by
  apply ext_inner_right ℝ
  intro y
  rw [Frame.atom_inner, real_inner_smul_left, Frame.atom_inner, g.gamma]
  change F.gamma i * G.readout (candidate y) (g.idx i) =
    (g.factor i : ℝ) * (F.gamma i * F.readout (candidate y) i)
  rw [g.fixed_entry (candidate_idem y), mul_left_comm]

theorem raw (i j : ι) :
    G.raw (g.idx i) (g.idx j) = g.factor i * F.raw i j * g.factor j := by
  rw [Frame.raw, g.fixed_entry (fixed_drift (G.atom_fixed _)).1, g.atom, map_smul]
  simp only [Frame.raw, Frame.readout, lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

variable [Fintype ι] [Fintype κ]

theorem row (i j : ι) :
    Stencil.row (G.rep (g.idx i)) (G.rep (g.idx j)) =
      g.factor i * Stencil.row (F.rep i) (F.rep j) * g.factor j := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_mul, Rat.cast_mul, Stencil.row_cast, Stencil.row_cast, g.raw]

theorem synth (x : ι → ℝ) : G.synth (g.coord x) = F.synth x := by
  rw [Frame.synth, Frame.synth, ← g.idx.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.coord_apply, g.atom, smul_smul, mul_comm _ (g.factor i : ℝ), g.cancel]

theorem mass (x : ι → ℝ) : G.mass (g.coord x) = F.mass x := by
  rw [← Frame.norm_synth_sq, ← Frame.norm_synth_sq, g.synth]

theorem unitSeed (x : ι → ℝ) : G.unitSeed (g.coord x) = F.unitSeed x := by
  rw [Frame.unitSeed, Frame.unitSeed, g.synth, g.mass]

theorem length (x : ι → ℝ) : G.length (g.coord x) = F.length x := by
  rw [Frame.length, Frame.length, g.mass]

theorem dot (x y : ι → ℝ) : G.dot (g.coord x) (g.coord y) = F.dot x y := by
  unfold Frame.dot
  rw [← Frame.synth_inner, ← Frame.synth_inner, g.synth, g.synth]

theorem pad (x : ι → ℝ) :
    (∀ j, outsideCube R (G.rep j).1 → g.coord x j = 0) ↔
      ∀ i, outsideCube R (F.rep i).1 → x i = 0 := by
  rw [← Frame.support_iff, ← Frame.support_iff, g.synth]

private theorem synth_injective (H : Frame ι) : Function.Injective H.synth := by
  intro x y h
  funext i
  rw [← H.synth_rep x i, h, H.synth_rep]

/-- The transported coordinates are forced by the synthesized field. -/
theorem synth_eq_iff (x : ι → ℝ) (y : κ → ℝ) :
    G.synth y = F.synth x ↔ y = g.coord x := by
  rw [← g.synth, (synth_injective G).eq_iff]

private theorem same_direction (u v : Lattice) :
    ‖u‖⁻¹ • u = ‖v‖⁻¹ • v ↔ ∃ a : ℝ, 0 < a ∧ u = a • v := by
  constructor
  · intro h
    by_cases hu : u = 0
    · subst u
      by_cases hv : v = 0
      · exact ⟨1, one_pos, by rw [hv, smul_zero]⟩
      · rw [smul_zero, eq_comm] at h
        simp [hv] at h
    have hv : v ≠ 0 := by
      rintro rfl
      simp [hu] at h
    refine ⟨‖u‖ * ‖v‖⁻¹, mul_pos (norm_pos_iff.mpr hu) (inv_pos.mpr (norm_pos_iff.mpr hv)), ?_⟩
    rw [mul_smul, ← h, smul_inv_smul₀ (norm_ne_zero_iff.mpr hu)]
  · rintro ⟨a, ha, rfl⟩
    rw [norm_smul_of_nonneg ha.le, mul_inv_rev, mul_smul, inv_smul_smul₀ ha.ne']

/-- Normalization forgets precisely one positive scalar, including when
the two coefficient vectors vanish. -/
theorem unitSeed_eq_iff (x : ι → ℝ) (y : κ → ℝ) :
    G.unitSeed y = F.unitSeed x ↔ ∃ a : ℝ, 0 < a ∧ y = a • g.coord x := by
  rw [Frame.unitSeed, Frame.unitSeed, ← Frame.norm_synth_sq, ← Frame.norm_synth_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), same_direction, ← g.synth]
  simp only [← Frame.synth_smul, (synth_injective G).eq_iff]

/-- A sparse vector can be moved into a different frame exactly when
every orbit with nonzero coefficient is represented there. -/
theorem representable (x : ι → ℝ) :
    F.synth x ∈ Set.range G.synth ↔
      ∀ i, x i ≠ 0 → ∃ j, signature (G.rep j) = signature (F.rep i) := by
  constructor
  · rintro ⟨y, hy⟩ i hi
    by_contra miss
    apply hi
    rw [← F.synth_rep x i, ← hy]
    apply G.synth_off
    intro j r e hit
    exact miss ⟨j, (signature_moved _ r e).symm.trans (congrArg signature hit)⟩
  · intro h
    refine ⟨G.readout (F.synth x), lp.ext (funext fun k => ?_)⟩
    ext a
    let v : Key := (k, a)
    change G.synth _ v.1 v.2 = F.synth x v.1 v.2
    by_cases hit : ∃ j r e, moved r e (G.rep j) = v
    · obtain ⟨j, r, e, hv⟩ := hit
      rw [← hv, G.synth_moved, Frame.readout]
      have hc := (fixed_iff_carried _).mp (F.deleted_synth x).2 r e
      simp only [moved, hc (G.rep j).1, PiLp.smul_apply, smul_eq_mul, basis_coord, twist, mul_assoc]
    · rw [G.synth_off _ v fun j r e he => hit ⟨j, r, e, he⟩]
      by_cases src : ∃ i r e, moved r e (F.rep i) = v
      · obtain ⟨i, r, e, hv⟩ := src
        have hz : x i = 0 := by
          by_contra ne
          obtain ⟨j, hj⟩ := h i ne
          have hs : signature (G.rep j) = signature v := by
            rw [← hv, signature_moved, hj]
          obtain ⟨s, f, he, _⟩ := Stencil.transport hs.symm
          exact hit ⟨j, s, f, he⟩
        rw [← hv, F.synth_moved, hz, mul_zero]
      · exact (F.synth_off x v fun i r e he => src ⟨i, r, e, he⟩).symm

/-- The signature set completely classifies the synthesized subspace. -/
theorem range_iff :
    Set.range F.synth = Set.range G.synth ↔
      Set.range (fun i => signature (F.rep i)) = Set.range (fun j => signature (G.rep j)) := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact (representable (F := F) (G := G) 1).mp (h ▸ Set.mem_range_self _) i one_ne_zero
    · rintro _ ⟨j, rfl⟩
      exact (representable (F := G) (G := F) 1).mp (h ▸ Set.mem_range_self _) j one_ne_zero
  · intro h
    let e := ofRange h
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨e.coord x, e.synth x⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := e.coord.surjective y
      exact ⟨x, (e.synth x).symm⟩

private theorem fixed_actions {y : Lattice} (hy : candidate y = y) :
    candidate ((-weightedGenerator) y) = (-weightedGenerator) y ∧
    candidate (adjoint (-weightedGenerator) y) = adjoint (-weightedGenerator) y := by
  have hd := fixed_drift hy
  simp only [weightedGenerator, map_neg, map_sub, map_smul, adjoint_one, neg_apply,
    sub_apply, smul_apply, one_apply_eq_self, hy, hd.1, hd.2, and_self]

private theorem table_raw (H : Frame ι) : H.table = H.raw :=
  funext fun i => funext (Stencil.row_cast H i)

/-- The compressed actions intertwine without any support or coverage hypotheses. -/
theorem forward (x : ι → ℝ) :
    Frame.forward G.table (g.coord x) = g.coord (Frame.forward F.table x) := by
  rw [table_raw G, table_raw F, ← Frame.readout_forward, ← Frame.readout_forward, g.synth]
  exact g.readout (fixed_actions (F.deleted_synth x).2).1

theorem backward (x : ι → ℝ) :
    G.backward G.table (g.coord x) = g.coord (F.backward F.table x) := by
  rw [table_raw G, table_raw F, ← Frame.readout_backward, ← Frame.readout_backward, g.synth]
  exact g.readout (fixed_actions (F.deleted_synth x).2).2

def series (p : Series F R) : Series G R where
  degree := p.degree
  c j := g.coord (p.c j)
  stop := by rw [p.stop, map_zero]
  pad j hj := (g.pad _).mpr (p.pad j hj)

def pair (p : Pair F R) : Pair G R := ⟨g.series p.direct, g.series p.dual⟩

def replay (p : Replay F R) : Replay G R :=
  ⟨g.pair p.base, g.pair p.once, g.pair p.twice, g.pair p.correction⟩

private theorem path (p : Series F R) : (g.series p).path = p.path := by
  simp only [Series.path, series, g.synth]

theorem point (p : Replay F R) : (g.replay p).point = p.point := by
  simp only [Replay.point, replay, pair, Pair.pass, g.path]

private theorem value (p : Series F R) : (g.series p).value = g.coord p.value := by
  simp only [Series.value, series, map_sum, map_smul]

private theorem error (p : Series F R) (x : ι → ℝ)
    {A : (ι → ℝ) → ι → ℝ} {D : (κ → ℝ) → κ → ℝ}
    (act : ∀ y, D (g.coord y) = g.coord (A y)) :
    (g.series p).error D (g.coord x) = p.error A x := by
  simp only [Series.error, series, act, ← map_sub, ← LinearEquiv.map_smul,
    ← map_add, g.length]

private theorem pair_error (p : Pair F R) (x : ι → ℝ) :
    (g.pair p).error (g.coord x) = p.error x := by
  rw [Pair.error, Pair.error, pair]
  dsimp only
  rw [g.value, g.error _ _ g.forward, g.error _ _ g.backward]

theorem first (p : Replay F R) : (g.replay p).first = g.coord p.first := by
  simp only [Replay.first, replay, pair, g.value, g.backward, map_neg, map_add]

theorem second (p : Replay F R) : (g.replay p).second = g.coord p.second := by
  simp only [Replay.second, replay, pair, g.value, g.backward, map_add]

/-- All thirteen inequalities are invariant, including both postactions,
the solve residual and the correction energy, even on sparse frames. -/
theorem checks (p : Replay F R) (x z : ι → ℝ) :
    (g.replay p).Checks (g.coord x) (g.coord z) ↔ p.Checks x z := by
  simp only [Replay.Checks, g.first, g.second, g.forward]
  simp only [replay, g.pair_error]
  simp only [pair, g.value, ← LinearEquiv.map_smul, ← map_sub, g.dot, g.length]

/-- The input to the signed third-variation test in `Replay.signedCenter`. -/
def signedValue (p : Replay F R) (x z : ι → ℝ) : ℝ :=
  -2 * F.dot (Frame.forward F.table x) p.second +
    6 * (F.dot z p.second - 2 * F.dot (Frame.forward F.table z) p.correction.dual.value)

/-- Each signed measurement is invariant before comparing to its threshold. -/
theorem signed (p : Replay F R) (x z : ι → ℝ) :
    G.length (Frame.forward G.table (g.coord x)) = F.length (Frame.forward F.table x) ∧
    G.dot (g.coord x) (g.coord z) = F.dot x z ∧
    signedValue (g.replay p) (g.coord x) (g.coord z) = signedValue p x z := by
  refine ⟨by rw [g.forward, g.length], g.dot _ _, ?_⟩
  simp only [signedValue, g.second, g.forward]
  simp only [replay, pair, g.value, g.dot]

/-- Every product of edges with balanced endpoints is invariant over the
rationals. A cyclic permutation gives closed walks, including repeated sites. -/
theorem cycle {α : Type*} [Fintype α] (v : α → ι) (next : Equiv.Perm α) :
    (∏ a, Stencil.row (G.rep (g.idx (v a))) (G.rep (g.idx (v (next a))))) =
      ∏ a, Stencil.row (F.rep (v a)) (F.rep (v (next a))) := by
  simp only [g.row, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp next (fun a => g.factor (v a)), mul_right_comm,
    ← Finset.prod_mul_distrib]
  simp only [g.factor_sq, Finset.prod_const_one, one_mul]

private def keys (reflectLast i : Bool) : Key :=
  if i then (![-4, -4, if reflectLast then 1 else -1], 0) else (![-4, -4, 0], 0)

private def exampleFrame (b : Bool) : Frame Bool where
  rep := keys b
  outer := by cases b <;> decide
  parity := by unfold compatible; cases b <;> decide
  distinct := by unfold Function.Injective; cases b <;> decide

private def reflection : Gauge (exampleFrame false) (exampleFrame true) where
  idx := Equiv.refl _
  aligned := by decide

/-- Keeping the two old coefficients after reflecting one representative
preserves the mass but flips a nonzero edge. The resulting unit seeds
make an obtuse angle and are not even equal up to a global sign. -/
theorem unsigned_counterexample :
    ∃ F G : Frame Bool, (∀ i, signature (F.rep i) = signature (G.rep i)) ∧
      F.mass 1 = 36 ∧ G.mass 1 = 36 ∧ F.raw true false = 3 / 16 ∧
      G.raw true false = -(3 / 16) ∧ ⟪F.unitSeed 1, G.unitSeed 1⟫_ℝ = -(1 / 3) := by
  let F := exampleFrame false
  let G := exampleFrame true
  have h₁ : reflection.factor true = -1 := by decide +kernel
  have h₀ : reflection.factor false = 1 := by decide +kernel
  have hm : F.gamma true = 24 ∧ F.gamma false = 12 := by
    norm_num [F, Frame.gamma, exampleFrame, keys, mult, Fin.prod_univ_three]
    decide
  have hG (i) : G.gamma i = F.gamma i := reflection.gamma i
  have mf : F.mass 1 = 36 := by
    norm_num [Frame.mass, Fintype.sum_bool, hm.1, hm.2]
  have mg : G.mass 1 = 36 := by
    norm_num [Frame.mass, Fintype.sum_bool, hG, hm.1, hm.2]
  have edge : Stencil.row (keys false true) (keys false false) = 3 / 16 := by decide +kernel
  have hf : F.raw true false = 3 / 16 := by
    rw [← Stencil.row_cast]
    change (Stencil.row (keys false true) (keys false false) : ℝ) = _
    rw [edge]
    norm_num
  refine ⟨F, G, fun i => (reflection.aligned i).symm, mf, mg, hf, ?_, ?_⟩
  · have hg : G.raw true false = reflection.factor true * F.raw true false *
        reflection.factor false := reflection.raw true false
    rw [hg, h₁, h₀, hf]
    norm_num
  · let y : Bool → ℝ := fun i => if i then -1 else 1
    have hy : reflection.coord y = 1 := by
      funext i
      change reflection.coord y (reflection.idx i) = 1
      rw [reflection.coord_apply]
      cases i <;> norm_num [y, h₁, h₀]
    have hs : G.synth 1 = F.synth y := by
      rw [← hy]
      exact reflection.synth y
    have sqrt : Real.sqrt 36 = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Frame.unitSeed, Frame.unitSeed, mf, mg, sqrt, hs, real_inner_smul_left,
      real_inner_smul_right, F.synth_inner]
    norm_num [Fintype.sum_bool, y, hm.1, hm.2]

end
end Gauge
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.factor_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.factor_sq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.gamma' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.gamma

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.covers' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.covers

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.coord_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.coord_apply

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.readout' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.readout

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.atom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.atom

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.raw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.raw

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.row

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.synth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.synth

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.mass

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.unitSeed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.unitSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.length' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.length

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.dot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.dot

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.pad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.pad

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.synth_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.synth_eq_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.unitSeed_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.unitSeed_eq_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.representable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.representable

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.range_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.range_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.forward

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.backward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.backward

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.point' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.point

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.first' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.first

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.second

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.checks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.checks

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.signed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.signed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.cycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.cycle

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.unsigned_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.unsigned_counterexample
