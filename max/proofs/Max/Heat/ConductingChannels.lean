import Max.Contact.PenaltyKernel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A floating-gauge channel obstruction on the periodic native grid

The graph is the unit-spaced periodic 3×3×3 staggered grid. All nine x rings
have conductance κ on each face; every y and z face has unit conductance.
For κ ≥ 1 the face contrast is κ. Induction is (1, 0, 0) T, so the native
motional voltage vanishes on x faces for every velocity. The quadratic form
uses unit velocity mass and a one-second step for the Ohmic energy, with no viscosity
or divergence augmentation.

Each slab may use its own additive potential constant. It omits one x layer,
where its potential is therefore common to all rods. The proof places no
support restriction on patch velocities, which may be restricted further.
-/

namespace Max.ConductingChannels

open Max.PenaltyKernel
open scoped BigOperators

/-- Tail-positive potential drop on the conducting x faces. -/
def strongVoltage : NativeState →ₗ[ℚ] (Cell → ℚ) where
  toFun z c := z.2 c - z.2 (nextLayer c.1, c.2)
  map_add' z w := by
    funext c
    change z.2 c + w.2 c - (z.2 (nextLayer c.1, c.2) + w.2 (nextLayer c.1, c.2)) =
      z.2 c - z.2 (nextLayer c.1, c.2) + (w.2 c - w.2 (nextLayer c.1, c.2))
    ring
  map_smul' q z := by
    funext c
    change q * z.2 c - q * z.2 (nextLayer c.1, c.2) = q * (z.2 c - z.2 (nextLayer c.1, c.2))
    ring

/-- Native constitutive voltage for x-aligned induction. On the transverse
faces the motional voltage uses the centered native face velocity. -/
def voltage (z : NativeState) (a : Axis) (c : Cell) : ℚ :=
  z.2 c - z.2 (nextCell a c) +
    (if a = 0 then 0 else if a = 1 then faceVelocity z.1 a 2 c else -faceVelocity z.1 a 1 c)

theorem voltage_x (z : NativeState) : voltage z 0 = strongVoltage z := by
  funext c
  simp [voltage, strongVoltage, nextCell]

def baseEnergy (z : NativeState) : ℚ :=
  (∑ a, normSq (z.1 a)) + normSq (voltage z 1) + normSq (voltage z 2)

def channelEnergy (kappa : ℚ) : NativeState → ℚ :=
  energy baseEnergy strongVoltage kappa

private theorem baseEnergy_nonneg (z : NativeState) : 0 ≤ baseEnergy z :=
  add_nonneg (add_nonneg (Finset.sum_nonneg (fun a _ => normSq_nonneg (z.1 a)))
    (normSq_nonneg _)) (normSq_nonneg _)

def shiftGauge (z : NativeState) (g : ℚ) : NativeState :=
  (z.1, fun c => z.2 c + g)

private theorem voltage_shiftGauge (z : NativeState) (g : ℚ) (a : Axis) :
    voltage (shiftGauge z g) a = voltage z a := by
  funext c
  simp only [voltage, shiftGauge]
  ring

@[simp] theorem channelEnergy_shiftGauge (kappa : ℚ) (z : NativeState) (g : ℚ) :
    channelEnergy kappa (shiftGauge z g) = channelEnergy kappa z := by
  simp only [channelEnergy, energy, baseEnergy, ← voltage_x, voltage_shiftGauge]
  rfl

private theorem sum_shiftGauge (pieces : Layer → NativeState) (offsets : Layer → ℚ) :
    (∑ i, shiftGauge (pieces i) (offsets i)) =
      shiftGauge (∑ i, pieces i) (∑ i, offsets i) := by
  simp only [Fin.sum_univ_three]
  refine Prod.ext rfl (funext fun c => ?_)
  simp [shiftGauge]
  ring

/-- The potential equals a common scalar on the omitted layer. -/
def FloatingSlab (i : Layer) (z : NativeState) : Prop :=
  ∀ a b : Transverse, z.2 (i, a) = z.2 (i, b)

@[simp] theorem floatingSlab_shiftGauge (i : Layer) (z : NativeState) (g : ℚ) :
    FloatingSlab i (shiftGauge z g) ↔ FloatingSlab i z := by
  simp [FloatingSlab, shiftGauge]

/-- Potential difference between two rods at x=0. -/
def rodDifference (a b : Transverse) : NativeState →ₗ[ℚ] ℚ where
  toFun z := z.2 (0, a) - z.2 (0, b)
  map_add' z w := by
    change z.2 (0, a) + w.2 (0, a) - (z.2 (0, b) + w.2 (0, b)) =
      z.2 (0, a) - z.2 (0, b) + (w.2 (0, a) - w.2 (0, b))
    ring
  map_smul' q z := by
    change q * z.2 (0, a) - q * z.2 (0, b) = q * (z.2 (0, a) - z.2 (0, b))
    ring

@[simp] theorem rodDifference_shiftGauge (a b : Transverse) (z : NativeState) (g : ℚ) :
    rodDifference a b (shiftGauge z g) = rodDifference a b z := by
  change z.2 (0, a) + g - (z.2 (0, b) + g) = z.2 (0, a) - z.2 (0, b)
  ring

private def rodSign (a b t : Transverse) : ℚ :=
  (if t = a then 1 else 0) - (if t = b then 1 else 0)

private theorem sum_rodSign_mul (a b : Transverse) (v : Transverse → ℚ) :
    (∑ t, rodSign a b t * v t) = v a - v b := by
  simp [rodSign, sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- On x=0 the omitted value already cancels. For the other cuts use the
single periodic edge from x=0 to x=1 or from x=2 to x=0, respectively. -/
private def cutWeight (omitted tail : Layer) : ℚ :=
  if omitted = 1 ∧ tail = 0 then 1 else if omitted = 2 ∧ tail = 2 then -1 else 0

private def dual (a b : Transverse) (omitted : Layer) (c : Cell) : ℚ :=
  cutWeight omitted c.1 * rodSign a b c.2

private theorem slab_dual {a b : Transverse} {i : Layer} {z : NativeState}
    (hSlab : FloatingSlab i z) :
    rodDifference a b z = pairing (dual a b i) (strongVoltage z) := by
  have h := hSlab a b
  unfold pairing
  rw [Fintype.sum_prod_type]
  simp_rw [dual, mul_assoc, ← Finset.mul_sum, sum_rodSign_mul]
  have h0 : nextLayer 0 = 1 := rfl
  have h2 : nextLayer 2 = 0 := rfl
  fin_cases i
  · change z.2 (0, a) = z.2 (0, b) at h
    simp +decide [rodDifference, cutWeight, h]
  · change z.2 (1, a) = z.2 (1, b) at h
    simp +decide [rodDifference, cutWeight, strongVoltage, h0, h]
  · change z.2 (2, a) = z.2 (2, b) at h
    simp +decide [rodDifference, cutWeight, strongVoltage, h2, h]

private theorem rodSign_normSq {a b : Transverse} (hab : a ≠ b) :
    normSq (rodSign a b) = 2 := by
  have h (t : Transverse) :
      rodSign a b t ^ 2 = (if t = a then 1 else 0) + (if t = b then 1 else 0) := by
    by_cases ha : t = a
    · subst t
      simp [rodSign, hab]
    · by_cases hb : t = b <;> simp [rodSign, ha, hb, Ne.symm hab]
  norm_num [normSq, h, Finset.sum_add_distrib]

private theorem dual_normSq {a b : Transverse} (hab : a ≠ b) :
    (∑ i, normSq (dual a b i)) = 4 := by
  have h (i : Layer) : normSq (dual a b i) =
      ∑ l, cutWeight i l ^ 2 * normSq (rodSign a b) := by
    simp [normSq, Fintype.sum_prod_type, dual, mul_pow, Finset.mul_sum]
  simp only [h, rodSign_normSq hab, Fin.sum_univ_three]
  decide +kernel

/-- For every split up to a global gauge, a unit difference between distinct
rods forces cost at least κ/4 across the three floating slabs. -/
theorem slab_split_lower {kappa : ℚ} (hk : 0 ≤ kappa) {a b : Transverse} (hab : a ≠ b)
    (fine : NativeState) (pieces : Layer → NativeState) (g : ℚ)
    (hCover : (∑ i, pieces i) = shiftGauge fine g)
    (hSlab : ∀ i, FloatingSlab i (pieces i)) :
    kappa * (rodDifference a b fine) ^ 2 / 4 ≤ ∑ i, channelEnergy kappa (pieces i) := by
  have h := dual_obstruction baseEnergy strongVoltage (dual a b) (rodDifference a b).toAddMonoidHom
    (shiftGauge fine g) pieces hk hCover (fun _ => baseEnergy_nonneg _)
    (fun i => slab_dual (hSlab i))
  change kappa * (rodDifference a b (shiftGauge fine g)) ^ 2 ≤
    (∑ i, normSq (dual a b i)) * ∑ i, channelEnergy kappa (pieces i) at h
  rw [rodDifference_shiftGauge, dual_normSq hab] at h
  linarith

/-- Every rod can carry its own potential with zero x-face current. -/
def channelMode (a : Transverse → ℚ) : NativeState :=
  (0, fun c => a c.2)

@[simp] theorem channelMode_strongVoltage (a : Transverse → ℚ) :
    strongVoltage (channelMode a) = 0 := by
  funext c
  exact sub_self _

/-- A potential of 1 V on one rod and 0 V on the others. -/
def unitMode : NativeState :=
  channelMode (fun t => if t = ((1, 0) : Transverse) then 1 else 0)

theorem unitMode_energy (kappa : ℚ) : channelEnergy kappa unitMode = 12 := by
  have hStrong : strongVoltage unitMode = 0 := channelMode_strongVoltage _
  have hBase : baseEnergy unitMode = 12 := by decide +kernel
  simp [channelEnergy, energy, hStrong, hBase]

theorem unitMode_slab_split {kappa : ℚ} (hk : 0 ≤ kappa)
    (pieces : Layer → NativeState) (g : ℚ) (hCover : (∑ i, pieces i) = shiftGauge unitMode g)
    (hSlab : ∀ i, FloatingSlab i (pieces i)) :
    (kappa / 48) * channelEnergy kappa unitMode ≤ ∑ i, channelEnergy kappa (pieces i) := by
  have h := slab_split_lower hk (a := (1, 0)) (b := (0, 0)) (by decide)
    unitMode pieces g hCover hSlab
  have hUnit : rodDifference (1, 0) (0, 0) unitMode = 1 := by
    norm_num [rodDifference, unitMode, channelMode]
  rw [unitMode_energy]
  norm_num [hUnit] at h
  linarith

/-- Every proposed uniform split bound is exceeded at a finite contrast. -/
theorem unitMode_no_uniform_bound {bound : ℚ} (hBound : 0 ≤ bound) :
    ∃ kappa : ℚ, 1 ≤ kappa ∧ ∀ (pieces : Layer → NativeState) (g : ℚ),
      (∑ i, pieces i) = shiftGauge unitMode g → (∀ i, FloatingSlab i (pieces i)) →
      bound * channelEnergy kappa unitMode < ∑ i, channelEnergy kappa (pieces i) := by
  let kappa := 48 * (bound + 1)
  have hk : 1 ≤ kappa := by dsimp [kappa]; linarith
  refine ⟨kappa, hk, ?_⟩
  intro pieces g hCover hSlab
  have h := unitMode_slab_split (zero_le_one.trans hk) pieces g hCover hSlab
  rw [unitMode_energy] at h ⊢
  dsimp [kappa] at h
  linarith

/-- The fine mode admits coordinate splits for any prescribed slab gauges,
including with all omitted velocity coordinates fixed to zero. -/
theorem unitMode_floating_cover (offsets : Layer → ℚ) :
    ∃ pieces : Layer → NativeState,
      (∑ i, pieces i) = shiftGauge unitMode (∑ i, offsets i) ∧
      ∀ i, (∀ a t, (pieces i).1 a (i, t) = 0) ∧ ∀ t, (pieces i).2 (i, t) = offsets i := by
  have hGauge : Gauged unitMode := by unfold Gauged; decide
  obtain ⟨pieces, hCover, _, hSlab⟩ := native_slab_coordinate_cover unitMode hGauge
  refine ⟨fun i => shiftGauge (pieces i) (offsets i), ?_, ?_⟩
  · rw [sum_shiftGauge, hCover]
  · intro i
    exact ⟨(hSlab i).1, fun t => by simp [shiftGauge, (hSlab i).2]⟩

/-- A coarse space containing the channel offsets admits each channel mode
at its fine energy, with zero-energy slab pieces in any independent gauges. -/
theorem channel_coarse_control (kappa : ℚ) (a : Transverse → ℚ) (offsets : Layer → ℚ) :
    let slabPiece := fun i => shiftGauge (0 : NativeState) (offsets i)
    channelMode a + (∑ i, slabPiece i) = shiftGauge (channelMode a) (∑ i, offsets i) ∧
      (∀ i, FloatingSlab i (slabPiece i)) ∧
      channelEnergy kappa (channelMode a) + (∑ i, channelEnergy kappa (slabPiece i)) =
        channelEnergy kappa (channelMode a) := by
  have hZero : channelEnergy kappa 0 = 0 := by
    have hVoltage (d : Axis) : voltage (0 : NativeState) d = 0 := by
      funext c
      simp [voltage, faceVelocity, cellVelocity]
    simp [channelEnergy, energy, baseEnergy, hVoltage]
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_shiftGauge, Finset.sum_const_zero]
    refine Prod.ext ?_ (funext fun c => ?_)
    · simp [shiftGauge, channelMode]
    · simp [shiftGauge, channelMode]
  · intro i
    simp [FloatingSlab, shiftGauge]
  · simp [hZero]

/-- Choose one reference from n+1 distinct rods and observe the other n
potentials relative to it. -/
def rodDifferences {n : ℕ} (rods : Fin (n + 1) ↪ Transverse) :
    NativeState →ₗ[ℚ] (Fin n → ℚ) :=
  LinearMap.pi (fun j => rodDifference (rods j.succ) (rods 0))

theorem rodDifferences_on_channel_modes {n : ℕ} (rods : Fin (n + 1) ↪ Transverse)
    (d : Fin n → ℚ) : ∃ a : Transverse → ℚ, rodDifferences rods (channelMode a) = d := by
  let a (t : Transverse) : ℚ := ∑ j : Fin n, if rods j.succ = t then d j else 0
  refine ⟨a, funext fun j => ?_⟩
  change a (rods j.succ) - a (rods 0) = d j
  simp [a, rods.injective.eq_iff, Fin.succ_ne_zero]

/-- If an exact decomposition of every channel mode uses a coarse piece and
slab pieces all with zero strong-face voltage, the coarse strong kernel
must span the n independent rod differences. -/
theorem coarse_kernel_rank {n : ℕ} (rods : Fin (n + 1) ↪ Transverse)
    (coarse : Submodule ℚ NativeState)
    (hSplit : ∀ a : Transverse → ℚ,
      ∃ c : ↥(coarse ⊓ LinearMap.ker strongVoltage), ∃ pieces : Layer → NativeState, ∃ g : ℚ,
        (c : NativeState) + (∑ i, pieces i) = shiftGauge (channelMode a) g ∧
        ∀ i, FloatingSlab i (pieces i) ∧ strongVoltage (pieces i) = 0) :
    n ≤ Module.finrank ℚ ↥(coarse ⊓ LinearMap.ker strongVoltage) := by
  let readCoarse := (rodDifferences rods).comp (coarse ⊓ LinearMap.ker strongVoltage).subtype
  have hSurj : Function.Surjective readCoarse := by
    intro d
    obtain ⟨a, ha⟩ := rodDifferences_on_channel_modes rods d
    obtain ⟨c, pieces, g, hCover, hSlab⟩ := hSplit a
    refine ⟨c, funext fun j => ?_⟩
    let read := rodDifference (rods j.succ) (rods 0)
    have hPiece (i : Layer) : read (pieces i) = 0 := by
      change rodDifference (rods j.succ) (rods 0) (pieces i) = 0
      simp [slab_dual (hSlab i).1, (hSlab i).2, pairing]
    have h := congrArg read hCover
    simp only [map_add, map_sum, hPiece, Finset.sum_const_zero, add_zero] at h
    exact h.trans ((rodDifference_shiftGauge _ _ _ _).trans (congrFun ha j))
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective hSurj

end Max.ConductingChannels

/-- info: 'Max.ConductingChannels.slab_split_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ConductingChannels.slab_split_lower

/-- info: 'Max.ConductingChannels.unitMode_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ConductingChannels.unitMode_energy

/-- info: 'Max.ConductingChannels.unitMode_no_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ConductingChannels.unitMode_no_uniform_bound

/-- info: 'Max.ConductingChannels.unitMode_floating_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ConductingChannels.unitMode_floating_cover

/-- info: 'Max.ConductingChannels.channel_coarse_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ConductingChannels.channel_coarse_control

/-- info: 'Max.ConductingChannels.coarse_kernel_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ConductingChannels.coarse_kernel_rank
