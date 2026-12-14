import Navier.CyclicTail.PeakSeedSparse
import Navier.CyclicTail.PeakSeedOctant

/-!
# The second shell can carry both squared actions

An input on the orbit of (0, -13, -1) in the first component reaches
(0, -15, -1) under both actions. The sparse computation only visits local
sites. The synthesis identities transfer it to the full lattice.

For every R > 2 the same family of inputs reaches radius R + m under
both powers of order m. At (0, -(R+1), -1) there is just one incoming
neighbor from the radius-R cube. The Leray projectors preserve its first
component. The rank-one terms do not contribute in that component.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant

open ContinuousLinearMap

set_option autoImplicit false

def index (R : ℕ) : Sparse.Index (frame R) := ⟨find R, hit⟩

def seed13 (i : Index 15) : ℚ := if i.val = (0, 13, 1) then 1 else 0

def probe15 : Index 15 := ⟨(0, 15, 1), by decide⟩

theorem shell_values :
    (index 15).forward ((index 15).forward seed13) probe15 = 10 / 3349 ∧
    (index 15).backward ((index 15).backward seed13) probe15 = 50 / 22261 := by
  decide +kernel

private theorem seed_pad (i : Index 15) (hi : outsideCube 13 ((frame 15).rep i).1) :
    seed13 i = 0 := by
  apply if_neg
  intro h
  change outsideCube 13 (key i.val).1 at hi
  rw [outside, h] at hi
  exact (by decide : ¬ 13 < radius (0, 13, 1)) hi

/-- Truncation to a single extra shell misses a nonzero coefficient of
each squared action, even for a deleted fixed input on one signed orbit. -/
theorem squared_leak :
    let y := (frame 15).synth (fun i => (seed13 i : ℝ))
    deletedFixed y ∧ exterior 13 y = 0 ∧
    exterior 14 ((-weightedGenerator) ((-weightedGenerator) y)) ≠ 0 ∧
    exterior 14 (adjoint (-weightedGenerator) (adjoint (-weightedGenerator) y)) ≠ 0 := by
  dsimp only
  obtain ⟨hf, hb⟩ := (index 15).squares (R := 13) (covers 15) seed13 seed_pad
  rw [← hf, ← hb]
  have out : outsideCube 14 ((frame 15).rep probe15).1 := by
    rw [frame, outside]
    decide
  refine ⟨(frame 15).deleted_synth _, (frame 15).support_synth_of_zero _
    (fun i h => by simp [seed_pad i h]), ?_, ?_⟩
  · intro h
    have zero := ((frame 15).support_iff _).mp h probe15 out
    norm_num [shell_values.1] at zero
  · intro h
    have zero := ((frame 15).support_iff _).mp h probe15 out
    norm_num [shell_values.2] at zero

/-- A sequence of waves with a transverse first coordinate. -/
def ray (R : ℕ) : Wave := ![0, -(R : ℤ), -1]

private theorem ray_step (R : ℕ) : neighbor (ray (R + 1)) 1 false = ray R := by
  funext i
  fin_cases i <;> simp [ray, neighbor, sign]

private theorem ray_tail {R : ℕ} (h : 2 < R) : tail (ray R) :=
  ⟨1, by simpa [ray] using h⟩

private theorem proj_ray (R : ℕ) (u : Vec) : project (ray R) u 0 = u 0 := by
  simp [project, waveVec, ray]

private theorem ray_weight (R : ℕ) : (weight (ray R) : ℝ) = R ^ 2 + (1 : ℝ) := by
  simp [weight, Fin.sum_univ_three, ray]

private theorem ray_pair {R : ℕ} (h : 2 < R) (u : Vec) :
    block (ray (R + 1)) 1 false u 0 = 3 / ((R : ℝ) ^ 2 + 1) * u 0 ∧
    symBlock (ray (R + 1)) 1 false u 0 =
      (3 / ((R : ℝ) ^ 2 + 1) * u 0 - 3 / (((R : ℝ) + 1) ^ 2 + 1) * u 0) / 2 := by
  have hw (n : ℕ) : (ray n) ((1 : Fin 3) + 1) = -1 := rfl
  have hc : 0 ≠ ((1 : Fin 3) + 1) := by decide
  simp only [block, symBlock, ray_step, ray_tail h, ray_tail (Nat.lt_succ_of_lt h), and_self,
    ↓reduceIte, PiLp.smul_apply, proj_ray, ray_weight, PiLp.add_apply, smul_eq_mul, hw,
    PiLp.single_apply, hc, sign]
  norm_num
  field_simp
  ring

private theorem zero_above {R : ℕ} {x : Lattice} (hx : exterior R x = 0)
    {k : Wave} (hk : R < (k 1).natAbs) : x k = 0 := by
  have he := congrArg (fun y : Lattice => y k) hx
  dsimp only at he
  rw [exterior_apply, if_pos ⟨1, hk⟩] at he
  exact he

private theorem off_ray {R : ℕ} {x : Lattice} (hx : exterior R x = 0)
    (j : Fin 3) (s : Bool) (h : j ≠ 1 ∨ s ≠ false) :
    x (neighbor (ray (R + 1)) j s) = 0 := by
  refine zero_above hx ?_
  by_cases he : j = 1
  · subst j
    have hs : s = true := by simpa using h
    simp [hs, neighbor, sign, ray]
    omega
  · simp [neighbor, Ne.symm he, ray]
    omega

private theorem ray_sum {R : ℕ} {x : Lattice} (hx : exterior R x = 0)
    (A : Wave → Fin 3 → Bool → Vec → Vec) (hz : ∀ j s, A (ray (R + 1)) j s 0 = 0) :
    ∑ j, ∑ s, A (ray (R + 1)) j s (x (neighbor (ray (R + 1)) j s)) =
      A (ray (R + 1)) 1 false (x (ray R)) := by
  rw [Finset.sum_eq_single (1 : Fin 3)]
  · rw [Finset.sum_eq_single false]
    · rw [ray_step]
    · intro s _ hs
      rw [off_ray hx 1 s (.inr hs), hz]
    · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun s _ => by rw [off_ray hx j s (.inl hj), hz]
  · simp

/-- Transfer of the first component across the outer face. -/
theorem ray_action {R : ℕ} (h : 2 < R) {x : Lattice} (hx : exterior R x = 0) :
    (-weightedGenerator) x (ray (R + 1)) 0 = 10 / ((R : ℝ) ^ 2 + 1) * x (ray R) 0 ∧
    adjoint (-weightedGenerator) x (ray (R + 1)) 0 =
      -10 / (((R : ℝ) + 1) ^ 2 + 1) * x (ray R) 0 := by
  have ha : x (ray (R + 1)) = 0 := zero_above hx (by simp [ray]; omega)
  have hd : drift x (ray (R + 1)) = block (ray (R + 1)) 1 false (x (ray R)) := by
    rw [drift_action]
    exact ray_sum hx block (by simp [block, project])
  have hs : symDrift x (ray (R + 1)) = symBlock (ray (R + 1)) 1 false (x (ray R)) := by
    rw [symDrift_apply]
    exact ray_sum hx symBlock (symBlock_zero _)
  have adj : adjoint drift x = (2 : ℝ) • symDrift x - drift x := by
    rw [symDrift, smul_apply, add_apply, smul_smul]
    norm_num
  obtain ⟨f, g⟩ := ray_pair h (x (ray R))
  simp only [weightedGenerator, map_neg, map_sub, map_smul, adjoint_one,
    neg_apply, sub_apply, smul_apply, one_apply_eq_self, adj,
    lp.coeFn_neg, lp.coeFn_sub, lp.coeFn_smul, Pi.neg_apply, Pi.sub_apply,
    Pi.smul_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    ha, hd, hs, f, g, PiLp.zero_apply]
  constructor <;> ring

private def Reaches (R : ℕ) (x : Lattice) : Prop :=
  exterior R x = 0 ∧ x (ray R) 0 ≠ 0

private theorem step_reaches {R : ℕ} (h : 2 < R) {x : Lattice} (hx : Reaches R x) :
    Reaches (R + 1) ((-weightedGenerator) x) ∧
    Reaches (R + 1) (adjoint (-weightedGenerator) x) := by
  obtain ⟨a, b⟩ := generator_support hx.1
  obtain ⟨f, g⟩ := ray_action h hx.1
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
  · rw [f]
    exact mul_ne_zero (by positivity) hx.2
  · rw [g]
    exact mul_ne_zero (div_ne_zero (by norm_num) (by positivity)) hx.2

private theorem Reaches.outside {R : ℕ} {x : Lattice} (hx : Reaches (R + 1) x) :
    exterior R x ≠ 0 := by
  intro h
  exact hx.2 (by rw [zero_above h (k := ray (R + 1)) (by simp [ray]; omega)]; rfl)

/-- Each power needs its own shell. One deleted fixed vector at radius R
simultaneously witnesses this for every power and both directions. -/
theorem sharp_shells (R : ℕ) (h : 2 < R) :
    ∃ x : Lattice, deletedFixed x ∧ exterior R x = 0 ∧ ∀ n : ℕ,
      exterior (R + n + 1) (((-weightedGenerator) ^ (n + 1)) x) = 0 ∧
      exterior (R + n + 1) ((adjoint (-weightedGenerator) ^ (n + 1)) x) = 0 ∧
      exterior (R + n) (((-weightedGenerator) ^ (n + 1)) x) ≠ 0 ∧
      exterior (R + n) ((adjoint (-weightedGenerator) ^ (n + 1)) x) ≠ 0 := by
  let i : Index R := ⟨(0, R, 1), by simp [radius, live]; omega⟩
  let c : Index R → ℝ := fun j => if j = i then 1 else 0
  let x := (frame R).synth c
  have hx : Reaches R x := by
    constructor
    · apply (frame R).support_synth
      intro j
      change ¬outsideCube R (key j.val).1
      rw [outside, not_lt]
      exact j.property.1
    · change (frame R).synth c ((frame R).rep i).1 ((frame R).rep i).2 ≠ 0
      rw [Frame.synth_rep]
      simp [c]
  have hit (n : ℕ) :
      Reaches (R + n) (((-weightedGenerator) ^ n) x) ∧
      Reaches (R + n) ((adjoint (-weightedGenerator) ^ n) x) := by
    induction n with
    | zero => simpa using And.intro hx hx
    | succ n ih =>
      simp only [pow_succ', mul_apply_eq_comp, Nat.add_succ]
      exact ⟨(step_reaches (by omega) ih.1).1, (step_reaches (by omega) ih.2).2⟩
  refine ⟨x, (frame R).deleted_synth c, hx.1, fun n => ?_⟩
  obtain ⟨f, b⟩ := hit (n + 1)
  exact ⟨f.1, b.1, f.outside, b.outside⟩

end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.shell_values' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.shell_values

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.squared_leak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.squared_leak

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.ray_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.ray_action

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.sharp_shells' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.sharp_shells
