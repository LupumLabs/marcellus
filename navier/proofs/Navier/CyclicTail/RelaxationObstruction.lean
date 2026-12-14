import Navier.CyclicTail.DriftSupport
import Navier.CyclicTail.Rayleigh
import Navier.CyclicTail.RelaxationGramian

/-!
# A shell-three obstruction to scalar weights

Restrict the existing integer Rayleigh witness to the first active shell.
All directed edges are summed on the full signed cube, with a zero input
beyond shell three. No assumption on the metric off this shell is needed.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

namespace ShellThree

open Rayleigh (radius dot velocity)

/-- The strong coordinates of the shell-three restriction. -/
def witness : Lattice := inside 3 Rayleigh.witness

private theorem outside_iff (n : ℕ) (k : Wave) :
    (∃ i, n < (k i).natAbs) ↔ n < radius k := by
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, radius, lt_max_iff]
  rfl

private theorem active {k : Wave} (h : radius k = 3) : tail k :=
  (outside_iff 2 k).mpr (by omega)

theorem witness_apply (k : Wave) :
    witness k = if radius k = 3 then Rayleigh.witness k else 0 := by
  simp only [witness, inside, sub_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_sub, Pi.sub_apply, exterior_apply, outside_iff]
  split_ifs with h e e
  · omega
  · exact sub_self _
  · exact sub_zero _
  · have ht : ¬tail k := mt (outside_iff 2 k).mp (by omega)
    simp [Rayleigh.witness_core ht]

theorem support : exterior 3 witness = 0 ∧ exterior 2 witness = witness := by
  constructor
  · simp [witness, inside, exterior_idem]
  · refine lp.ext (funext fun k => ?_)
    rw [exterior_apply, witness_apply]
    split
    · rfl
    · rename_i h
      exact (if_neg (mt active h)).symm

theorem witness_transverse (k : Wave) : transverse k (witness k) := by
  rw [witness_apply]
  split
  · exact Rayleigh.witness_transverse k
  · simp [transverse]

theorem witness_odd (k : Wave) : witness (-k) = -witness k := by
  simp [witness_apply, radius, Rayleigh.witness_odd]
  split <;> simp

private def massAt (k : Wave) : ℤ :=
  if radius k = 3 then dot k k ^ 2 * dot (velocity k) (velocity k) else 0

private def edgeAt (k : Wave) (j : Fin 3) (s : Bool) : ℤ :=
  if radius k = 3 ∧ radius (neighbor k j s) = 3 then Rayleigh.drift k j s else 0

private def row (k : Wave) : ℤ × ℤ :=
  let pair := fun j => edgeAt k j true + edgeAt k j false
  (massAt k, pair 0 + pair 1 + pair 2)

private def site (x y z : ℕ) : Wave := ![(x : ℤ)-3, (y : ℤ)-3, (z : ℤ)-3]

private def subtotal (f : ℕ → ℤ × ℤ) := ((List.range 7).map f).sum

private def plane (x : ℕ) := subtotal fun y => subtotal fun z => row (site x y z)

private def expected : ℕ → ℤ × ℤ
  | 0 | 6 => (449068433173, -153628502586)
  | 1 | 5 => (113060397644, -54098797188)
  | 2 | 4 => (300722732616, -237902162436)
  | 3 => (822879134700, 124358529888)
  | _ => (0, 0)

set_option maxHeartbeats 1000000 in
private theorem planes (x : ℕ) (hx : x < 7) : plane x = expected x := by
  interval_cases x <;> decide +kernel

private def index : ℕ × ℕ × ℕ ↪ Wave where
  toFun p := site p.1 p.2.1 p.2.2
  inj' := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
    have hx := congrFun h 0
    have hy := congrFun h 1
    have hz := congrFun h 2
    simp [site] at hx hy hz
    exact Prod.ext hx (Prod.ext hy hz)

private def cube : Finset Wave :=
  (Finset.range 7 ×ˢ (Finset.range 7 ×ˢ Finset.range 7)).map index

private theorem mem_cube {k : Wave} (h : radius k = 3) : k ∈ cube := by
  let n := fun i => (k i + 3).toNat
  unfold radius at h
  apply Finset.mem_map.mpr
  refine ⟨(n 0, n 1, n 2), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range, n]
    omega
  · funext i
    change site (n 0) (n 1) (n 2) i = k i
    fin_cases i <;> simp [site, n] <;> omega

private theorem subtotal_eq (f : ℕ → ℤ × ℤ) :
    subtotal f = ∑ x ∈ Finset.range 7, f x := by
  rw [← List.toFinset_range, List.sum_toFinset f List.nodup_range]
  rfl

private theorem totals :
    ∑ k ∈ cube, (massAt k, ∑ j, ∑ s, edgeAt k j s) =
      (2548582261566, -766900394532) := by
  simp only [cube, Finset.sum_map, Finset.sum_product, Fin.sum_univ_three, Fintype.sum_bool]
  calc
    _ = ∑ x ∈ Finset.range 7, plane x := by simp only [plane, subtotal_eq]; rfl
    _ = ∑ x ∈ Finset.range 7, expected x := Finset.sum_congr rfl fun x hx =>
      planes x (Finset.mem_range.mp hx)
    _ = _ := by rw [← subtotal_eq]; decide +kernel

private theorem finite_pair (x : Lattice) :
    ⟪x, witness⟫_ℝ = ∑ k ∈ cube, ⟪x k, witness k⟫_ℝ := by
  rw [lp.inner_eq_tsum]
  apply tsum_eq_sum
  intro k hk
  rw [witness_apply, if_neg (mt mem_cube hk), inner_zero_right]

private theorem mass_at (k : Wave) : ⟪witness k, witness k⟫_ℝ = (massAt k : ℝ) := by
  rw [witness_apply, massAt]
  split
  · exact Rayleigh.witness_mass_at k
  · simp

private theorem edge_at (k : Wave) (j : Fin 3) (s : Bool) :
    ⟪block k j s (witness (neighbor k j s)), witness k⟫_ℝ = (edgeAt k j s : ℝ) := by
  rw [witness_apply, witness_apply, edgeAt]
  by_cases hk : radius k = 3
  · by_cases hl : radius (neighbor k j s) = 3
    · rw [if_pos hl, if_pos hk, if_pos ⟨hk, hl⟩, Rayleigh.signed_block]
    · simp [hl, block, project]
  · simp [hk]

theorem mass : ‖witness‖ ^ 2 = 2548582261566 := by
  have h := congrArg Prod.fst totals
  rw [Prod.fst_sum] at h
  rw [← real_inner_self_eq_norm_sq, finite_pair]
  simp only [mass_at, ← Int.cast_sum, h]
  norm_num

theorem pairing : ⟪drift witness, witness⟫_ℝ = -766900394532 := by
  have h := congrArg Prod.snd totals
  rw [Prod.snd_sum] at h
  rw [finite_pair]
  simp only [drift_action, sum_inner, edge_at, ← Int.cast_sum, h]
  norm_num

theorem energy : ⟪atAmplitude 20 witness, witness⟫_ℝ = -7752386874 := by
  change ⟪witness + (20 / 6 : ℝ) • drift witness, witness⟫_ℝ = _
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, mass, pairing]
  norm_num

theorem negative_slack {M : Lattice →L[ℝ] Lattice} {w ρ : ℝ}
    (hw : 0 < w) (hρ : 0 ≤ ρ) (h : M witness = w • witness) :
    slack M ρ 20 witness < 0 := by
  rw [slack, h, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm, energy, mass]
  exact mul_neg_of_pos_of_neg hw (by linarith only [hρ])

end ShellThree

/-- Any positive scalar action on shell three fails the Lyapunov inequality
at amplitude twenty, even at rate zero and regardless of the outer weights. -/
theorem shell_three_obstruction {M : Lattice →L[ℝ] Lattice} {w ρ : ℝ}
    (hw : 0 < w) (hρ : 0 ≤ ρ)
    (shell : ∀ p, exterior 3 p = 0 → exterior 2 p = p → M p = w • p) :
    ¬ ∀ x, 0 ≤ slack M ρ 20 x := by
  intro h
  exact (ShellThree.negative_slack hw hρ
    (shell _ ShellThree.support.1 ShellThree.support.2)).not_ge (h _)

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.ShellThree.support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.ShellThree.support

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.ShellThree.witness_transverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.ShellThree.witness_transverse

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.ShellThree.witness_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.ShellThree.witness_odd

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.ShellThree.mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.ShellThree.mass

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.ShellThree.pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.ShellThree.pairing

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.ShellThree.energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.ShellThree.energy

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.ShellThree.negative_slack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.ShellThree.negative_slack

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.shell_three_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.shell_three_obstruction
