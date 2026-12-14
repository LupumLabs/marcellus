import Navier.CyclicTail.FiveColumn
import Navier.CyclicTail.FiveEntry
import Navier.CyclicTail.RelaxationCommutator

/-! Exact outgoing Gram entries on the cube-five reflection columns. -/

namespace Navier.CyclicTail.Lattice.Five

open ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable def port (x : Lattice) : Lattice :=
  exterior 5 (adjoint (atAmplitude 20) x + atAmplitude 20 x)

/-- The full exterior output of a retained input lives on shell six. -/
theorem port_shell {x : Lattice} (hx : exterior 5 x = 0) :
    exterior 5 (port x) = port x ∧ exterior 6 (port x) = 0 := by
  obtain ⟨hf, hb⟩ := Relaxation.amplitude_support 20 hx
  refine ⟨exterior_idem 5 _, ?_⟩
  have swap (z : Lattice) : exterior 6 (exterior 5 z) = exterior 5 (exterior 6 z) := by
    refine lp.ext (funext fun k => ?_)
    simp only [exterior_apply]
    split_ifs <;> rfl
  rw [port, swap, map_add (exterior 6), hb, hf, add_zero, map_zero]

/-- Recover the full boundary charge from the unrounded corrected diagonal.
The signs cancel on each common site of two valid columns in the same sector. -/
def portGram (_σ : Sector) (u v : Key) : ℚ :=
  if u.1 = v.1 then
    let d := Entry.diagonal u.1 u.2 v.2
    (20 / 3 : ℚ) ^ 2 * (311547 / 1000000 - 16 / 125) *
      ((if u.2 = v.2 then (Entry.orbitSize u.1 : ℚ) else 0) * (311547 / 1000000) -
        d.num / (d.den : ℚ))
  else 0

private theorem port_eq {σ : Sector} {u : Key} (hu : valid σ u) :
    port (column σ u) = (20 / 3 : ℝ) • exterior 5 (symDrift (column σ u)) := by
  simp only [port, atAmplitude, symDrift, map_add, map_smul, adjoint_id, id_apply,
    add_apply, smul_apply, column_out, if_neg hu.1.2.2]
  module

private theorem distinct_sites {u v : Key} (hu : inCore u.1) (hv : inCore v.1)
    (hne : u.1 ≠ v.1) (e f : Sector) : (reflect e u).1 ≠ (reflect f v).1 := by
  intro h
  apply hne
  funext i
  have hi := congrFun h i
  have := hu.1 i
  have := hv.1 i
  rw [reflect_coord, reflect_coord] at hi
  cases he : e i <;> cases hf : f i <;> simp [he, hf, sign] at hi <;> omega

private theorem offsite {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v)
    (hne : u.1 ≠ v.1) :
    ⟪exterior 5 (symDrift (column σ u)), exterior 5 (symDrift (column σ v))⟫_ℝ = 0 := by
  have zero (e f : Sector) :
      ⟪exterior 5 (symDrift (impulse (reflect e u))),
        exterior 5 (symDrift (impulse (reflect f v)))⟫_ℝ = 0 :=
    Direct.boundary_orthogonal (mt (outside_mode 0 e 5 u.1).mp hu.1.2.2)
      (mt (outside_mode 0 f 5 v.1).mp hv.1.2.2) (distinct_sites hu.1 hv.1 hne e f) _ _
  simp only [column, map_smul, map_sum, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum, zero, mul_zero, Finset.sum_const_zero]

private theorem same_color_drift (σ : Sector) (k : Wave) (a b : Fin 3) :
    ⟪drift (column σ (k, a)), column σ (k, b)⟫_ℝ = 0 := by
  have flip (x : Lattice) : checker (drift x) = -drift (checker x) := by
    rw [anticommute, neg_neg]
  have h := checker.inner_map_map (drift (column σ (k, a))) (column σ (k, b))
  rw [flip, checker_column, checker_column, map_smul, inner_neg_left,
    real_inner_smul_left, real_inner_smul_right] at h
  unfold color at h
  split at h <;> linarith only [h]

private theorem same_site (σ : Sector) (k : Wave) (a b : Fin 3) :
    ⟪symDrift (column σ (k, a)), column σ (k, b)⟫_ℝ = 0 := by
  rw [symDrift, smul_apply, add_apply, real_inner_smul_left, inner_add_left, adjoint_inner_left,
    real_inner_comm _ (column σ (k, a)), same_color_drift, same_color_drift]
  ring

private theorem diagonal {σ : Sector} {k : Wave} {a b : Fin 3}
    (hu : valid σ (k, a)) (hv : valid σ (k, b)) :
    ⟪port (column σ (k, a)), port (column σ (k, b))⟫_ℝ =
      (portGram σ (k, a) (k, b) : ℝ) := by
  have h := entry_column hu hv
  rw [Direct.entry, column_inner hu hv, same_site, (Entry.diagonal_rep hu.1 a b).2, q, t] at h
  simp only [Prod.mk.injEq, true_and] at h
  rw [port_eq hu, port_eq hv, real_inner_smul_left, real_inner_smul_right, portGram, if_pos rfl]
  have hm : Entry.orbitSize k = mult k := by rw [mult, Fin.prod_univ_three]; rfl
  dsimp only
  rw [hm]
  split_ifs at * <;> push_cast <;> rw [← h] <;> ring

theorem portGram_eq {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v) :
    ⟪port (column σ u), port (column σ v)⟫_ℝ = (portGram σ u v : ℝ) := by
  by_cases h : u.1 = v.1
  · obtain ⟨k, a⟩ := u
    obtain ⟨l, b⟩ := v
    change k = l at h
    subst l
    exact diagonal hu hv
  · rw [port_eq hu, port_eq hv, real_inner_smul_left, real_inner_smul_right, offsite hu hv h,
      portGram, if_neg h, Rat.cast_zero, mul_zero, mul_zero]

example : portGram ![false, false, false] (![5, 1, 0], 2) (![5, 1, 0], 2) ≠ 0 := by
  decide +kernel

-- Different polarizations at a corner share three outgoing faces.
example : portGram ![false, false, false] (![5, 5, 5], 0) (![5, 5, 5], 2) =
    -408556 / 5963025 := by decide +kernel

end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.port_shell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.port_shell

/-- info: 'Navier.CyclicTail.Lattice.Five.portGram_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.portGram_eq
