import Navier.CyclicTail.DirectRows
import Navier.CyclicTail.Far
import Navier.CyclicTail.Reflection
import Mathlib.Data.Nat.Sqrt

/-! Weighted exterior estimate for the radius-five direct certificate. -/

namespace Navier.CyclicTail.Lattice.Direct

open scoped InnerProductSpace

set_option autoImplicit false

private instance (x w y z p : ℕ) : Decidable (Fits x w y z p) := by
  unfold Fits
  dsimp only
  infer_instance

/-- Zero inside the core, then three, two, and one on successive shells. -/
private def radial (m : ℕ) : ℕ := if 5 < m then 1 + (8 - m) else 0

/-- Propose a spectral cap at scale 10000. The scan checks both inequalities. -/
private def guess (x w y z : ℕ) : ℕ :=
  let d := y * y + z * z
  let a := x * x + d
  let b := w * w + d
  let ab := a * b
  let r := (x + w) * y
  let t := (ab + 1) * r * r + (a * a * a + b * b * b) * z * z
  let u := r * r + ab * z * z
  let delta := t * t - 4 * ab * u * u
  (112500000 * (t + delta.sqrt + 1) / (ab * ab * ab)).sqrt + 1

private def pair (x y z : ℕ) : ℕ :=
  guess x (inward x) y z * radial (max (inward x) (max y z)) +
  guess x (x + 1) y z * radial (max (x + 1) (max y z))

private def check (x y z : ℕ) : Bool :=
  decide (5 < max x (max y z) →
    Fits x (inward x) y z (guess x (inward x) y z) ∧
    Fits x (x + 1) y z (guess x (x + 1) y z) ∧
    pair x y z + pair y z x + pair z x y ≤ 1280 * radial (max x (max y z)))

private def scan : Bool :=
  (List.range 12).all fun x => (List.range 12).all fun y => (List.range 12).all fun z =>
    check x y z

set_option maxHeartbeats 12000000 in
private theorem scanned : scan = true := by decide +kernel

private def cubeRadius (k : Wave) : ℕ := max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)

private theorem outside_iff (m : ℕ) (k : Wave) : outsideCube m k ↔ m < cubeRadius k := by
  simp [outsideCube, cubeRadius, Fin.exists_fin_succ]

private theorem cyclic (k : Wave) (j : Fin 3) :
    cubeRadius k = max (k j).natAbs (max (k (j + 1)).natAbs (k (j + 2)).natAbs) := by
  fin_cases j <;> simp +decide [cubeRadius] <;> omega

private noncomputable def wt (k : Wave) : ℝ := radial (cubeRadius k)

private theorem shifted (k : Wave) (j : Fin 3) (s : Bool) :
    wt (neighbor k j s) =
      (radial (max (neighbor k j s j).natAbs (max (k (j + 1)).natAbs (k (j + 2)).natAbs)) : ℝ) := by
  rw [wt, cyclic _ j,
    show neighbor k j s (j + 1) = k (j + 1) from
      if_neg ((by decide : ∀ i : Fin 3, i + 1 ≠ i) j),
    show neighbor k j s (j + 2) = k (j + 2) from
      if_neg ((by decide : ∀ i : Fin 3, i + 2 ≠ i) j)]

private theorem bounds (k : Wave) (hk : outsideCube 5 k) :
    ∃ f : Fin 3 → Bool → ℝ, (∀ j s, EdgeBound k j s (f j s)) ∧
      ∑ j, ∑ s, f j s * wt (neighbor k j s) ≤ 16 / 125 * wt k := by
  by_cases h : outsideCube 11 k
  · refine ⟨fun _ _ => 3 / (2 * 72), fun j s => ⟨by norm_num, fun u v hu hv =>
      far_edge_at k j s u v hu hv (r := 11) (by decide) h (by norm_num) (by norm_num)⟩, ?_⟩
    have one (l : Wave) (hl : outsideCube 8 l) : wt l = 1 := by
      rw [outside_iff] at hl
      simp [wt, radial, show 5 < cubeRadius l by omega, show 8 - cubeRadius l = 0 by omega]
    obtain ⟨i, hi⟩ := h
    have adj (j : Fin 3) (s : Bool) : wt (neighbor k j s) = 1 := by
      refine one _ ⟨i, ?_⟩
      unfold neighbor sign
      split_ifs <;> omega
    norm_num [adj, one k ⟨i, by omega⟩]
  · have small (i : Fin 3) : (k i).natAbs < 12 := Nat.lt_succ_of_le
      (le_of_not_gt fun hi => h ⟨i, hi⟩)
    have hs := scanned
    simp only [scan, List.all_eq_true, List.mem_range, check, decide_eq_true_eq] at hs
    have hc (j : Fin 3) := hs _ (small j) _ (small (j+1)) _ (small (j+2))
      (by rw [← cyclic]; exact (outside_iff _ _).mp hk)
    let f := fun j s => (guess (k j).natAbs (neighbor k j s j).natAbs
      (k (j+1)).natAbs (k (j+2)).natAbs : ℝ) / 10000
    refine ⟨f, ?_, ?_⟩
    · intro j s
      obtain ⟨r, hin, hout⟩ := orientation k j
      unfold f
      apply covered
      apply Or.inr
      rcases (by decide : ∀ a b : Bool, a = b ∨ a = !b) s r with e | e
      · rw [e, hin]
        exact (hc j).1
      · rw [e, hout]
        exact (hc j).2.1
    · have hp (j : Fin 3) : ∑ s, f j s * wt (neighbor k j s) =
          (pair (k j).natAbs (k (j+1)).natAbs (k (j+2)).natAbs : ℝ) / 10000 := by
        obtain ⟨r, hin, hout⟩ := orientation k j
        have swap (g : Bool → ℝ) : ∑ s, g s = g r + g (!r) := by
          cases r <;> simp [add_comm]
        rw [swap]
        simp only [f, shifted, hin, hout, pair, Nat.cast_add, Nat.cast_mul]
        ring
      simp only [hp]
      rw [Fin.sum_univ_three, ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, wt,
        show (16 / 125 : ℝ) = 1280 / 10000 by norm_num, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      have hr := (Nat.cast_le (α := ℝ)).mpr (hc 0).2.2
      rw [Nat.cast_mul, Nat.cast_ofNat] at hr
      exact hr

theorem five_rows : ∃ w c, DirectRows 5 (16 / 125) w c := by
  choose! f hf hs using bounds
  let c := fun k m => ∑ j, ∑ s, if neighbor k j s = m then f k j s else 0
  refine ⟨wt, c, ?_, ?_, ?_⟩
  · intro k hk
    rw [wt, radial, if_pos ((outside_iff 5 k).mp hk)]
    positivity
  · intro k hk m _ u v
    rw [symDrift_apply]
    simp only [inner_sum, c, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    by_cases he : neighbor k j s = m
    · rw [if_pos he, he, lp.single_apply_self, real_inner_comm, symBlock_inner]
      have hcap := (hf k hk j s).1
      refine ((hf k hk j s).2 _ _ (project_transverse _ _) (project_transverse _ _)).trans ?_
      gcongr <;> exact norm_project_le _ _
    · rw [if_neg he, lp.single_apply_ne _ _ _ he, symBlock_zero]
      simp
  · intro k hk
    simp only [c, Finset.sum_mul]
    apply le_trans _ (hs k hk)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq]
    split
    · exact le_rfl
    · exact mul_nonneg (hf k hk j s).1 (Nat.cast_nonneg _)

theorem five_exterior (x : Lattice) (hx : exterior 5 x = x) :
    ⟪symDrift x, x⟫_ℝ ≤ (16 / 125 : ℝ) * ‖x‖ ^ 2 := by
  obtain ⟨_, _, h⟩ := five_rows
  exact h.bound x hx

end Navier.CyclicTail.Lattice.Direct

/-- info: 'Navier.CyclicTail.Lattice.Direct.five_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Direct.five_rows

/-- info: 'Navier.CyclicTail.Lattice.Direct.five_exterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Direct.five_exterior
