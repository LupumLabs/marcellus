import Navier.Analysis.ShearColumnFees
import Navier.Analysis.ShearColumnTrial

/-!
# From integer charges to a continuous time grid

Use the upper endpoint of the density interval as the cell cap. Enclosing
the product of that cap and the uncertain width also covers negative work.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

set_option autoImplicit false
noncomputable section

open Set Ball

variable {T a b α : ℝ} {c : Corner}

private theorem sum_eq (f : ℕ → ℕ) (n : ℕ) : sum f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, ih, Finset.sum_range_succ]

private theorem chunks (c : Corner) (n : ℕ) :
    sum (chunk c) n = ∑ i ∈ Finset.range (64*n), fee c i := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih, chunk, sum_eq, Nat.mul_succ, Finset.sum_range_add]

private theorem cover {x : Ball} {v : ℝ} (h : x.Holds v) :
    (scale:ℝ) * v + scale ≤ charge x := by
  have n : x.pos + x.rad + scale ≤ charge x + x.neg := by unfold charge; omega
  have r : (x.pos:ℝ) + x.rad + scale ≤ (charge x:ℝ) + x.neg := by exact_mod_cast n
  linarith only [r, (abs_le.mp h).2]

private theorem price (peak : LinearPeak T) (ha : c.a.Holds a) (hb : c.b.Holds b) :
    (scale:ℝ) * (grid peak ha hb).price + 1025 * scale ≤ cost c := by
  let cap := fun i => (cell c i (word i) (word (i+1))).upper
  have each (i : ℕ) : (scale:ℝ) * ((T/cells) * cap i) + scale ≤ fee c i :=
    cover ((holds_width peak).mul (holds_upper _))
  have all := Finset.sum_le_sum (s := Finset.range cells) (fun i _ => each i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at all
  have last := cover (endpoint_ok peak)
  have h : (cost c : ℝ) = (charge (terminal (word cells)):ℝ) +
      ∑ i ∈ Finset.range cells, (fee c i:ℝ) := by
    rw [cost, chunks, Nat.cast_add, Nat.cast_sum]
    rfl
  rw [h, Grid.price]
  change (scale:ℝ) * (endpoint T (path T false) (path T true) +
    ∑ i ∈ Finset.range cells, (knotAt T cells (i+1) - knotAt T cells i) * cap i) +
      1025 * scale ≤ _
  simp_rw [step]
  rw [show (cells:ℝ) = 1024 by norm_num [cells]] at all ⊢
  linarith only [all, last]

abbrev Enclosed (T a b α : ℝ) :=
  Fits T (path T false) (path T true) cells (knotAt T cells) a b α

theorem enclose (peak : LinearPeak T) (ha : c.a.Holds a) (hb : c.b.Holds b)
    (h : (cost c:ℝ) ≤ scale * (α + 0.192 * tangent a b) + 1025 * scale) :
    Enclosed T a b α := by
  refine ⟨grid peak ha hb, rfl, rfl, ?_⟩
  exact le_of_mul_le_mul_left (le_of_add_le_add_right ((price peak ha hb).trans h))
    (by norm_num [scale])

theorem corners (peak : LinearPeak T) :
    Enclosed T 1.65 (-0.68) 1.666177146015 ∧
    Enclosed T 1.95 (-0.68) 1.635235782305 ∧
    Enclosed T 1.65 (-0.38) 1.668531522548 ∧
    Enclosed T 1.95 (-0.38) 1.623845476719 := by
  refine ⟨enclose (c := vertex false false) peak ?_ ?_ ?_,
    enclose (c := vertex true false) peak ?_ ?_ ?_,
    enclose (c := vertex false true) peak ?_ ?_ ?_,
    enclose (c := vertex true true) peak ?_ ?_ ?_⟩
  all_goals
    try simp only [cost_ll, cost_hl, cost_lh, cost_hh]
    norm_num [Holds, scale, vertex, point, tangent]

theorem Enclosed.mono {β : ℝ} (h : Enclosed T a b α) (le : α ≤ β) : Enclosed T a b β := by
  obtain ⟨w,n,k,cap⟩ := h
  exact ⟨w,n,k,cap.trans (add_le_add_left le _)⟩

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.corners' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.corners
