import Navier.Analysis.ShearColumnCell
import Navier.Analysis.ShearColumnProposal

/-!
# One pair of piecewise linear witnesses for the rectangle
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

set_option autoImplicit false
noncomputable section

open Set Ball

variable {T t a b : ℝ} {c : Corner}

def node (dual : Bool) (i : ℕ) := lift (values (word i) dual)
def path (T : ℝ) (dual : Bool) := interpolate T cells (node dual)

private theorem cells_pos : 0 < cells := by decide

theorem support (peak : LinearPeak T) (dual : Bool) :
    ∀ t ∈ Ioo 0 T, ∀ j : strip.waves, 6 < |j.val.1| → path T dual t j = 0 :=
  interpolate_guard (positive peak) cells_pos _ (fun i => guard _ (off (word i) dual))

private theorem seed : node false 0 = strip.detector := by
  have digits : ∀ i : Fin 13,
      word 0 / radix^i.val % radix = if i.val = 7 then bias+scale else bias := by
    decide +kernel
  rw [node, ← lift_seed]
  apply congrArg lift
  funext j
  by_cases h : j.natAbs ≤ 6
  · have e := digits ⟨(j+6).toNat,by omega⟩
    change word 0 / radix^(j+6).toNat % radix =
      if (j+6).toNat = 7 then bias+scale else bias at e
    simp only [show (j+6).toNat = 7 ↔ j = 1 by omega] at e
    simp only [values, sample, if_pos h, Bool.false_eq_true, ↓reduceIte, add_zero,
      Ball.center, e]
    split <;> norm_num [bias, scale]
  rw [off _ _ _ (by rw [← Int.natCast_natAbs]; omega), if_neg (by omega)]

private theorem trace_cell (peak : LinearPeak T) {i : ℕ} (hi : i < cells)
    (ht : t ∈ Ioo (knotAt T cells i) (knotAt T cells (i+1))) (d : Bool) :
    DifferentiableAt ℝ (path T d) t ∧
    deriv (path T d) t = lift (gradient T (word i) (word (i+1)) d) ∧
    ∃ k ∈ Icc (0:ℝ) 1, path T d t = lift (blend (word i) (word (i+1)) d k) := by
  obtain ⟨⟨k,hk,h⟩,d'⟩ := interpolate_cell (positive peak) cells_pos (node d) i hi ht
  refine ⟨d'.differentiableAt, ?_, k, hk, ?_⟩
  · rw [path, d'.deriv, gradient, map_smul, map_sub]; rfl
  rw [path, h, blend, map_add, map_smul, map_smul]; rfl

def grid (peak : LinearPeak T) (ha : c.a.Holds a) (hb : c.b.Holds b) :
    Grid (velocity a b) T (path T false) (path T true) where
  n := cells
  knot := knotAt T cells
  cap i := (cell c i (word i) (word (i+1))).upper
  first := by simp [knotAt]
  last := last
  order i _ := sub_pos.mp ((step T i).symm ▸
    (div_pos (positive peak) (by norm_num [cells]) : 0 < T/cells))
  seed := by
    have h := interpolate_node (positive peak) cells_pos (node false) 0 (Nat.zero_le _)
    rw [show knotAt T cells 0 = 0 by simp [knotAt]] at h
    exact h.trans seed
  primal := interpolate_cont (positive peak) cells_pos _
  dual := interpolate_cont (positive peak) cells_pos _
  check i hi t ht := by
    obtain ⟨dx,ex,k,hk,x⟩ := trace_cell peak hi ht false
    obtain ⟨dp,ep,m,hm,p⟩ := trace_cell peak hi ht true
    refine ⟨dx,dp,?_⟩
    rw [density_eq a b T t (blend_off _ _ _ _) (blend_off _ _ _ _) x p ex ep]
    exact (holds_total _ _ 17 fun j => row_ok peak ha hb hi ht _ _ hk hm ((j:ℤ)-8)).le

theorem endpoint_ok (peak : LinearPeak T) :
    (terminal (word cells)).Holds (endpoint T (path T false) (path T true)) := by
  have atT (d : Bool) : path T d T = lift (values (word cells) d) := by
    have h := interpolate_node (positive peak) cells_pos (node d) cells le_rfl
    rw [last] at h
    exact h
  rw [endpoint_eq T (atT false) (atT true)]
  exact terminal_ok peak _

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay
