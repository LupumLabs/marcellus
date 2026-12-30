import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionFlow
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePlane

/-! # Opposing projections at a common receiver

A strip width for the signed force changes and a spatial width for
the original sites imply an explicit lower price for the negative
part of the exactly balanced projection. Both widths may depend
on the physical array. At least seven sites force both signs.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionRefusal

open Electrostatics Resolution.BranchEigen RayPruneProjectionAtom RayPruneProjectionPlane
open RayPruneProjectionWidth RayPruneProjectionFlow JointWeakDeletePlane
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e v : Space}
  {c d R : ℝ} {j : Fin n}

theorem lower (thick : Thick p q c) (cp : 0 < c) (width : Width p d)
    (root : Equilibrium p q x) (ax : Axis p q x e) (norm : Normal p q x e v)
    (unit : ‖v‖ = 1) (j : Fin n) (rp : 0 < R) (bound : ∀ i, dist x (p i) ≤ R) :
    ↑(n - 6 : ℕ) * (c*d) ≤ 2 * back p q x e v j * R^2 := by
  let B := (Finset.univ.erase j).filter fun i => |delta p q x e j i| ≤ c
  let T := Finset.univ.erase j \ B
  have high : B.card ≤ 2 := thick x root e ax.1 j
  have card : n - 6 ≤ T.card - 3 := by
    have count := Finset.card_le_card_sdiff_add_card (s := Finset.univ.erase j) (t := B)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      Fintype.card_fin] at count
    change n - 1 ≤ T.card + B.card at count
    omega
  have price (i) (hi : i ∈ T) : c/R^2 * dist x (p i)^2 ≤ |delta p q x e j i| := by
    obtain ⟨mem,away⟩ := Finset.mem_sdiff.mp hi
    have big : c < |delta p q x e j i| :=
      lt_of_not_ge fun h => away (Finset.mem_filter.mpr ⟨mem,h⟩)
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (bound i) 2)
      (by positivity : 0 ≤ c/R^2))
    rw [div_mul_cancel₀ c (by positivity)]
    exact big.le
  have cost := bill root.1 ax norm unit width (a := c/R^2) (by positivity) price
  rw [← div_le_iff₀ (by positivity)]
  refine le_trans ?_ cost
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (mul_pos cp width.1).le

theorem opposing (thick : Thick p q c) (cp : 0 < c) (width : Width p d)
    (root : Equilibrium p q x) (ax : Axis p q x e) (norm : Normal p q x e v)
    (unit : ‖v‖ = 1) (j : Fin n) (large : 7 ≤ n) :
    (∃ i, 0 < force p q x e v j i) ∧ ∃ i, force p q x e v j i < 0 := by
  have point : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j,Finset.mem_univ _⟩
  let S := Finset.univ.sup' point fun i => dist x (p i)
  have bound (i) : dist x (p i) ≤ S :=
    Finset.le_sup' (f := fun i => dist x (p i)) (Finset.mem_univ i)
  have pos := (dist_pos.mpr (root.1 j)).trans_le (bound j)
  have h := lower thick cp width root ax norm unit j pos bound
  have live : 0 < n - 6 := by omega
  have dp := width.1
  have backPos : 0 < back p q x e v j := by
    by_contra! neg
    have rev := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) neg) (sq_nonneg S)
    exact (show 0 < ((n - 6 : ℕ) : ℝ) * (c*d) by positivity).not_ge (h.trans rev)
  constructor
  · rw [← symmetry root.1 ax norm] at backPos
    by_contra! no
    simp [max_eq_right (no _)] at backPos
  by_contra! no
  simp [back,max_eq_right (neg_nonpos.mpr (no _))] at backPos

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionRefusal
