import Mhd.Joule.ResolvedShear
import Mhd.Core.Transfer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! Exact steady charge projection of a transverse shear on a periodic square grid.
A mode is specified by its two second differences, without phase conventions. -/

namespace Mhd.ResolvedShear

noncomputable section

set_option autoImplicit false

variable {ι : Type*} {X Y : Equiv.Perm ι} {a b : ℝ} {u v : ι → ℝ}

open Aeneas.Std in
def rowValue (row : (Usize × I32) × (Usize × I32) × (Usize × I32))
    (back center forward : ℝ) : ℝ :=
  (row.1.2.val * back + row.2.1.2.val * center + row.2.2.2.val * forward) / 8

open Aeneas.Std in
/-- The signed words from the captured tap function give the shear gather
when supplied with the backward, current and forward values in this order. -/
theorem captured_row (X : Equiv.Perm ι) (u : ι → ℝ)
    (base count back center forward : Usize)
    (fits : base.val + count.val ≤ Usize.max + 1)
    (hb : back.val < count.val) (hc : center.val < count.val)
    (hf : forward.val < count.val) :
    ∃ slots, Generated.quadratic_taps base back center forward = .ok (quadraticResult slots) ∧
      (∀ j, SlotInBlock base count (quadraticOffsets back center forward j) (slots j)) ∧
      ∀ i, rowValue (quadraticResult slots) (u (X.symm i)) (u i) (u (X i)) = gather X u i := by
  obtain ⟨slots,run,inside⟩ := quadratic_taps_in_block base count back center forward fits hb hc hf
  refine ⟨slots,run,inside,fun i => ?_⟩
  obtain ⟨a,b,c⟩ := quadratic_weight_values
  simp only [rowValue, quadraticResult, a, b, c, gather]
  norm_num

def Mode (X : Equiv.Perm ι) (a : ℝ) (v : ι → ℝ) : Prop :=
  ∀ i, v (X i) + v (X.symm i) = (2 - a) * v i

private theorem inv_comm (c : Function.Commute X Y) : Function.Commute X.symm Y := by
  intro i
  apply X.injective
  rw [Equiv.apply_symm_apply, c, Equiv.apply_symm_apply]

private theorem shift (c : Function.Commute X Y) (h : Mode Y b v) :
    Mode Y b (fun i => v (X i)) := by
  intro i
  dsimp only
  rw [c, (inv_comm c.symm).symm]
  exact h (X i)

private theorem transferred (c : Function.Commute X Y) (h : Mode Y b u) :
    Mode Y b (mid X u) ∧ Mode Y b (gather X u) := by
  have hp := shift c h
  have hm := shift (inv_comm c) h
  constructor
  · intro i
    unfold mid
    linarith only [h i, hp i]
  · intro i
    unfold gather
    linarith only [h i, hp i, hm i]

/-- Exact witness for the steady potential, up to an additive constant. -/
theorem projected_current (c : Function.Commute X Y) (hx : Mode X a v)
    (hy : Mode Y b v) (nz : a + b ≠ 0) :
    ∃ p, Closed X Y v p ∧ ∀ i, currentX X v p i = b / (a+b) * v i := by
  let p (i : ι) := (v (X.symm i) - v i) / (a+b)
  have j (i : ι) : currentX X v p i = b / (a+b) * v i := by
    simp only [currentX, diff, p, Equiv.symm_apply_apply]
    field_simp
    linarith only [hx i]
  have py : Mode Y b p := by
    intro i
    unfold p
    field_simp
    linarith only [hy i, shift (inv_comm c) hy i]
  refine ⟨p, ?_, j⟩
  intro i
  rw [j, j]
  simp only [currentY, diff, Equiv.apply_symm_apply]
  have balance : b / (a+b) * v i - b / (a+b) * v (X.symm i) = -b * p i := by
    unfold p
    ring
  linarith only [balance, py i]

variable [Fintype ι]

/-- A choice of gauge cannot affect the longitudinal current. -/
theorem current_unique {p q : ι → ℝ} (hp : Closed X Y v p) (hq : Closed X Y v q) :
    currentX X v p = currentX X v q := by
  have zero : Closed X Y 0 (p - q) := by
    intro i
    have a := hp i
    have b := hq i
    simp only [currentX, currentY, diff, Pi.sub_apply, Pi.zero_apply] at a b ⊢
    linarith only [a,b]
  have bound := heat_minimal zero 0
  have empty : heat X Y 0 0 = 0 := by simp [heat, sqSum, currentX, currentY, diff]
  rw [empty, heat] at bound
  have eq : sqSum (currentX X 0 (p - q)) = 0 := by
    linarith only [bound, sqSum_nonneg (currentY Y (p - q)), sqSum_nonneg (currentX X 0 (p - q))]
  unfold sqSum at eq
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp eq i (Finset.mem_univ i)
  have nil := sq_eq_zero_iff.mp h
  simp only [currentX, diff, Pi.sub_apply, Pi.zero_apply] at nil ⊢
  linarith only [nil]

private theorem closed_mode (c : Function.Commute X Y) (hx : Mode X a v)
    (hy : Mode Y b v) (nz : a + b ≠ 0) {p : ι → ℝ} (hp : Closed X Y v p) (i : ι) :
    currentX X v p i = b / (a+b) * v i := by
  obtain ⟨q,hq,j⟩ := projected_current c hx hy nz
  rw [current_unique hp hq, j]

omit [Fintype ι] in
private theorem transpose_gain (hx : Mode X a u) (i : ι) :
    mid X.symm (mid X u) i = (1 - a/4) * u i ∧
    gather X.symm (gather X u) i = (1 - 3/4 * (a/4)^2) * u i := by
  have f := hx (X i)
  have g := hx (X.symm i)
  simp only [mid, gather, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at f g ⊢
  constructor
  · linarith only [hx i]
  · linarith only [hx i, f, g, congrArg (fun z => a*z) (hx i)]

/-- The projected drag is parallel to the original mode. -/
theorem mode_force (c : Function.Commute X Y) (hx : Mode X a u)
    (hy : Mode Y b u) (nz : a + b ≠ 0) {p q : ι → ℝ}
    (hp : Closed X Y (mid X u) p) (hq : Closed X Y (gather X u) q) (i : ι) :
    -mid X.symm (currentX X (mid X u) p) i = -(b / (a+b)) * ((1 - a/4) * u i) ∧
    force X u q i = -(b / (a+b)) * ((1 - 3/4 * (a/4)^2) * u i) := by
  obtain ⟨xm,xg⟩ := transferred (Function.Commute.refl X) hx
  obtain ⟨ym,yg⟩ := transferred c hy
  obtain ⟨em,eg⟩ := transpose_gain hx i
  rw [← em, ← eg]
  constructor
  · simp only [mid, closed_mode c xm ym nz hp]
    ring
  · simp only [force, gather, closed_mode c xg yg nz hq]
    ring

theorem projected_heat (c : Function.Commute X Y) (hx : Mode X a v)
    (hy : Mode Y b v) (nz : a + b ≠ 0) {p : ι → ℝ} (closed : Closed X Y v p) :
    heat X Y v p = b / (a+b) * sqSum v := by
  obtain ⟨q,hq,j⟩ := projected_current c hx hy nz
  rw [le_antisymm (heat_minimal closed q) (heat_minimal hq p)]
  calc
    _ = ∑ i, currentX X v q i * v i := by
      rw [← add_zero (heat _ _ _ _), ← orthogonal hq q]
      simp only [heat, sqSum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold currentX currentY
      ring
    _ = _ := by simp only [j, sqSum, Finset.mul_sum, pow_two, mul_assoc]

theorem mid_gain (hx : Mode X a u) :
    sqSum (mid X u) = (1 - a / 4) * sqSum u := by
  have row (i : ι) : mid X u i ^ 2 + mid X u (X.symm i) ^ 2 =
      2 * (1 - a/4) * u i ^ 2 + (u (X i)^2 + u (X.symm i)^2 - 2*u i^2)/4 := by
    simp only [mid, Equiv.apply_symm_apply]
    linarith only [congrArg (fun z => z * u i) (hx i)]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => row i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum] at sum
  rw [Equiv.sum_comp X.symm (fun i => mid X u i ^ 2),
    Equiv.sum_comp X (fun i => u i ^ 2), Equiv.sum_comp X.symm (fun i => u i ^ 2)] at sum
  unfold sqSum
  linarith only [sum]

theorem quadratic_gain (hx : Mode X a u) :
    sqSum (gather X u) = (1 - 3/4 * (a / 4)^2) * sqSum u := by
  have second : (fun i => u (X.symm i) - 2 * u i + u (X i)) = fun i => -a * u i := by
    funext i
    linarith only [hx i]
  have h := gather_upper_identity X u
  rw [second] at h
  simp only [sqSum, mul_pow, neg_sq, ← Finset.mul_sum] at h
  unfold sqSum
  linarith only [h]

/-- Both heat predictions include the charge projection as well as the transfer. -/
theorem transfer_response (c : Function.Commute X Y) (hx : Mode X a u)
    (hy : Mode Y b u) (nz : a + b ≠ 0) {p q : ι → ℝ}
    (hp : Closed X Y (mid X u) p) (hq : Closed X Y (gather X u) q) :
    heat X Y (mid X u) p = b / (a+b) * ((1 - a/4) * sqSum u) ∧
    heat X Y (gather X u) q = b / (a+b) * ((1 - 3/4 * (a/4)^2) * sqSum u) := by
  obtain ⟨xm,xg⟩ := transferred (Function.Commute.refl X) hx
  obtain ⟨ym,yg⟩ := transferred c hy
  rw [projected_heat c xm ym nz hp, projected_heat c xg yg nz hq,
    mid_gain hx, quadratic_gain hx]
  exact ⟨rfl,rfl⟩

end
end Mhd.ResolvedShear
