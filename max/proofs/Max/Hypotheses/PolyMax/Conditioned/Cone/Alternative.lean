import Max.Hypotheses.PolyMax.Conditioned.Cone

/-! # Two sources of residual angular complexity

Only linearly many roots can avoid both conditions. Either both signs
carry substantial inverse-cube weight, or the majority sign carries
substantial weight outside every narrow double cone.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Cone

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {sg : ℝ}

def opposed (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (sg : ℝ) : ℝ :=
  ∑ i, if 0 ≤ sg * q i then 0 else |q i| / dist x (p i)^3

def transverse (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (sg : ℝ) : ℝ :=
  ∑ i, if 0 ≤ sg * q i ∧ |⟪e,x-p i⟫| < (15/16 : ℝ) * ‖x-p i‖
    then |q i| / dist x (p i)^3 else 0

private theorem loss_bound {z : Space} (nz : z ≠ 0) (e : Space) (a sg m : ℝ) (hm : 0 ≤ m) :
    m * loss e (NormedSpace.normalize z) sg a ≤
      31/256 * m + (2/3 - 31/256) * (if 0 ≤ sg*a then 0 else m) +
      225/256 * (if 0 ≤ sg*a ∧ |⟪e,z⟫| < 15/16 * ‖z‖ then m else 0) := by
  by_cases sign : 0 ≤ sg*a
  · simp only [loss,sign,if_true,true_and]
    split
    · linarith only [mul_nonneg hm (sq_nonneg ⟪e,NormedSpace.normalize z⟫)]
    · rename_i near
      have pos := norm_pos_iff.mpr nz
      have small : (15/16 : ℝ) ≤ |⟪e,NormedSpace.normalize z⟫| := by
        rw [NormedSpace.normalize,real_inner_smul_right,← div_eq_inv_mul,abs_div,abs_of_pos pos]
        exact (le_div_iff₀ pos).mpr (le_of_not_gt near)
      have le := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15/16) small 2
      rw [sq_abs] at le
      linarith only [mul_le_mul_of_nonneg_left le hm]
  · simp only [loss,sign,if_false,false_and]
    linarith

theorem defect_le (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (e : Space) (sg : ℝ) :
    defect p q x e sg ≤ 31/256 * slope p q x + (2/3 - 31/256) * opposed p q x sg +
      225/256 * transverse p q x e sg := by
  simp only [defect,slope,opposed,transverse,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => loss_bound (sub_ne_zero.mpr (off i)) e (q i) sg _ (by positivity)

/-- The minority can carry up to three eighths of the total weight,
with no angular restriction at all on those sites. -/
theorem majority (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (sign : |sg| = 1)
    (mass : opposed p q x sg ≤ 3/8 * slope p q x)
    (thin : transverse p q x e sg ≤ 1/1024 * slope p q x) :
    Coherent p q 6 x := by
  refine ⟨e,sg,unit,sign,?_⟩
  have nn : 0 ≤ slope p q x := sum_nonneg fun i _ => by positivity
  linarith only [defect_le off q e sg, mass, thin, nn]

def Mixed (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  ∀ sg : ℝ, |sg| = 1 → 3/8 * slope p q x < opposed p q x sg

def Broad (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  ∃ sg : ℝ, |sg| = 1 ∧ opposed p q x sg ≤ 3/8 * slope p q x ∧
    ∀ e : Space, ‖e‖ = 1 → 1/1024 * slope p q x < transverse p q x e sg

theorem alternative (root : Equilibrium p q x) :
    SlopeResolved p q 6 x ∨ Mixed p q x ∨ Broad p q x := by
  by_cases reg : SlopeResolved p q 6 x
  · exact .inl reg
  right
  by_cases mix : Mixed p q x
  · exact .inl mix
  unfold Mixed at mix
  push Not at mix
  obtain ⟨sg,sign,mass⟩ := mix
  exact .inr ⟨sg,sign,mass,fun _ unit =>
    lt_of_not_ge fun low => reg ((majority root.1 unit sign mass low).resolved root)⟩

/-- The significance test of R2.H2.R3 can use any reference weight. -/
theorem Broad.witness (h : Broad p q x) :
    ∃ sg : ℝ, |sg| = 1 ∧ opposed p q x sg ≤ 3/8 * slope p q x ∧
      ∀ e : Space, ‖e‖ = 1 → ∀ j, ∃ i,
        (1/1024 : ℝ) / n * (|q j| / dist x (p j)^3) < |q i| / dist x (p i)^3 ∧
        0 ≤ sg * q i ∧ |⟪e,x-p i⟫| < 15/16 * ‖x-p i‖ := by
  obtain ⟨sg,sign,mass,wide⟩ := h
  refine ⟨sg,sign,mass,?_⟩
  intro e unit j
  let m (i : Fin n) := |q i| / dist x (p i)^3
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  by_contra no
  apply (wide e unit).not_ge
  calc
    _ ≤ ∑ _i : Fin n, (1/1024 : ℝ) / n * m j := by
      refine sum_le_sum fun i _ => ?_
      split
      · rename_i h
        exact le_of_not_gt fun lt => no ⟨i,lt,h⟩
      · unfold m
        positivity
    _ = 1/1024 * m j := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (f := m)
      (fun _ _ => by unfold m; positivity) (mem_univ j)) (by norm_num)

end
end Max.Hypotheses.PolyMax.Conditioned.Cone
