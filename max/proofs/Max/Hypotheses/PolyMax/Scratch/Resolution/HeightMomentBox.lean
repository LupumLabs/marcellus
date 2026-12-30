import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentPlane

/-! # Direct counting in a box with two resolved transverse directions

Let c be any equilibrium admitting a transverse inverse with relative
cost 2^L, and write R=gap(c)/2^(L+20). In the ball of radius R·2^−g,
a selection of at most 2^t equilibria with absolute relative determinant
at least 2^−K has size at most m whenever gm ≥ K+t+22. Neither the
centre nor the unselected roots need to be regular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentBox

open Electrostatics Conditioned HeightMomentIsolation BranchChartPlane SplitScale
open LiftProject Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L m K g t : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e : Space} {B : Space →L[ℝ] Space} {T : Finset Space}

def radius (p : Fin n → Space) (c : Space) (L : ℕ) :=
  gap p c / (2:ℝ)^(L+20)

theorem positive (off : ∀ i, c ≠ p i) (L : ℕ) :
    0 < radius p c L := div_pos (gap_pos off) (by positivity)

theorem small (off : ∀ i, c ≠ p i) (L : ℕ) :
    128 * radius p c L ≤ gap p c := by
  refine HeightMomentPlane.small (L := L) (positive off L) ?_
  rw [radius,mul_div_cancel₀ _ (by positivity)]

def near (p : Fin n → Space) (c : Space) (L g : ℕ) (x : Space) : Prop :=
  (2:ℝ)^g * dist c x ≤ radius p c L

theorem weighted_axis (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (inv : Inverse p q c HeightMomentFrame.axis L B)
    (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, dist c x ≤ radius p c L)
    {b : Space → ℝ} (low : ∀ x ∈ T, 1 ≤ b x * |relative p q x|)
    (cost : 2^22 * (∑ x ∈ T, (|⟪HeightMomentFrame.axis,x-c⟫| / radius p c L)^m * b x) ≤ 1) :
    T.card ≤ m := by
  let R := radius p c L
  have pos : 0 < R := positive root.1 L
  let v (i : T) := R⁻¹ • (i.val - c)
  let ρ (i : T) := dist c i.val / R
  have bound (i : T) : ρ i ≤ 1 := (div_le_one pos).mpr (close i i.property)
  have size (i : T) (j : Fin 3) : |v i j| ≤ ρ i := by
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans_eq ?_
    rw [show v i = _ from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
      ← dist_eq_norm,dist_comm,inv_mul_eq_div]
  have eq (i : T) : point c R v i = i.val := by
    rw [point, show v i = _ from rfl, smul_inv_smul₀ pos.ne', add_sub_cancel]
  have reg (i : T) : Equilibrium p q (point c R v i) := (eq i).symm ▸ roots i i.property
  have inj : Function.Injective (point c R v) := fun i j h =>
    Subtype.ext ((eq i).symm.trans (h.trans (eq j)))
  have tiny : (2:ℝ)^(L+20) * R ≤ gap p c := by
    unfold R radius
    rw [mul_div_cancel₀ _ (by positivity)]
  have clear (a : T) (i : Fin n) : 64*R ≤ dist (point c R v a) (p i) := by
    rw [eq]
    have le : dist c a.val ≤ R := close _ a.property
    linarith [HeightMomentPlane.small pos tiny, nearest p c i, dist_triangle c a.val (p i)]
  have box : BranchFlatMoment.UnitBox v := fun i k => (size i k).trans (bound i)
  have fit := HeightMomentPlane.fit live root inv box reg pos tiny
  rw [← Fintype.card_coe]
  apply HeightMomentRank.weighted live box fit pos inj reg clear (b := fun i => b i.val)
  · intro i
    rw [eq]
    exact low _ i.property
  have axis (i : T) : |v i 0| = |⟪HeightMomentFrame.axis,i.val-c⟫| / R := by
    rw [show v i = _ from rfl,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),
      inv_mul_eq_div,HeightMomentFrame.axis,EuclideanSpace.inner_single_left,conj_trivial,one_mul]
  rw [← T.sum_coe_sort] at cost
  simp only [axis]
  exact cost

/-- Only the projected radii enter this cost, even at a singular centre. -/
theorem weighted (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (inv : Inverse p q c e L B) (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, dist c x ≤ radius p c L)
    {b : Space → ℝ} (low : ∀ x ∈ T, 1 ≤ b x * |relative p q x|)
    (cost : 2^22 * (∑ x ∈ T, (|⟪e,x-c⟫| / radius p c L)^m * b x) ≤ 1) :
    T.card ≤ m := by
  obtain ⟨U,hu⟩ := HeightMomentFrame.place inv.unit
  obtain ⟨D,rot⟩ := HeightMomentFrame.inverse U root.1 inv
  rw [hu] at rot
  have eq : radius (U ∘ p) (U c) L = radius p c L := by
    rw [radius,radius,HeightMomentFrame.gap_eq]
  rw [← Finset.card_image_of_injective T U.injective]
  apply weighted_axis live (HeightMomentFrame.root U root) rot (b := fun z => b (U.symm z))
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact HeightMomentFrame.root U (roots x hx)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [U.isometry.dist_eq,eq]
    exact close x hx
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [HeightMomentFrame.invariant U (roots x hx).1 q,U.symm_apply_apply]
    exact low x hx
  rw [sum_image U.injective.injOn,← hu]
  simp only [← map_sub,U.inner_map_map,eq,U.symm_apply_apply]
  exact cost

theorem count (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (inv : Inverse p q c e L B) (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, near p c L g x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^K * |relative p q x|)
    (size : T.card ≤ 2^t) (budget : K+22+t ≤ g*m) : T.card ≤ m := by
  have pos := positive root.1 L
  have le (x) (hx : x ∈ T) : dist c x / radius p c L ≤ ((2:ℝ)^g)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ pos (by positivity), one_mul, mul_comm]
    exact close x hx
  have projected (x) (hx : x ∈ T) : |⟪e,x-c⟫| / radius p c L ≤ ((2:ℝ)^g)⁻¹ := by
    apply le_trans _ (le x hx)
    apply div_le_div_of_nonneg_right _ pos.le
    exact (abs_real_inner_le_norm e (x-c)).trans_eq
      (by rw [inv.unit,one_mul,← dist_eq_norm,dist_comm])
  apply weighted live root inv roots _ (b := fun _ => 2^K) low
  · have cmp := sum_le_sum (s := T) fun x hx =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (div_nonneg (abs_nonneg _) pos.le) (projected x hx) m) (show (0:ℝ) ≤ 2^K by positivity)
    apply (mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ 2^22 by positivity)).trans
    have card : (T.card : ℝ) ≤ 2^t := by exact_mod_cast size
    rw [sum_const,nsmul_eq_mul,inv_pow]
    have price := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) budget
    rw [pow_add _ _ t,pow_add _ _ 22,pow_mul] at price
    field_simp
    linarith only [price, mul_le_mul_of_nonneg_left card (by positivity : (0:ℝ) ≤ 2^K*2^22)]
  intro x hx
  exact (div_le_one pos).mp ((le x hx).trans (inv_le_one_of_one_le₀
    (one_le_pow₀ (by norm_num))))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentBox
