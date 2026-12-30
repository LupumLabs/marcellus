import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticFit

/-! # Nine axial lists at a flat centre with a large third derivative

At a centre with sufficiently small first and second derivatives, a
single axis works for every sample in the ball.
The centre may be singular. Only axial radii and the sampled relative
determinants contribute to the moment budget.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticBox

open Electrostatics SplitScale BranchSpectrum BranchQuarticNormal BranchQuarticLeak
open HeightMomentFrame HeightMomentIsolation
open BranchFlatMoment LiftProject Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n K m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {c : Space} {T : Finset Space}

def radius (p : Fin n → Space) (c : Space) (K : ℕ) := width * reach p c (K+29)

theorem radial (p : Fin n → Space) (c : Space) (K : ℕ) :
    radius p c K = gap p c / (2:ℝ)^(K+69) := by
  rw [radius,BranchFlatNormal.radius,width,pow_add _ K 69,pow_add _ (K+29) 18,pow_add _ K 29]
  ring

theorem positive (off : ∀ i, c ≠ p i) (K : ℕ) : 0 < radius p c K := by
  exact mul_pos (by norm_num [width] : 0 < width) (reach_pos off _)

private def stretch (k : Fin 3) := if k = 0 then width else (1:ℝ)

private theorem stretch_ge (k : Fin 3) : width ≤ stretch k := by
  unfold stretch
  split <;> norm_num [width]

theorem weighted (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (flat : Flat p q c (3*K+121)) (low : ¬ BranchBinarySlice.Large p q c (2*K+74))
    (high : Large p q c K) :
    ∃ e : Space, ‖e‖ = 1 ∧ ∀ {m : ℕ} {T : Finset Space} {b : Space → ℝ},
      (∀ x ∈ T, Equilibrium p q x) → (∀ x ∈ T, dist c x ≤ radius p c K) →
      (∀ x ∈ T, 1 ≤ b x * |relative p q x|) →
      2^22 * (∑ x ∈ T, (|⟪e,x-c⟫| / radius p c K)^m * b x) ≤ 1 →
      T.card ≤ 9*m := by
  obtain ⟨U,r,pay,h⟩ := BranchQuarticFit.adapt live root.1 high
  have center := HeightMomentFrame.root U root
  refine ⟨U.symm axis,by rw [U.symm.norm_map]; simp [axis],?_⟩
  intro m T b roots close det budget
  let R := reach p c (K+29)
  let v (i : T) := R⁻¹ • U (i.val - c)
  let w (i : T) : Space := WithLp.toLp 2 (fun k => v i k / stretch k)
  have rp : 0 < R := reach_pos root.1 _
  have fp : 0 < width := by norm_num [width]
  have wp (k) : 0 < stretch k := fp.trans_le (stretch_ge k)
  have link : Linked v w := by
    intro i k
    change v i k = stretch k * (v i k / stretch k)
    rw [mul_div_cancel₀ _ (wp k).ne']
  have box : UnitBox w := by
    intro i k
    change |v i k / stretch k| ≤ 1
    rw [abs_div,abs_of_pos (wp k),div_le_one (wp k),← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans (le_trans ?_ (stretch_ge k))
    rw [show v i = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),U.norm_map,
      ← dist_eq_norm,dist_comm,inv_mul_eq_div,div_le_iff₀ rp]
    exact close _ i.property
  have eq (i : T) : point (U c) R v i = U i.val := by
    rw [point,show v i = _ from rfl,smul_inv_smul₀ rp.ne',map_sub,add_sub_cancel]
  have reg (i : T) : Equilibrium (U ∘ p) q (point (U c) R v i) := by
    rw [eq]
    exact HeightMomentFrame.root U (roots _ i.property)
  have inj : Function.Injective (point (U c) R v) := fun i j same =>
    Subtype.ext (U.injective ((eq i).symm.trans (same.trans (eq j))))
  have clear (a : T) (i : Fin n) : 64*R ≤ dist (point (U c) R v a) ((U ∘ p) i) := by
    rw [eq,Function.comp_apply,U.isometry.dist_eq]
    have tiny : 65*R ≤ gap p c := by
      unfold R
      rw [BranchFlatNormal.radius,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm 65]
      exact mul_le_mul_of_nonneg_left
        ((by norm_num : (65:ℝ) ≤ 2^18).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
        (gap_pos root.1).le
    have cl : dist c a.val ≤ width * R := close _ a.property
    unfold width at cl
    linarith only [tiny,cl,rp,nearest p c i,dist_triangle c a.val (p i)]
  have same : reach (U ∘ p) (U c) (K+29) = R := by rw [reach,gap_eq]; rfl
  have fit := BranchQuarticFit.reduce live center (BranchBinaryFrame.flat U root.1 flat)
    (BranchQuarticFit.rotate U root.1 low) pay h link box (fun i => by rw [same]; exact (reg i).2)
  rw [← Fintype.card_coe]
  apply BranchSectionRank.weighted live box fit link.compression rp inj reg clear
    (b := fun i => b i.val)
  · intro i
    rw [eq,HeightMomentFrame.invariant U (roots _ i.property).1]
    exact det _ i.property
  have along (i : T) : |w i 0| = |⟪U.symm axis,i.val-c⟫| / radius p c K := by
    change |v i 0 / width| = _ / (width*R)
    rw [abs_div,abs_of_pos fp,show v i = _ from rfl,PiLp.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr rp),inv_mul_eq_div,← U.inner_map_map (U.symm axis),
      U.apply_symm_apply,axis,EuclideanSpace.inner_single_left,conj_trivial,one_mul]
    ring
  rw [← T.sum_coe_sort] at budget
  simp only [along]
  exact budget

/-- Common lower bound on the sampled determinants and a common radial discount. -/
theorem count {L t g : ℕ} (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (flat : Flat p q c (3*K+121)) (low : ¬ BranchBinarySlice.Large p q c (2*K+74))
    (high : Large p q c K)
    (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, 2^g * dist c x ≤ radius p c K)
    (det : ∀ x ∈ T, 1 ≤ (2:ℝ)^L * |relative p q x|)
    (size : T.card ≤ 2^t) (paid : L+22+t ≤ g*m) : T.card ≤ 9*m := by
  obtain ⟨e,unit,weight⟩ := weighted live root flat low high
  have pos := positive root.1 K
  have le (x) (hx : x ∈ T) : dist c x / radius p c K ≤ ((2:ℝ)^g)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ pos (by positivity),one_mul,mul_comm]
    exact close x hx
  have proj (x) (hx : x ∈ T) : |⟪e,x-c⟫| / radius p c K ≤ ((2:ℝ)^g)⁻¹ := by
    apply le_trans _ (le x hx)
    apply div_le_div_of_nonneg_right _ pos.le
    exact (abs_real_inner_le_norm e (x-c)).trans_eq
      (by rw [unit,one_mul,← dist_eq_norm,dist_comm])
  apply weight roots _ (b := fun _ => 2^L) det
  · have cmp := sum_le_sum (s := T) fun x hx =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (div_nonneg (abs_nonneg _) pos.le) (proj x hx) m) (show (0:ℝ) ≤ 2^L by positivity)
    apply (mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ 2^22 by positivity)).trans
    have card : (T.card : ℝ) ≤ 2^t := by exact_mod_cast size
    rw [sum_const,nsmul_eq_mul,inv_pow]
    have price := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) paid
    rw [pow_add _ _ t,pow_add _ _ 22,pow_mul] at price
    field_simp
    linarith only [price,mul_le_mul_of_nonneg_left card (by positivity : (0:ℝ) ≤ 2^L*2^22)]
  intro x hx
  exact (div_le_one pos).mp ((le x hx).trans (inv_le_one_of_one_le₀
    (one_le_pow₀ (by norm_num))))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticBox
