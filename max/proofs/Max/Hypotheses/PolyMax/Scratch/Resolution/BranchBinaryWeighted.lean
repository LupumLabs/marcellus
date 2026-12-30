import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryFrame
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentIsolation

/-! # Weighted count at a nearly binary centre

One adapted axis works for every finite sample near the same root.
There is no assumption of transversality, even at the centre. Only
the scalar projections onto this axis enter the weighted determinant
test. The full distances are used to ensure convergence in the chart.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryWeighted

open Electrostatics Conditioned SplitScale BranchSpectrum BranchFlatNormal BranchFlatRay
open BranchBinarySlice BranchBinaryRank BranchFlatDualPhysical BranchFlatMoment
open HeightMomentFrame HeightMomentIsolation LiftProject Finset

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {m : ℕ} {R : ℝ}
variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

theorem estimate (live : ∃ i, q i ≠ 0) (box : UnitBox v) (fit : Fit v)
    (pos : 0 < R) (inj : Function.Injective (point c R v))
    (roots : ∀ i, Equilibrium p q (point c R v i))
    (tiny : ∀ a i, 64*R ≤ dist (point c R v a) (p i))
    {b : ι → ℝ} (large : ∀ i, 1 ≤ b i * |relative p q (point c R v i)|)
    (budget : 2^22 * (∑ i, |v i 0|^m * b i) ≤ 1) :
    Fintype.card ι ≤ 4*m := by
  have one : Function.Injective v := fun i k eq => inj (by simp [point,eq])
  apply BranchBinaryRank.rank one box fit
  intro u M hm hM
  have atom (a : ι) : |u a| ≤ b a * (2^21*M) := by
    have weight := large a
    have nonneg := (pos_of_mul_pos_left (zero_lt_one.trans_le weight) (abs_nonneg _)).le
    have h := isolate live box pos inj roots a (tiny a) hm hM
    refine (le_mul_of_one_le_right (abs_nonneg (u a)) weight).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h nonneg
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (atom i)
    (pow_nonneg (abs_nonneg _) m)).trans ?_
  simp only [← mul_assoc,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right budget hm]

variable [NeZero n]

theorem fit (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (flat : Flat p q c (level (K+14))) (high : Large p q c K)
    (low : BranchBinaryTensor.weak (tensor p q c) ((2:ℝ)^(K+14))⁻¹)
    (box : UnitBox v) (roots : ∀ i, Equilibrium p q (point c (reach p c (K+14)) v i)) :
    Fit v := by
  refine BranchBinaryTensor.fit (harmonic root.1 q) (represents p q c) low
    (by positivity) (binary live root.1 high low) (fun j => ?_)
  refine (zeros box live root flat (fun i => (roots i).2) j).mono ?_
  rw [pow_add _ (K+14) 18]
  field_simp
  norm_num

theorem weighted (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (flat : Flat p q c (level (K+14))) (high : Large p q c K)
    (miss : ¬ SecondGain p q c (K+14)) :
    ∃ e : Space, ‖e‖ = 1 ∧ ∀ {m : ℕ} {T : Finset Space} {b : Space → ℝ},
      (∀ x ∈ T, Equilibrium p q x) → (∀ x ∈ T, dist c x ≤ reach p c (K+14)) →
      (∀ x ∈ T, 1 ≤ b x * |relative p q x|) →
      2^22 * (∑ x ∈ T, (|⟪e,x-c⟫| / reach p c (K+14))^m * b x) ≤ 1 →
      T.card ≤ 4*m := by
  obtain ⟨U,low⟩ := BranchBinaryFrame.rotate live root.1 miss
  refine ⟨U.symm axis,by rw [U.symm.norm_map]; simp [axis],?_⟩
  intro m T b roots close det budget
  let R := reach p c (K+14)
  let v (i : T) := R⁻¹ • U (i.val - c)
  have rp : 0 < R := reach_pos root.1 _
  have box : UnitBox v := by
    intro i k
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans ?_
    rw [show v i = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),U.norm_map,
      ← dist_eq_norm,dist_comm,inv_mul_eq_div,div_le_one rp]
    exact close _ i.property
  have eq (i : T) : point (U c) R v i = U i.val := by
    rw [point,show v i = _ from rfl,smul_inv_smul₀ rp.ne',map_sub,add_sub_cancel]
  have reg (i : T) : Equilibrium (U ∘ p) q (point (U c) R v i) := by
    rw [eq]
    exact HeightMomentFrame.root U (roots _ i.property)
  have inj : Function.Injective (point (U c) R v) := fun i j h =>
    Subtype.ext (U.injective ((eq i).symm.trans (h.trans (eq j))))
  have clear (a : T) (i : Fin n) : 64*R ≤ dist (point (U c) R v a) ((U ∘ p) i) := by
    rw [eq,Function.comp_apply,U.isometry.dist_eq]
    have tiny : 65*R ≤ gap p c := by
      unfold R
      rw [BranchFlatNormal.radius,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm 65]
      exact mul_le_mul_of_nonneg_left
        ((by norm_num : (65:ℝ) ≤ 2^18).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
        (gap_pos root.1).le
    have cl : dist c a.val ≤ R := close _ a.property
    linarith only [tiny,cl,nearest p c i,dist_triangle c a.val (p i)]
  have same : reach (U ∘ p) (U c) (K+14) = R := by rw [reach,gap_eq]; rfl
  have normed := fit live (HeightMomentFrame.root U root)
    (BranchBinaryFrame.flat U root.1 flat) (BranchBinaryFrame.large U root.1 high)
    low box (by rw [same]; exact reg)
  rw [← Fintype.card_coe]
  apply estimate live box normed rp inj reg clear (b := fun i => b i.val)
  · intro i
    rw [eq,HeightMomentFrame.invariant U (roots _ i.property).1]
    exact det _ i.property
  have along (i : T) : |v i 0| = |⟪U.symm axis,i.val-c⟫| / R := by
    rw [show v i = _ from rfl,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr rp),
      inv_mul_eq_div,← U.inner_map_map (U.symm axis),U.apply_symm_apply,axis,
      EuclideanSpace.inner_single_left,conj_trivial,one_mul]
  rw [← T.sum_coe_sort] at budget
  simp only [along]
  exact budget

theorem count {T : Finset Space} {L t : ℕ} (live : ∃ i, q i ≠ 0)
    (root : Equilibrium p q c) (flat : Flat p q c (level (K+14))) (high : Large p q c K)
    (miss : ¬ SecondGain p q c (K+14)) (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, 2 * dist c x ≤ reach p c (K+14))
    (det : ∀ x ∈ T, 1 ≤ (2:ℝ)^L * |relative p q x|)
    (size : T.card ≤ 2^t) (paid : L+22+t ≤ m) : T.card ≤ 4*m := by
  obtain ⟨e,unit,weight⟩ := weighted live root flat high miss
  have pos := reach_pos root.1 (K+14)
  have le (x) (hx : x ∈ T) : |⟪e,x-c⟫| / reach p c (K+14) ≤ (2:ℝ)⁻¹ := by
    have lo := abs_real_inner_le_norm e (x-c)
    rw [unit,one_mul,← dist_eq_norm,dist_comm] at lo
    rw [div_le_iff₀ pos]
    linarith only [lo,close x hx]
  apply weight roots (fun x hx => by linarith [close x hx]) (b := fun _ => 2^L) det
  have cmp := sum_le_sum (s := T) fun x hx =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (div_nonneg (abs_nonneg _) pos.le) (le x hx) m) (show (0:ℝ) ≤ 2^L by positivity)
  apply (mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ 2^22 by positivity)).trans
  have card : (T.card : ℝ) ≤ 2^t := by exact_mod_cast size
  rw [sum_const,nsmul_eq_mul,inv_pow]
  have price := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) paid
  rw [pow_add _ _ t,pow_add _ _ 22] at price
  field_simp
  linarith only [price,mul_le_mul_of_nonneg_left card (by positivity : (0:ℝ) ≤ 2^L*2^22)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryWeighted
