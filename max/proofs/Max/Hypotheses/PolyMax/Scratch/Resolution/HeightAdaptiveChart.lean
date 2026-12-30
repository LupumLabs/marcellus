import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCost

/-! # An enlarged linear chart under measured curvature

The transverse inverse may be as expensive as 2^(2k+96). A second
derivative bounded at level k−1 suffices to use a chart of radius
gap/2^(k+106). At level zero the unconditional radius applies. Only
the centre is tested for either derivative condition.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveChart

open Electrostatics Conditioned SplitScale BranchFlatMoment HeightAdaptiveCost
open HeightMomentFrame HeightMomentIsolation BranchChartPlane BranchSpectrum
open HeightMomentAxis LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {n k J m t : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {B : Space →L[ℝ] Space} {T : Finset Space}

theorem fit {ι : Type} [Fintype ι] {v : ι → Space}
    (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c) (weak : Weak p q c k)
    (inv : Inverse p q c axis (precision k) B)
    (box : UnitBox v) (roots : ∀ i, Equilibrium p q (point c (radius p c k) v i)) :
    Fit v 0 := by
  have sp := slope_pos live root.1
  have bound (z : Space) : ‖B z‖ ≤ ((2:ℝ)^precision k / slope p q c) * ‖z‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ sp,mul_comm]
    exact inv.bound _
  have base := HeightMomentPlane.applied (w := fun i => fderiv ℝ (field p q) c (v i))
    (residual box live root weak roots) bound
  intro j nj
  refine ((base j).mono (price (gap_pos root.1) sp (radius_eq p c k))).congr ?_
  intro i
  rw [inv.left]
  simp [BranchCone.perp,axis,nj]

theorem linear (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (weak : Weak p q c k) (strong : ¬Flat p q c (precision k))
    (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, 2^2 * dist c x ≤ radius p c k)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^J * |relative p q x|)
    (size : T.card ≤ 2^t) (budget : J+22+t ≤ 2*m) : T.card ≤ m := by
  obtain ⟨e,along,trans⟩ := (alternative root.1 q _).resolve_left strong
  obtain ⟨D,inv⟩ := exists_inverse live root.1 along trans
  obtain ⟨U,ax⟩ := place inv.unit
  obtain ⟨B,rot⟩ := inverse U root.1 inv
  rw [ax] at rot
  let R := radius p c k
  let v (i : T) := R⁻¹ • U (i.val - c)
  have rp : 0 < R := HeightMomentBox.positive root.1 _
  have bd (i : T) (j : Fin 3) : |v i j| ≤ ((2:ℝ)^2)⁻¹ := by
    rw [← Real.norm_eq_abs]
    apply (PiLp.norm_apply_le _ _).trans
    rw [show v i = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),
      U.norm_map,← dist_eq_norm,dist_comm,inv_mul_eq_div,← one_div,
      div_le_div_iff₀ rp (by positivity),one_mul,mul_comm]
    exact close _ i.property
  have box : UnitBox v := fun i j => (bd i j).trans (by norm_num)
  have eq (i : T) : point (U c) R v i = U i.val := by
    rw [point,show v i = _ from rfl,smul_inv_smul₀ rp.ne',map_sub,add_sub_cancel]
  have reg (i : T) : Equilibrium (U ∘ p) q (point (U c) R v i) := by
    rw [eq]
    exact HeightMomentFrame.root U (roots i i.property)
  have inj : Function.Injective (point (U c) R v) := fun i j h =>
    Subtype.ext (U.injective ((eq i).symm.trans (h.trans (eq j))))
  have clear (a : T) (i : Fin n) : 64*R ≤ dist (point (U c) R v a) ((U ∘ p) i) := by
    rw [eq,Function.comp_apply,U.isometry.dist_eq]
    have cl : 2^2 * dist c a.val ≤ R := close _ a.property
    have le : 128*R ≤ gap p c := small root.1 k
    linarith only [cl,le,rp,nearest p c i,dist_triangle c a.val (p i)]
  have agree : radius (U ∘ p) (U c) k = R := by
    unfold R
    rw [radius_eq,radius_eq,gap_eq]
  have test := fit live (HeightMomentFrame.root U root) (weak.rotate root.1 U) rot box
    (fun i => by rw [agree]; exact reg i)
  rw [← Fintype.card_coe]
  apply HeightMomentRank.weighted live box test rp inj reg clear (b := fun _ => 2^J)
  · intro i
    rw [eq,invariant U (roots i i.property).1]
    exact low i i.property
  have cmp := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (bd i 0) m) (show (0:ℝ) ≤ 2^J by positivity)
  apply (mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ 2^22 by positivity)).trans
  have card : (T.card : ℝ) ≤ 2^t := by exact_mod_cast size
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,inv_pow]
  have pay := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) budget
  rw [pow_add _ _ t,pow_add _ _ 22,pow_mul] at pay
  field_simp
  linarith only [pay,mul_le_mul_of_nonneg_left card (by positivity : (0:ℝ) ≤ 2^J*2^22)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveChart
