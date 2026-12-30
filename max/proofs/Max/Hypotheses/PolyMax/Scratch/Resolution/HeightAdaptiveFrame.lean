import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveQuartic

/-! # One chart criterion for linear and quadratic responses

The map from normalized coordinates w to physical chart coordinates v
is diagonal with positive entries bounded by one. A contraction for each
transverse linear coordinate also controls both binary quadrics, so the
same four lists of axial moments suffice in either case.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveFrame

open Electrostatics SplitScale LiftProject HeightMomentFrame HeightMomentIsolation
open HeightAdaptiveKernelCover BranchFlatMoment BranchFlatCost BranchBinaryRank
open BranchHarmonicScale Finset

set_option autoImplicit false
noncomputable section

variable {n D : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
  {R : ℝ} {U : Frame} {d : Fin 3 → ℝ}

theorem fit {ι : Type} [Fintype ι] {w : ι → Space}
    (h : ∀ j : Fin 3, j ≠ 0 → Cost w (fun i => w i j) (1/4)) : Fit w := by
  have y := h 1 (by decide)
  have z := h 2 (by decide)
  exact ⟨(y.mul z).mono (by norm_num),((y.pow 2).sub (z.pow 2)).mono (by norm_num)⟩

omit [NeZero n] in
def Model (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) (d : Fin 3 → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {v w : ι → Space},
    (∀ i j, v i j = d j * w i j) → UnitBox w →
    (∀ i, Equilibrium p q (point c R v i)) → Fit w

theorem chart (live : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i) (rp : 0 < R)
    (tiny : 128*R ≤ gap p c) (scale : ∀ j, HeightMomentBox.radius p c D ≤ d j * R)
    (limit : ∀ j, d j ≤ 1) (model : Model (U ∘ p) q (U c) R d) :
    Chart p q D 0 c := by
  intro J S roots close low
  rw [pow_zero,one_mul]
  by_contra! many
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have sz : T.card ≤ 2^(J+53+3) := by
    rw [size,pow_add]
    have := Nat.lt_two_pow_self (n := J+53)
    norm_num
    omega
  have dp (j) := pos_of_mul_pos_left ((HeightMomentBox.positive off D).trans_le (scale j)) rp.le
  let v (i : T) := R⁻¹ • U (i.val - c)
  let w (i : T) : Space := WithLp.toLp 2 (fun j => v i j / d j)
  have link (i : T) (j : Fin 3) : v i j = d j * w i j := (mul_div_cancel₀ _ (dp j).ne').symm
  have compress : Compression v w := ⟨d,fun j => by rw [abs_of_pos (dp j)]; exact limit j,link⟩
  have bd (i : T) (j : Fin 3) : |w i j| ≤ ((2:ℝ)^2)⁻¹ := by
    change |v i j / d j| ≤ _
    rw [abs_div,abs_of_pos (dp j),div_le_iff₀ (dp j),← Real.norm_eq_abs]
    apply (PiLp.norm_apply_le ..).trans
    rw [show v i = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),
      U.norm_map,← dist_eq_norm,dist_comm,inv_mul_eq_div,div_le_iff₀ rp,
      mul_assoc,le_inv_mul_iff₀ (by positivity)]
    exact (close _ (sub i.property)).trans (scale j)
  have box : UnitBox w := fun i j => (bd i j).trans (by norm_num)
  have eq (i : T) : point (U c) R v i = U i.val := by
    rw [point,show v i = _ from rfl,smul_inv_smul₀ rp.ne',map_sub,add_sub_cancel]
  have reg (i : T) : Equilibrium (U ∘ p) q (point (U c) R v i) := by
    rw [eq]
    exact HeightMomentFrame.root U (roots i (sub i.property))
  have inj : Function.Injective (point (U c) R v) := fun i j h =>
    Subtype.ext (U.injective ((eq i).symm.trans (h.trans (eq j))))
  have clear (a : T) (i : Fin n) : 64*R ≤ dist (point (U c) R v a) ((U ∘ p) i) := by
    rw [eq,Function.comp_apply,U.isometry.dist_eq]
    have cl := (close a.val (sub a.property)).trans (scale 0)
    have near := mul_le_of_le_one_left rp.le (limit 0)
    linarith only [tiny,cl,rp,near,nearest p c i,dist_triangle c a.val (p i)]
  suffices T.card ≤ 4*(J+53) by omega
  rw [← Fintype.card_coe]
  apply BranchHarmonicScale.weighted live box (model link box reg) compress rp inj reg clear
    (b := fun _ => 2^J)
  · intro i
    rw [eq,HeightMomentFrame.invariant U (roots _ (sub i.property)).1]
    exact low _ (sub i.property)
  have cmp := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (bd i 0) (J+53)) (show (0:ℝ) ≤ 2^J by positivity)
  apply (mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ 2^22 by positivity)).trans
  have card : (T.card : ℝ) ≤ 2^(J+53+3) := by exact_mod_cast sz
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,inv_pow]
  have pay := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show J+22+(J+53+3) ≤ 2*(J+53) by omega)
  rw [pow_add _ _ (J+53+3),pow_add _ J 22,pow_mul] at pay
  field_simp
  linarith only [pay,mul_le_mul_of_nonneg_left card (by positivity : (0:ℝ) ≤ 2^J*2^22)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveFrame
