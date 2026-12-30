import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Form
import Max.Hypotheses.PolyMax.Annulus.Distance
import Max.Hypotheses.PolyMax.Annulus.Fractional.Geometry

/-! # Charged distance ratios after a common rescaling -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n : ℕ} {p : Fin n → Space} {M : ℝ} {a : Fin n → ℂ}
  {P : (Fin n → ℂ) → ℂ} {z : Lift.Point n}

private theorem normalize (m : Fractional.Geometry p M)
    (ha : ∀ i, a i ≠ 0) (hz : Lift.system p a z = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • Lift.radii z‖ ≤ 1 ∧
      ∀ i, ‖a i‖ * factor (c • Lift.radii z) i ≤ M^200 * ‖a‖ := by
  by_cases ne : Nonempty (Fin n)
  case neg =>
    haveI : IsEmpty (Fin n) := not_nonempty_iff.mp ne
    exact ⟨1,one_ne_zero,(pi_norm_le_iff_of_nonneg zero_le_one).mpr isEmptyElim,isEmptyElim⟩
  obtain ⟨k,_,top⟩ := univ.exists_max_image (fun j => ‖Lift.radii z j‖) univ_nonempty
  have pos := norm_pos_iff.mpr (Lift.nonzero hz k)
  refine ⟨(Lift.radii z k)⁻¹,inv_ne_zero (Lift.nonzero hz k),?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Pi.smul_apply,norm_smul,norm_inv,inv_mul_le_iff₀ pos,mul_one]
    exact top _ (mem_univ i)
  intro i
  have spread (j) : ‖a j‖ ≤ M * ‖a‖ :=
    (norm_le_pi_norm a j).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [m.two]))
  have le := Distance.weighted_compare (x := z ∘ Sum.inl) m.two m.size m.sites i
    (m.margin.marked i) (ha i) (norm_le_pi_norm a i) spread (Lift.squares hz)
    (Lift.nonzero hz) (Distance.vector_force p (Lift.force hz)) k
  rw [factor,Pi.smul_apply,norm_smul,norm_inv,mul_pow,inv_pow,mul_inv,inv_inv,
    ← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (Lift.nonzero hz i)) 2),
    mul_assoc _ ‖a‖]
  exact le

theorem factor_nonneg (r : Fin n → ℂ) (i : Fin n) : 0 ≤ factor r i := by
  unfold factor
  positivity

theorem normalized (m : Fractional.Geometry p M) (h : Form P)
    (ha : ∀ i, a i ≠ 0) (hz : Lift.system p a z = 0) :
    ∃ r : Fin n → ℂ, ‖r‖ ≤ 1 ∧ (∀ i, r i ≠ 0) ∧
      (∀ i, ‖a i‖ * factor r i ≤ M^200 * ‖a‖) ∧ evaluate P z = quotient P r ∧
      ∀ s, evaluate P (Lift.sign s z) = quotient P (Path.flip s r) := by
  obtain ⟨c,hc,le,control⟩ := normalize m ha hz
  refine ⟨_,le,fun i => ?_,control,(h.scale hc _).symm,fun s => ?_⟩
  · exact mul_ne_zero hc (Lift.nonzero hz i)
  rw [evaluate,Lift.radii_sign,← scale_flip,h.scale hc]

theorem Form.comparable (h : Form P) (m : Fractional.Geometry p M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ a : Fin n → ℂ,
      (∀ i, R ≤ ‖a i‖ ∧ ‖a i‖ ≤ 2*R) → ∀ z, Lift.system p a z = 0 → ‖evaluate P z‖ ≤ C := by
  obtain ⟨C,hC,le⟩ := h.control
  refine ⟨C * (2*M^200)^n,by positivity,fun R hr a box z hz => ?_⟩
  obtain ⟨r,sm,_,bound,eq,_⟩ := normalized m h
    (fun i => norm_pos_iff.mp (hr.trans_le (box i).1)) hz
  rw [eq,norm_quotient]
  apply mul_le_mul (le _ sm).1 _ (prod_nonneg fun i _ => factor_nonneg _ i) hC
  have norm : ‖a‖ ≤ 2*R :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (box i).2
  refine le_trans (b := ∏ _ : Fin n, (2*M^200)) ?_ (by simp)
  refine prod_le_prod (fun i _ => factor_nonneg _ i) fun i _ => le_of_mul_le_mul_left ?_ hr
  calc
    _ ≤ ‖a i‖ * factor r i := mul_le_mul_of_nonneg_right (box i).1 (factor_nonneg _ _)
    _ ≤ M^200 * ‖a‖ := bound i
    _ ≤ M^200 * (2*R) := by gcongr
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
