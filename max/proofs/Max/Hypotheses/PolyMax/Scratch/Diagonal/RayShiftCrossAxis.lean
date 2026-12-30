import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCross
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSilentExample

/-! # A positive axial test at explicit depth 32

Every axial positive equilibrium has inverse gain one relative to
the unsigned slope. For the two positive charges at distances one
and two, the unshifted data vanish at the starting equilibrium on
every fitted cone. With one positive array floor the shifted test
starts strong and has a first regular loss on every bearing of the
unit square for every d ≥ 32.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossAxis

open Electrostatics Resolution.SplitScale RayRationalFrame JointWeak JointWeakFloor
open JointWeakEntry RayShiftCrossPoint JointAxial

set_option autoImplicit false
noncomputable section

theorem stretch {u : Space} (unit : ‖u‖ = 1) (v : Space) :
    ‖v‖ ≤ ‖v - (3 * inner ℝ u v) • u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,real_inner_comm v u]
  linarith only [sq_nonneg (inner ℝ v u)]

theorem axial {n : ℕ} [NeZero n] {P : Fin n → Space} {Q : Fin n → ℝ} {o u x : Space}
    {b : Fin n → ℝ} (sites : ∀ i, P i = Axial.point o u (b i))
    (unit : ‖u‖ = 1) (hq : ∀ i, 0 < Q i) (zero : Equilibrium P Q x) : Gain P Q x 0 := by
  obtain ⟨t,rfl⟩ := Cauchy.positive_on_axis sites hq zero
  let y := Axial.point o u t
  intro v
  have eq : fderiv ℝ (field P Q) y v = Conditioned.slope P Q y •
      (v - (3 * inner ℝ u v) • u) := by
    rw [fderiv_field zero.1,jacobian_apply,Conditioned.slope,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have disp : y - P i = (t-b i) • u := by
      rw [sites,show y = Axial.point o u t from rfl,Axial.point,Axial.point,
        add_sub_add_left_eq_sub,sub_smul]
    have sq : dist y (P i)^2 = (t-b i)^2 := by
      rw [dist_eq_norm,disp,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]
    have nd : dist y (P i) ≠ 0 := (dist_pos.mpr (zero.1 i)).ne'
    rw [disp,smul_sub,real_inner_smul_left,smul_smul,smul_smul,abs_of_pos (hq i)]
    congr 2
    unfold y at nd sq ⊢
    field_simp
    rw [sq]
  have nn : 0 ≤ Conditioned.slope P Q y := Finset.sum_nonneg fun _ _ => by positivity
  rw [show Axial.point o u t = y from rfl,eq,pow_zero,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left (stretch unit v) nn

theorem array : Function.Injective (p 2) ∧ (∀ i, q 2 i ≠ 0) ∧ (∑ i, q 2 i) ≠ 0 := by
  have ne := dist_pos.mp (show 0 < dist (p 2 0) (p 2 1) by
    rw [apart (by norm_num)]; norm_num)
  refine ⟨fun i j => ?_,fun i => ?_,?_⟩
  · intro h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    rfl
  · fin_cases i <;> norm_num [q]
  norm_num [Fin.sum_univ_two,q]

theorem fixture :
    Nondegenerate (p 2) (q 2) 0 ∧ (∃ f, Fits (p 2) f 0) ∧
    (∀ f, Fits (p 2) f 0 → JointSilent.Silent (p 2) (q 2) f 0) ∧
    ∃ τ, Floor (p 2) (q 2) τ ∧
      (∀ d, 0 ∉ weak (p 2) (q 2) τ d) ∧
      ∀ d ≥ 32, exposed (p 2) (q 2) τ d 0 = RayBudget.square ∧
        ∀ a ∈ RayBudget.square, ∃ y, Event (p 2) (q 2) τ 0 d 0 a y := by
  obtain ⟨root,fit,silent⟩ := JointSilentExample.refusal
  obtain ⟨hp,hq,net⟩ := array
  obtain ⟨τ,floor⟩ := exists_floor hp hq net
  have g := axial (P := p 2) (Q := q 2) (o := 0) (b := ![1,-2])
    (fun i => by fin_cases i <;> simp [p,Axial.point]) unit
    (fun i => by fin_cases i <;> norm_num [q]) root.1
  refine ⟨root,fit,silent,τ,floor,initial floor root.1,fun d hd =>
    ⟨RayShiftCross.entire floor root g hd,fun a sq => ?_⟩⟩
  exact crossing (M := 0) floor root g (by simpa using RayRows.narrow sq) hd

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossAxis
