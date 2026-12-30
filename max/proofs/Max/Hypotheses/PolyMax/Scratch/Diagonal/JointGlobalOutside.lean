import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalForce
import Max.Hypotheses.PolyMax.Energy.Flux.Limits
import Max.Hypotheses.PolyMax.Exterior
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # Clearance of small-field components at the sites and infinity -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalOutside

open Electrostatics Energy.Flux Conditioned Resolution.SplitScale JointGlobalTail
  Filter Topology Set Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {τ : ℝ}

theorem amplitude_limit (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun x => dist x (p i)^2 * amplitude p q x) (𝓝[≠] (p i)) (𝓝 |q i|) := by
  classical
  have h (j : Fin n) (_ : j ∈ Finset.univ) :
      Tendsto (fun x => dist x (p i)^2 * (|q j| / dist x (p j)^2)) (𝓝[≠] (p i))
        (𝓝 (if j = i then |q i| else 0)) := by
    by_cases eq : j = i
    · subst j
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (mul_div_cancel₀ _ (pow_ne_zero 2 (dist_ne_zero.mpr hx))).symm
    rw [if_neg eq]
    have smooth : ContinuousAt (fun x => dist x (p i)^2 * (|q j| / dist x (p j)^2)) (p i) :=
      ((continuousAt_id.dist continuousAt_const).pow 2).mul
        (continuousAt_const.div ((continuousAt_id.dist continuousAt_const).pow 2)
          (pow_ne_zero 2 (dist_ne_zero.mpr (hp.ne (Ne.symm eq)))))
    simpa using smooth.continuousWithinAt (s := {p i}ᶜ) |>.tendsto
  simpa [amplitude,mul_sum] using tendsto_finsetSum univ h

variable [NeZero n]

theorem away (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (tn : 0 ≤ τ) (ts : τ < 1)
    {x : Space} (hx : x ∈ closure (smallField p q τ)) (i : Fin n) : x ≠ p i := by
  rintro rfl
  have h := ((amplitude_limit hp q i).const_mul τ).eventually_lt (pole_field hp q i)
    (mul_lt_of_lt_one_left (abs_pos.mpr (hq i)) ts)
  obtain ⟨x,hit,low⟩ := (mem_closure_iff_frequently.mp hx).and_eventually
    (eventually_nhdsWithin_iff.mp h) |>.exists
  have small : scale p q x ≤ amplitude p q x := by
    rw [scale_eq]
    exact slope_le_amplitude (gap_pos hit.1) (nearest p x)
  have le := mul_le_mul_of_nonneg_left (hit.2.le.trans (mul_le_mul_of_nonneg_left small tn))
    (sq_nonneg (dist x (p i)))
  exact (low (hit.1 i)).not_ge (le.trans_eq (mul_left_comm ..))

def OneEnd (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) :=
  ∃ R : ℝ, ∀ x ∈ smallField p q τ, R < ‖x‖ →
    ∀ y ∈ smallField p q τ, R < ‖y‖ → y ∈ connectedComponentIn (smallField p q τ) x

theorem unique_end (p : Fin n → Space) (ne : |∑ i, q i| ≠ τ * ∑ i, |q i|) :
    OneEnd p q τ := by
  rcases ne.lt_or_gt with low|high
  · obtain ⟨R,_,good⟩ := exterior_component p low
    exact ⟨R,fun x _ far _ _ hy => good.self_of_nhds x far hy⟩
  obtain ⟨R,_,good⟩ := exterior_test p q τ (lt_mem_nhds (sub_pos.mpr high))
  refine ⟨R,?_⟩
  intro x hx far
  have pos : 0 < ‖x‖ ^ 2 * (‖field p q x‖ - τ * scale p q x) :=
    (good.self_of_nhds x far).2
  exact False.elim (pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (sub_nonpos.mpr hx.2.le)))

theorem choose (p : Fin n → Space) (active : ∃ i, q i ≠ 0) (L : ℕ) :
    ∃ τ : ℝ, eps L < τ ∧ τ < ((2:ℝ)^L)⁻¹ ∧ OneEnd p q τ := by
  obtain ⟨i,hi⟩ := active
  have pos : 0 < ∑ i, |q i| := sum_pos' (fun j _ => abs_nonneg _)
    ⟨i,mem_univ _,abs_pos.mpr hi⟩
  have ep := eps_pos L
  have eq : ((2:ℝ)^L)⁻¹ = 4*eps L := by unfold eps; ring
  rw [eq]
  by_cases mid : |∑ i, q i| = (2*eps L) * ∑ i, |q i|
  · exact ⟨3*eps L,by linarith,by linarith,unique_end p (mid.trans_lt
      (mul_lt_mul_of_pos_right (by linarith) pos)).ne⟩
  exact ⟨2*eps L,by linarith,by linarith,unique_end p mid⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalOutside
