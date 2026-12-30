import Max.Hypotheses.PolyMax.Conditioned.Line.Estimate
import Max.Hypotheses.PolyMax.Meridian.Dual.Isolation

/-! # Linear growth already at one bit of conditioning

Take identical positive charges at consecutive integers along a line.
The derivative on the axis multiplies transverse vectors by the sum of
inverse cubes and axial vectors by minus twice that sum. Together with
the endpoint estimate this gives a one-bit bound at each gap zero.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

namespace Line

def row (n : ℕ) (e : Space) (j : Fin n) : Space := (j.val : ℝ) • e

variable {n : ℕ} {e : Space} {t : ℝ}

private theorem distance (unit : ‖e‖ = 1) (t : ℝ) (j : Fin n) :
    dist (t • e) (row n e j) = |t - j.val| := by
  rw [dist_eq_norm, row, ← sub_smul, norm_smul, unit, mul_one, Real.norm_eq_abs]

private theorem away (unit : ‖e‖ = 1) (i : Fin n)
    (ht : t ∈ Set.Ioo (i.val : ℝ) (i.val + 1 : ℝ)) (j : Fin (n+1)) :
    t • e ≠ row (n+1) e j := by
  rw [← dist_pos, distance unit]
  exact (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).trans_le (gap_distance j)

private theorem axial (unit : ‖e‖ = 1) (t : ℝ) :
    let F := field (row n e) (fun _ => 1) (t • e)
    F = ⟪F,e⟫ • e := by
  simp only [field, sum_inner, real_inner_smul_left, Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [row, ← sub_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, unit,
    one_pow, mul_one, smul_smul]

private theorem gap_zero (unit : ‖e‖ = 1) (i : Fin n) :
    ∃ t ∈ Set.Ioo (i.val : ℝ) (i.val + 1 : ℝ),
      Equilibrium (row (n+1) e) (fun _ => 1) (t • e) := by
  let F := field (row (n+1) e) (fun _ => 1)
  let g (s : ℝ) := ⟪F (s • e),e⟫
  have pole (j : Fin (n+1)) :
      ∀ᶠ s : ℝ in 𝓝[≠] (j.val : ℝ), 0 < (s-j.val) * |s-j.val| * g s := by
    have h := Meridian.pole_sign (p := row (n+1) e) (q := fun _ => 1) (a := 0)
      (v := e) (fun _ => one_pos) unit (by simp [unit]) (b := j.val)
      ⟨j,by rw [zero_add, row]⟩
    simpa only [zero_add] using h
  have step : (i.val : ℝ) < i.val + 1 := by linarith
  have l := pole i.castSucc
  have r := pole i.succ
  rw [Fin.val_castSucc] at l
  rw [Fin.val_succ, Nat.cast_succ] at r
  obtain ⟨s,hs,pos⟩ := ((show ∀ᶠ s in 𝓝[>] (i.val : ℝ), s ∈ Set.Ioo (i.val : ℝ)
    (i.val + 1 : ℝ) from Ioo_mem_nhdsGT step).and (l.filter_mono (nhdsGT_le_nhdsNE _))).exists
  obtain ⟨u,hu,neg⟩ := ((show ∀ᶠ u in 𝓝[<] (i.val + 1 : ℝ), u ∈ Set.Ioo (i.val : ℝ)
    (i.val + 1 : ℝ) from Ioo_mem_nhdsLT step).and (r.filter_mono (nhdsLT_le_nhdsNE _))).exists
  have p : 0 < g s := pos_of_mul_pos_right pos
    (mul_nonneg (sub_nonneg.mpr hs.1.le) (abs_nonneg _))
  have m : g u < 0 := neg_of_mul_pos_right neg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2.le) (abs_nonneg _))
  have cont : ContinuousOn g (Set.Ioo (i.val : ℝ) (i.val + 1 : ℝ)) := by
    intro w hw
    have h : ContinuousAt F (w • e) := (hasStrictFDerivAt_field (away unit i hw)).continuousAt
    exact (ContinuousAt.inner (𝕜 := ℝ) (h.comp (f := fun z : ℝ => z • e)
      (continuousAt_id.smul continuousAt_const)) continuousAt_const).continuousWithinAt
  obtain ⟨z,hz,zero⟩ := isPreconnected_Ioo.intermediate_value hu hs cont
    (show (0 : ℝ) ∈ Set.Icc (g u) (g s) from ⟨m.le,p.le⟩)
  refine ⟨z,hz,away unit i hz,?_⟩
  exact (axial (n := n+1) unit z).trans ((congrArg (fun b : ℝ => b • e) zero).trans (zero_smul _ _))

private theorem transverse (unit : ‖e‖ = 1) (v : Space) :
    ‖v‖ ≤ ‖v - (3 * ⟪e,v⟫) • e‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e v, norm_smul, unit,
    mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪e,v⟫]

private theorem derivative (unit : ‖e‖ = 1) (eq : Equilibrium (row n e) (fun _ => 1) (t • e))
    (v : Space) :
    (∑ k, 1 / dist (t • e) (row n e k)^3) * ‖v‖ ≤
      ‖fderiv ℝ (field (row n e) (fun _ => 1)) (t • e) v‖ := by
  let d (k : Fin n) := dist (t • e) (row n e k)
  have pos (k : Fin n) : 0 < d k := dist_pos.mpr (eq.1 k)
  have jac : jacobian (row n e) (fun _ => 1) (t • e) v =
      (∑ k, 1 / (d k)^3) • (v - (3 * ⟪e,v⟫) • e) := by
    rw [jacobian_apply, sum_smul]
    refine sum_congr rfl fun k _ => ?_
    have disp : t • e - row n e k = (t-k.val) • e := by rw [row,sub_smul]
    have sq : d k ^ 2 = (t - k.val)^2 := by rw [show d k = _ from distance unit t k, sq_abs]
    rw [disp, real_inner_smul_left, smul_smul, smul_sub, smul_smul]
    congr 2
    change 3 * 1 / d k ^ 5 * _ * _ = _
    have := pos k
    field_simp
    rw [sq]
  have nn : 0 ≤ ∑ k, 1/(d k)^3 :=
    sum_nonneg fun k _ => (one_div_pos.mpr (pow_pos (pos k) 3)).le
  rw [fderiv_field eq.1, jac, norm_smul, Real.norm_eq_abs, abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left (transverse unit v) nn

theorem gap_resolved (unit : ‖e‖ = 1) (i : Fin n) :
    ∃ t ∈ Set.Ioo (i.val : ℝ) (i.val + 1 : ℝ),
      Resolved (row (n+1) e) (fun _ => 1) 1 (t • e) := by
  obtain ⟨z,hz,eq⟩ := gap_zero unit i
  refine ⟨z,hz,eq,fun v j => ?_⟩
  have amp := one_bit hz (distance unit z) j
  simp only [amplitude, abs_one, pow_one]
  refine (mul_le_mul_of_nonneg_right amp (norm_nonneg v)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (derivative unit eq v) (by positivity)

end Line

/-- Consecutive equally spaced unit charges give n−1 distinct equilibria
satisfying the amplitude condition with just one bit. -/
theorem line (n : ℕ) (hn : 0 < n) :
    ∃ (a : Fin n → Space) (T : Finset Space), Function.Injective a ∧ T.card = n-1 ∧
      ∀ x ∈ T, Resolved a (fun _ => 1) 1 x := by
  cases n with
  | zero => omega
  | succ n =>
    let e : Space := EuclideanSpace.single 0 1
    have unit : ‖e‖ = 1 := by simp [e]
    have inj := smul_left_injective ℝ (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))
    have row_inj : Function.Injective (Line.row (n+1) e) := by
      intro i j eq
      exact Fin.ext (Nat.cast_injective (R := ℝ) (inj eq))
    choose t gap root using (fun i : Fin n => Line.gap_resolved unit i)
    have order : StrictMono t := by
      intro i j lt
      have le : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
      exact (gap i).2.trans (le.trans_lt (gap j).1)
    refine ⟨_,univ.image (fun i => t i • e),row_inj,?_,?_⟩
    · have sites : Function.Injective (fun i => t i • e) := inj.comp order.injective
      rw [card_image_of_injective _ sites, card_univ, Fintype.card_fin]
      omega
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact root i

end
end Max.Hypotheses.PolyMax.Conditioned
