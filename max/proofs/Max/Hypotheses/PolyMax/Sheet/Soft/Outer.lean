import Max.Hypotheses.PolyMax.Sheet.Soft.Limit

/-! # An additional simple zero at infinity

At x = t⁻¹ v divide the field by t². The resulting profile is smooth
at the nonzero limiting center M e and its simple zero persists.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Soft.Outer

open Electrostatics Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {t : ℝ}

private def profile (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ) (v : Space) :=
  (∑ i, (q i / Real.sqrt (square (t • p) (t^2) v i) ^ 3) • (v - t • p i)) -
    (‖v - t • p j‖^2 / Real.sqrt (square (t • p) (t^2) v j) ^ 3) • axis

private theorem offset (ht : 0 < t) (p : Fin n → Space) (v : Space) (i : Fin n) :
    v - t • p i = t • (t⁻¹ • v - p i) := by
  rw [smul_sub,smul_inv_smul₀ ht.ne']

private theorem radial (ht : 0 < t) (p : Fin n → Space) (v : Space) (i : Fin n) :
    Real.sqrt (square (t • p) (t^2) v i) =
      t * Real.sqrt (square p t (t⁻¹ • v) i) := by
  have eq : square (t • p) (t^2) v i = t^2 * square p t (t⁻¹ • v) i := by
    rw [square,square,Pi.smul_apply,dist_eq_norm,dist_eq_norm,offset ht,
      norm_smul,Real.norm_of_nonneg ht.le]
    ring
  rw [eq,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le]

private theorem scale (ht : 0 < t) (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (v : Space) : profile p q j t v = (t^2)⁻¹ • soft p q j t (t⁻¹ • v) := by
  have pos (i : Fin n) : 0 < Real.sqrt (square p t (t⁻¹ • v) i) :=
    Real.sqrt_pos.mpr (square_pos p ht.ne' _ _)
  rw [profile,soft,smul_sub,smul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [radial ht,offset ht,smul_smul,smul_smul]
    congr 1
    field_simp [pos i]
  · rw [radial ht,offset ht,norm_smul,Real.norm_of_nonneg ht.le,smul_smul,axis]
    congr 1
    field_simp [pos j]

private theorem smooth (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    {v : Space} (nz : v ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (profile p q j)) (0,v) := by
  let z : ℝ × Space := (0,v)
  have diff (i : Fin n) : ContDiffAt ℝ 1
      (fun u : ℝ × Space => u.2 - u.1 • p i) z :=
    contDiffAt_snd.sub (contDiffAt_fst.smul contDiffAt_const)
  have sq (i : Fin n) : ContDiffAt ℝ 1
      (fun u : ℝ × Space => square (u.1 • p) (u.1^2) u.2 i) z := by
    simp only [square,Pi.smul_apply,dist_eq_norm]
    exact ((diff i).norm_sq ℝ).add ((contDiffAt_fst.pow 2).pow 2)
  have pos (i : Fin n) : 0 < square (z.1 • p) (z.1^2) z.2 i := by
    simpa [square,z] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz)
  unfold Function.uncurry profile
  apply ContDiffAt.sub
  · refine ContDiffAt.sum fun i _ => ?_
    exact (quotient (f := fun _ => q i) contDiffAt_const (sq i) (pos i)).smul (diff i)
  exact (quotient ((diff j).norm_sq ℝ) (sq j) (pos j)).smul contDiffAt_const

private theorem limit (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) :
    profile p q j 0 =
      fun v => (‖v‖^3)⁻¹ • ((∑ i, q i) • v - ‖v‖^2 • axis) := by
  funext v
  simp only [profile,square,zero_smul,Pi.zero_apply,dist_zero_right,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero,Real.sqrt_sq (norm_nonneg _),sub_zero]
  rw [← sum_smul,← sum_div, smul_sub,smul_smul,smul_smul]
  simp only [div_eq_inv_mul]

/-- Multiplying the escaping branch by t gives a continuous extension
with limit (∑ qᵢ) e. -/
theorem branch (p : Fin n → Space) (mass : ∑ i, q i ≠ 0) (j : Fin n) :
    ∃ g : ℝ → Space, g 0 = (∑ i, q i) • axis ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Simple (soft p q j t) (t⁻¹ • g t) := by
  have base : Simple (profile p q j 0) ((∑ i, q i) • axis) := by
    rw [limit]
    exact limit_simple mass
  obtain ⟨g,hg,cont,roots⟩ := JetPersistence.persistence_at
    (smooth p q j (center_ne mass)) base.1 base.2
  refine ⟨g,hg,cont,?_⟩
  filter_upwards [roots.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t root (ht : 0 < t)
  have h : Simple (soft p q j t) (0 + t⁻¹ • g t) :=
    Simple.transfer (G := profile p q j t) (v := g t) root
      (inv_ne_zero (pow_ne_zero 2 ht.ne')) (fun y => by rw [zero_add,scale ht])
      (differentiable p q j ht.ne' _)
  simpa only [zero_add] using h

end
end Max.Hypotheses.PolyMax.Sheet.Soft.Outer
