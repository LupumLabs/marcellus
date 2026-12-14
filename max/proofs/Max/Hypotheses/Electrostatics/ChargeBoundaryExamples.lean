import Max.Hypotheses.Electrostatics.ChargeBoundary
import Max.Hypotheses.Electrostatics.CoulombControls

/-! # A degenerate equilibrium approaching a disappearing site

The inverse-cube weights sum to six before normalization. The weight at
the origin tends to four. This realizes the two-thirds bound in the
limit on a fixed support.
-/

namespace Max.Hypotheses.Electrostatics.ChargeBoundary.Collision

set_option autoImplicit false
noncomputable section
open Filter Topology
open Controls (Space X Z)

def sites : Fin 4 → Space := ![X, -X, Z, 0]

def coeff (t : ℝ) : Fin 4 → ℝ := ![1 + t ^ 2, 1 + t ^ 2, 6 * t, 4 - 2 * t ^ 2 - 6 * t]

def raw (t : ℝ) (i : Fin 4) : ℝ := coeff t i * dist (t • Z) (sites i) ^ 3

def mass (t : ℝ) : ℝ := ∑ i, raw t i

def charge (t : ℝ) (i : Fin 4) : ℝ := raw t i / mass t

theorem distinct : Function.Injective sites := by
  intro i j h
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hx := congrArg (fun v : Space => v 0) h
  have hz := congrArg (fun v : Space => v 2) h
  fin_cases i <;> fin_cases j <;>
    first | rfl | norm_num [sites, X, Z, h02] at hx <;> norm_num [sites, X, Z] at hz

variable {t : ℝ}

private theorem away (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) (i : Fin 4) :
    t • Z ≠ sites i := by
  intro h
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hx := congrArg (fun v : Space => v 0) h
  have hz := congrArg (fun v : Space => v 2) h
  fin_cases i <;> norm_num [sites, X, Z, h02] at hx <;>
    norm_num [sites, X, Z] at hz <;> linarith [ht.1, ht.2]

private theorem raw_pos (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) (i : Fin 4) : 0 < raw t i := by
  apply mul_pos _ (pow_pos (dist_pos.mpr (away ht i)) _)
  fin_cases i <;> simp [coeff] <;> nlinarith [ht.1, ht.2]

private theorem mass_pos (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < mass t :=
  Finset.sum_pos (fun i _ => raw_pos ht i) Finset.univ_nonempty

theorem normalized (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) : OneCharge.Normalized (charge t) := by
  refine ⟨fun i => div_pos (raw_pos ht i) (mass_pos ht), ?_⟩
  unfold charge
  rw [← Finset.sum_div]
  exact div_self (mass_pos ht).ne'

private theorem weight_eq (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) (i : Fin 4) :
    weight sites (charge t) (t • Z) i = coeff t i / mass t := by
  have hd := (dist_pos.mpr (away ht i)).ne'
  unfold weight charge raw
  rw [div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero 3 hd)]

theorem equilibrium (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Equilibrium sites (charge t) (t • Z) := by
  refine ⟨away ht, ?_⟩
  simp only [field, weight_eq ht, Fin.sum_univ_four]
  ext j
  fin_cases j <;> simp [sites, coeff, X, Z]
  ring

private theorem proj (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) (i : Fin 4) :
    3 * charge t i / dist (t • Z) (sites i) ^ 5 * inner ℝ (t • Z - sites i) X =
      ![-3, 3, 0, 0] i / mass t := by
  have hd := (dist_pos.mpr (away ht i)).ne'
  have hm := (mass_pos ht).ne'
  have hs : dist (t • Z) X ^ 2 = 1 + t ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, norm_smul]
    simp [X, Z, EuclideanSpace.inner_single_left, Real.norm_eq_abs, add_comm]
  have hs' : dist (t • Z) (-X) ^ 2 = 1 + t ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, norm_smul, inner_neg_right]
    simp [X, Z, EuclideanSpace.inner_single_left, Real.norm_eq_abs, add_comm]
  rw [show 3 * charge t i / dist (t • Z) (sites i) ^ 5 =
    3 * weight sites (charge t) (t • Z) i / dist (t • Z) (sites i) ^ 2 by
      unfold weight
      field_simp, weight_eq ht]
  have hn : 1 + t ^ 2 ≠ 0 := by positivity
  fin_cases i <;> simp [sites, coeff, hs, hs', inner_sub_left, inner_add_left, real_inner_smul_left,
    show inner ℝ Z X = 0 by simp [X, Z, EuclideanSpace.inner_single_left],
    show ‖X‖ = 1 by simp [X]] <;> field_simp

theorem singular (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ¬ Nondegenerate sites (charge t) (t • Z) := by
  have hz : fderiv ℝ (field sites (charge t)) (t • Z) X = 0 := by
    rw [fderiv_field (away ht), jacobian_apply]
    have hw := weight_eq ht
    unfold weight at hw
    simp only [proj ht, hw, Fin.sum_univ_four]
    ext j
    fin_cases j <;> simp [sites, coeff, X, Z] <;> ring
  intro h
  have hX : X ≠ 0 := by simp [X]
  exact hX (h.2.1 (hz.trans (map_zero _).symm))

private theorem mass_zero : mass 0 = 2 := by
  rw [mass, Fin.sum_univ_four]
  simp [raw, sites, coeff, X, Z]
  norm_num

theorem charge_zero : charge 0 = ![(1 : ℝ) / 2, 1 / 2, 0, 0] := by
  ext i
  fin_cases i <;> norm_num [charge, raw, mass_zero, coeff, sites, X, Z]

theorem limit_charge :
    Tendsto charge (𝓝 0) (𝓝 ![(1 : ℝ) / 2, 1 / 2, 0, 0]) := by
  have hc (i : Fin 4) : Continuous (fun s => raw s i) := by
    unfold raw
    refine Continuous.mul ?_ (by fun_prop)
    fin_cases i <;> simp [coeff] <;> fun_prop
  have hm : Continuous mass := by
    unfold mass
    exact continuous_finsetSum _ fun i _ => hc i
  rw [← charge_zero]
  exact tendsto_pi_nhds.mpr fun i =>
    ((hc i).tendsto 0).div (hm.tendsto 0) (by norm_num [mass_zero])

/-- The two remaining charges balance only at the origin. It is excluded
as a site in the fixed-label model. -/
theorem no_limit_equilibrium (x : Space) : ¬ Equilibrium sites (charge 0) x := by
  intro h
  have hx : 0 < dist x X := dist_pos.mpr (h.1 0)
  have hy : 0 < dist x (-X) := dist_pos.mpr (h.1 1)
  have he : ((1 / 2 : ℝ) / dist x X ^ 3) • (x - X) +
      ((1 / 2 : ℝ) / dist x (-X) ^ 3) • (x - -X) = 0 := by
    have hh := h.2
    rw [charge_zero, field, Fin.sum_univ_four] at hh
    simpa [weight, sites] using hh
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg, norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  have hd : dist x X = dist x (-X) := by
    field_simp at hn
    nlinarith
  rw [← hd, ← smul_add] at he
  have hz := (smul_eq_zero.mp he).resolve_left (by positivity)
  apply h.1 3
  change x = 0
  have he' : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    convert hz using 1
    abel
  exact (smul_eq_zero.mp he').resolve_left (by norm_num)

theorem collision_obstruction : Obstruction sites (charge 0) 0 := by
  refine Or.inr ⟨3, rfl, ?_, ?_⟩
  · rw [charge_zero]
    rfl
  rw [charge_zero, field, Fin.sum_univ_four]
  simp [sites, weight, X]

/-- The barycentric coefficient of the disappearing center site tends
to two thirds. All four charges are positive along this approach. -/
theorem limit_fraction :
    Tendsto (fun s => weight sites (charge s) (s • Z) 3 /
      ∑ i, weight sites (charge s) (s • Z) i) (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) := by
  have hc : Continuous (fun s : ℝ => (4 - 2 * s ^ 2 - 6 * s) / 6) := by fun_prop
  have ht : Tendsto (fun s : ℝ => (4 - 2 * s ^ 2 - 6 * s) / 6)
      (𝓝[>] 0) (𝓝 (2 / 3)) := by
    convert (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)) using 2
    norm_num
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs hs'
  have hi : s ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hs, hs'⟩
  have hm := (mass_pos hi).ne'
  simp only [weight_eq hi, ← Finset.sum_div, Fin.sum_univ_four]
  have hsum : coeff s 0 + coeff s 1 + coeff s 2 + coeff s 3 = 6 := by
    simp [coeff]
    ring
  rw [hsum]
  change _ = (4 - 2 * s ^ 2 - 6 * s) / mass s / (6 / mass s)
  field_simp

/-- No smaller upper bound holds even on this single fixed support. -/
theorem sharp_cap {a ε : ℝ} (ha : a < 2 / 3) (hε : 0 < ε) :
    ∃ q x, OneCharge.Normalized q ∧ Equilibrium sites q x ∧ ¬ Nondegenerate sites q x ∧
      dist x (sites 3) < ε ∧ a < weight sites q x 3 / ∑ i, weight sites q x i := by
  have hd : Tendsto (fun s : ℝ => dist (s • Z) (sites 3)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => dist (s • Z) (sites 3)) := by fun_prop
    simpa [sites] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨s, ⟨hs, hdist⟩, hfrac⟩ :=
    ((hi.and (hd.eventually (gt_mem_nhds hε))).and
      (limit_fraction.eventually (lt_mem_nhds ha))).exists
  exact ⟨charge s, s • Z, normalized hs, equilibrium hs, singular hs, hdist, hfrac⟩

end
end Max.Hypotheses.Electrostatics.ChargeBoundary.Collision
