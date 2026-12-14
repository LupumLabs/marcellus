import Max.Hypotheses.Electrostatics.KernelJetsCubicLayers
import Max.Hypotheses.Electrostatics.KernelTwoLayer

/-! # A strict separator on the full loci cubic

Only harmonic moments through degree five are used. The separator is at
least one on every outer zero. Its half-radius extension is at least
three fifty-sixths at every singular direction. These two inequalities
contradict exactness for any nonnegative masses of total mass one.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic

set_option autoImplicit false
noncomputable section

open JetControl MeasureTheory

/-- The five nonconstant harmonic layers, in ascending degree. -/
def g : Ambient → ℝ :=
  (24 / 7 : ℝ) • coord 2 +
  (17 / 7 : ℝ) • (fun u : Ambient => 3 * u 2 ^ 2 - 1) -
  (8 / 3 : ℝ) • (fun u : Ambient => 5 * u 2 ^ 3 - 3 * u 2) -
  (30 : ℝ) • quartic + (120 : ℝ) • quintic

theorem g_mem : g ∈ space Ambient 5 := by
  have h₁ := mono (show 1 ≤ 5 by decide) one.1
  have h₂ := mono (show 2 ≤ 5 by decide) two.1
  have h₃ := mono (show 3 ≤ 5 by decide) three.1
  have h₄ := mono (show 4 ≤ 5 by decide) four.1
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂))
    (Submodule.smul_mem _ _ h₃)) (Submodule.smul_mem _ _ h₄)) (Submodule.smul_mem _ _ five.1)

theorem g_apply (u : Ambient) : g u = 1 + 3 * u 2 ^ 2 + 120 * u 0 * u 1 * f (1 / 4) u := by
  simp only [g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coord, quartic_apply,
    quintic_apply, f_apply]
  ring

theorem outer_bound {u : Ambient} (h : f (1 / 4) u = 0) : 1 ≤ g u := by
  rw [g_apply, h, mul_zero, add_zero]
  exact le_add_of_nonneg_right (by positivity)

private theorem mean_layer {n : ℕ} {p : Ambient → ℝ} (h : Band.Layer n p) (hn : n + 1 ≤ 5) :
    areaMoment Ambient 5 (restrict (mono hn h.1)) = 0 := by
  rw [areaMoment_apply]
  simpa [Band.pair] using h.2 (fun _ => 1) (const_mem 1)

theorem mean_zero : (⨍ u, g u.val ∂(volume : Measure Ambient).toSphere) = 0 := by
  rw [← areaMoment_apply g_mem]
  change areaMoment Ambient 5
    ((24 / 7 : ℝ) • restrict (mono (by decide) one.1) +
      (17 / 7 : ℝ) • restrict (mono (by decide) two.1) -
      (8 / 3 : ℝ) • restrict (mono (by decide) three.1) -
      (30 : ℝ) • restrict (mono (by decide) four.1) +
      (120 : ℝ) • restrict (mono (by decide) five.1)) = 0
  simp only [map_add, map_sub, map_smul, mean_layer one (by decide), mean_layer two (by decide),
    mean_layer three (by decide), mean_layer four (by decide), mean_layer five (by decide),
    smul_zero, add_zero, sub_zero]

variable {D : ℕ} {T : (Ambient → ℝ) →ₗ[ℝ] (Ambient → ℝ)}

/-- The multiplier formula holds for every extension satisfying the harmonic moment law. -/
theorem extension {r : ℝ} (ht : Multipliers T r D) (hD : 5 ≤ D) (u : UnitNode Ambient) :
    T g u.val = 24 / 7 * (r * u.val 2) +
      17 / 7 * (r ^ 2 * (3 * u.val 2 ^ 2 - 1)) -
      8 / 3 * (r ^ 3 * (5 * u.val 2 ^ 3 - 3 * u.val 2)) -
      30 * (r ^ 4 * quartic u.val) + 120 * (r ^ 5 * quintic u.val) := by
  simp only [g, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, ht 0 (by omega) _ one, ht 1 (by omega) _ two, ht 2 (by omega) _ three,
    ht 3 (by omega) _ four, ht 4 (by omega) _ five, Nat.zero_add, pow_one]
  rfl

/-- The north pole, south pole, and the four latitude crossings, respectively. -/
theorem singular_values (ht : Multipliers T (1 / 2) D) (hD : 5 ≤ D)
    (u : UnitNode Ambient) (hu : Singular (1 / 4) u) :
    T g u.val = if u.val 2 = 1 then 127 / 56 else
      if u.val 2 = -1 then 3 / 56 else 491 / 1792 := by
  rw [extension ht hD, quartic_apply, quintic_apply]
  rcases hu with ⟨h₀, _, hz | hz⟩ | ⟨hxy, hz⟩
  · norm_num [h₀, hz]
  · norm_num [h₀, hz]
  · rcases mul_eq_zero.mp hxy with h | h <;> norm_num [h, hz]

theorem inner_bound (ht : Multipliers T (1 / 2) D) (hD : 5 ≤ D)
    (u : UnitNode Ambient) (hu : Singular (1 / 4) u) : 3 / 56 ≤ T g u.val := by
  rw [singular_values ht hD u hu]
  split_ifs <;> norm_num

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
  {w : κ → ℝ} {v : ι → ℝ}

/-- The separator forces detection at an inner node carrying positive mass. -/
theorem active_of_rule (ht : Multipliers T (1 / 2) D) (hD : 5 ≤ D)
    (rule : Rule x y w v T D) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (mass : (∑ i, w i) + (∑ i, v i) = 1) (outer : ∀ i, 0 < w i → f (1 / 4) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y 3 (restrict (f_mem (1 / 4))) i ≠ 0 := by
  by_contra! hj
  exact no_positive_balance (x := x) (y := y) (g := g) (h := T g) hw hv mass
    ((rule g (mono hD g_mem)).trans mean_zero) (show (0 : ℝ) < 3/56 by norm_num)
    (fun i hi => le_trans (by norm_num) (outer_bound (outer i hi)))
    (fun i hi => inner_bound ht hD _ ((jet_iff (1 / 4) y i).mp (hj i hi)))

/-- Full-locus exclusion at half radius from physical balance alone.
The hypothesis and conclusion both concern only positive-weight sites. -/
theorem active_detection (mom : TwoRadius x y w v (1 / 2) D) (hD : 5 ≤ D)
    (outer : ∀ i, 0 < w i → f (1 / 4) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y 3 (restrict (f_mem (1 / 4))) i ≠ 0 := by
  have dim : Module.finrank ℝ Ambient = 3 := by simp [Ambient]
  obtain ⟨T, ht, layers⟩ := exists_multiplier dim (1 / 2) D
  exact active_of_rule layers hD (mom.rule dim ht layers) mom.outer mom.inner mom.mass outer

/-- In particular, the cubic cannot belong to both the outer kernel and the inner jet kernel. -/
theorem detection (mom : TwoRadius x y w v (1 / 2) D) (hD : 5 ≤ D)
    (outer : restrict (f_mem (1 / 4)) ∈ (sample x 3).ker) :
    firstJet y 3 (restrict (f_mem (1 / 4))) ≠ 0 := by
  obtain ⟨i, _, hi⟩ := active_detection mom hD fun j _ =>
    congrFun (LinearMap.mem_ker.mp outer) j
  exact fun h => hi (congrFun h i)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic
