import Max.Hypotheses.Electrostatics.RepresentedKernelRim

/-! # Count distinct active inner directions -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Finset Module

set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {m j : ℕ}
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}

private theorem merge_weights {α : Type*} (y : ι → α) (hv : ∀ i, 0 ≤ v i) :
    ∃ u : Band.support y v → ℝ, (∀ i, 0 < u i) ∧
      ∀ f : α → ℝ, ∑ i, u i * f i.val = ∑ i, v i * f (y i) := by
  classical
  let mass z := ∑ i with y i = z, v i
  refine ⟨fun z => mass z.val, fun i => ?_, ?_⟩
  · exact lt_of_le_of_ne (sum_nonneg fun j _ => hv j) (mem_filter.mp i.property).2.symm
  intro f
  rw [← sum_fiberwise_of_maps_to (g := y) (t := univ.image y)
    (fun i hi => mem_image_of_mem _ hi)]
  trans ∑ z ∈ Band.support y v, mass z * f z
  · exact sum_attach (Band.support y v) (fun z => mass z * f z)
  · unfold Band.support
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    have eq : (∑ i with y i = z, v i * f (y i)) = mass z * f z := by
      unfold mass
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [eq]
    change (if mass z ≠ 0 then _ else _) = _
    split
    · rfl
    · rename_i h; rw [not_not.mp h, zero_mul]

theorem Rule.merge_mass {D : ℕ} {T : (V → ℝ) → V → ℝ} (rule : Rule x y w v T D)
    (hv : ∀ i, 0 ≤ v i) :
    ∃ u : Band.support y v → ℝ, (∀ i, 0 < u i) ∧ (∑ i, u i) = ∑ i, v i ∧
      Rule x (fun i : Band.support y v => i.val) w u T D := by
  obtain ⟨u, pos, eq⟩ := merge_weights y hv
  refine ⟨u, pos, by simpa using eq (fun _ => 1), fun g hg => ?_⟩
  rw [← rule g hg]
  exact congrArg (_ + ·) (eq fun z => T g z.val)

/-- Merge coincident inner directions before applying a bound on the index set. -/
theorem Rule.merge {D : ℕ} {T : (V → ℝ) → V → ℝ} (rule : Rule x y w v T D)
    (hv : ∀ i, 0 ≤ v i) :
    ∃ u : Band.support y v → ℝ, (∀ i, 0 < u i) ∧
      Rule x (fun i : Band.support y v => i.val) w u T D := by
  obtain ⟨u, pos, _, merged⟩ := rule.merge_mass hv
  exact ⟨u, pos, merged⟩

theorem Rule.merge_outer {D : ℕ} {T : (V → ℝ) → V → ℝ} (rule : Rule x y w v T D)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ a : Band.support x w → ℝ, (∀ i, 0 < a i) ∧
      Rule (fun i => i.val) y a v T D := by
  obtain ⟨a, pos, eq⟩ := merge_weights x hw
  refine ⟨a, pos, fun g hg => ?_⟩
  rw [← rule g hg]
  exact congrArg (· + _) (eq fun z => g z.val)

/-- Remove zero weights and repetitions from both shells before counting rank. -/
theorem Rule.active {D : ℕ} {T : (V → ℝ) → V → ℝ} (rule : Rule x y w v T D)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (mass : 0 < ∑ i, v i) :
    Nonempty (Band.support y v) ∧
    ∃ a : Band.support x w → ℝ, ∃ b : Band.support y v → ℝ,
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      Rule (fun i => i.val) (fun i => i.val) a b T D := by
  obtain ⟨b, pos, sum, merged⟩ := rule.merge_mass hv
  obtain ⟨a, pos', active⟩ := merged.merge_outer hw
  refine ⟨?_, a, b, pos', pos, active⟩
  by_contra! empty
  rw [← sum, Fintype.sum_empty] at mass
  exact lt_irrefl _ mass

theorem kernel_rim_support {r : ℝ} {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)}
    (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    {p : V → ℝ} (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
    (zeros : ∀ i, p (x i).val = 0) (hj : j ≤ m) :
    (((m-j:ℕ):ℝ)+1)^2 ≤
      2 * (Band.support y v).card * (max 1 (4 * ((m:ℝ)+1) * (1-r)))^2 := by
  obtain ⟨u, pos, merged⟩ := rule.merge hv
  simpa only [Fintype.card_coe] using
    kernel_rim_scaled dim rad merged hw (fun i => (pos i).le) hp active zeros hj

variable {r : ℝ} {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)}

/-- The active inner support pays the full radial dimension times its mass. -/
theorem radial_support (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, v i) * radialDimension r m ≤ (Band.support y v).card := by
  obtain ⟨u, pos, mass, merged⟩ := rule.merge_mass hv
  have cap := sum_le_sum (s := univ) fun i _ =>
    atom_radial dim rad merged hw (fun j => (pos j).le) le_rfl i
  simpa only [← sum_mul, mass, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one] using cap

theorem rank_radial (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    (1 - (sampleRank x m : ℝ) / ((m:ℝ)+1)^2) * radialDimension r m ≤
      (Band.support y v).card :=
  (mul_le_mul_of_nonneg_right (rank_mass dim rad rule hv)
    ((show 0 ≤ r^(2*m) * ((m:ℝ)+1)^2 by have := rad.radius.1; positivity).trans
      (radialDimension_lower rad.radius.1 rad.radius.2 m))).trans (radial_support dim rad rule hw hv)

/-- At radius one the outer rank and active inner count cover all restrictions. -/
theorem common_radius (dim : finrank ℝ V = 3)
    (rule : Rule x y w v id (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    (m+1)^2 ≤ sampleRank x m + (Band.support y v).card := by
  have rad : Radial (LinearMap.id (R := ℝ) (M := V → ℝ)) 1 m :=
    ⟨⟨zero_lt_one, le_rfl⟩, fun _ => rfl, fun _ _ h z => h _ z.property,
      fun _ _ _ _ _ => by simp⟩
  have h := rank_radial dim rad rule hw hv
  rw [radialDimension_one, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at h
  exact_mod_cast (show ((m:ℝ)+1)^2 ≤ (sampleRank x m : ℝ) + (Band.support y v).card by linarith)

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
