import Max.Hypotheses.Electrostatics.SphereBand

/-! # Zero total mass allows linear support even with distinct sites

On an equator, multiplication by its defining linear form embeds the
previous degree into the kernel of restriction. Thus at most 2D+1
independent evaluations survive. One extra point gives a nonzero signed
measure killing every test through D, constants included.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.Band

open Module NormedSpace

set_option autoImplicit false
noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 3)

private def height : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj 2).toLinearMap

private theorem degree : (height : E → ℝ) ∈ space E 1 := by
  rw [space_one]
  exact ⟨0, height, by simp⟩

private def raiseDegree (n : ℕ) : restrictions E n →ₗ[ℝ] restrictions E (n+1) where
  toFun f := ⟨fun x => f.val x * height x.val, by
    obtain ⟨_, g, hg, rfl⟩ := f
    exact ⟨_, mul_mem hg degree, rfl⟩⟩
  map_add' f g := Subtype.ext (funext fun _ => add_mul _ _ _)
  map_smul' r f := Subtype.ext (funext fun _ => mul_assoc r _ _)

private theorem injective (n : ℕ) : Function.Injective (raiseDegree n) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  rintro ⟨_, g, hg, rfl⟩ zero
  have h := product_zero (by simp [E]) hg degree
    (fun x hx => congrFun (congrArg Subtype.val zero) ⟨x, hx⟩)
  rcases h with h | h
  · exact Subtype.ext (funext fun x => h x.val x.property)
  · have bad := h (EuclideanSpace.single 2 1) (by simp)
    simp [height] at bad

private theorem dependence (n : ℕ) (p : Fin (2*n+4) → E)
    (unit : ∀ i, ‖p i‖ = 1) (equator : ∀ i, height (p i) = 0) :
    ∃ w : Fin (2*n+4) → ℝ, w ≠ 0 ∧ ∀ f ∈ space E (n+1), ∑ i, w i * f (p i) = 0 := by
  let I := Fin (2*n+4)
  have dim : finrank ℝ E = 3 := by simp [E]
  haveI := (restrictions_dimension dim n).1
  haveI := (restrictions_dimension dim (n+1)).1
  let R := LinearMap.range (raiseDegree n)
  let T : (I → ℝ) →ₗ[ℝ] Dual ℝ (restrictions E (n+1)) :=
    ∑ i, (LinearMap.proj i).smulRight ((LinearMap.proj ⟨p i, unit i⟩).domRestrict _)
  have sub (w : I → ℝ) : T w ∈ R.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨f, rfl⟩
    simp [T, LinearMap.sum_apply, raiseDegree, equator]
  have lt : finrank ℝ R.dualAnnihilator < finrank ℝ (I → ℝ) := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq R
    have rank : finrank ℝ R = (n+1)^2 :=
      (LinearMap.finrank_range_of_inj (injective n)).trans (restrictions_finrank dim n)
    rw [rank, restrictions_finrank dim] at h
    rw [finrank_pi, Fintype.card_fin]
    nlinarith
  have le : LinearMap.range T ≤ R.dualAnnihilator := by
    rintro _ ⟨w, rfl⟩
    exact sub w
  have ker : LinearMap.ker T ≠ ⊥ := by
    intro h
    have rank := T.finrank_range_add_finrank_ker
    rw [h, finrank_bot, add_zero] at rank
    exact lt.not_ge (rank.symm.trans_le (Submodule.finrank_mono le))
  obtain ⟨w, hz, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  have zero : T w = 0 := LinearMap.mem_ker.mp hz
  refine ⟨w, ne, fun f hf => ?_⟩
  simpa [T, LinearMap.sum_apply, restrict] using LinearMap.congr_fun zero (restrict hf)

/-- The surviving support is nonempty, even after merging. For example
at D = 8 the construction uses at most 18 sites instead of the 25 forced
by a nonzero total mass and vanishing layers 1 through 8. -/
theorem equator_counterexample (D : ℕ) (pos : 0 < D) :
    ∃ (p : Fin (2*D+2) → EuclideanSpace ℝ (Fin 3)) (w : Fin (2*D+2) → ℝ),
      Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧ (∀ i, p i 2 = 0) ∧
      (support p w).Nonempty ∧ (support p w).card ≤ 2*D+2 ∧
      ∑ i, w i = 0 ∧ Vanishes p w 0 D ∧ ∀ f ∈ space _ D, ∑ i, w i * f (p i) = 0 := by
  classical
  obtain _ | n := D
  · omega
  rw [show 2 * (n+1) + 2 = 2*n+4 by omega]
  let u (i : Fin (2*n+4)) : E := !₂[1, (i.val : ℝ), 0]
  have ne (i) : u i ≠ 0 := by
    intro h
    have e := congrArg (fun x : E => x 0) h
    simp [u] at e
  let p i := normalize (u i)
  have unit (i) : ‖p i‖ = 1 := norm_normalize (ne i)
  have eq (i) : p i 2 = 0 := by simp [p, NormedSpace.normalize, u]
  have inj : Function.Injective p := by
    intro i j h
    have a := congrArg (fun x : E => x 0) h
    have b := congrArg (fun x : E => x 1) h
    simp [p, NormedSpace.normalize, u] at a b
    change ‖u i‖ = ‖u j‖ at a
    change ‖u i‖⁻¹ * (i.val : ℝ) = ‖u j‖⁻¹ * (j.val : ℝ) at b
    rw [a] at b
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀
      (inv_ne_zero (norm_ne_zero_iff.mpr (ne j))) b))
  obtain ⟨w, hn, vanish⟩ := dependence n p unit eq
  refine ⟨p, w, inj, unit, eq, ?_, ?_, by simpa using vanish _ (const_mem 1), ?_, vanish⟩
  · exact support_nonempty inj hn
  · simpa using support_card_le p w
  · exact fun _ _ h f hf => vanish f (mono h hf.1)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.Band
