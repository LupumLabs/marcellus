import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Index.Physical.Cubic
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.LinearAlgebra.Determinant

/-! # Clearing all Coulomb poles

Multiplying by the distance cubes adds a zero at each site. Only the
summand belonging to that site contributes to the derivative there.
At every physical zero the derivative is multiplied by a positive scalar.
-/

namespace Max.Hypotheses.PolyMax.Index

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def factor (p : Fin n → Space) (s : Finset (Fin n)) (x : Space) :=
  ∏ i ∈ s, dist x (p i) ^ 3

def cleared (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  ∑ i, (factor p (Finset.univ.erase i) x * q i) • (x - p i)

theorem contDiff_factor (p : Fin n → Space) (s : Finset (Fin n)) :
    ContDiff ℝ 2 (factor p s) :=
  contDiff_prod (f := fun i x => dist x (p i) ^ 3) fun i _ => contDiff_dist_cube (p i)

theorem contDiff_cleared (p : Fin n → Space) (q : Fin n → ℝ) :
    ContDiff ℝ 2 (cleared p q) :=
  ContDiff.sum (f := fun i x => (factor p (Finset.univ.erase i) x * q i) • (x - p i))
    fun _ _ => ((contDiff_factor p _).mul contDiff_const).smul (contDiff_id.sub contDiff_const)

private theorem factor_deriv_zero {s : Finset (Fin n)} {i : Fin n} (h : i ∈ s) :
    HasFDerivAt (factor p s) (0 : Space →L[ℝ] ℝ) (p i) := by
  have eq : factor p s = fun x => dist x (p i) ^ 3 * factor p (s.erase i) x :=
    funext fun x => (s.mul_prod_erase (fun j => dist x (p j) ^ 3) h).symm
  rw [eq]
  simpa using (hasFDerivAt_dist_cube (p i)).fun_mul
    (((contDiff_factor p (s.erase i)).differentiable (by norm_num)) (p i)).hasFDerivAt

private theorem factor_zero {s : Finset (Fin n)} {i : Fin n} (h : i ∈ s) :
    factor p s (p i) = 0 :=
  Finset.prod_eq_zero h (by simp)

theorem cleared_site (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    cleared p q (p i) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i = j
  · simp [h]
  simp [factor_zero (p := p) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)]

theorem cleared_deriv_site (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (cleared p q) (p i) =
      (factor p (Finset.univ.erase i) (p i) * q i) • ContinuousLinearMap.id ℝ Space := by
  let f := fun (j : Fin n) (x : Space) => factor p (Finset.univ.erase j) x * q j
  have hd (j) : DifferentiableAt ℝ (f j) (p i) :=
    (((contDiff_factor p (Finset.univ.erase j)).differentiable (by norm_num)) _).mul_const _
  have der (j) := (hd j).hasFDerivAt.fun_smul ((hasFDerivAt_id (𝕜 := ℝ) (p i)).sub_const (p j))
  have eq := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => der j)).fderiv
  refine eq.trans ?_
  rw [Finset.sum_eq_single i]
  · simp [f]
  · intro j _ hj
    have hm : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩
    have hz : fderiv ℝ (f j) (p i) = 0 := by
      simpa [f] using ((factor_deriv_zero (p := p) hm).fun_mul
        (hasFDerivAt_const (q j) (p i) (𝕜 := ℝ))).fderiv
    have hv : f j (p i) = 0 := by simp [f, factor_zero (p := p) hm]
    simp [hz, hv]
  · simp

theorem det_cleared_site_pos (hp : Function.Injective p) (hq : ∀ i, 0 < q i) (i : Fin n) :
    0 < (fderiv ℝ (cleared p q) (p i)).det := by
  have hc : 0 < factor p (Finset.univ.erase i) (p i) * q i :=
    mul_pos (Finset.prod_pos fun j hj =>
      pow_pos (dist_pos.mpr (hp.ne (Finset.mem_erase.mp hj).1.symm)) _) (hq i)
  rw [cleared_deriv_site]
  change 0 < LinearMap.det ((factor p (Finset.univ.erase i) (p i) * q i) •
    (LinearMap.id : Space →ₗ[ℝ] Space))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos hc _

theorem factor_pos (away : ∀ i, x ≠ p i) : 0 < factor p Finset.univ x :=
  Finset.prod_pos fun i _ => pow_pos (dist_pos.mpr (away i)) _

theorem cleared_eq (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    cleared p q x = factor p Finset.univ x • field p q x := by
  rw [cleared, field, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul, weight, factor, factor, ← Finset.prod_erase_mul _ _ hi,
    mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 3 (dist_ne_zero.mpr (away i)))]

theorem cleared_zero_iff : cleared p q x = 0 ↔ x ∈ Set.range p ∨ Equilibrium p q x := by
  by_cases h : x ∈ Set.range p
  · obtain ⟨i, rfl⟩ := h
    exact iff_of_true (cleared_site p q i) (Or.inl (Set.mem_range_self i))
  have away : ∀ i, x ≠ p i := fun i e => h ⟨i, e.symm⟩
  rw [cleared_eq q away, smul_eq_zero, or_iff_right (factor_pos away).ne', or_iff_right h]
  exact ⟨fun e => ⟨away, e⟩, fun e => e.2⟩

theorem cleared_deriv (hx : Equilibrium p q x) :
    fderiv ℝ (cleared p q) x = factor p Finset.univ x • fderiv ℝ (field p q) x := by
  have eq : cleared p q =ᶠ[𝓝 x] fun y => factor p Finset.univ y • field p q y := by
    have ha : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
      eventually_all.mpr fun i => isOpen_ne.mem_nhds (hx.1 i)
    exact ha.mono fun _ h => cleared_eq q h
  rw [eq.fderiv_eq, fderiv_fun_smul
    ((contDiff_factor p Finset.univ).differentiable (by norm_num) x)
    (hasStrictFDerivAt_field hx.1).hasFDerivAt.differentiableAt, hx.2]
  simp

end
end Max.Hypotheses.PolyMax.Index
