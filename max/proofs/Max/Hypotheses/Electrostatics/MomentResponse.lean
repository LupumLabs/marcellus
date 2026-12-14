import Max.Hypotheses.Electrostatics.SphereObstruction
import Max.Hypotheses.Electrostatics.Coulomb
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp

/-! # Field response with prescribed polynomial moments

Use the full affine numerator. This controls the inverse-cube weight sum
alongside the field, even when the observation point is on the unit sphere.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section

open Module
open scoped Pointwise

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {n : ℕ} {x : V}

/-- The grid identity extends after clearing denominators. Its degree
is at most 2n + 3 since squared distances are affine on the sphere. -/
theorem Unisolvent.affine_obstruction (grid : Unisolvent p (2 * n + 3))
    (unit : ∀ i, ‖p i‖ = 1) (dim : 1 < finrank ℝ V)
    (hx : x ≠ 0) (away : ∀ i, x ≠ p i) {f : V → ℝ} (hf : f ∈ space V n)
    (c : ℝ) (l : V →ₗ[ℝ] ℝ)
    (eq : ∀ i, f (p i) = (c - l (p i)) / dist x (p i) ^ 3) :
    c = 0 ∧ l = 0 := by
  let N := fun a => c - l a
  let D := fun a => ‖x‖ ^ 2 + 1 - 2 * inner ℝ x a
  have hN : N ∈ space V 1 := by
    rw [space_one]
    exact ⟨c, -l, fun a => by simp [N, sub_eq_add_neg]⟩
  have hD : D ∈ space V 1 := by
    rw [space_one]
    exact ⟨‖x‖ ^ 2 + 1, (-2 : ℝ) • innerₗ V x, fun a => by
      change _ = _ + (-2 : ℝ) * inner ℝ x a
      unfold D
      ring⟩
  have dist_sq (a : V) (ha : ‖a‖ = 1) : D a = ‖x - a‖ ^ 2 := by
    rw [norm_sub_sq_real, ha]
    unfold D
    ring
  have rhs : f ^ 2 * D ^ 3 ∈ space V (2 * n + 3) := by
    simpa only [one_mul, mul_comm n 2] using mul_mem (pow_mem hf 2) (pow_mem hD 3)
  have lhs := mono (V := V) (show 1 * 2 ≤ 2 * n + 3 by omega) (pow_mem hN 2)
  have rows (i) : (N ^ 2 - f ^ 2 * D ^ 3) (p i) = 0 := by
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, eq, dist_sq _ (unit i), N,
      ← dist_eq_norm]
    field_simp [dist_ne_zero.mpr (away i)]
    ring
  apply obstruction dim hx (pow_mem hf 2) c l
  intro a ha
  simpa only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, dist_sq a ha, sub_eq_zero, N] using
    grid _ ((space V _).sub_mem lhs rhs) rows a ha

variable [Fintype ι]

/-- Directions preserving all polynomial moments through degree n, including mass. -/
def variations (p : ι → V) (n : ℕ) : Submodule ℝ (ι → ℝ) where
  carrier := {h | ∀ f ∈ space V n, ∑ i, h i * f (p i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro h k hh hk f hf
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hh f hf, hk f hf, add_zero]
  smul_mem' := by
    intro r h hh f hf
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hh f hf, mul_zero]

theorem mass_zero {h : ι → ℝ} (hh : h ∈ variations p n) : ∑ i, h i = 0 := by
  simpa using hh _ (const_mem 1)

/-- The annihilator of the moment kernel is precisely the sampled row space. -/
theorem sampled_iff (p : ι → V) (n : ℕ) (b : ι → ℝ) :
    (∃ f ∈ space V n, ∀ i, f (p i) = b i) ↔
      ∀ h ∈ variations p n, ∑ i, h i * b i = 0 := by
  classical
  constructor
  · rintro ⟨f, hf, eq⟩ h hh
    simpa only [eq] using hh f hf
  intro ann
  let W := (space V n).map (LinearMap.funLeft ℝ ℝ p)
  have hb : b ∈ W := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W b).mp
    intro φ hφ
    let h := fun i => φ (Pi.single i 1)
    have rep (v : ι → ℝ) : φ v = ∑ i, h i * v i := by
      conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have eq : Pi.single i (v i) = v i • (Pi.single i 1 : ι → ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [eq, map_smul, smul_eq_mul, mul_comm]
    rw [rep]
    apply ann
    intro f hf
    have z := (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.mem_map.mpr ⟨f, hf, rfl⟩)
    rw [rep] at z
    exact z
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hb
  exact ⟨f, hf, fun _ => rfl⟩

def response (p : ι → V) (x : V) : (ι → ℝ) →ₗ[ℝ] ℝ × V where
  toFun h := (∑ i, weight p h x i, field p h x)
  map_add' h k := by
    simp [weight, field, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' r h := by
    simp [weight, field, mul_div_assoc, mul_smul, Finset.mul_sum, Finset.smul_sum]

/-- Every inverse-cube weight sum and field can be imposed together.
The same grid works at every noncentral observation point off the poles. -/
theorem Unisolvent.response_surjective (grid : Unisolvent p (2 * n + 3))
    (unit : ∀ i, ‖p i‖ = 1) (dim : 1 < finrank ℝ V)
    (hx : x ≠ 0) (away : ∀ i, x ≠ p i) :
    Function.Surjective ((response p x).domRestrict (variations p n)) := by
  let T := (response p x).domRestrict (variations p n)
  intro y
  change y ∈ LinearMap.range T
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  let l := φ.comp (LinearMap.inr ℝ ℝ V)
  have proj (a : V) : φ (1, x - a) = φ (1, x) - l a := by
    rw [show ((1 : ℝ), x - a) = (1, x) - (0, a) by ext <;> simp, map_sub]
    rfl
  obtain ⟨f, hf, eq⟩ := (sampled_iff p n (fun i =>
      (φ (1, x) - l (p i)) / dist x (p i) ^ 3)).mpr (by
    intro h hh
    have rep : T ⟨h, hh⟩ = ∑ i, weight p h x i • ((1 : ℝ), x - p i) := by
      change (∑ i, weight p h x i, field p h x) = _
      ext <;> simp [field, Prod.fst_sum, Prod.snd_sum]
    have z := (Submodule.mem_dualAnnihilator φ).mp hφ _ (LinearMap.mem_range_self T ⟨h, hh⟩)
    rw [rep, map_sum] at z
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
    rw [map_smul, proj, smul_eq_mul, weight]
    ring)
  obtain ⟨hc, hl⟩ := grid.affine_obstruction unit dim hx away hf _ l eq
  have decomp : y = y.1 • ((1 : ℝ), x) + (0, y.2 - y.1 • x) := by
    ext <;> simp
  have vanish (v : V) : φ (0, v) = 0 := LinearMap.congr_fun hl v
  rw [decomp, map_add, map_smul, hc, vanish, smul_zero, add_zero]

theorem Unisolvent.field_surjective (grid : Unisolvent p (2 * n + 3))
    (unit : ∀ i, ‖p i‖ = 1) (dim : 1 < finrank ℝ V)
    (hx : x ≠ 0) (away : ∀ i, x ≠ p i) (y : V) :
    ∃ h ∈ variations p n, field p h x = y ∧ ∑ i, weight p h x i = 0 := by
  obtain ⟨h, eq⟩ := grid.response_surjective unit dim hx away (0, y)
  exact ⟨h, h.property, congrArg Prod.snd eq, congrArg Prod.fst eq⟩

/-- Fixing the first moments freezes the entire response at the center. -/
theorem center (unit : ∀ i, ‖p i‖ = 1) (hn : 1 ≤ n)
    {h : ι → ℝ} (hh : h ∈ variations p n) : response p 0 h = 0 := by
  have cancel (l : V →ₗ[ℝ] ℝ) : ∑ i, h i * l (p i) = 0 :=
    hh l (mono hn (by rw [space_one]; exact ⟨0, l, by simp⟩))
  have wh (i) : weight p h 0 i = h i := by simp [weight, dist_zero_left, unit]
  change (∑ i, weight p h 0 i, field p h 0) = 0
  apply Prod.ext
  · exact (Finset.sum_congr rfl fun i _ => wh i).trans (mass_zero hh)
  change field p h 0 = 0
  rw [field_eq, smul_zero, zero_sub, neg_eq_zero]
  apply ext_inner_left ℝ
  intro v
  rw [inner_zero_right, inner_sum, ← cancel (innerₗ V v)]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, wh]; rfl

/-- With only mass fixed, the center is regular in the parameter directions. -/
theorem Unisolvent.center_surjective (grid : Unisolvent p 1) (unit : ∀ i, ‖p i‖ = 1)
    (y : V) : ∃ h ∈ variations p 0, field p h 0 = y := by
  let T := ((LinearMap.snd ℝ ℝ V).comp (response p 0)).domRestrict (variations p 0)
  suffices y ∈ LinearMap.range T by
    obtain ⟨h, eq⟩ := this
    exact ⟨h, h.property, eq⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  obtain ⟨f, hf, eq⟩ := (sampled_iff p 0 (fun i => φ (p i))).mpr (by
    intro h hh
    have z := (Submodule.mem_dualAnnihilator φ).mp hφ _ (LinearMap.mem_range_self T ⟨h, hh⟩)
    change φ (field p h 0) = 0 at z
    simpa [field, weight, unit, map_sum, map_smul, Finset.sum_neg_distrib] using z)
  have af : (fun a => f a - φ a) ∈ space V 1 :=
    (space V 1).sub_mem (mono (by decide : 0 ≤ 1) hf)
      (show (φ : V → ℝ) ∈ space V 1 by rw [space_one]; exact ⟨0, φ, by simp⟩)
  have same := grid _ af (fun i => sub_eq_zero.mpr (eq i))
  rw [space, pow_zero] at hf
  obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hf
  by_cases hy : y = 0
  · rw [hy, map_zero]
  let u := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have h₁ : c - φ u = 0 := same u hu
  have h₂ : c - φ (-u) = 0 := same (-u) (by rwa [norm_neg])
  rw [map_neg] at h₂
  have z : φ u = 0 := by linarith
  rw [← smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y, map_smul, z, smul_zero]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
