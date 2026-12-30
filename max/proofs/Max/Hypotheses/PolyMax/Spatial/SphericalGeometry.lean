import Max.Hypotheses.PolyMax.Planar.Order

/-! # Null moments on translated spheres and planes

For sites at distance R from o put a = x − o and λ = ‖a‖² − R².
The inverted displacements w satisfy 2 ⟪a,w⟫ = 1 + λ ‖w‖², so
a − λ w lies on the radius R sphere about zero.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Planar Electrostatics EuclideanGeometry NormedSpace Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {w p : ι → Space} {a x o : Space} {R : ℝ}

theorem sphere_identity (away : ∀ i, x ≠ p i) (radius : ∀ i, dist (p i) o = R)
    (i : ι) : 2 * ⟪x - o, invSite x (p i)⟫ =
      1 + (‖x - o‖ ^ 2 - R ^ 2) * ‖invSite x (p i)‖ ^ 2 := by
  have radial : ‖invSite x (p i)‖ = 1 / dist x (p i) := by
    rw [← dist_zero_right, invSite, dist_inversion_center, dist_zero_right, ← dist_eq_norm, one_pow]
  have he : ‖(x - o) - (x - p i)‖ ^ 2 = R ^ 2 := by
    rw [sub_sub_sub_cancel_left, ← dist_eq_norm, radius]
  rw [norm_sub_sq_real, ← dist_eq_norm (a := x) (b := p i)] at he
  have h := congrArg (fun v => ⟪x - o, v⟫) (invSite_eq (away i))
  simp only [real_inner_smul_right] at h
  rw [radial]
  have ne := dist_ne_zero.mpr (away i)
  field_simp
  linarith

theorem sphere_transform (away : ∀ i, x ≠ p i) (radius : ∀ i, dist (p i) o = R)
    (i : ι) : ‖x - o - (‖x - o‖ ^ 2 - R ^ 2) • invSite x (p i)‖ = R := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by rw [← radius i]; exact dist_nonneg)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination -(‖x - o‖ ^ 2 - R ^ 2) * sphere_identity away radius i

theorem transformed_sphere (away : ∀ i, x ≠ p i) (radius : ∀ i, dist (p i) o = R)
    (off : ‖x - o‖ ^ 2 - R ^ 2 ≠ 0) : Cospherical (Set.range (invSite x ∘ p)) := by
  let k := ‖x - o‖ ^ 2 - R ^ 2
  refine ⟨k⁻¹ • (x - o), ‖k⁻¹‖ * R, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [dist_comm, dist_eq_norm, Function.comp_apply,
    ← sphere_transform away radius i, ← norm_smul,
    smul_sub _ (x - o), inv_smul_smul₀ off]

theorem transformed_nonplane (away : ∀ i, x ≠ p i) (radius : ∀ i, dist (p i) o = R)
    (off : ‖x - o‖ ^ 2 - R ^ 2 ≠ 0) (np : ¬Coplanar ℝ (Set.range p)) :
    ¬Coplanar ℝ (Set.range (invSite x ∘ p)) := by
  intro flat
  obtain ⟨v, hv, r, he⟩ := normal flat
  let u := v - (2*r) • (x - o)
  have eq (i) : ⟪u, x - p i⟫ = -r * (‖x - o‖ ^ 2 - R ^ 2) := by
    have h := he _ (Set.mem_range_self i)
    change ⟪v, invSite x (p i)⟫ = r at h
    have e : ‖(x - o) - (x - p i)‖ ^ 2 = R ^ 2 := by
      rw [sub_sub_sub_cancel_left, ← dist_eq_norm, radius]
    rw [norm_sub_sq_real, ← dist_eq_norm (a := x) (b := p i)] at e
    unfold u
    rw [inner_sub_left, real_inner_smul_left]
    have ev : ⟪v, x - p i⟫ = dist x (p i) ^ 2 * r := by
      rw [← invSite_eq (away i), real_inner_smul_right, h]
    rw [ev]
    linear_combination r * e
  have ne : u ≠ 0 := by
    intro z
    have : Nonempty ι := by
      by_contra h
      haveI := not_nonempty_iff.mp h
      exact np (by rw [Set.range_eq_empty]; exact coplanar_empty _ _)
    obtain ⟨i⟩ := this
    have zero := eq i
    rw [z, inner_zero_left] at zero
    have hr := neg_eq_zero.mp ((mul_eq_zero.mp zero.symm).resolve_right off)
    simp [u, hr] at z
    simp [z] at hv
  apply np
  apply coplanar_of_level (norm_normalize ne)
    (b := ‖u‖⁻¹ * (⟪u, x⟫ - -r * (‖x - o‖ ^ 2 - R ^ 2)))
  rintro _ ⟨i, rfl⟩
  rw [NormedSpace.normalize, real_inner_smul_left, ← eq i, inner_sub_right, sub_sub_cancel]

variable [Fintype ι] {c : ι → ℝ} {d : ℕ}

/-- A weighted rule reproduces null powers through d at a target. -/
def Rule (w : ι → Space) (c : ι → ℝ) (a : Space) (d : ℕ) : Prop :=
  ∀ z : NullDirection, ∀ k ≤ d, ∑ i, (c i : ℂ) * z.coord (w i) ^ k =
    (∑ i, (c i : ℂ)) * z.coord a ^ k

theorem Rule.affine (h : Rule w c a d) (r : ℝ) (b : Space) :
    Rule (fun i => r • w i + b) c (r • a + b) d := by
  intro z k hk
  simp only [map_add, map_smul, Complex.real_smul, add_pow, mul_pow, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hm := h z j (by have := mem_range.mp hj; omega)
  calc
    _ = ((∑ i, (c i : ℂ) * z.coord (w i) ^ j) * (r : ℂ) ^ j *
        z.coord b ^ (k-j)) * k.choose j := by
      simp only [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hm]; ring

theorem field_rule {q : ι → ℝ} (away : ∀ i, x ≠ p i)
    (zero : ∀ k < d, iteratedFDeriv ℝ k (field p q) x = 0) :
    Rule (invSite x ∘ p) (fun i => q i / dist x (p i)) 0 d := by
  intro z k hk
  cases k with
  | zero => simp
  | succ k =>
    rw [map_zero, zero_pow (Nat.succ_ne_zero _), mul_zero]
    have h := z.contract_field away q k
    rw [zero k hk, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (NullDirection.factor_ne_zero _ _)

theorem Rule.cancel_surface (h : Rule w c a d) (mass : ∑ i, c i = 0)
    (b v : Space) (hv : ‖v‖ = 1) (r : ℝ)
    (surf : ∀ i, ⟪v, w i - b⟫ = r * ‖w i - b‖ ^ 2) :
    Cancels w (fun i => (c i : ℂ)) d := by
  have mom (z : NullDirection) (k) (hk : k ≤ d) :
      ∑ i, (c i : ℂ) * z.coord (w i - b) ^ k = 0 := by
    simpa only [one_smul, ← sub_eq_add_neg, ← Complex.ofReal_sum, mass,
      Complex.ofReal_zero, zero_mul] using h.affine 1 (-b) z k hk
  have hw := cancels_of_null hv surf mom
  suffices ∀ f : ι → ℂ, Cancels (fun i => w i - b) f d → Cancels w f d from this _ hw
  clear h hw mom
  induction d with
  | zero => exact fun _ e => e
  | succ d ih =>
    intro f hf
    rw [Cancels] at hf ⊢
    refine ⟨hf.1, fun u t => ih _ ?_⟩
    convert hf.2 u (t - ⟪u, b⟫) using 1
    ext i
    simp [cut, inner_sub_right]

theorem Rule.cancel_sphere (h : Rule w c a d) (mass : ∑ i, c i = 0)
    (sphere : Cospherical (Set.range w)) : Cancels w (fun i => (c i : ℂ)) d := by
  obtain ⟨o, r, hr⟩ := sphere
  let v : Space := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  by_cases ne : r = 0
  · apply h.cancel_surface mass o v hv 0
    intro i
    have eq := dist_eq_zero.mp ((hr _ (Set.mem_range_self i)).trans ne)
    simp [eq]
  let b := o - r • v
  apply h.cancel_surface mass b v hv (2*r)⁻¹
  intro i
  have e : ‖r • v - (w i - b)‖ ^ 2 = r ^ 2 := by
    rw [show r • v - (w i - b) = o - w i by unfold b; abel, ← dist_eq_norm, dist_comm,
      hr _ (Set.mem_range_self i)]
  rw [norm_sub_sq_real, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left] at e
  field_simp
  linarith

end
end Max.Hypotheses.PolyMax.Spatial
