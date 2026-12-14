import Max.Hypotheses.Electrostatics.KernelRotation

/-! # The rotation Casimir on the two-sphere

The cross term in the product rule for the sum of squares can be
computed on pairs of affine factors. Induction then gives the leading
term on all polynomials. Skew-adjointness eliminates the remainder
on each area-orthogonal layer.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Rotation

set_option autoImplicit false
noncomputable section

open Module MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {m n : ℕ} {f g : V → ℝ}
  (dim : finrank ℝ V = 3)

private def cross (f g : V → ℝ) (x : V) : ℝ := ∑ i, X dim i f x * X dim i g x

private def lap (f : V → ℝ) (x : V) : ℝ := ∑ i, X dim i (X dim i f) x

private theorem coords (l : V →ₗ[ℝ] ℝ) (x : V) :
    l x = ⟪basis dim 0, x⟫ * l (basis dim 0) + ⟪basis dim 1, x⟫ * l (basis dim 1) +
      ⟪basis dim 2, x⟫ * l (basis dim 2) := by
  simpa only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul,
    (basis dim).repr_apply_apply] using (congrArg l ((basis dim).sum_repr x)).symm

private theorem cross_affine (hf : f ∈ space V 1) (hg : g ∈ space V 1) :
    ∃ h ∈ space V 1, ∀ x, ‖x‖ = 1 → cross dim f g x + f x * g x = h x := by
  rw [space_one] at hf hg
  obtain ⟨c, l, hl⟩ := mem_affine.mp hf
  obtain ⟨d, k, hk⟩ := mem_affine.mp hg
  let C := ∑ i, l (basis dim i) * k (basis dim i)
  refine ⟨fun x => (C + c*d) + (c • k + d • l) x, ?_, fun x hx => ?_⟩
  · rw [space_one]
    exact ⟨_, c • k + d • l, fun _ => rfl⟩
  have hs := EuclideanSpace.norm_sq_eq ((basis dim).repr x)
  simp only [LinearIsometryEquiv.norm_map, hx, one_pow, Fin.sum_univ_three,
    (basis dim).repr_apply_apply, Real.norm_eq_abs, sq_abs] at hs
  rw [funext hl, funext hk]
  simp only [cross, affine_apply, C, Fin.sum_univ_three, LinearMap.comp_apply,
    velocity_apply, show (0 : Fin 3)+1 = 1 from rfl, show (1 : Fin 3)+1 = 2 from rfl,
    show (2 : Fin 3)+1 = 0 from rfl, map_sub, map_smul, smul_eq_mul, LinearMap.add_apply,
    LinearMap.smul_apply, coords dim l x, coords dim k x]
  linear_combination -(l (basis dim 0) * k (basis dim 0) + l (basis dim 1) * k (basis dim 1) +
    l (basis dim 2) * k (basis dim 2)) * hs

private theorem linear_apply (i : Fin 3) (l : V →ₗ[ℝ] ℝ) :
    X dim i l = ⇑(l.comp (velocity dim i)) := by
  simpa only [zero_add] using affine_apply dim i 0 l

private theorem lap_affine (hf : f ∈ space V 1) :
    ∃ c : ℝ, ∀ x, lap dim f x + 2 * f x = c := by
  rw [space_one] at hf
  obtain ⟨c, l, hl⟩ := mem_affine.mp hf
  refine ⟨2*c, fun x => ?_⟩
  rw [funext hl]
  have h (i : Fin 3) : velocity dim i (velocity dim i x) =
      -(⟪basis dim (i+1), x⟫ • basis dim (i+1)) - ⟪basis dim i, x⟫ • basis dim i := by
    have ne : i ≠ i+1 := by fin_cases i <;> decide
    simp only [velocity_apply, inner_sub_right, real_inner_smul_right,
      (basis dim).orthonormal.inner_eq_zero ne, (basis dim).orthonormal.inner_eq_zero ne.symm,
      real_inner_self_eq_norm_sq, (basis dim).orthonormal.1, one_pow, mul_one, mul_zero,
      sub_zero, zero_sub, neg_smul]
  simp only [lap, affine_apply, linear_apply, LinearMap.comp_apply, h, Fin.sum_univ_three,
    show (0 : Fin 3)+1 = 1 from rfl, show (1 : Fin 3)+1 = 2 from rfl,
    show (2 : Fin 3)+1 = 0 from rfl, map_sub, map_neg, map_smul, smul_eq_mul, coords dim l x]
  ring

private theorem cross_mul {a : V → ℝ} (ha : a ∈ space V 1) (hf : f ∈ space V n)
    (x : V) : cross dim g (a * f) x =
      cross dim g a x * f x + a x * cross dim g f x := by
  simp only [cross, mul dim _ ha hf, Pi.add_apply, Pi.mul_apply, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem cross_lower (hg : g ∈ space V 1) (hf : f ∈ space V n) :
    ∃ h ∈ space V n, ∀ x, ‖x‖ = 1 → cross dim g f x + n * g x * f x = h x := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun k b _ => ∃ h ∈ space V k, ∀ x, ‖x‖ = 1 →
      cross dim g b x + k * g x * b x = h x) ?_ ?_ ?_ hf
  · intro r
    refine ⟨0, Submodule.zero_mem _, fun x _ => ?_⟩
    change cross dim g (fun _ => r) x + (0 : ℕ) * g x * r = 0
    simp [cross, constant]
  · rintro a b j _ _ ⟨c,hc,ec⟩ ⟨d,hd,ed⟩
    refine ⟨c+d, Submodule.add_mem _ hc hd, fun x hx => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, ← ec x hx, ← ed x hx]
    simp only [cross, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rintro a ha j b hb ⟨c,hc,ec⟩
    have h₁ : a ∈ space V 1 := by rwa [space_one]
    have h₂ : b ∈ space V j := hb
    obtain ⟨d, hd, ed⟩ := cross_affine dim hg h₁
    refine ⟨d*b + a*c, ?_, fun x hx => ?_⟩
    · rw [Nat.succ_eq_add_one, add_comm]
      exact Submodule.add_mem _ (mul_mem hd h₂) (mul_mem h₁ hc)
    simp only [cross_mul dim h₁ h₂, Pi.mul_apply, Pi.add_apply, ← ec x hx, ← ed x hx,
      Nat.cast_succ]
    ring

private theorem lap_mul (hf : f ∈ space V n) (hg : g ∈ space V m) (x : V) :
    lap dim (f * g) x =
      lap dim f x * g x + f x * lap dim g x + 2 * cross dim f g x := by
  simp only [lap, cross, mul dim _ hf hg, map_add, mul dim _ (mem dim _ hf) hg,
    mul dim _ hf (mem dim _ hg), Pi.add_apply, Pi.mul_apply, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem lap_lower (hf : f ∈ space V n) :
    ∃ h ∈ space V (n-1), (n = 0 → h = 0) ∧
      ∀ x, ‖x‖ = 1 → lap dim f x + n * (n + 1 : ℝ) * f x = h x := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun k b _ => ∃ h ∈ space V (k-1), (k = 0 → h = 0) ∧
      ∀ x, ‖x‖ = 1 → lap dim b x + k * (k + 1 : ℝ) * b x = h x) ?_ ?_ ?_ hf
  · intro r
    refine ⟨0, Submodule.zero_mem _, fun _ => rfl, fun x _ => ?_⟩
    change lap dim (fun _ => r) x + (0 : ℕ) * (↑(0 : ℕ) + 1 : ℝ) * r = 0
    simp [lap, constant]
  · rintro a b j _ _ ⟨c,hc,zc,ec⟩ ⟨d,hd,zd,ed⟩
    refine ⟨c+d, Submodule.add_mem _ hc hd, fun h => by rw [zc h, zd h, zero_add], fun x hx => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, ← ec x hx, ← ed x hx]
    simp only [lap, map_add, Pi.add_apply, Finset.sum_add_distrib]
    ring
  · rintro a ha j b hb ⟨c,hc,zc,ec⟩
    have h₁ : a ∈ space V 1 := by rwa [space_one]
    have h₂ : b ∈ space V j := hb
    obtain ⟨d, ed⟩ := lap_affine dim h₁
    obtain ⟨u, hu, eu⟩ := cross_lower dim h₁ h₂
    have ac : a * c ∈ space V j := by
      by_cases z : j = 0
      · rw [zc z, mul_zero]
        exact Submodule.zero_mem _
      exact mono (by omega) (mul_mem h₁ hc)
    refine ⟨d • b + a*c + (2 : ℝ) • u, ?_, by simp, fun x hx => ?_⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ d h₂) ac)
        (Submodule.smul_mem _ _ hu)
    simp only [lap_mul dim h₁ h₂, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ← ec x hx, ← eu x hx, ← ed x, Nat.cast_succ]
    ring

variable [MeasurableSpace V] [BorelSpace V]

private theorem pair_formula {h : V → ℝ} {c : ℝ}
    (hf : f ∈ space V n) (hg : g ∈ space V m) (hh : h ∈ space V n)
    (eq : ∀ x, ‖x‖ = 1 → lap dim f x + c * f x = h x) :
    (∑ i, Band.pair (X dim i (X dim i f)) g) + c * Band.pair f g = Band.pair h g := by
  obtain ⟨k, _, p, _, hp, _, _, w, _, _, rule⟩ := exists_area_quadrature (basis dim) 0 (n+m)
  have pair {a : V → ℝ} (ha : a ∈ space V n) :
      Band.pair a g = ∑ j, w j * (a (p j) * g (p j)) :=
    (rule _ (mul_mem ha hg)).symm
  simp only [pair (mem dim _ (mem dim _ hf)), pair hf, pair hh]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← eq _ (hp j)]
  simp only [lap, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The spherical Laplacian acts on degree n by the scalar -n(n+1). -/
theorem eigen (hf : HarmonicLayer n f) (x : V) (hx : ‖x‖ = 1) :
    ∑ i, X dim i (X dim i f) x = -(n : ℝ) * (n + 1) * f x := by
  have hm := hf.mem
  obtain ⟨h, hh, z, eq⟩ := lap_lower dim hm
  have zero : h x = 0 := by
    cases n with
    | zero => rw [z rfl]; rfl
    | succ n =>
      change h ∈ space V n at hh
      have orth (i : Fin 3) : Band.pair (X dim i (X dim i f)) h = 0 :=
        (show Band.Layer n _ from layer dim i (layer dim i hf)).2 _ hh
      have oh := (show Band.Layer n f from hf).2 _ hh
      have he := pair_formula dim hm hh (mono (Nat.le_succ n) hh) eq
      simp only [orth, Finset.sum_const_zero, oh, mul_zero, zero_add] at he
      exact square_detects hh (by simpa only [Band.pair, sq] using he.symm) ⟨x,hx⟩
  change lap dim f x = _
  linear_combination eq x hx + zero

private theorem pair_nonneg (g : V → ℝ) : 0 ≤ Band.pair g g := by
  rw [Band.pair, average_eq, smul_eq_mul]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => mul_self_nonneg _)

/-- The three squared rotation norms sum to the Casimir energy. -/
theorem energy (hf : HarmonicLayer n f) :
    ∑ i, Band.pair (X dim i f) (X dim i f) = n * (n + 1 : ℝ) * Band.pair f f := by
  have hm := hf.mem
  have eq (x : V) (hx : ‖x‖ = 1) : lap dim f x + n * (n + 1 : ℝ) * f x = (0 : V → ℝ) x := by
    rw [lap, eigen dim hf x hx, Pi.zero_apply]
    ring
  have h := pair_formula dim hm hm (Submodule.zero_mem _) eq
  have z : Band.pair (0 : V → ℝ) f = 0 := by simp [Band.pair]
  simp only [skew dim _ (mem dim _ hm) hm, Finset.sum_neg_distrib, z] at h
  exact (neg_add_eq_zero.mp h)

private theorem layer_bound (i : Fin 3) (hf : HarmonicLayer n f) :
    Band.pair (X dim i f) (X dim i f) ≤ n * (n + 1 : ℝ) * Band.pair f f := by
  rw [← energy dim hf]
  exact Finset.single_le_sum (fun j _ => pair_nonneg (X dim j f)) (Finset.mem_univ i)

private theorem split_pair (hf : f ∈ space V n) (hg : Band.Layer n g) :
    Band.pair (f + g) (f + g) = Band.pair f f + Band.pair g g := by
  simpa only [Band.pair, one_smul, one_pow, one_mul, sq] using layer_square hf hg 1

theorem bound_sq (i : Fin 3) (hf : f ∈ space V n) :
    Band.pair (X dim i f) (X dim i f) ≤ n * (n + 1 : ℝ) * Band.pair f f := by
  induction n generalizing f with
  | zero => exact layer_bound dim i (n := 0) hf
  | succ n ih =>
    obtain ⟨a, ha, hb⟩ := split_layer dim hf
    have top := layer_bound dim i (n := n+1) hb
    have bot := ih ha
    have le : n * (n + 1 : ℝ) ≤ ↑(n+1 : ℕ) * (↑(n+1 : ℕ) + 1 : ℝ) := by
      push_cast
      gcongr <;> linarith
    have xh : Band.Layer n (X dim i (f-a)) := layer dim i (n := n+1) hb
    have h := add_le_add (bot.trans (mul_le_mul_of_nonneg_right le (pair_nonneg a))) top
    rw [← split_pair (mem dim i ha) xh, ← map_add, ← mul_add, ← split_pair ha hb,
      add_sub_cancel] at h
    exact h

/-- On the whole degree-n space each generator has area L² norm at most n+1. -/
theorem bound (i : Fin 3) (hf : f ∈ space V n) :
    Band.pair (X dim i f) (X dim i f) ≤ ((n : ℝ) + 1)^2 * Band.pair f f := by
  refine (bound_sq dim i hf).trans (mul_le_mul_of_nonneg_right ?_ (pair_nonneg f))
  rw [sq]
  gcongr
  linarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Rotation
