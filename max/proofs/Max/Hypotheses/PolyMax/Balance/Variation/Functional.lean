import Max.Hypotheses.PolyMax.Balance.Transverse
import Max.Hypotheses.PolyMax.Balance.Variation.Factors

/-! # Linear relations in the distance lift

An isolated off-span equilibrium excludes a whole nonconstant line
of profiles. A functional separating a missing profile from the lift
is therefore nontrivial on functions of the slope. Its coefficients
annihilate all displacements, forcing the sign pattern of an affine
multiple of the charges.
-/

namespace Max.Hypotheses.PolyMax.Balance.Variation

open Electrostatics Module Five PowerKernel Transverse Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x : V} {j : ι} {s : ι → ℝ}

private theorem coefficients (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ m : ι → ℝ, ∀ r, L r = ∑ i, m i * r i := by
  classical
  let e (i k : ι) : ℝ := if i = k then 1 else 0
  refine ⟨fun i => L (e i), fun r => ?_⟩
  have h : ∑ i, r i • e i = r := by
    ext k
    simp [Finset.sum_apply, e]
  calc
    L r = L (∑ i, r i • e i) := congrArg L h.symm
    _ = _ := by simp [map_sum, mul_comm]

private theorem kernel_of_functional {L : (ι → ℝ) →ₗ[ℝ] ℝ} {m : ι → ℝ}
    (eq : ∀ r, L r = ∑ i, m i * r i)
    (kill : LinearMap.range (lift p x) ≤ LinearMap.ker L) : combine p x m = 0 := by
  let v := combine p x m
  have h : L (lift p x (v, 0)) = 0 := kill (LinearMap.mem_range_self _ _)
  rw [eq] at h
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪∑ i, m i • (x - p i), v⟫ = 0
  simpa [sum_inner, real_inner_smul_left, lift] using h

variable [FiniteDimensional ℝ V]

/-- The fixed slope vector parametrizes every relation in the
displacement kernel, including all other exceptional weights. -/
theorem affine_of_kernel (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Exceptional p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (fixed : s j = 0) (ne : s ≠ 0)
    (rel : combine p x (fun i => weight p q x i * s i) = 0)
    {m : ι → ℝ} (hm : combine p x m = 0) :
    ∃ u v : ℝ, ∀ i, m i = weight p q x i * (u + v * s i) := by
  let b := weight p q x
  let r (i : ι) := b i * s i
  let W := LinearMap.ker (combine p x)
  obtain ⟨z, hz⟩ := normal off
  have dim : finrank ℝ W ≤ 2 := by
    have surj := combine_surjective (p := p) (x := x) fun _ h => kernel_zero hx hz iso h
    have h := (combine p x).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_pi] at h
    unfold W
    omega
  have hb : b ∈ W := combine_zero hx x
  have nz (i : ι) : b i ≠ 0 := div_ne_zero (hq i) (pow_ne_zero _ (dist_ne_zero.mpr (hx.1.1 i)))
  have nr : r ≠ 0 := fun h => ne (funext fun i =>
    (mul_eq_zero.mp (congrFun h i)).resolve_left (nz i))
  let u := m j / b j
  let w := m + (1 - u) • b
  have hw : w ∈ W := W.add_mem hm (W.smul_mem _ hb)
  have wj : w j = b j := by
    change m j + (1 - u) * b j = b j
    unfold u
    have := nz j
    field_simp
    ring
  obtain ⟨k, hk⟩ := on_line (v := r) dim hb rel nr (nz j) (by simp [r, fixed]) hw wj
  refine ⟨u, k, fun i => ?_⟩
  have h := congrFun hk i
  change m i + (1-u)*b i = b i + k * (b i * s i) at h
  change m i = b i * _
  linear_combination h

/-- Supply the missing profile, together with the coefficients of
its separating functional. -/
theorem detector (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Exceptional p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (fixed : s j = 0) (ne : s ≠ 0)
    (rel : ∀ y, combine p y (fun i => weight p q x i * s i) = 0) :
    ∃ (c : ι → ℝ) (u v : ℝ), Detects s c ∧
      (∀ i, c i = weight p q x i * square p x i * (u + v * s i)) ∧
      ∀ f : ℝ → ℝ, (fun i => square p x i * f (s i)) ∈ LinearMap.range (lift p x) →
        ∑ i, c i * f (s i) = 0 := by
  obtain ⟨z, hz⟩ := normal off
  obtain ⟨t, out⟩ : ∃ t, row (2 / 3) (square p x) s t ∉ LinearMap.range (lift p x) := by
    by_contra! h
    exact ne (slope_zero hq hx hz iso fixed rel h)
  obtain ⟨L, nonzero, kill⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨m, eq⟩ := coefficients L
  obtain ⟨u, v, form⟩ := affine_of_kernel hq size hx off iso fixed ne (rel x)
    (kernel_of_functional eq kill)
  let c (i : ι) := m i * square p x i
  have dot (f : ℝ → ℝ) :
      ∑ i, c i * f (s i) = L (fun i => square p x i * f (s i)) := by
    rw [eq]
    simp only [c, mul_assoc]
  refine ⟨c, u, v, ⟨value (2 / 3) t, ?_⟩, fun i => ?_, fun f h => ?_⟩
  · rw [dot]
    exact nonzero
  · unfold c
    rw [form]
    ring
  rw [dot]
  exact kill h

end
end Max.Hypotheses.PolyMax.Balance.Variation
