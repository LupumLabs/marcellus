import Max.Hypotheses.PolyMax.Balance.Five
import Max.Hypotheses.PolyMax.Balance.Transverse.Marked

/-! # Tangency at a singular off-span root

At an isolated off-span point, infinitesimal spatial variations modulo
scaling inject into the space of weight profiles modulo scaling. When
the displacement kernel has dimension at most two, a singular field
derivative forces tangency of the whole normalized profile line.
-/

namespace Max.Hypotheses.PolyMax.Balance.Transverse

open Electrostatics Module Five PowerKernel Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x y u : V} {j : ι} {s : ι → ℝ} {t d : ℝ}

/-- The distance lift at an off-span point contains every distance
lift, independently of the choice of the second point. -/
theorem lift_le (hu : ∀ i, ⟪x - p i, u⟫ = 1) (y : V) :
    LinearMap.range (lift p y) ≤ LinearMap.range (lift p x) := by
  rintro _ ⟨⟨v, c⟩, rfl⟩
  have eq : lift p y (v, c) = lift p x (v + ⟪y - x, v⟫ • u, 0) + c • square p y := by
    funext i
    change ⟪y - p i, v⟫ + _ = ⟪x - p i, v + ⟪y - x, v⟫ • u⟫ + 0 * square p x i +
      c * square p y i
    rw [← sub_add_sub_cancel y x (p i), inner_add_left, inner_add_right, real_inner_smul_right, hu]
    ring
  rw [eq]
  exact Submodule.add_mem _ (LinearMap.mem_range_self _ _)
    (Submodule.smul_mem _ _ (square_mem hu y))

variable [Fintype ι]

private def variation (p : ι → V) (q : ι → ℝ) (x v : V) (i : ι) : ℝ :=
  weight p q x i * (⟪x - p i, v⟫ / square p x i)

private theorem derivative (hx : Exceptional p q x) (v : V) :
    fderiv ℝ (field p q) x v = (-3 : ℝ) • combine p x (variation p q x v) := by
  rw [fderiv_field hx.1.1, jacobian_apply, Finset.sum_sub_distrib]
  have zero : ∑ i, (q i / dist x (p i) ^ 3) • v = 0 := by
    change ∑ i, weight p q x i • v = 0
    rw [← Finset.sum_smul, hx.2, zero_smul]
  rw [zero, zero_sub, neg_smul]
  congr 1
  change _ = (3 : ℝ) • ∑ i, variation p q x v i • (x - p i)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, variation, weight, square]
  congr 1
  have := dist_pos.mpr (hx.1.1 i)
  field_simp

variable [FiniteDimensional ℝ V]

/-- Null velocities and one scaling direction inject into the
displacement kernel. This also applies beyond the two-dimensional
weight case. -/
theorem nullity_bound [Nonempty ι] (hq : ∀ i, q i ≠ 0) (hx : Equilibrium p q x)
    (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x) :
    finrank ℝ V + finrank ℝ (LinearMap.ker (fderiv ℝ (field p q) x).toLinearMap) + 1 ≤
      Fintype.card ι := by
  obtain ⟨u, hu⟩ := normal off
  have ex := exceptional_of_off_span hx off
  let K := LinearMap.ker (fderiv ℝ (field p q) x).toLinearMap
  let W := LinearMap.ker (combine p x)
  let J : K × ℝ →ₗ[ℝ] V × ℝ := K.subtype.prodMap LinearMap.id
  let c (i : ι) := weight p q x i / square p x i
  let A : K × ℝ →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi fun i => c i • ((LinearMap.proj i).comp ((lift p x).comp J))
  have sd (i : ι) : square p x i ≠ 0 := pow_ne_zero _ (dist_ne_zero.mpr (hx.1 i))
  have into (z : K × ℝ) : A z ∈ W := by
    have zero : fderiv ℝ (field p q) x z.1 = 0 := z.1.property
    rw [derivative ex] at zero
    have h := (smul_eq_zero.mp zero).resolve_left (by norm_num)
    have eq : A z = variation p q x z.1 + z.2 • weight p q x := by
      funext i
      change (weight p q x i / square p x i) * (⟪x - p i, (z.1 : V)⟫ + z.2 * square p x i) =
        weight p q x i * (⟪x - p i, (z.1 : V)⟫ / square p x i) + z.2 * weight p q x i
      have := sd i
      field_simp
    change combine p x (A z) = 0
    rw [eq, map_add, map_smul, combine_zero ex, h, smul_zero, zero_add]
  have inj : Function.Injective (A.codRestrict W into) := by
    intro z w eq
    have a : A z = A w := congrArg Subtype.val eq
    have h : J z = J w := by
      apply lift_injective ex hu iso
      funext i
      have nc : c i ≠ 0 := div_ne_zero (div_ne_zero (hq i)
        (pow_ne_zero _ (dist_ne_zero.mpr (hx.1 i)))) (sd i)
      exact mul_left_cancel₀ nc (congrFun a i)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h₁) h₂
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod, finrank_self] at bound
  have surj := combine_surjective (p := p) (x := x) fun _ h => kernel_zero ex hu iso h
  have dim := (combine p x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_pi] at dim
  unfold W K at bound
  omega

private theorem null_vector (hx : Exceptional p q x) (sing : ¬Nondegenerate p q x) :
    ∃ v : V, v ≠ 0 ∧ combine p x (variation p q x v) = 0 := by
  by_contra! h
  have inj : Function.Injective (fderiv ℝ (field p q) x).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro v hv
    have zero : fderiv ℝ (field p q) x v = 0 := hv
    rw [derivative hx] at zero
    by_contra ne
    exact h v ne ((smul_eq_zero.mp zero).resolve_left (by norm_num))
  exact sing ⟨hx.1, inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- At a singular isolated point every admissible relative direction
with one zero coordinate is realized by the distance lift. -/
theorem direction_mem (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Exceptional p q x) (sing : ¬Nondegenerate p q x)
    (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (fixed : s j = 0) (ne : s ≠ 0)
    (rel : combine p x (fun i => weight p q x i * s i) = 0) :
    (fun i => square p x i * s i) ∈ LinearMap.range (lift p x) := by
  let b := weight p q x
  let r (i : ι) := b i * s i
  let W := LinearMap.ker (combine p x)
  obtain ⟨u, hu⟩ := normal off
  have dim : finrank ℝ W ≤ 2 := by
    have surj := combine_surjective (p := p) (x := x) fun _ h => kernel_zero hx hu iso h
    have h := (combine p x).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_pi] at h
    unfold W
    omega
  have hb : b ∈ W := combine_zero hx x
  have nz (i : ι) : b i ≠ 0 := div_ne_zero (hq i) (pow_ne_zero _ (dist_ne_zero.mpr (hx.1.1 i)))
  have nr : r ≠ 0 := fun h => ne (funext fun i =>
    (mul_eq_zero.mp (congrFun h i)).resolve_left (nz i))
  obtain ⟨v, nv, zero⟩ := null_vector hx sing
  let a := ⟪x - p j, v⟫ / square p x j
  let w := variation p q x v + (1 - a) • b
  have hw : w ∈ W := W.add_mem zero (W.smul_mem _ hb)
  have wj : w j = b j := by
    change b j * a + (1 - a) * b j = b j
    ring
  obtain ⟨k, hk⟩ := on_line (v := r) dim hb rel nr (nz j) (by simp [r, fixed]) hw wj
  have eq : lift p x (v, -a) = k • (fun i => square p x i * s i) := by
    funext i
    have hi := congrFun hk i
    change b i * (⟪x - p i, v⟫ / square p x i) + (1-a)*b i = b i + k * (b i * s i) at hi
    have h : ⟪x - p i, v⟫ / square p x i - a = k * s i := by
      apply mul_left_cancel₀ (nz i)
      linear_combination hi
    have sd : square p x i ≠ 0 := pow_ne_zero _ (dist_ne_zero.mpr (hx.1.1 i))
    rw [sub_eq_iff_eq_add, div_eq_iff sd] at h
    change ⟪x - p i, v⟫ + -a * square p x i = k * (square p x i * s i)
    rw [h]
    ring
  have nk : k ≠ 0 := by
    rintro rfl
    rw [zero_smul] at eq
    exact nv (kernel_zero hx hu iso eq)
  exact ⟨k⁻¹ • (v, -a), by rw [map_smul, eq, inv_smul_smul₀ nk]⟩

omit [Fintype ι] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem rescale (pos : ∀ i, 0 < 1 + t * s i) (hd : 0 < d)
    (eq : square p y = d • row (2 / 3) (square p x) s t) :
    (fun i => weight p q y i * (s i / (1 + t * s i))) =
      (d ^ (3 / 2 : ℝ))⁻¹ • (fun i => weight p q x i * s i) := by
  rw [← radial_square, ← radial_square, eq]
  funext i
  simp only [radial, row, value, Pi.smul_apply, smul_eq_mul]
  have nn : 0 ≤ square p x i := sq_nonneg _
  have rp := Real.rpow_nonneg (pos i).le (-(2 / 3))
  rw [Real.mul_rpow hd.le (mul_nonneg nn rp), Real.mul_rpow nn rp, ← Real.rpow_mul (pos i).le,
    show -(2 / 3 : ℝ) * (3 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hp := pos i
  field_simp

/-- The parameter of a singular off-span point contributes both a
row and its first derivative to the original distance space. -/
theorem marked_row (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hu : ∀ i, ⟪x - p i, u⟫ = 1)
    (hy : Exceptional p q y) (sing : ¬Nondegenerate p q y)
    (off : y ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ z in 𝓝 y, Equilibrium p q z → z = y)
    (fixed : s j = 0) (ne : s ≠ 0)
    (rel : combine p y (fun i => weight p q x i * s i) = 0)
    (pos : ∀ i, 0 < 1 + t * s i)
    (eq : square p y = d • row (2 / 3) (square p x) s t) :
    tangentRow (2 / 3) (square p x) s t ∈ LinearMap.range (lift p x) := by
  have hd : 0 < d := by
    have e : square p y j = d * square p x j := by
      simpa [row, value, fixed] using congrFun eq j
    have a : 0 < square p y j := pow_pos (dist_pos.mpr (hy.1.1 j)) _
    exact pos_of_mul_pos_left (e ▸ a) (sq_nonneg _)
  let r (i : ι) := s i / (1 + t * s i)
  have nr : r ≠ 0 := fun h => ne (funext fun i =>
    (div_eq_zero_iff.mp (congrFun h i)).resolve_right (pos i).ne')
  have hr : combine p y (fun i => weight p q y i * r i) = 0 := by
    unfold r
    rw [rescale pos hd eq, map_smul, rel, smul_zero]
  have mem := lift_le hu y (direction_mem hq size hy sing off iso
    (s := r) (j := j) (by simp [r, fixed]) nr hr)
  have e : (fun i => square p y i * r i) = d • tangentRow (2 / 3) (square p x) s t := by
    funext i
    rw [eq]
    simp only [Pi.smul_apply, smul_eq_mul, row, tangentRow, PowerKernel.tangent, value, r,
      mul_comm _ t]
    ring
  rw [e] at mem
  simpa only [inv_smul_smul₀ hd.ne'] using
    (LinearMap.range (lift p x)).smul_mem d⁻¹ mem

end
end Max.Hypotheses.PolyMax.Balance.Transverse
