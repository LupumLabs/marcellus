import Max.Hypotheses.Electrostatics.SixContact
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Pairing and the support sphere for six charges

An infinite zero-potential exceptional set forces three pairs. Their
individual potentials vanish at every such point. In dimension three,
the zero-potential relations exhaust the affine relations, so the sites
have a common sphere.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem Module

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {σ : ι → ι}

/-- Each pair imposes a linear equation on the full space of relations.
A test relation separates any two different pairs. -/
structure SixPairing (p : ι → V) (q : ι → ℝ) (σ : ι → ι) : Prop where
  involutive : Function.Involutive σ
  ne : ∀ i, σ i ≠ i
  law : ∀ w ∈ zeroRelations p, ∀ i, q i ^ 2 * w i + q (σ i) ^ 2 * w (σ i) = 0
  separate : ∀ i j, j ≠ i → j ≠ σ i →
    ∃ w ∈ zeroRelations p, w i = 0 ∧ w j = 1

theorem six_zero_pairing (size : Fintype.card ι = 6) (hp : Function.Injective p)
    (hq : ∀ k, q k ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : Set.Infinite {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}) :
    ∃ σ : ι → ι, SixPairing p q σ := by
  choose σ ne law test using six_contact size hp hq span inf
  refine ⟨σ, ?_, ne, ?_, ?_⟩
  · intro i
    obtain ⟨w, hw, iff⟩ := test i
    have h := law (σ i) w hw
    rw [(iff (σ i)).mpr (.inr rfl), mul_zero, zero_add] at h
    exact ((iff _).mp ((mul_eq_zero.mp h).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq _))))).resolve_right (ne _)
  · intro w hw i
    have h : (fun k => (w k : ℂ)) ∈ relations p :=
      ⟨hw, (zeroRelations p).zero_mem⟩
    exact_mod_cast law i _ h
  · intro i j ji nj
    obtain ⟨w, hw, iff⟩ := test i
    have nz : w j ≠ 0 := fun e => ((iff _).mp e).elim ji nj
    refine ⟨_, ((relations p).smul_mem (w j)⁻¹ hw).1, ?_, ?_⟩
    · simp [(iff i).mpr (.inl rfl)]
    simp [nz]

namespace SixPairing

theorem partner_unique (H : SixPairing p q σ) (hq : ∀ k, q k ≠ 0) {i j : ι}
    (ne : j ≠ i) (law : ∀ w ∈ zeroRelations p, q i ^ 2 * w i + q j ^ 2 * w j = 0) :
    j = σ i := by
  by_contra h
  obtain ⟨w, hw, wi, wj⟩ := H.separate i j ne h
  simpa [wi, wj, hq] using law w hw

/-- The charge ratio is fixed by positive physical distances. -/
theorem distance (H : SixPairing p q σ) {x : V} (hx : Exceptional p q x)
    (zero : Kelvin.potential p q x = 0) (i : ι) :
    q (σ i) * dist x (p i) = -q i * dist x (p (σ i)) := by
  have h := H.law _ (weight_mem hx zero) i
  have nd (k) := dist_ne_zero.mpr (hx.1.1 k)
  simp only [weight] at h
  field_simp [nd] at h
  apply (Odd.pow_inj (by decide : Odd 3)).mp
  linear_combination h

theorem opposite (H : SixPairing p q σ) (hq : ∀ k, q k ≠ 0)
    {x : V} (hx : Exceptional p q x) (zero : Kelvin.potential p q x = 0) (i : ι) :
    q i * q (σ i) < 0 := by
  apply neg_of_mul_neg_left _ (dist_nonneg (x := x) (y := p i))
  rw [mul_assoc, H.distance hx zero, ← mul_assoc, mul_neg, ← sq]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (hq _)))
    (dist_pos.mpr (hx.1.1 _))

end SixPairing

variable [FiniteDimensional ℝ V]

/-- The converse to the usual squared-distance test. If every affine
relation kills squared norms then the latter form an affine function. -/
theorem center_of_zeroRelations (span : affineSpan ℝ (Set.range p) = ⊤)
    (eq : zeroRelations p = LinearMap.ker (moments p)) : ∃ c, Center p c := by
  classical
  obtain ⟨_, k, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
  obtain ⟨g, hg⟩ := (moments p).exists_rightInverse_of_surjective (range_moments span k)
  let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ i, w i * ‖p i‖ ^ 2
      map_add' := fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [mul_assoc, ← Finset.mul_sum] }
  have eval (i : ι) : f (g (1, p i)) = ‖p i‖ ^ 2 := by
    have mem : g (1, p i) - Pi.single i 1 ∈ zeroRelations p := by
      rw [eq, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply]
      simp [moments, Pi.single_apply]
    have z : f (g (1, p i) - Pi.single i 1) = 0 := by
      simpa [f] using mem.2 0
    rw [map_sub, sub_eq_zero] at z
    rw [z]
    simp [f, Pi.single_apply]
  let l := (f.comp g).comp (LinearMap.inr ℝ ℝ V)
  let d := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap l)
  have inner_eq (i : ι) : inner ℝ d (p i) = ‖p i‖ ^ 2 - f (g (1, 0)) := by
    unfold d
    rw [InnerProductSpace.toDual_symm_apply]
    change f (g (0, p i)) = _
    rw [← eval, ← map_sub, ← map_sub]
    simp
  let c : V := (2 : ℝ)⁻¹ • d
  have rad (i) : dist c (p i) ^ 2 = ‖c‖ ^ 2 + f (g (1, 0)) := by
    rw [dist_eq_norm, norm_sub_sq_real]
    unfold c
    rw [real_inner_smul_left, inner_eq]
    ring
  exact ⟨c, fun i j => (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2 ≠ 0)).mp
    ((rad i).trans (rad j).symm)⟩

/-- Full affine span in dimension three leaves two degrees of freedom.
Both are needed for infinite variation. -/
theorem six_zero_sphere (size : Fintype.card ι = 6) (dim : finrank ℝ V = 3)
    (hq : ∀ k, q k ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : Set.Infinite {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}) :
    ∃ c, Center p c := by
  obtain ⟨_, k, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
  have rank := (moments p).finrank_range_add_finrank_ker
  rw [range_moments span k, finrank_top, finrank_prod, finrank_self,
    dim, finrank_pi, size] at rank
  apply center_of_zeroRelations span
  have sub : zeroRelations p ≤ LinearMap.ker (moments p) := fun _ h => h.1
  apply Submodule.eq_of_le_of_finrank_le sub
  obtain ⟨a, _, many⟩ := physical_reduction hq span inf
  obtain ⟨C, hk⟩ := contact many k
  have lt : ℂ ∙ cube C.s < relations p := by
    refine lt_of_le_not_ge ((Submodule.span_singleton_le_iff_mem ..).mpr C.cube_mem) fun h => ?_
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (h (C.mem 0))
    apply (C.sol 0).ne k
    rw [← cube_zero, ← hb, Pi.smul_apply, cube_zero.mpr (mem_zeros.mp hk), smul_zero]
  have lower := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton C.cube_ne, relations, finrank_complexify] at lower
  omega

end Max.Hypotheses.Electrostatics
