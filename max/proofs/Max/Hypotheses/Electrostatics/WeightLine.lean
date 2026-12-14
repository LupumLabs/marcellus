import Max.Hypotheses.Electrostatics.AffineProbe
import Max.Hypotheses.Electrostatics.Coulomb
import Max.Hypotheses.Electrostatics.DistanceProfiles
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! # Physical inverse-cube weights have finite intersection with every affine line

Recover the point and its squared norm separately from squared distances.
On a weight line these are linear combinations of reciprocal radicals.
In the norm identity, the diagonal coefficient at each moving profile is
a real squared norm. The double-pole test kills it and hence the entire
vector coefficient. No equilibrium or regularity assumption is needed.
-/

namespace Max.Hypotheses.Electrostatics

open Polynomial

set_option autoImplicit false
noncomputable section

namespace WeightLine

private def profile (k : ℝ) : ℝ[X] := (1 + C k * X) ^ 2

private theorem coprime {k l : ℝ} (ne : k ≠ l) : IsCoprime (profile k) (profile l) := by
  apply IsCoprime.pow
  refine ⟨C (l / (l - k)), C (-k / (l - k)), ?_⟩
  have h : C (l - k) ≠ (0 : ℝ[X]) := C_ne_zero.mpr (sub_ne_zero.mpr ne.symm)
  apply mul_left_cancel₀ h
  rw [mul_add, ← mul_assoc, ← mul_assoc (C (l - k)), ← map_mul, ← map_mul,
    mul_div_cancel₀ _ (sub_ne_zero.mpr ne.symm), mul_div_cancel₀ _ (sub_ne_zero.mpr ne.symm),
    map_sub, map_neg]
  ring

private theorem moving {k : ℝ} (ne : k ≠ 0) : ¬ IsUnit (profile k) := by
  intro h
  have := h.map (evalRingHom (-k⁻¹))
  simp [profile, ne] at this

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem constant {s : Finset ℝ} (hz : 0 ∈ s) {S : Set ℝ} (inf : S.Infinite)
    (d : ℝ → ℝ → ℝ) (rad : ∀ t ∈ S, ∀ k ∈ s, d k t ^ 3 = (profile k).eval t)
    (nz : ∀ t ∈ S, ∀ k ∈ s, d k t ≠ 0) (u : ℝ → ℝ × V) (x : ℝ → V)
    (rep : ∀ t ∈ S, (‖x t‖ ^ 2, x t) = ∑ k ∈ s, (d k t)⁻¹ • u k) :
    ∀ t ∈ S, x t = (u 0).2 := by
  have one (t) (ht : t ∈ S) : d 0 t = 1 := by
    apply (show Odd 3 by decide).pow_injective
    simp [rad t ht 0 hz, profile]
  let c (i j : ℝ) := inner ℝ (u i).2 (u j).2 - if j = 0 then (u i).1 else 0
  have scalar (t) (ht : t ∈ S) : ‖x t‖ ^ 2 = ∑ i ∈ s, (u i).1 / d i t := by
    simpa [map_sum, div_eq_mul_inv, mul_comm] using congrArg (LinearMap.fst ℝ ℝ V) (rep t ht)
  have vec (t) (ht : t ∈ S) : x t = ∑ i ∈ s, (d i t)⁻¹ • (u i).2 := by
    simpa [map_sum] using congrArg (LinearMap.snd ℝ ℝ V) (rep t ht)
  have zeros (t) (ht : t ∈ S) : ∑ i ∈ s, ∑ j ∈ s, c i j / d j t / d i t = 0 := by
    have h := real_inner_self_eq_norm_sq (x t)
    rw [scalar t ht, vec t ht, sum_inner] at h
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right] at h
    simp only [c, sub_div, Finset.sum_sub_distrib, ite_div, zero_div, Finset.sum_ite_eq',
      hz, if_true, one t ht, div_one, sub_eq_zero]
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have diag := DistanceProfiles.unit_of_quadratic s profile c d (by decide : 0 < 3)
    (fun _ _ _ _ h => coprime h) inf rad nz zeros
  intro t ht
  rw [vec t ht, Finset.sum_eq_single_of_mem 0 hz, one t ht, inv_one, one_smul]
  intro k hk ne
  have h : c k k = 0 := by_contra fun h => moving ne (diag k hk h)
  simp only [c, if_neg ne, sub_zero, inner_self_eq_zero] at h
  rw [h, smul_zero]

private theorem recover {p : ι → V} (span : affineSpan ℝ (Set.range p) = ⊤) :
    ∃ g : (ι → ℝ) →ₗ[ℝ] ℝ × V, ∀ x : V,
      g (fun i => dist x (p i) ^ 2 - ‖p i‖ ^ 2) = (‖x‖ ^ 2, x) := by
  let f : ℝ × V →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun y i => y.1 - 2 * inner ℝ y.2 (p i)
      map_add' := by intros; ext; simp [inner_add_left]; ring
      map_smul' := by intros; ext; simp [real_inner_smul_left]; ring }
  have ker : f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨r, x⟩ h
    have he (i) : r - 2 * inner ℝ x (p i) = 0 := congrFun (LinearMap.mem_ker.mp h) i
    obtain ⟨hx, hr⟩ := zero_of_constant_inner span (v := x) (a := r / 2)
      (fun i => by linarith [he i])
    exact Prod.ext (by change r = 0; linarith) hx
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective ker
  refine ⟨g, fun x => ?_⟩
  have eq : (fun i => dist x (p i) ^ 2 - ‖p i‖ ^ 2) = f (‖x‖ ^ 2, x) := by
    funext i
    simp [dist_eq_norm, norm_sub_sq_real, f]
  rw [eq, ← LinearMap.comp_apply, hg, LinearMap.id_apply]

variable [Fintype ι] {p : ι → V} {q : ι → ℝ}

/-- Group by relative slope at a realized parameter. The zero slope
also carries the constant part of the metric reconstruction. -/
private theorem unique (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    {x : ℝ → V} {S : Set ℝ} (inf : S.Infinite) (zero : 0 ∈ S) (v : ι → ℝ)
    (away : ∀ t ∈ S, ∀ i, x t ≠ p i)
    (line : ∀ t ∈ S, weight p q (x t) = weight p q (x 0) + t • v) :
    ∃ y, ∀ t ∈ S, x t = y := by
  obtain ⟨g, hg⟩ := recover span
  let b (i) := v i / weight p q (x 0) i
  let s := insert 0 (Finset.univ.image b)
  have hz : 0 ∈ s := Finset.mem_insert_self ..
  have hb (i) : b i ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let d (k t : ℝ) := ((1 + k * t) ^ 2) ^ (((3 : ℕ) : ℝ)⁻¹)
  have rad (t) (_ : t ∈ S) (k) (_ : k ∈ s) : d k t ^ 3 = (profile k).eval t := by
    unfold d
    rw [Real.rpow_inv_natCast_pow (sq_nonneg _) (by decide)]
    simp [profile]
  have metric (t) (ht : t ∈ S) (i) : d (b i) t = (dist (x 0) (p i) / dist (x t) (p i)) ^ 2 := by
    have dx := dist_ne_zero.mpr (away t ht i)
    have dy := dist_ne_zero.mpr (away 0 zero i)
    have ratio : 1 + b i * t = (dist (x 0) (p i) / dist (x t) (p i)) ^ 3 := by
      have he : q i / dist (x t) (p i) ^ 3 = q i / dist (x 0) (p i) ^ 3 + t * v i :=
        congrFun (line t ht) i
      unfold b weight
      field_simp [hq i, dx, dy] at he ⊢
      linarith
    apply (show Odd 3 by decide).pow_injective
    simp only [rad t ht _ (hb i), profile, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X,
      ratio, ← pow_mul]
  have nz (t) (ht : t ∈ S) (k) (hk : k ∈ s) : d k t ≠ 0 := by
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp [d]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    rw [metric t ht]
    exact pow_ne_zero _ (div_ne_zero (dist_ne_zero.mpr (away 0 zero i))
      (dist_ne_zero.mpr (away t ht i)))
  let a (k : ℝ) (i : ι) := (if k = b i then dist (x 0) (p i) ^ 2 else 0) -
    if k = 0 then ‖p i‖ ^ 2 else 0
  refine ⟨_, constant hz inf d rad nz (fun k => g (a k)) x ?_⟩
  intro t ht
  rw [← hg]
  simp only [← map_smul, ← map_sum]
  congr 1
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a, mul_sub, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', hb, hz, if_true, metric t ht]
  have one : d 0 t = 1 := by simp [d]
  rw [one, inv_one, one_mul, div_pow, inv_div, div_mul_cancel₀ _
    (pow_ne_zero _ (dist_ne_zero.mpr (away 0 zero i)))]

omit [Fintype ι] in
private theorem injective (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    {x y : V} (hx : ∀ i, x ≠ p i) (hy : ∀ i, y ≠ p i)
    (eq : weight p q x = weight p q y) : x = y := by
  obtain ⟨g, hg⟩ := recover span
  have same (i) : dist x (p i) = dist y (p i) := by
    apply (show Odd 3 by decide).pow_injective
    have h := congrFun eq i
    unfold weight at h
    exact (mul_left_cancel₀ (hq i) ((div_eq_div_iff
      (pow_ne_zero _ (dist_ne_zero.mpr (hx i))) (pow_ne_zero _ (dist_ne_zero.mpr (hy i)))).mp h)).symm
  have h := hg x
  simp only [same, hg] at h
  exact (congrArg Prod.snd h).symm

end WeightLine

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ}

/-- Even without the field equation, an affine line of actual weights
has only finitely many pole-free realizations on a spanning support. -/
theorem finite_weight_line (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (u v : ι → ℝ) :
    Set.Finite {x | (∀ i, x ≠ p i) ∧ ∃ t : ℝ, weight p q x = u + t • v} := by
  classical
  let A := {x | (∀ i, x ≠ p i) ∧ ∃ t : ℝ, weight p q x = u + t • v}
  suffices ¬ A.Infinite from by simpa using this
  intro inf
  obtain ⟨z, hz, r, base⟩ := inf.nonempty
  let S := {t : ℝ | ∃ x, (∀ i, x ≠ p i) ∧ weight p q x = weight p q z + t • v}
  have sub : ∀ y ∈ A, ∃ t ∈ S, weight p q y = weight p q z + t • v := by
    rintro y ⟨hy, t, ht⟩
    have eq : weight p q y = weight p q z + (t - r) • v := by
      rw [base, ht, sub_smul]
      abel
    exact ⟨_, ⟨y, hy, eq⟩, eq⟩
  choose! x away line using (show ∀ t ∈ S, ∃ y, (∀ i, y ≠ p i) ∧
    weight p q y = weight p q z + t • v from fun _ h => h)
  have cover : A ⊆ x '' S := by
    intro y hy
    obtain ⟨t, ht, eq⟩ := sub y hy
    exact ⟨t, ht, WeightLine.injective hq span (away t ht) hy.1 ((line t ht).trans eq.symm)⟩
  have zero : 0 ∈ S := ⟨z, hz, by simp⟩
  have many := inf.mono cover
  obtain ⟨y, eq⟩ := WeightLine.unique hq span (Set.Infinite.of_image x many) zero v away
    (fun t ht => by rw [line t ht, line 0 zero, zero_smul, add_zero])
  apply many
  apply (Set.finite_singleton y).subset
  rintro _ ⟨t, ht, rfl⟩
  exact eq t ht

end
end Max.Hypotheses.Electrostatics
