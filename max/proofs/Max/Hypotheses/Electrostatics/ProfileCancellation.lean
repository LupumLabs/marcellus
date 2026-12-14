import Max.Hypotheses.Electrostatics.AffineLayer
import Max.Hypotheses.Electrostatics.Coulomb
import Max.Hypotheses.Electrostatics.DistanceProfiles

/-! # Recovering affine cancellation from infinitely many exceptional samples

Divide out the common chart denominator and a positive site scale. The
remaining squared distances are monic quadratics, identified by their two
coefficients. Only charges with the same quadratic can cancel one another.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V]

structure ProfileChart (p : ι → V) where
  path : ℝ → V
  den : ℝ → ℝ
  scale : ι → ℝ
  key : ι → ℝ × ℝ
  den_pos : ∀ t, 0 < den t
  scale_pos : ∀ i, 0 < scale i
  metric : ∀ t i, dist (path t) (p i) ^ 2 * den t =
    scale i ^ 2 * (t ^ 2 - 2 * (key i).1 * t + (key i).2)

namespace ProfileChart

variable {p : ι → V} (C : ProfileChart p) [Fintype ι]

def levels : Finset (ℝ × ℝ) := Finset.univ.image C.key

def layer (k : ℝ × ℝ) : Finset ι := Finset.univ.filter fun i => C.key i = k

def coeff (q : ι → ℝ) (i : ι) : ℝ := q i / C.scale i ^ 3

def Balanced [InnerProductSpace ℝ V] (q : ι → ℝ) : Prop :=
  ∀ k ∈ C.levels, (∑ i ∈ C.layer k, C.coeff q i) = 0 ∧
    (∑ i ∈ C.layer k, C.coeff q i • p i) = 0

def moment (q : ι → ℝ) (k : ℝ × ℝ) : ℝ :=
  ∑ i ∈ C.layer k, C.coeff q i * C.scale i ^ 2

theorem key_mem (i : ι) : C.key i ∈ C.levels :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem count : ∑ k ∈ C.levels, (C.layer k).card = Fintype.card ι := by
  simpa [layer] using Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (fun i _ => C.key_mem i) (fun _ => (1 : ℕ))

private theorem admissible (k : ℝ × ℝ) (hk : k ∈ C.levels) : k.1 ^ 2 ≤ k.2 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  have h := C.metric (C.key i).1 i
  have hn := mul_nonneg (sq_nonneg (dist (C.path (C.key i).1) (p i))) (C.den_pos (C.key i).1).le
  rw [h] at hn
  linarith [nonneg_of_mul_nonneg_right hn (pow_pos (C.scale_pos i) 2)]

private theorem positive (t : ℝ) (away : ∀ i, C.path t ≠ p i)
    (k : ℝ × ℝ) (hk : k ∈ C.levels) : 0 < t ^ 2 - 2 * k.1 * t + k.2 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  apply pos_of_mul_pos_right _ (sq_nonneg (C.scale i))
  rw [← C.metric]
  exact mul_pos (pow_pos (dist_pos.mpr (away i)) _) (C.den_pos _)

private theorem grouped (q f : ι → ℝ) (t : ℝ) :
    ∑ i, weight p q (C.path t) i * f i = Real.sqrt (C.den t) ^ 3 *
      ∑ k ∈ C.levels, (∑ i ∈ C.layer k, C.coeff q i * f i) /
        Real.sqrt (t ^ 2 - 2 * k.1 * t + k.2) ^ 3 := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => C.key_mem i)
    (fun i => weight p q (C.path t) i * f i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := congrArg Real.sqrt (C.metric t i)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq (C.scale_pos i).le] at h
  rw [← (Finset.mem_filter.mp hi).2, weight, coeff]
  have hd := Real.sqrt_pos_of_pos (C.den_pos t)
  rw [← eq_div_iff (ne_of_gt hd)] at h
  rw [h, div_pow, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

variable [InnerProductSpace ℝ V] {q : ι → ℝ}

theorem balanced_of_infinite (inf : {t | Exceptional p q (C.path t)}.Infinite) :
    C.Balanced q := by
  let T := {t | Exceptional p q (C.path t)}
  have rel (t) (ht : t ∈ T) := ((exceptional_iff ..).mp ht).2
  have recover (f : ι → ℝ) (hf : ∀ t ∈ T, ∑ i, weight p q (C.path t) i * f i = 0) :=
    DistanceProfiles.quad_interpolate C.levels C.admissible
      (fun k => ∑ i ∈ C.layer k, C.coeff q i * f i) inf
      (fun t ht => C.positive t ((exceptional_iff ..).mp ht).1) (by
        intro t ht
        have h := hf t ht
        rw [C.grouped] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_pos (Real.sqrt_pos_of_pos (C.den_pos t)) 3).ne')
  intro k hk
  constructor
  · simpa using recover (fun _ => 1) (by simpa using fun t ht => (rel t ht).1) k hk
  · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [sum_inner]
    simp only [real_inner_smul_left]
    apply recover _ _ k hk
    intro t ht
    simp only [← real_inner_smul_left, ← sum_inner, (rel t ht).2, inner_zero_left]

variable {C}

omit [InnerProductSpace ℝ V] in
private theorem layer_nonempty {k} (hk : k ∈ C.levels) : (C.layer k).Nonempty := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩

omit [InnerProductSpace ℝ V] [Fintype ι] in
private theorem coeff_ne (hq : ∀ i, q i ≠ 0) (i) : C.coeff q i ≠ 0 :=
  div_ne_zero (hq i) (pow_ne_zero _ (C.scale_pos i).ne')

namespace Balanced

theorem three_le (hb : C.Balanced q) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) {k} (hk : k ∈ C.levels) : 3 ≤ (C.layer k).card := by
  classical
  obtain ⟨mass, vec⟩ := hb k hk
  have h := Finset.card_pos.mpr (layer_nonempty hk)
  by_contra! small
  rcases (show (C.layer k).card = 1 ∨ (C.layer k).card = 2 by omega) with one | two
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp one
    rw [hi, Finset.sum_singleton] at mass
    exact coeff_ne hq i mass
  · obtain ⟨i, j, ne, hij⟩ := Finset.card_eq_two.mp two
    rw [hij, Finset.sum_pair ne] at mass vec
    rw [eq_neg_of_add_eq_zero_left mass, neg_smul, neg_add_eq_zero] at vec
    exact hp.ne ne (smul_right_injective V (coeff_ne (C := C) hq j) vec)

theorem exceptional (hb : C.Balanced q) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (t : ℝ) : Exceptional p q (C.path t) := by
  have away (i) : C.path t ≠ p i := by
    intro hi
    have h := C.metric t i
    rw [hi, dist_self, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
    have hz := (mul_eq_zero.mp h.symm).resolve_left (pow_pos (C.scale_pos i) _).ne'
    have same (j) (hj : j ∈ C.layer (C.key i)) : j = i := by
      have d := C.metric t j
      rw [(Finset.mem_filter.mp hj).2, hz, mul_zero] at d
      have eq := (mul_eq_zero.mp d).resolve_right (C.den_pos t).ne'
      exact hp ((dist_eq_zero.mp (sq_eq_zero_iff.mp eq)).symm.trans hi)
    have small := Finset.card_le_one.mpr fun j hj l hl => (same j hj).trans (same l hl).symm
    have count := hb.three_le hp hq (C.key_mem i)
    omega
  refine (exceptional_iff ..).mpr ⟨away, ?_, ?_⟩
  · have h := C.grouped q (fun _ => 1) t
    simp only [mul_one] at h
    rw [h, Finset.sum_eq_zero fun k hk => by rw [(hb k hk).1, zero_div], mul_zero]
  · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [sum_inner]
    simp only [real_inner_smul_left]
    rw [C.grouped, Finset.sum_eq_zero, mul_zero]
    intro k hk
    simp only [← real_inner_smul_left, ← sum_inner, (hb k hk).2, inner_zero_left, zero_div]

theorem four_le (hb : C.Balanced q) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) {k} (hk : k ∈ C.levels) (zero : C.moment q k = 0) :
    4 ≤ (C.layer k).card := by
  refine AffineLayer.four_le (layer_nonempty hk) hp (coeff_ne hq) (hb k hk).1 ?_
  intro x
  let o := C.path 0
  have center : ∑ i ∈ C.layer k, C.coeff q i * dist (p i) o ^ 2 = 0 := by
    apply (mul_left_inj' (C.den_pos 0).ne').mp
    rw [zero_mul]
    refine Eq.trans ?_ (show C.moment q k * k.2 = 0 by rw [zero, zero_mul])
    rw [moment,
      Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, dist_comm, C.metric 0 i, (Finset.mem_filter.mp hi).2, mul_assoc]
    simp [mul_assoc]
  have term (i : ι) : C.coeff q i * dist (p i) x ^ 2 =
      C.coeff q i * dist (p i) o ^ 2 + C.coeff q i * (‖x‖ ^ 2 - ‖o‖ ^ 2) -
        2 * inner ℝ (C.coeff q i • p i) (x - o) := by
    simp only [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, inner_sub_right]
    ring
  simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, center, ← Finset.sum_mul,
    ← Finset.mul_sum, ← sum_inner, (hb k hk).1, (hb k hk).2, inner_zero_left, zero_mul,
    mul_zero, add_zero, sub_zero]

end Balanced
end ProfileChart
end
end Max.Hypotheses.Electrostatics
