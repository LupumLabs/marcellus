import Max.Hypotheses.Electrostatics.SphericalLift

/-! # Two exceptional samples with two distance scales

On a common sphere, folding turns squared distances into affine gaps
up to a common factor. Along the folded segment each ratio class gets
one multiplier. Two endpoint weight vectors span all such rescalings.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x y c : V}

private theorem relation_two_scales {u v w : ι → ℝ}
    (hu : Relation p u) (hv : Relation p v) {a b s t : ℝ} (ne : a ≠ b)
    (cover : ∀ i, (v i = a * u i ∧ w i = s * u i) ∨ (v i = b * u i ∧ w i = t * u i)) :
    Relation p w := by
  let B := (s - t) / (a - b)
  let A := s - B * a
  have h : B * (a - b) = s - t := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have eq (i) : w i = A * u i + B * v i := by
    unfold A
    rcases cover i with ⟨e, f⟩ | ⟨e, f⟩
    · rw [f, e]
      ring
    rw [f, e]
    linear_combination u i * h
  simp only [Relation, eq, add_smul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_smul,
    ← Finset.smul_sum, hu.1, hu.2, hv.1, hv.2, mul_zero, smul_zero, add_zero, and_self]

namespace SphericalLift

/-- The whole folded segment is admissible, including both endpoints. -/
theorem lineMap_of_two_gaps {R : ℝ} {u v : V} (hu : u ∈ solutions R p q)
    (hv : v ∈ solutions R p q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b)
    (cover : ∀ i, gap R v (p i) = a * gap R u (p i) ∨ gap R v (p i) = b * gap R u (p i))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AffineMap.lineMap u v t ∈ solutions R p q := by
  let z := AffineMap.lineMap u v t
  have tz := ht.1
  have to₁ := sub_nonneg.mpr ht.2
  have affine (i) : gap R z (p i) = (1 - t) * gap R u (p i) + t * gap R v (p i) := by
    simp only [z, AffineMap.lineMap_apply_module, gap, inner_add_left, real_inner_smul_left]
    ring
  have pos (i) : 0 < gap R z (p i) := by
    rw [affine]
    rcases tz.eq_or_lt with e | e
    · rw [← e, sub_zero, one_mul, zero_mul, add_zero]
      exact hu.2.1 i
    exact add_pos_of_nonneg_of_pos (mul_nonneg to₁ (hu.2.1 i).le) (mul_pos e (hv.2.1 i))
  refine ⟨?_, pos, ?_⟩
  · have U : u ∈ Metric.closedBall (0 : V) R := by simpa using hu.1
    have W : v ∈ Metric.closedBall (0 : V) R := by simpa using hv.1
    simpa [AffineMap.lineMap_apply_module] using
      convex_closedBall 0 R U W to₁ tz (sub_add_cancel 1 t)
  let m (r : ℝ) := (√r ^ 3)⁻¹
  have diff : m a ≠ m b := by
    simp only [m, ne_eq, inv_inj, Odd.pow_inj (by decide : Odd 3), Real.sqrt_inj ha.le hb.le]
    exact ne
  refine relation_two_scales hu.2.2 hv.2.2 (s := m (1 - t + t * a)) (t := m (1 - t + t * b))
    diff (fun i => ?_)
  have scale (r : ℝ) (hr : 0 < r) (h : gap R v (p i) = r * gap R u (p i)) :
      q i / √(gap R v (p i)) ^ 3 = m r * (q i / √(gap R u (p i)) ^ 3) ∧
      q i / √(gap R z (p i)) ^ 3 = m (1 - t + t * r) * (q i / √(gap R u (p i)) ^ 3) := by
    have hz : gap R z (p i) = (1 - t + t * r) * gap R u (p i) := by
      rw [affine, h]; ring
    rw [h, hz, Real.sqrt_mul hr.le, Real.sqrt_mul (add_nonneg to₁ (mul_nonneg tz hr.le))]
    simp only [m, mul_pow, div_eq_mul_inv, mul_inv_rev]
    constructor <;> ring
  exact (cover i).imp (scale _ ha) (scale _ hb)

end SphericalLift

private theorem exceptional_translate (p : ι → V) (q : ι → ℝ) (x c : V) :
    Exceptional (fun i => p i - c) q (x - c) ↔ Exceptional p q x := by
  rw [exceptional_iff, exceptional_iff]
  simp only [ne_eq, sub_left_inj, Relation, weight, dist_sub_right, smul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_smul]
  exact and_congr_right fun _ => and_congr_right fun h => by simp [h]

open SphericalLift

/-- Two attained distance ratios covering the whole support force an
infinite exceptional set. Neither injectivity nor full span is needed. -/
theorem infinite_of_two_scales (hc : Center p c) (hx : Exceptional p q x)
    (hy : Exceptional p q y) {a b : ℝ} (ne : a ≠ b)
    (ha : ∃ i, dist y (p i) / dist x (p i) = a)
    (hb : ∃ i, dist y (p i) / dist x (p i) = b)
    (cover : ∀ i, dist y (p i) / dist x (p i) = a ∨ dist y (p i) / dist x (p i) = b) :
    Set.Infinite {z | Exceptional p q z} := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have unequal : p i ≠ p j := by
    intro eq
    rw [eq, hj] at hi
    exact ne hi.symm
  let R := dist c (p i)
  have hr : 0 < R := by
    apply dist_pos.mpr
    intro e
    have ej : c = p j := dist_eq_zero.mp ((hc j i).trans (dist_eq_zero.mpr e))
    exact unequal (e.symm.trans ej)
  let P (k) := p k - c
  have radius (k) : ‖P k‖ = R := by
    rw [show P k = p k - c from rfl, ← dist_eq_norm, dist_comm]
    exact hc k i
  let u := fold R (x - c)
  let v := fold R (y - c)
  have hu : u ∈ solutions R P q := (exceptional hr radius).mp
    ((exceptional_translate p q x c).mpr hx)
  have hv : v ∈ solutions R P q := (exceptional hr radius).mp
    ((exceptional_translate p q y c).mpr hy)
  let K (z : V) := (R ^ 2 + ‖z - c‖ ^ 2) / R ^ 2
  have pos (z) : 0 < K z := by unfold K; positivity
  have physical (z : V) (k) : dist z (p k) ^ 2 =
      K z * gap R (fold R (z - c)) (P k) := by
    rw [← dist_sub_right z (p k) c]
    exact distance hr _ (radius k)
  let scale (r : ℝ) := K x / K y * r ^ 2
  have scale_pos {r : ℝ} (k) (h : dist y (p k) / dist x (p k) = r) : 0 < r := by
    rw [← h]
    exact div_pos (dist_pos.mpr (hy.1.1 k)) (dist_pos.mpr (hx.1.1 k))
  have pa := scale_pos i hi
  have pb := scale_pos j hj
  have pk := div_pos (pos x) (pos y)
  have na : 0 < scale a := mul_pos pk (sq_pos_of_pos pa)
  have nb : 0 < scale b := mul_pos pk (sq_pos_of_pos pb)
  have diff : scale a ≠ scale b :=
    fun h => ne ((sq_eq_sq₀ pa.le pb.le).mp (mul_left_cancel₀ pk.ne' h))
  have ratio (k) {r : ℝ} (h : dist y (p k) / dist x (p k) = r) :
      gap R v (P k) = scale r * gap R u (P k) := by
    apply mul_left_cancel₀ (pos y).ne'
    rw [← physical y k, (div_eq_iff (dist_ne_zero.mpr (hx.1.1 k))).mp h, mul_pow, physical x k]
    unfold scale u
    field_simp [(pos y).ne']
  have distinct : u ≠ v := by
    intro eq
    have one (k) {r : ℝ} (h : dist y (p k) / dist x (p k) = r) : scale r = 1 := by
      have e := ratio k h
      rw [← eq] at e
      exact mul_right_cancel₀ (hu.2.1 k).ne' (e.symm.trans (one_mul _).symm)
    exact diff ((one i hi).trans (one j hj).symm)
  apply Set.Infinite.of_image (fun z => z - c)
  have translated : (fun z => z - c) '' {z | Exceptional p q z} =
      {z | Exceptional P q z} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (exceptional_translate p q w c).mpr hw
    intro hz
    refine ⟨z + c, (exceptional_translate p q _ c).mp ?_, add_sub_cancel_right z c⟩
    rw [add_sub_cancel_right]
    exact hz
  rw [translated, infinite_iff hr radius]
  apply ((Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).image
    (AffineMap.lineMap_injective ℝ distinct).injOn).mono
  rintro _ ⟨t, ht, rfl⟩
  exact lineMap_of_two_gaps hu hv na nb diff (fun k =>
    (cover k).imp (ratio k) (ratio k)) ht

end Max.Hypotheses.Electrostatics
