import Max.Hypotheses.Electrostatics.SixChord

/-! # Scalar reduction for a paired support

The common projective point gives one Apollonius equation. On this
surface each pair contributes a multiple of the same vector. Taking the
positive site from each pair leaves a single sum with three terms.
-/

namespace Max.Hypotheses.Electrostatics.SixPairing

open SevenSystem

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {σ : ι → ι} {c x : V}

private theorem sum_pairs {M : Type*} [AddCommMonoid M]
    (inv : Function.Involutive σ) (hs : ∀ i, q i * q (σ i) < 0) (f : ι → M) :
    ∑ k, f k = ∑ k with 0 < q k, (f k + f (σ k)) := by
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < q i) f]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Fintype.sum_equiv (inv.toPerm σ)
  intro i
  change (if ¬0 < q i then f i else 0) = (if 0 < q (σ i) then f (σ (σ i)) else 0)
  rw [inv i]
  rcases mul_neg_iff.mp (hs i) with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · simp [hi, hj.not_gt]
  simp [hi.not_gt, hj]

theorem three_positive (size : Fintype.card ι = 6)
    (inv : Function.Involutive σ) (hs : ∀ i, q i * q (σ i) < 0) :
    (Finset.univ.filter fun k => 0 < q k).card = 3 := by
  have h := sum_pairs inv hs (fun _ => (1 : ℕ))
  simp [size] at h
  omega

omit [Fintype ι] in
private theorem distance_all (hc : Center p c) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (ne : ∀ i, σ i ≠ i) (hs : ∀ i, q i * q (σ i) < 0)
    {k : ι} {a : ι → ℝ} (dir : ∀ i, chord p q σ i = a i • chord p q σ k)
    (base : q (σ k) * dist x (p k) = -q k * dist x (p (σ k))) (i : ι) :
    x ≠ p i ∧ q (σ i) * dist x (p i) = -q i * dist x (p (σ i)) := by
  let A := ‖x - c‖ ^ 2 + 2 * inner ℝ (x - c) c + dist c (p k) ^ 2
  let F (z : ℝ × V) := z.1 * A - 2 * inner ℝ (x - c) z.2
  have gap (j) : dist x (p j) ^ 2 = A - 2 * inner ℝ (x - c) (p j) := by
    rw [dist_eq_norm, ← sub_add_sub_cancel x c (p j), norm_add_sq_real,
      ← dist_eq_norm c (p j), hc j k, inner_sub_right]
    unfold A
    ring
  have eval (j) : F (chord p q σ j) =
      (q (σ j) * dist x (p j)) ^ 2 - (-q j * dist x (p (σ j))) ^ 2 := by
    simp only [F, chord, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, inner_sub_right, real_inner_smul_right, mul_pow, gap]
    ring
  have z : F (chord p q σ k) = 0 := by rw [eval, base, sub_self]
  have zi : F (chord p q σ i) = 0 := by
    rw [dir i]
    simp only [F, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right] at z ⊢
    linear_combination a i * z
  rw [eval, sub_eq_zero] at zi
  have away (j l : ι) (jl : j ≠ l) (u v : ℝ) (nv : v ≠ 0)
      (h : (u * dist x (p j)) ^ 2 = (v * dist x (p l)) ^ 2) : x ≠ p j := by
    rintro rfl
    simpa [nv, dist_ne_zero.mpr (hp.ne jl)] using h.symm
  have ni := away i (σ i) (ne i).symm _ _ (neg_ne_zero.mpr (hq i)) zi
  have nj := away (σ i) i (ne i) _ _ (hq _) zi.symm
  refine ⟨ni, (sq_eq_sq_iff_eq_or_eq_neg.mp zi).resolve_right ?_⟩
  rw [neg_mul, neg_neg]
  have di := dist_pos.mpr ni
  have dj := dist_pos.mpr nj
  rcases mul_neg_iff.mp (hs i) with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact ne_of_lt ((mul_neg_of_neg_of_pos hj di).trans (mul_pos hi dj))
  exact ne_of_gt ((mul_neg_of_neg_of_pos hi dj).trans (mul_pos hj di))

/-- A direct field computation. Only the geometry, signs and one scalar
sum are needed in this direction. -/
theorem scalar_test (hc : Center p c) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (inv : Function.Involutive σ) (ne : ∀ i, σ i ≠ i)
    (hs : ∀ i, q i * q (σ i) < 0) {k : ι} {a : ι → ℝ}
    (dir : ∀ i, chord p q σ i = a i • chord p q σ k)
    (base : q (σ k) * dist x (p k) = -q k * dist x (p (σ k))) :
    Exceptional p q x ↔
      (∑ i with 0 < q i, weight p q x i / q (σ i) ^ 2 * a i) = 0 := by
  have d := distance_all hc hp hq ne hs dir base
  have nd (i) := dist_ne_zero.mpr (d i).1
  have law (i) : q i ^ 2 * weight p q x i + q (σ i) ^ 2 * weight p q x (σ i) = 0 := by
    simp only [weight]
    field_simp [nd]
    linear_combination congrArg (fun z : ℝ => z ^ 3) (d i).2
  have pair (i) : weight p q x i • ((1 : ℝ), p i) +
      weight p q x (σ i) • ((1 : ℝ), p (σ i)) =
      (weight p q x i / q (σ i) ^ 2 * a i) • chord p q σ k := by
    rw [pair_sum p _ (hq _) (law i), dir i, smul_smul]
  rw [exceptional_iff, and_iff_right (fun i => (d i).1), ← mem_moments, LinearMap.mem_ker,
    moments_sum, sum_pairs inv hs]
  simp only [pair, ← Finset.sum_smul, smul_eq_zero, or_iff_left (chord_ne ne hp hq k)]

/-- An exact description of every exceptional point, including those
outside the infinite set used to obtain the pairs. -/
theorem reduction (H : SixPairing p q σ) (size : Fintype.card ι = 6)
    (hc : Center p c) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (hs : ∀ i, q i * q (σ i) < 0) (k : ι) :
    ∃ a : ι → ℝ, (∀ i, chord p q σ i = a i • chord p q σ k) ∧
      ∀ x, Exceptional p q x ↔
        q (σ k) * dist x (p k) = -q k * dist x (p (σ k)) ∧
        (∑ i with 0 < q i, weight p q x i / q (σ i) ^ 2 * a i) = 0 := by
  choose a dir using fun i => H.chord_proportional size hq i k
  refine ⟨a, dir, fun x => ?_⟩
  constructor
  · intro hx
    have zero : Kelvin.potential p q x = 0 := by
      rw [← Kelvin.second_moment hx c]
      simp only [dist_comm _ c, hc _ k, ← Finset.mul_sum, hx.2, mul_zero]
    have base := H.distance hx zero k
    exact ⟨base, (scalar_test hc hp hq H.involutive H.ne hs dir base).mp hx⟩
  rintro ⟨base, sum⟩
  exact (scalar_test hc hp hq H.involutive H.ne hs dir base).mpr sum

end
end Max.Hypotheses.Electrostatics.SixPairing
