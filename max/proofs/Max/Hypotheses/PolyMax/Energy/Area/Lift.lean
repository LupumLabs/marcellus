import Max.Hypotheses.PolyMax.Energy.Area.Charts
import Max.Hypotheses.PolyMax.Lift.Coordinates
import Max.Hypotheses.PolyMax.Regions

/-! # Uniform finiteness of regular logarithmic-gradient fibers

Use one positive inverse distance per site. The field has lifted degree
four, its spatial derivative has degree seven, and the tilted equations
have degree eleven. This exponential estimate is used for absolute
integrability only.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology MvPolynomial Lift

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x a : Space}

namespace Area.Lifted

private abbrev Poly (n : ℕ) := MvPolynomial (Coord (Fin n)) ℝ

private def offset (p : Fin n → Space) (i : Fin n) (j : Fin 3) : Poly n :=
  X (.inl j) - C (p i j)

private def radial (p : Fin n → Space) (i : Fin n) : Poly n :=
  X (.inr i) ^ 2 * (∑ j, offset p i j ^ 2) - 1

private def force (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin 3) : Poly n :=
  ∑ i, C (q i) * X (.inr i) ^ 3 * offset p i j

private def eqn (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) (j : Fin 3) : Poly n :=
  (∑ i, (C (q i) * X (.inr i) ^ 3 * force p q j -
    C (3 * q i) * X (.inr i) ^ 5 * (∑ k, offset p i k * force p q k) * offset p i j)) +
    (∑ k, force p q k ^ 2) * C (a j)

private def energy (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) : Poly n :=
  (∑ i, radial p i ^ 2) + ∑ j, eqn p q a j ^ 2

private theorem degree (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) :
    (energy p q a).totalDegree ≤ 22 := by
  have off (i : Fin n) (j : Fin 3) : (offset p i j).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  have coef (c : ℝ) (i : Fin n) (d : ℕ) :
      (C c * X (.inr i) ^ d : Poly n).totalDegree ≤ d :=
    (totalDegree_mul ..).trans (by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow ..).trans (by simp))
  have hf (j : Fin 3) : (force p q j).totalDegree ≤ 4 :=
    totalDegree_finsetSum_le fun i _ =>
      (totalDegree_mul ..).trans (Nat.add_le_add (coef _ _ 3) (off i j))
  have he (j : Fin 3) : (eqn p q a j).totalDegree ≤ 11 := by
    refine (totalDegree_add ..).trans (max_le (totalDegree_finsetSum_le fun i _ => ?_) ?_)
    · refine (totalDegree_sub ..).trans (max_le ?_ ?_)
      · exact ((totalDegree_mul ..).trans
          (Nat.add_le_add (coef _ _ 3) (hf j))).trans (by decide)
      · have dot : (∑ k, offset p i k * force p q k).totalDegree ≤ 5 :=
          totalDegree_finsetSum_le fun k _ =>
            (totalDegree_mul ..).trans (Nat.add_le_add (off i k) (hf k))
        exact (totalDegree_mul ..).trans (Nat.add_le_add
          ((totalDegree_mul ..).trans (Nat.add_le_add (coef _ _ 5) dot)) (off i j))
    · refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C, add_zero]
      exact totalDegree_finsetSum_le fun k _ =>
        ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (hf k))).trans (by decide)
  refine (totalDegree_add ..).trans (max_le (totalDegree_finsetSum_le fun i _ => ?_)
    (totalDegree_finsetSum_le fun j _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (he j))))
  have hr : (radial p i).totalDegree ≤ 4 := by
    refine (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans ?_) (by simp))
    refine Nat.add_le_add (show _ ≤ 2 from (totalDegree_pow ..).trans (by simp))
      (show _ ≤ 2 from totalDegree_finsetSum_le fun j _ => ?_)
    exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (off i j))
  exact ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 hr)).trans (by decide)

variable {y : Coord (Fin n) → ℝ}

private theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (a : Space)
    (y : Coord (Fin n) → ℝ) : 0 ≤ eval y (energy p q a) := by
  simp only [energy, map_add, map_sum, map_pow]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem zero_iff :
    eval y (energy p q a) = 0 ↔
      (∀ i, eval y (radial p i) = 0) ∧ ∀ j, eval y (eqn p q a j) = 0 := by
  simp only [energy, map_add, map_sum, map_pow]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

private theorem radial_eval (i : Fin n) :
    eval y (radial p i) = (y (.inr i) * dist (point y) (p i)) ^ 2 - 1 := by
  rw [mul_pow, EuclideanSpace.dist_sq_eq]
  simp only [radial, offset, map_sub, map_mul, map_pow, map_sum, eval_X, eval_C, map_one,
    Real.dist_eq, sq_abs]
  rfl

private theorem eqn_eval (inverse : ∀ i, y (.inr i) = (dist (point y) (p i))⁻¹)
    (q : Fin n → ℝ) (a : Space) (j : Fin 3) :
    eval y (eqn p q a j) = tilted p q a (point y) j := by
  have hf (k : Fin 3) : eval y (force p q k) = field p q (point y) k := by
    simp only [force, map_sum, map_mul, map_pow, eval_C, eval_X, offset, map_sub, field,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      weight, div_eq_mul_inv, ← inv_pow, inverse]
    rfl
  have hd (i : Fin n) :
      eval y (∑ k, offset p i k * force p q k) =
        inner ℝ (point y - p i) (field p q (point y)) := by
    simp only [map_sum, map_mul, hf]
    simp [offset, PiLp.inner_apply, mul_comm, point]
  simp only [eqn, map_add, map_sum, map_sub, map_mul, map_pow, eval_C, eval_X, hf, inverse,
    tilted, jacobian_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.real_norm_sq_eq, div_eq_mul_inv, ← inv_pow]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [map_sum, map_mul, hf] at hd
  rw [hd]
  simp [offset, point]

private theorem root (hx : x ∈ fiber p q a) : eval (encode p x) (energy p q a) = 0 := by
  have inv (i : Fin n) : encode p x (.inr i) = (dist (point (encode p x)) (p i))⁻¹ := rfl
  refine zero_iff.mpr ⟨fun i => ?_, fun j => ?_⟩
  · rw [radial_eval, inv, point_encode, inv_mul_cancel₀ (dist_ne_zero.mpr (hx.1 i)),
      one_pow, sub_self]
  · rw [eqn_eval inv, point_encode, (tilted_zero_iff hx.2.1).mpr hx.2.2]
    rfl

private theorem isolated (hx : x ∈ fiber p q a)
    (iso : ∀ᶠ z in 𝓝 x, level p q z = a → z = x) :
    ∀ᶠ y in 𝓝 (encode p x), eval y (energy p q a) = 0 → y = encode p x := by
  have pos : ∀ᶠ y in 𝓝 (encode p x), ∀ i, 0 < y (.inr i) :=
    eventually_all.mpr fun i => continuousAt_const.eventually_lt
      (continuous_apply (Sum.inr i : Coord (Fin n))).continuousAt
      (inv_pos.mpr (dist_pos.mpr (hx.1 i)))
  have ht : Tendsto point (𝓝 (encode p x)) (𝓝 x) := point_continuous.continuousAt
  have nz := (analyticAt_field hx.1 q).continuousAt.eventually_ne hx.2.1
  filter_upwards [pos, ht.eventually iso, ht.eventually nz] with y hy near nonzero zero
  obtain ⟨hr, he⟩ := zero_iff.mp zero
  have inv (i : Fin n) : y (.inr i) = (dist (point y) (p i))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply (sq_eq_sq₀ (mul_nonneg (hy i).le dist_nonneg) zero_le_one).mp
    rw [one_pow, ← sub_eq_zero, ← radial_eval]
    exact hr i
  have eq : point y = x := by
    apply near
    apply (tilted_zero_iff nonzero).mp
    exact PiLp.ext fun j => by rw [← eqn_eval inv]; exact he j
  rw [← eq]
  funext k
  cases k with
  | inl j => rfl
  | inr i => exact inv i

theorem count {κ : Type*} [Fintype κ] {z : κ → Space} (inj : Function.Injective z)
    (mem : ∀ i, z i ∈ fiber p q a)
    (iso : ∀ i, ∀ᶠ y in 𝓝 (z i), level p q y = a → y = z i) :
    Fintype.card κ ≤ 22 ^ (3+n) := by
  have enc : Function.Injective (fun i => encode p (z i)) :=
    fun _ _ e => inj (congrArg point e)
  have bound := isolated_zero_bound (by decide : 0 < 22) (degree p q a)
    (nonneg p q a) enc (fun i => root (mem i)) (fun i => isolated (mem i) (iso i))
  simpa only [Coord, Fintype.card_sum, Fintype.card_fin] using bound

end Area.Lifted

/-- A uniform bound for every regular level, including the zero level.
The sites need not be distinct and some charges may vanish. -/
theorem regular_fiber_bound (ha : RegularLevel p q a) :
    (fiber p q a).Finite ∧ (fiber p q a).ncard ≤ 22 ^ (3+n) := by
  have iso (x : Space) (hx : x ∈ fiber p q a) :
      ∀ᶠ y in 𝓝 x, level p q y = a → y = x := by
    let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ (level p q) x)
      (LinearMap.ker_eq_bot.mpr (ha _ hx).1) (LinearMap.range_eq_top.mpr (ha _ hx).2)
    have hd : HasStrictFDerivAt (level p q) (L : Space →L[ℝ] Space) x :=
      (smooth_level ⟨hx.1, hx.2.1⟩).hasStrictFDerivAt one_ne_zero
    filter_upwards [hd.eventually_left_inverse] with y hy eq
    exact hy.symm.trans (by rw [eq, ← hx.2.2, hd.localInverse_apply_image])
  have count (T : Set Space) (sub : T ⊆ fiber p q a) (fin : T.Finite) :
      T.ncard ≤ 22 ^ (3+n) := by
    letI := fin.fintype
    rw [← Set.fintypeCard_eq_ncard]
    exact Area.Lifted.count (z := fun t : T => t.val) Subtype.val_injective
      (fun t => sub t.property) (fun t => iso _ (sub t.property))
  have fin : (fiber p q a).Finite := by
    by_contra inf
    obtain ⟨T, sub, ht, card⟩ := Set.Infinite.exists_subset_ncard_eq inf (22 ^ (3+n) + 1)
    exact Nat.not_succ_le_self _ (card ▸ count T sub ht)
  exact ⟨fin, count _ Set.Subset.rfl fin⟩

end
end Max.Hypotheses.PolyMax.Energy
