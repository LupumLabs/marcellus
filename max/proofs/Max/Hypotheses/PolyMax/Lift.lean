import Max.Hypotheses.PolyMax.Lift.Coordinates
import Max.Hypotheses.PolyMax.Regions

/-! # An unconditional count of isolated Coulomb equilibria

Sites sharing a label need only have equal distances at the selected zeros.
Keep every site's radial equation, using one inverse distance per used label.
The resulting sum of squares has degree at most eight.
Positivity selects the physical branch locally at each lifted equilibrium.
No sign, rank, or regularity hypothesis is needed.
-/

namespace Max.Hypotheses.PolyMax

open Max.Hypotheses.Electrostatics
open MvPolynomial Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*}

namespace Lift

private abbrev Poly (ι : Type*) := MvPolynomial (Coord ι) ℝ

variable {δ : Type*}

private def delta (p : ι → Space) (i : ι) (j : Fin 3) : Poly δ :=
  X (.inl j) - C (p i j)

private def radial (l : ι → δ) (p : ι → Space) (i : ι) : Poly δ :=
  X (.inr (l i)) ^ 2 * (∑ j, delta p i j ^ 2) - 1

variable [Fintype ι]

private def force (l : ι → δ) (p : ι → Space) (q : ι → ℝ) (j : Fin 3) : Poly δ :=
  ∑ i, C (q i) * X (.inr (l i)) ^ 3 * delta p i j

private def energy (l : ι → δ) (p : ι → Space) (q : ι → ℝ) : Poly δ :=
  (∑ i, radial l p i ^ 2) + ∑ j, force l p q j ^ 2

variable {l : ι → δ} {p : ι → Space} {q : ι → ℝ} {x : Space}

private theorem degree (l : ι → δ) (p : ι → Space) (q : ι → ℝ) :
    (energy l p q).totalDegree ≤ 8 := by
  have hd (i : ι) (j : Fin 3) : (delta (δ := δ) p i j).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  refine (totalDegree_add ..).trans (max_le (totalDegree_finsetSum_le fun i _ => ?_)
    (totalDegree_finsetSum_le fun j _ => ?_))
  · refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2
      (show (radial l p i).totalDegree ≤ 4 from ?_))
    refine (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans ?_) (by simp))
    refine Nat.add_le_add (show _ ≤ 2 from (totalDegree_pow ..).trans (by simp))
      (show _ ≤ 2 from totalDegree_finsetSum_le fun j _ => ?_)
    exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hd i j))
  · refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2
      (show (force l p q j).totalDegree ≤ 4 from ?_))
    refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans
      (Nat.add_le_add (show _ ≤ 3 from ?_) (hd i j))
    exact (totalDegree_mul ..).trans (by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow ..).trans (by simp))

private theorem nonneg (l : ι → δ) (p : ι → Space) (q : ι → ℝ) (y : Coord δ → ℝ) :
    0 ≤ eval y (energy l p q) := by
  simp only [energy, map_add, map_sum, map_pow]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem zero_iff (y : Coord δ → ℝ) :
    eval y (energy l p q) = 0 ↔
      (∀ i, eval y (radial l p i) = 0) ∧ ∀ j, eval y (force l p q j) = 0 := by
  simp only [energy, map_add, map_sum, map_pow]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

omit [Fintype ι] in
private theorem radial_eval (y : Coord δ → ℝ) (i : ι) :
    eval y (radial l p i) = (y (.inr (l i)) * dist (point y) (p i)) ^ 2 - 1 := by
  rw [mul_pow, EuclideanSpace.dist_sq_eq]
  simp only [radial, delta, map_sub, map_mul, map_pow, map_sum, eval_X, eval_C, map_one,
    Real.dist_eq, sq_abs]
  rfl

private theorem force_eval {y : Coord δ → ℝ}
    (inverse : ∀ i, y (.inr (l i)) = (dist (point y) (p i))⁻¹) (j : Fin 3) :
    eval y (force l p q j) = field p q (point y) j := by
  simp only [force, map_sum, map_mul, map_pow, eval_C, eval_X, delta, map_sub, field,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    weight, div_eq_mul_inv, ← inv_pow, inverse]
  rfl

variable {rep : δ → ι}

private theorem root (h : Equilibrium p q x)
    (equal : ∀ i, dist x (p (rep (l i))) = dist x (p i)) :
    eval (encode (p ∘ rep) x) (energy l p q) = 0 := by
  have inverse (i : ι) :
      encode (p ∘ rep) x (.inr (l i)) = (dist (point (encode (p ∘ rep) x)) (p i))⁻¹ :=
    congrArg Inv.inv (equal i)
  refine (zero_iff _).mpr ⟨fun i => ?_, fun j => ?_⟩
  · rw [radial_eval, inverse, point_encode,
      inv_mul_cancel₀ (dist_ne_zero.mpr (h.1 i)), one_pow, sub_self]
  · rw [force_eval inverse, point_encode, h.2]
    rfl

private theorem decode (right : Function.RightInverse rep l) {y : Coord δ → ℝ}
    (pos : ∀ a, 0 < y (.inr a)) (h : eval y (energy l p q) = 0) :
    Equilibrium p q (point y) ∧ y = encode (p ∘ rep) (point y) := by
  obtain ⟨hr, hf⟩ := (zero_iff _).mp h
  have mul (i : ι) : y (.inr (l i)) * dist (point y) (p i) = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (pos (l i)).le dist_nonneg) zero_le_one).mp
    rw [one_pow, ← sub_eq_zero, ← radial_eval]
    exact hr i
  have inverse (i : ι) := eq_inv_of_mul_eq_one_left (mul i)
  refine ⟨⟨fun i hi => ?_, PiLp.ext fun j => ?_⟩, ?_⟩
  · have m := mul i
    rw [hi, dist_self, mul_zero] at m
    exact zero_ne_one m
  · rw [← force_eval inverse]
    exact hf j
  · funext k
    cases k with
    | inl j => rfl
    | inr a =>
      have eq := inverse (rep a)
      rw [right a] at eq
      exact eq

private theorem isolated [Fintype δ] (right : Function.RightInverse rep l)
    (h : Equilibrium p q x) (iso : ∀ᶠ z in 𝓝 x, Equilibrium p q z → z = x) :
    ∀ᶠ y in 𝓝 (encode (p ∘ rep) x), eval y (energy l p q) = 0 →
      y = encode (p ∘ rep) x := by
  have hp : ∀ᶠ y in 𝓝 (encode (p ∘ rep) x), ∀ a, 0 < y (.inr a) :=
    eventually_all.mpr fun a => continuousAt_const.eventually_lt
      (continuous_apply (Sum.inr a : Coord δ)).continuousAt
      (inv_pos.mpr (dist_pos.mpr (h.1 (rep a))))
  have ht : Tendsto point (𝓝 (encode (p ∘ rep) x)) (𝓝 x) := point_continuous.continuousAt
  filter_upwards [hp, ht.eventually iso] with y pos near hy
  obtain ⟨he, eq⟩ := decode right pos hy
  exact eq.trans (congrArg (encode (p ∘ rep)) (near he))

end Lift

variable [Fintype ι] {p : ι → Space} {q : ι → ℝ}

/-- A common labeling of equal distances controls the number of variables.
Restricting to the range keeps unused labels from adding free coordinates. -/
theorem labeled_equilibrium_bound {δ : Type*} [Fintype δ] [Fintype κ] {x : κ → Space}
    (l : ι → δ) (equal : ∀ i j, l i = l j → ∀ k, dist (x k) (p i) = dist (x k) (p j))
    (inj : Function.Injective x) (root : ∀ k, Equilibrium p q (x k))
    (iso : ∀ k, ∀ᶠ z in 𝓝 (x k), Equilibrium p q z → z = x k) :
    Fintype.card κ ≤ 8 ^ (3 + Fintype.card δ) := by
  classical
  let label := Set.rangeFactorization l
  obtain ⟨rep, right⟩ : Function.HasRightInverse label :=
    Set.rangeFactorization_surjective.hasRightInverse
  have eq (k : κ) (i : ι) : dist (x k) (p (rep (label i))) = dist (x k) (p i) :=
    equal _ _ (congrArg Subtype.val (right (label i))) k
  have enc : Function.Injective (fun k => Lift.encode (p ∘ rep) (x k)) := by
    intro j k e
    exact inj (congrArg Lift.point e)
  have bound := isolated_zero_bound (by decide : 0 < 8) (Lift.degree label p q)
    (Lift.nonneg label p q) enc (fun k => Lift.root (root k) (eq k))
    (fun k => Lift.isolated right (root k) (iso k))
  simp only [Lift.Coord, Fintype.card_sum, Fintype.card_fin] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Fintype.card_subtype_le _) _))

/-- An absolute bound for every finite family of distinct isolated equilibria.
The charges may have either sign, and the sites need not be distinct. -/
theorem isolated_equilibrium_bound [Fintype κ] {x : κ → Space}
    (inj : Function.Injective x) (root : ∀ k, Equilibrium p q (x k))
    (iso : ∀ k, ∀ᶠ z in 𝓝 (x k), Equilibrium p q z → z = x k) :
    Fintype.card κ ≤ 8 ^ (3 + Fintype.card ι) := by
  exact labeled_equilibrium_bound id (fun i j eq _ => by rw [show i = j from eq]) inj root iso

/-- The full isolated locus is finite, even if the same field vanishes
along positive-dimensional sets elsewhere. -/
theorem isolated_equilibria_finite (p : ι → Space) (q : ι → ℝ) :
    let S := isolatedLocus p q
    S.Finite ∧ S.ncard ≤ 8 ^ (3 + Fintype.card ι) := by
  intro S
  have bound (T : Set Space) (sub : T ⊆ S) (fin : T.Finite) :
      T.ncard ≤ 8 ^ (3 + Fintype.card ι) := by
    letI := fin.fintype
    rw [← Set.fintypeCard_eq_ncard]
    exact isolated_equilibrium_bound (x := fun t : T => t.val) (p := p) (q := q)
      Subtype.val_injective (fun t => (sub t.property).1) (fun t => (sub t.property).2)
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨T, sub, finite, card⟩ := Set.Infinite.exists_subset_ncard_eq inf
      (8 ^ (3 + Fintype.card ι) + 1)
    have le := bound T sub finite
    rw [card] at le
    exact Nat.not_succ_le_self _ le
  exact ⟨fin, bound S Set.Subset.rfl fin⟩

end
end Max.Hypotheses.PolyMax
