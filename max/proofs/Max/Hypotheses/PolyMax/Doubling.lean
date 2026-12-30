import Max.Hypotheses.PolyMax.Doubling.Shell

/-! # A doubling bound for normalized Coulomb moments

The first 2N normalized moments of a component control its geometric tail
for N sites at distance ≥ 8t. For a null direction with unit real part,
the order-k derivative uses the factor `t^k / (2k−1)!!`. The estimate
allows arbitrary signs and repeated projected nodes. See `Angular` for
the transfer between these contractions and physical balls.
-/

namespace Max.Hypotheses.PolyMax.NullDirection

open Complex Electrostatics Doubling

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {x b : Space} {t : ℝ}

private theorem finite_control {u v : ℕ → ℂ} {m : ℕ} (h : Recurrence (1/8) m u)
    (scale : ∀ j, ‖v j‖ = 2 ^ j * ‖u j‖) (k : ℕ) :
    Summable (fun i => ‖v (k+i)‖) ∧
      ∑' i, ‖v (k+i)‖ ≤ 2 * 16 ^ m * (∑ j ∈ Finset.range m, ‖u j‖) * (1/2) ^ k := by
  simp only [scale]
  exact h.tail (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun _ hj => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj)) k

variable (z : NullDirection)

/-- The potential requires only one coefficient per site. -/
theorem potential_tail (unit : ‖z.u‖ = 1) (ht : 0 < t)
    (far : ∀ i, 8*t ≤ dist x (p i)) (q : ι → ℝ) (k : ℕ) :
    Summable (fun i => ‖z.potentialMoment p q x (2*t) (k+i)‖) ∧
      ∑' i, ‖z.potentialMoment p q x (2*t) (k+i)‖ ≤
        2 * 16 ^ Fintype.card ι *
          (∑ j ∈ Finset.range (Fintype.card ι), ‖z.potentialMoment p q x t j‖) * (1/2) ^ k := by
  refine finite_control (v := z.potentialMoment p q x (2*t))
    (z.potential_recurrence unit ht far q) (fun j => ?_) k
  simp only [potentialMoment, norm_mul, norm_div, norm_pow, norm_neg, ofReal_mul,
    ofReal_ofNat, norm_ofNat, mul_pow]
  ring

/-- Absolute convergence and explicit tail at doubled radius. This
estimate takes the finite input from the same real component and null
direction at radius `t`, allowing arbitrary cancellation between sites. -/
theorem component_tail (unit : ‖z.u‖ = 1) (ht : 0 < t)
    (far : ∀ i, 8*t ≤ dist x (p i)) (q : ι → ℝ) (b : Space) (k : ℕ) :
    Summable (fun i => ‖z.componentMoment p q x b (2*t) (k+i)‖) ∧
      ∑' i, ‖z.componentMoment p q x b (2*t) (k+i)‖ ≤
        2 * 16 ^ (2 * Fintype.card ι) *
          (∑ j ∈ Finset.range (2 * Fintype.card ι), ‖z.componentMoment p q x b t j‖) *
            (1/2) ^ k := by
  refine finite_control (v := z.componentMoment p q x b (2*t))
    (z.component_recurrence unit ht far q b) (fun j => ?_) k
  simp only [componentMoment, norm_mul, norm_div, norm_pow, norm_neg, ofReal_mul,
    ofReal_ofNat, norm_ofNat, mul_pow]
  ring

/-- Absolute coefficient mass at radius `2t` is controlled by that at
radius `t`. Both series converge for every eligible center and radius. -/
theorem component_doubling (unit : ‖z.u‖ = 1) (ht : 0 < t)
    (far : ∀ i, 8*t ≤ dist x (p i)) (q : ι → ℝ) (b : Space) :
    Summable (fun i => ‖z.componentMoment p q x b t i‖) ∧
    Summable (fun i => ‖z.componentMoment p q x b (2*t) i‖) ∧
    ∑' i, ‖z.componentMoment p q x b (2*t) i‖ ≤
      2 * 16 ^ (2 * Fintype.card ι) * ∑' j, ‖z.componentMoment p q x b t j‖ := by
  have ht' : 0 < t/2 := by positivity
  have small := (z.component_tail unit ht' (p := p) (x := x)
    (fun i => by linarith [far i]) q b 0).1
  have large := z.component_tail unit ht far q b 0
  simp only [zero_add, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    pow_zero, mul_one] at small large
  refine ⟨small, large.1, large.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (small.sum_le_tsum _ fun _ _ => norm_nonneg _) (by positivity)

/-- On a shell, the first layers at two radii control the entire absolute
tail at every intermediate radius and down to half the reference radius.
The two families may have unrelated sizes and arbitrary signs. -/
theorem shell_tail {κ : Type*} [Fintype κ] {a : κ → Space}
    (unit : ‖z.u‖ = 1) (ht : 0 < t) (far : ∀ i, 8*t ≤ dist x (p i))
    (near : ∀ i, dist x (a i) ≤ t/8) (q : ι → ℝ) (c : κ → ℝ) (b : Space)
    {s : ℝ} (lo : 1/2 ≤ s) (hi : s ≤ 2) (k : ℕ) :
    let m := max (2 * Fintype.card ι) (2 * Fintype.card κ)
    let H := layer (z.componentMoment p q x b t) (z.innerMoment a c x b t)
    let B := ∑ j ∈ Finset.range m, max ‖H 1 j‖ ‖H 2 j‖
    Summable (fun i => ‖H s (k+i)‖) ∧
      ∑' i, ‖H s (k+i)‖ ≤ 22 * 16 ^ m * B * (1/2) ^ k := by
  intro m H B
  have pos (j : ℕ) : 0 ≤ max ‖H 1 j‖ ‖H 2 j‖ := le_max_of_le_left (norm_nonneg _)
  have nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ => pos j
  have samples (j : ℕ) (hj : j < m) : ‖H 1 j‖ ≤ B ∧ ‖H 2 j‖ ≤ B :=
    max_le_iff.mp (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_range.mpr hj))
  let C := 11 * 16 ^ m * B * (1/2) ^ k
  have bound (i : ℕ) : ‖H s (k+i)‖ ≤ C * (1/2) ^ i := by
    have h := layer_decay (z.component_recurrence unit ht far q b)
      (z.inner_recurrence unit ht near c b) nonneg samples lo hi (k+i)
    rw [pow_add, ← mul_assoc] at h
    exact h
  have geom := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left C
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound geom.summable
  refine ⟨hs,(hs.tsum_le_tsum bound geom.summable).trans ?_⟩
  rw [geom.tsum_eq]
  dsimp only [C]
  exact le_of_eq (by ring)

end
end Max.Hypotheses.PolyMax.NullDirection
