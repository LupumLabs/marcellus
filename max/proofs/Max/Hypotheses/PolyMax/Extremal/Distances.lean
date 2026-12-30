import Max.Hypotheses.PolyMax.Extremal.Rigidity

/-! # The distance law at a maximal-order root

On a line the null projection scales all lengths equally. Ratios of
projected differences therefore give distance ratios before inversion.
The absolute strengths determine the ratios of all distances to the sites.
-/

namespace Max.Hypotheses.PolyMax.Extremal

open Electrostatics EuclideanGeometry Finset

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem node_distance (line : Collinear ℝ (insert x (Set.range p)))
    (away : ∀ i, x ≠ p i) (z : NullDirection) (i j : Fin n) :
    ‖z.node x (p i) - z.node x (p j)‖ =
      ‖z.node x (p j)‖ * (dist (p i) (p j) / dist x (p i)) := by
  let w (l : Fin n) := inversion 0 1 (x - p l)
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert x (Set.range p))).mp line
  have along (l) : ∃ r : ℝ, w l = r • v := by
    obtain ⟨r, hr⟩ := hv _ (Set.mem_insert_of_mem _ (Set.mem_range_self l))
    unfold w
    rw [inversion]
    have e : x - p l = (-r) • v := by rw [hr, vadd_eq_add, neg_smul]; abel
    rw [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, e, smul_smul]
    exact ⟨_, rfl⟩
  have cross : ‖z.coord (w i - w j)‖ * ‖w j‖ = ‖z.coord (w j)‖ * ‖w i - w j‖ := by
    obtain ⟨a, ha⟩ := along i
    obtain ⟨b, hb⟩ := along j
    rw [ha, hb, ← sub_smul, map_smul, map_smul, norm_smul, norm_smul, norm_smul, norm_smul]
    ring
  have h (l) : x - p l ≠ 0 := sub_ne_zero.mpr (away l)
  rw [map_sub, ← dist_zero_right (w j), ← dist_eq_norm (w i) (w j)] at cross
  unfold w at cross
  rw [dist_inversion_center, dist_inversion_inversion (h i) (h j),
    dist_sub_left, dist_zero_right, dist_zero_right, ← dist_eq_norm x (p i),
    ← dist_eq_norm x (p j)] at cross
  unfold NullDirection.node
  field_simp [dist_ne_zero.mpr (away i), dist_ne_zero.mpr (away j)] at cross ⊢
  exact cross

/-- Each strength is fixed by the equilibrium position and potential, up
to sign. The product excludes the marked site. -/
theorem distance_law (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) (zero : ∀ k < n - 1, iteratedFDeriv ℝ k (field p q) x = 0)
    (i : Fin n) :
    |q i| * ∏ j ∈ univ.erase i, dist (p i) (p j) =
      |Kelvin.potential p q x| * dist x (p i) ^ n := by
  obtain ⟨z, _, hn⟩ := NullDirection.exists_separating hp away
  have line := (rigidity_field hp hq away zero).2.2
  let t := fun j => z.node x (p j)
  have prod_ne : (∏ j ∈ univ.erase i, ‖t j‖) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hn j)
  let c (j) := (q j / dist x (p j) : ℝ)
  have h := congrArg norm (value_product (Fintype.card_fin n)
    (c := fun j => (c j : ℂ)) (t := t) (moments away zero z) i)
  have eq (j) : ‖t i - t j‖ = ‖t j‖ * (dist (p i) (p j) / dist x (p i)) :=
    node_distance line away z i j
  rw [norm_mul, norm_mul, norm_prod, norm_prod, ← Complex.ofReal_sum,
    Complex.norm_real, Complex.norm_real] at h
  simp only [eq, norm_neg, prod_mul_distrib, prod_div_distrib, prod_const, card_erase_of_mem
    (mem_univ i), card_univ, Fintype.card_fin, Real.norm_eq_abs] at h
  change |q i / dist x (p i)| * _ = |Kelvin.potential p q x| * _ at h
  have hd := dist_ne_zero.mpr (away i)
  rw [abs_div, abs_of_nonneg dist_nonneg] at h
  field_simp [prod_ne] at h
  rw [h, ← pow_succ' (dist x (p i)), Nat.sub_add_cancel (Nat.zero_le i.val |>.trans_lt i.isLt),
    mul_comm]

end Max.Hypotheses.PolyMax.Extremal
