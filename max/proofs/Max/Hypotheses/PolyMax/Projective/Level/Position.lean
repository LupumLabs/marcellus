import Max.Hypotheses.PolyMax.Projective.Level.Sign

/-! # The sign of the energy from the place of the top coefficient

Take strictly increasing nodes and nonzero charges with exactly 2a+1 sign
changes. A like pair is a pair of consecutive charges of the same sign. At a
polynomial with the first 2a+1 rows the Cauchy transform of the weights has a
zero η strictly between the two nodes of every like pair (`gap_exists`), and by
`next_roots` the next row is the missing row s times the difference of the sum
of the nodes and the sum of these zeros. With `energy_eq` the energy is

    E = s (A + Σ t - Σ η),

where A is the coefficient of degree 2a+1 (`energy_factor`). Let there be at
least one like pair. When A plus the sum of all nodes is at least the sum of the
upper nodes of the like pairs, the energy has the sign of s, opposite to the
first charge (`energy_above`). When it is at most the sum of the lower nodes,
the energy has the sign of the first charge (`energy_below`).

Let ε times the charge be positive at every like pair, with at least one like
pair, and let α ≥ 1. If ε times the first charge is positive and A is at least
the sum of the upper nodes of the like pairs minus the sum of all nodes, then
ε E < 0 at every polynomial with the first 2a+1 rows and coefficient A, and
`nonpos_bound` counts all of them: at most 1 + (n+1) n^(a+1). This is
`above_bound`. `below_bound` is the same count when ε times the first charge is
negative and A is at most the sum of the lower nodes minus the sum of all nodes.
For A strictly between the two thresholds the polynomials with ε E > 0 are not
counted.

`Branch.ratio_strictAnti` is `ratio_strictAnti` on a branch over a convex set,
for nonzero α and the same hypothesis on the signs: ε times the next row over
the missing row is strictly decreasing in the missing row. It assumes no
differentiable family of zeros. The counts do not use it.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α ε : ℝ} {Q : ℝ[X]}

/-- With strictly increasing nodes, nonzero charges and exactly 2a+1 sign changes, a
polynomial Q with the first 2a+1 rows has, for every like pair k, a point η k strictly
between the nodes k and k+1 such that the energy is the missing row times the coefficient
of degree 2a+1 plus the sum of the nodes minus the sum of the η k over the like pairs. -/
theorem energy_factor (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) :
    ∃ η : Fin n → ℝ, (∀ k ∈ like c, t k.castSucc < η k ∧ η k < t k.succ) ∧
      energy t c α Q =
        top t c α a Q * (Q.coeff (2*a+1) + ∑ j, t j - ∑ k ∈ like c, η k) := by
  have ex (k : Fin n) : ∃ u, k ∈ like c →
      t k.castSucc < u ∧ u < t k.succ ∧ transform t c α Q u = 0 := by
    by_cases hk : k ∈ like c
    · obtain ⟨u,hu⟩ := gap_exists (α := α) ht (fun j => h.2.2.1 (t j)) (mem_like.mp hk)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hk' => absurd hk' hk⟩
  choose η zero using ex
  refine ⟨η,fun k hk => ⟨(zero k hk).1,(zero k hk).2.1⟩,?_⟩
  rw [energy_eq h,next_roots ht nz odd h zero]
  ring

/-- With strictly increasing nodes, nonzero charges, exactly 2a+1 sign changes and at
least one like pair, let Q have the first 2a+1 rows. If its coefficient of degree 2a+1
plus the sum of the nodes is at least the sum of the upper nodes of the like pairs, then
the energy has the sign opposite to the first charge. -/
theorem energy_above (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (some : (like c).Nonempty)
    (far : ∑ k ∈ like c, t k.succ ≤ Q.coeff (2*a+1) + ∑ j, t j) :
    energy t c α Q * c 0 < 0 := by
  obtain ⟨η,inside,eq⟩ := energy_factor ht nz odd h
  have lt : ∑ k ∈ like c, η k < ∑ k ∈ like c, t k.succ :=
    sum_lt_sum_of_nonempty some fun k hk => (inside k hk).2
  rw [eq,mul_right_comm]
  exact mul_neg_of_neg_of_pos (top_sign ht nz odd h) (by linarith)

/-- With strictly increasing nodes, nonzero charges, exactly 2a+1 sign changes and at
least one like pair, let Q have the first 2a+1 rows. If its coefficient of degree 2a+1
plus the sum of the nodes is at most the sum of the lower nodes of the like pairs, then
the energy has the sign of the first charge. -/
theorem energy_below (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (some : (like c).Nonempty)
    (far : Q.coeff (2*a+1) + ∑ j, t j ≤ ∑ k ∈ like c, t k.castSucc) :
    0 < energy t c α Q * c 0 := by
  obtain ⟨η,inside,eq⟩ := energy_factor ht nz odd h
  have lt : ∑ k ∈ like c, t k.castSucc < ∑ k ∈ like c, η k :=
    sum_lt_sum_of_nonempty some fun k hk => (inside k hk).1
  rw [eq,mul_right_comm]
  exact mul_pos_of_neg_of_neg (top_sign ht nz odd h) (by linarith)

/-- All polynomials with a large top coefficient. Take n+1 strictly increasing nodes,
nonzero charges with exactly 2a+1 sign changes and α ≥ 1. Let ε times the charge be
positive at every like pair, with at least one like pair, and at the first node. Let A
plus the sum of the nodes be at least the sum of the upper nodes of the like pairs. Then
the polynomials with the first 2a+1 rows and coefficient A of degree 2a+1 number at most
1 + (n+1) n^(a+1). -/
theorem above_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 ≤ α) (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty)
    (first : 0 < ε * c 0) {A : ℝ} (far : ∑ k ∈ like c, t k.succ ≤ A + ∑ j, t j) :
    {Q ∈ Phase.rows t c α (a+1) (2*a+1) | Q.coeff (2*a+1) = A}.encard ≤
      ((1 + (n+1)*n^(a+1) : ℕ) : ℕ∞) := by
  refine (Set.encard_le_encard fun Q hQ => ?_).trans (nonpos_bound ht nz odd hα sign some A)
  have neg := mul_neg_of_neg_of_pos
    (energy_above ht nz odd hQ.1 some (by rw [hQ.2]; exact far)) first
  rw [show energy t c α Q * c 0 * (ε * c 0) = ε * energy t c α Q * (c 0 * c 0) by ring] at neg
  exact ⟨hQ.1,hQ.2,(neg_of_mul_neg_left neg (mul_self_nonneg _)).le⟩

/-- All polynomials with a small top coefficient. Take n+1 strictly increasing nodes,
nonzero charges with exactly 2a+1 sign changes and α ≥ 1. Let ε times the charge be
positive at every like pair, with at least one like pair, and negative at the first
node. Let A plus the sum of the nodes be at most the sum of the lower nodes of the like
pairs. Then the polynomials with the first 2a+1 rows and coefficient A of degree 2a+1
number at most 1 + (n+1) n^(a+1). -/
theorem below_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 ≤ α) (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty)
    (first : ε * c 0 < 0) {A : ℝ} (far : A + ∑ j, t j ≤ ∑ k ∈ like c, t k.castSucc) :
    {Q ∈ Phase.rows t c α (a+1) (2*a+1) | Q.coeff (2*a+1) = A}.encard ≤
      ((1 + (n+1)*n^(a+1) : ℕ) : ℕ∞) := by
  refine (Set.encard_le_encard fun Q hQ => ?_).trans (nonpos_bound ht nz odd hα sign some A)
  have neg := mul_neg_of_pos_of_neg
    (energy_below ht nz odd hQ.1 some (by rw [hQ.2]; exact far)) first
  rw [show energy t c α Q * c 0 * (ε * c 0) = ε * energy t c α Q * (c 0 * c 0) by ring] at neg
  exact ⟨hQ.1,hQ.2,(neg_of_mul_neg_left neg (mul_self_nonneg _)).le⟩

variable {I : Set ℝ} {γ : ℝ → Fin (2*a+2) → ℝ}

/-- Monotone ratio along a branch. Let the nodes increase strictly, with nonzero charges
and exactly 2a+1 sign changes. Let ε times the charge be positive at every like pair, with
at least one like pair, and let α be nonzero. On a branch over a convex set I, ε times the
next row over the missing row s is strictly decreasing in s. -/
theorem Branch.ratio_strictAnti (h : Branch t c α a I γ) (ht : StrictMono t)
    (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1) (hα : α ≠ 0) (conv : Convex ℝ I)
    (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) :
    StrictAntiOn (fun s => ε * (moment t c α (poly a (γ s)) (2*a+2) / s)) I := by
  have ne (s : ℝ) (hs : s ∈ I) : s ≠ 0 := left_ne_zero_of_mul (h.row_sign ht nz odd hs).ne
  have value (s : ℝ) (hs : s ∈ I) : moment t c α (poly a (γ s)) (2*a+2) =
      energy t c α (poly a (γ s)) - γ s (Fin.last (2*a+1)) * s := by
    rw [energy_eq (h.2 s hs).1.1,poly_top,(h.2 s hs).1.2]
    ring
  have cont : ContinuousOn (fun s => ε * (moment t c α (poly a (γ s)) (2*a+2) / s)) I := by
    refine continuousOn_const.mul (ContinuousOn.div ?_ continuousOn_id ne)
    refine (h.energy_continuousOn.sub
      (((continuous_apply (Fin.last (2*a+1))).comp_continuousOn h.1).mul
        continuousOn_id)).congr fun s hs => ?_
    exact value s hs
  refine strictAntiOn_of_deriv_neg conv cont fun s hs => ?_
  have int := mem_interior_iff_mem_nhds.mp hs
  have mem := interior_subset hs
  obtain ⟨v,dγ,tan,one⟩ := h.velocity hα int
  have lvl : ∀ᶠ r in 𝓝 s, poly a (γ r) ∈ level t c α a r := by
    filter_upwards [int] with r hr using (h.2 r hr).1
  have sp := energy_speed ht nz odd (h.2 s mem).1.1 tan one sign some
  have coeff : (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)).coeff (2*a+1) =
      v (Fin.last (2*a+1)) := lower_coeff v (Fin.last (2*a+1))
  rw [(h.2 s mem).1.2,coeff] at sp
  have d : HasDerivAt (fun s => ε * (moment t c α (poly a (γ s)) (2*a+2) / s))
      (ε * ((-(γ s (Fin.last (2*a+1)) + α * s * v (Fin.last (2*a+1))) * s -
        moment t c α (poly a (γ s)) (2*a+2) * 1) / s^2)) s := by
    have raw :=
      ((next lvl dγ.differentiableAt).div (hasDerivAt_id' s) (ne s mem)).const_mul ε
    rw [dγ.deriv] at raw
    exact raw
  rw [d.deriv,value s mem]
  have sq := sq_pos_of_ne_zero (ne s mem)
  have eq : ε * ((-(γ s (Fin.last (2*a+1)) + α * s * v (Fin.last (2*a+1))) * s -
      (energy t c α (poly a (γ s)) - γ s (Fin.last (2*a+1)) * s) * 1) / s^2) =
      -(ε * (energy t c α (poly a (γ s)) + α * s^2 * v (Fin.last (2*a+1)))) / s^2 := by
    ring
  rw [eq]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos sp) sq

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
