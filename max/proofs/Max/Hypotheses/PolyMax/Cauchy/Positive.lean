import Max.Hypotheses.PolyMax.Cauchy.Sharp
import Max.Hypotheses.Electrostatics.PositiveLocalization

/-! # Positive realization of interlacing points

Pad the evaluation rows by zero at both ends, then take successive
differences. The new matrix has zero column sums and strictly negative
off-diagonal entries. Summing the equations over the positive coordinates
of a null vector rules out mixed signs.
-/

namespace Max.Hypotheses.PolyMax.Cauchy

open Electrostatics Axial Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

private theorem common_sign {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : ι → ι → ℝ} (col : ∀ j, ∑ i, D i j = 0)
    (off : ∀ i j, i ≠ j → D i j < 0)
    {c : ι → ℝ} (nz : ∀ i, c i ≠ 0) (null : ∀ i, ∑ j, c j * D i j = 0) :
    (∀ i, 0 < c i) ∨ (∀ i, c i < 0) := by
  classical
  by_contra! h
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  let S := univ.filter fun i => 0 < c i
  have pos (i) : i ∈ S ↔ 0 < c i := by simp [S]
  have neg (i) : i ∈ Sᶜ ↔ c i < 0 := by
    rw [mem_compl, pos, not_lt]
    exact le_iff_lt_or_eq.trans (or_iff_left (nz i))
  have p : S.Nonempty := ⟨v, (pos v).mpr (hv.lt_of_ne (nz v).symm)⟩
  have q : Sᶜ.Nonempty := ⟨u, (neg u).mpr (hu.lt_of_ne (nz u))⟩
  have strict (j) : 0 < c j * ∑ i ∈ S, D i j := by
    by_cases hj : j ∈ S
    · have lt : ∑ i ∈ Sᶜ, D i j < 0 :=
        sum_neg (fun i hi => off i j fun e => mem_compl.mp hi (e.symm ▸ hj)) q
      have eq := S.sum_compl_add_sum (fun i => D i j)
      rw [col] at eq
      exact mul_pos ((pos j).mp hj) (by linarith)
    · exact mul_pos_of_neg_of_neg ((neg j).mp (mem_compl.mpr hj))
        (sum_neg (fun i hi => off i j fun e => hj (e ▸ hi)) p)
  have total := sum_pos (fun j (_ : j ∈ univ) => strict j) univ_nonempty
  simp only [mul_sum] at total
  rw [sum_comm] at total
  simp [null] at total

variable {n m : ℕ} {a : Fin (n+1) → ℝ} {x : Fin n → ℝ}

private theorem decrease {s t : ℝ} (hm : 0 < m) (even : Even m) (lt : s < t)
    (same : 0 < s ∨ t < 0) : kernel m t < kernel m s := by
  rcases same with h | h
  · have h' := h.trans lt
    simpa [kernel, h, h'] using
      one_div_lt_one_div_of_lt (pow_pos h m) (pow_lt_pow_left₀ lt h.le hm.ne')
  · have h' := lt.trans h
    have p := one_div_lt_one_div_of_lt (pow_pos (neg_pos.mpr h) m)
      (pow_lt_pow_left₀ (neg_lt_neg lt) (neg_nonneg.mpr h.le) hm.ne')
    rw [even.neg_pow, even.neg_pow] at p
    simpa [kernel, h, h', neg_div] using neg_lt_neg p

private def row (x : Fin n → ℝ) (a : Fin (n+1) → ℝ) (m : ℕ)
    (i : Fin (n+2)) (j : Fin (n+1)) :=
  if h : 0 < i.val ∧ i.val ≤ n then kernel m (x ⟨i.val - 1, by omega⟩ - a j) else 0

private theorem rows_decrease (ha : StrictMono a) (hm : 0 < m) (even : Even m)
    (inter : ∀ i, a i.castSucc < x i ∧ x i < a i.succ)
    (i j : Fin (n+1)) (ne : i ≠ j) :
    row x a m i.succ j < row x a m i.castSucc j := by
  have left {j : Fin (n+1)} (k : Fin n) (hk : j.val ≤ k.val) : a j < x k :=
    (ha.monotone (show j ≤ k.castSucc from hk)).trans_lt (inter k).1
  have right {j : Fin (n+1)} (k : Fin n) (hk : k.val + 1 ≤ j.val) : x k < a j :=
    (inter k).2.trans_le (ha.monotone (show k.succ ≤ j from hk))
  unfold row
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
  split_ifs with p q q
  · apply decrease hm even
    · exact sub_lt_sub_right ((right ⟨i.val - 1, by omega⟩ (j := i) (by dsimp; omega)).trans
        (left ⟨i.val, by omega⟩ (j := i) (by dsimp; omega))) _
    · rcases ne.lt_or_gt with h | h
      · exact Or.inr (sub_neg.mpr (right _ (by dsimp; omega)))
      · exact Or.inl (sub_pos.mpr (left _ (by dsimp; omega)))
  · rw [kernel_of_even even]
    have h := sub_neg.mpr (right (j := j) ⟨i.val, by omega⟩ (by dsimp; omega))
    exact div_neg_of_neg_of_pos h (pow_pos (abs_pos.mpr h.ne) _)
  · rw [kernel_of_even even]
    have h := sub_pos.mpr (left (j := j) ⟨i.val - 1, by omega⟩ (by dsimp; omega))
    exact div_pos h (pow_pos (abs_pos.mpr h.ne') _)
  · omega

private theorem interlacing_sign (ha : StrictMono a) (hm : 0 < m) (even : Even m)
    (inter : ∀ i, a i.castSucc < x i ∧ x i < a i.succ)
    {c : Fin (n+1) → ℝ} (nz : ∀ i, c i ≠ 0)
    (zero : ∀ i, reciprocalSum univ a c m (x i) = 0) :
    (∀ i, 0 < c i) ∨ (∀ i, c i < 0) := by
  let R := row x a m
  let D (i j : Fin (n+1)) := R i.succ j - R i.castSucc j
  have col (j) : ∑ i, D i j = 0 := by
    have e := (Fin.sum_univ_succ (fun i => R i j)).symm.trans
      (Fin.sum_univ_castSucc (fun i => R i j))
    have l : R 0 j = 0 := by simp [R, row]
    have r : R (Fin.last (n+1)) j = 0 := by simp [R, row]
    rw [l, r, zero_add, add_zero] at e
    simpa only [D, sum_sub_distrib, sub_eq_zero] using e
  have null (i) : ∑ j, c j * R i j = 0 := by
    by_cases h : 0 < i.val ∧ i.val ≤ n
    · simpa [reciprocalSum, R, row, h] using zero ⟨i.val-1, by omega⟩
    · simp only [R, row, dif_neg h, mul_zero, sum_const_zero]
  refine common_sign col (fun i j h => sub_neg.mpr (rows_decrease ha hm even inter i j h)) nz ?_
  intro i
  simp only [D, mul_sub, sum_sub_distrib, null, sub_zero]

private theorem interlaced_away (ha : StrictMono a)
    (inter : ∀ i, a i.castSucc < x i ∧ x i < a i.succ)
    (i : Fin n) (j : Fin (n+1)) : x i ≠ a j := by
  by_cases h : j ≤ i.castSucc
  · exact ((ha.monotone h).trans_lt (inter i).1).ne'
  · have k : i.succ ≤ j := Nat.succ_le_of_lt (show i.val < j.val from lt_of_not_ge h)
    exact ((inter i).2.trans_le (ha.monotone k)).ne

/-- Place one prescribed simple zero in every bounded gap with positive
weights. The resulting sum has no further ordinary zeros. -/
theorem positive_orders (ha : StrictMono a) (hm : 0 < m) (even : Even m)
    (inter : ∀ i, a i.castSucc < x i ∧ x i < a i.succ) :
    ∃ c : Fin (n+1) → ℝ, (∀ i, 0 < c i) ∧ ∀ t, (∀ j, t ≠ a j) →
      analyticOrderAt (reciprocalSum univ a c m) t = if t ∈ univ.image x then 1 else 0 := by
  have mono : StrictMono x := by
    intro i j lt
    have h : i.succ ≤ j.castSucc := Nat.succ_le_of_lt lt
    exact ((inter i).2.trans_le (ha.monotone h)).trans (inter j).1
  have away (t) (ht : t ∈ univ.image x) (j) : t ≠ a j := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact interlaced_away ha inter i j
  obtain ⟨c, nz, _, ord⟩ := prescribe_orders (k := fun _ => 1) (z := 0) ha.injective hm even
    away (by simp [card_image_of_injective _ mono.injective])
  have zero (i) : reciprocalSum univ a c m (x i) = 0 := by
    apply apply_eq_zero_of_analyticOrderAt_ne_zero
    rw [ord _ (interlaced_away ha inter i)]
    simp
  rcases interlacing_sign ha hm even inter nz zero with pos | neg
  · exact ⟨c, pos, fun t ht => by simpa using ord t ht⟩
  have flip : reciprocalSum univ a (-c) m = -reciprocalSum univ a c m := by
    funext y
    simp [reciprocalSum, sum_neg_distrib]
  refine ⟨-c, fun i => neg_pos.mpr (neg i), ?_⟩
  intro t ht
  rw [flip, analyticOrderAt_neg]
  simpa using ord t ht

section Physical

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {p : ι → Space} {q b : ι → ℝ} {o u : Space}

/-- Positive charges on a line have no off-axis equilibria. -/
theorem positive_on_axis (pos : ∀ i, p i = point o u (b i)) (hq : ∀ i, 0 < q i)
    {y : Space} (eq : Equilibrium p q y) : ∃ t, point o u t = y := by
  have sub : Set.range p ⊆ Set.range (point o u) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, (pos i).symm⟩
  have cv : Convex ℝ (Set.range (point o u)) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ α β _ _ h
    refine ⟨α*s + β*t, ?_⟩
    unfold point
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, h, one_smul, add_smul,
      mul_smul, mul_smul]
  exact convexHull_min sub cv (eq.mem_convexHull hq)

/-- At an axial equilibrium the derivative is a positive scalar times
the identity minus three times the axial projection. -/
theorem positive_nondegenerate (pos : ∀ i, p i = point o u (b i)) (hu : u ≠ 0)
    (hq : ∀ i, 0 < q i) {y : Space} (eq : Equilibrium p q y) : Nondegenerate p q y := by
  obtain ⟨t, rfl⟩ := positive_on_axis pos hq eq
  let y := point o u t
  let w (i : ι) := q i / dist y (p i) ^ 3
  have total : 0 < ∑ i, w i :=
    sum_pos (fun i _ => div_pos (hq i) (pow_pos (dist_pos.mpr (eq.1 i)) _)) univ_nonempty
  let d (v : Space) := 3 * inner ℝ u v / ‖u‖ ^ 2
  have unit := norm_ne_zero_iff.mpr hu
  have jac (v : Space) : jacobian p q y v = (∑ i, w i) • (v - d v • u) := by
    rw [jacobian_apply, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    have nd : dist y (p i) ≠ 0 := (dist_pos.mpr (eq.1 i)).ne'
    have disp : y - p i = (t - b i) • u := by
      rw [pos, show y = point o u t from rfl, point, point, add_sub_add_left_eq_sub, sub_smul]
    have sq : dist y (p i) ^ 2 = (t - b i) ^ 2 * ‖u‖ ^ 2 := by
      rw [dist_eq_norm, disp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [disp, smul_sub, real_inner_smul_left, smul_smul, smul_smul]
    congr 2
    unfold d w
    field_simp
    rw [sq]
    ring
  have inj : Function.Injective (jacobian p q y) := by
    apply (LinearMap.ker_eq_bot (f := (jacobian p q y).toLinearMap)).mp
    rw [LinearMap.ker_eq_bot']
    intro v hz
    change jacobian p q y v = 0 at hz
    rw [jac, smul_eq_zero, or_iff_right total.ne', sub_eq_zero] at hz
    have e : d v = 3 * d v := by
      calc
        d v = d (d v • u) := congrArg d hz
        _ = 3 * d v := by
          unfold d
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
    rw [hz, show d v = 0 by linarith, zero_smul]
  refine ⟨eq, ?_⟩
  rw [fderiv_field eq.1]
  exact ⟨inj, (LinearMap.injective_iff_surjective (f := (jacobian p q y).toLinearMap)).mp inj⟩

end Physical

/-- Arbitrarily prescribed interlacing points are exactly the equilibria
of some positive Coulomb configuration on the given sites. All are regular. -/
theorem positive_realization {p : Fin (n+1) → Space} {o u : Space}
    (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0) (ha : StrictMono a)
    (inter : ∀ i, a i.castSucc < x i ∧ x i < a i.succ) :
    ∃ q : Fin (n+1) → ℝ, (∀ i, 0 < q i) ∧
      (∀ y, Equilibrium p q y ↔ ∃ i, point o u (x i) = y) ∧
      ∀ y, Equilibrium p q y → Nondegenerate p q y := by
  obtain ⟨q, hq, ord⟩ := positive_orders ha (by decide : 0 < 2) (by decide) inter
  refine ⟨q, hq, ?_, fun _ => positive_nondegenerate pos hu hq⟩
  intro y
  constructor
  · intro eq
    obtain ⟨t, rfl⟩ := positive_on_axis pos hq eq
    have f := (equilibrium_iff pos hu t).mp eq
    have nz := analyticOrderAt_ne_zero.mpr
      (And.intro (analytic_sum (I := univ) (fun i _ => f.1 i) q 2) f.2)
    rw [ord t f.1] at nz
    have h : t ∈ univ.image x := by simpa using nz
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    have off := interlaced_away ha inter i
    refine (equilibrium_iff pos hu _).mpr ⟨off, apply_eq_zero_of_analyticOrderAt_ne_zero ?_⟩
    rw [ord (x i) off]
    simp

end
end Max.Hypotheses.PolyMax.Cauchy
