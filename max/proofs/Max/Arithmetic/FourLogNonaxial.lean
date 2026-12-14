import Max.Arithmetic.FourLogProducer

/-!. Minimum weighted product with two nonzero relation coefficients. -/

namespace Max.Arithmetic.FourLogNonaxial

open FourLogProjection FourLogDescent FourLogReduction FourLogProducer

set_option autoImplicit false

variable {h : Fin 4 → ℕ} {u v : Vector4} {s t : Terms}

/-- The cheapest of the two diagonals of the basis parallelogram. -/
def diagonal (h : Fin 4 → ℕ) (u v : Vector4) :=
  min (cost h (u + v)) (cost h (u - v))

private def tilt (h : Fin 4 → ℕ) (s : Terms) :=
  if cost h (s.u + s.v) ≤ cost h (s.u - s.v) then s.shift 1 else s.shift (-1)

/-- Keep the transverse column and take the cheaper diagonal. Prefer
the sum on ties. A relation already using both columns is unchanged. -/
def repair (h : Fin 4 → ℕ) (s : Terms) : Terms :=
  if s.x = 0 then tilt h s else if s.y = 0 then tilt h s.swap else s

theorem repair_fixed (hx : s.x ≠ 0) (hy : s.y ≠ 0) : repair h s = s := by
  simp [repair, hx, hy]

theorem repair_rebased (h : Fin 4 → ℕ) (s : Terms) : Rebased s (repair h s) := by
  have ht (t : Terms) : Rebased t (tilt h t) := by
    unfold tilt
    split
    · exact .shift 1 (.refl _)
    · exact .shift (-1) (.refl _)
  unfold repair
  split
  · exact ht _
  split
  · exact .swap (ht _)
  · exact .refl _

theorem repair_max (h : Fin 4 → ℕ) (s : Terms) :
    max (repair h s).x.natAbs (repair h s).y.natAbs = max s.x.natAbs s.y.natAbs := by
  unfold repair tilt
  split_ifs <;> simp_all [Terms.shift, Terms.swap]

theorem repair_spec (hg : Int.gcd s.x s.y = 1) :
    Rebased s (repair h s) ∧ (repair h s).x ≠ 0 ∧ (repair h s).y ≠ 0 := by
  refine ⟨repair_rebased _ _, ?_⟩
  unfold repair tilt
  split_ifs <;> simp_all [Terms.shift, Terms.swap] <;> omega

private lemma diagonal_swap (h : Fin 4 → ℕ) (u v : Vector4) :
    diagonal h v u = diagonal h u v := by
  rw [diagonal, diagonal, add_comm, ← neg_sub u v]
  simp only [cost, Pi.neg_apply, Int.natAbs_neg]

private lemma tilt_product (h : Fin 4 → ℕ) (s : Terms) :
    (tilt h s).product h = cost h s.u * diagonal h s.u s.v := by
  unfold tilt diagonal
  split
  · rename_i hle
    rw [min_eq_left hle, Terms.product, Terms.shift]
    simp [show combine s.u s.v 1 1 = s.u + s.v by funext i; simp [combine]]
  · rename_i hlt
    rw [min_eq_right (le_of_not_ge hlt), Terms.product, Terms.shift]
    simp only [show combine s.u s.v (-1) 1 = -(s.u - s.v) by
      funext i; simp [combine, sub_eq_add_neg, add_comm],
      cost, Pi.neg_apply, Int.natAbs_neg]

theorem repair_product (h : Fin 4 → ℕ) (s : Terms) :
    (repair h s).product h =
      if s.x = 0 then cost h s.u * diagonal h s.u s.v
      else if s.y = 0 then cost h s.v * diagonal h s.u s.v
      else s.product h := by
  unfold repair
  split_ifs <;> simp only [tilt_product, Terms.swap, diagonal_swap h s.u s.v]

-- Complete the smaller coefficient to the larger one, preserving its sign.
private lemma mixed_le {a b : ℤ} (hab : b.natAbs ≤ a.natAbs)
    (hv : cost h v ≤ diagonal h u v) :
    b.natAbs * diagonal h u v ≤ cost h (combine u v a b) := by
  obtain ⟨w, k, hk, hd, he⟩ :
      ∃ (w : Vector4) (k : ℤ), k.natAbs + b.natAbs = a.natAbs ∧
        diagonal h u v ≤ cost h w ∧ ∀ i, a * w i = combine u v a b i + k * v i := by
    by_cases hp : (a - b).natAbs + b.natAbs = a.natAbs
    · refine ⟨u + v, a - b, hp, min_le_left _ _, fun i => ?_⟩
      rw [Pi.add_apply, combine]
      ring
    · refine ⟨u - v, -a - b, by omega, min_le_right _ _, fun i => ?_⟩
      rw [Pi.sub_apply, combine]
      ring
  have each (i) : a.natAbs * ((w i).natAbs * h i) ≤
      (combine u v a b i).natAbs * h i + k.natAbs * ((v i).natAbs * h i) := by
    have ht := Int.natAbs_add_le (combine u v a b i) (k * v i)
    rw [← he, Int.natAbs_mul, Int.natAbs_mul] at ht
    simpa only [add_mul, mul_assoc] using Nat.mul_le_mul_right (h i) ht
  have ht : a.natAbs * cost h w ≤ cost h (combine u v a b) + k.natAbs * cost h v := by
    unfold cost
    linarith only [each 0, each 1, each 2, each 3]
  have hl := (Nat.mul_le_mul_left a.natAbs hd).trans ht
  rw [← hk, add_mul] at hl
  linarith only [hl, Nat.mul_le_mul_left k.natAbs hv]

/-- The minimum outside both axes is attained on a diagonal.
The multiplicity estimate also applies when some weights vanish. -/
theorem mixed_minimum (r : Reduced h u v) (a b : ℤ) :
    min a.natAbs b.natAbs * diagonal h u v ≤ cost h (combine u v a b) := by
  have hd : cost h v ≤ diagonal h u v := le_min r.plus r.minus
  rcases le_total a.natAbs b.natAbs with hab | hab
  · rw [min_eq_left hab, show combine u v a b = combine v u b a by
      funext i; exact add_comm _ _, ← diagonal_swap]
    exact mixed_le hab (by rw [diagonal_swap]; exact r.ordered.trans hd)
  · rw [min_eq_right hab]
    exact mixed_le hab hd

private lemma mixed (r : Reduced h u v) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    diagonal h u v ≤ cost h (combine u v a b) :=
  (Nat.le_mul_of_pos_left _ (lt_min (Int.natAbs_pos.mpr ha)
    (Int.natAbs_pos.mpr hb))).trans (mixed_minimum r a b)

/-- A pair using both relation coefficients cannot contain either column
parallel to the relation. In the axial case this forces a mixed column.
No determinant-one or positivity hypothesis is needed for the lower bound. -/
theorem repair_minimum (red : Reduced h s.u s.v) (a b c d x y : ℤ)
    (det : a * d ≠ b * c) (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : x * a + y * c = s.x) (ey : x * b + y * d = s.y) :
    (repair h s).product h ≤ cost h (combine s.u s.v a b) * cost h (combine s.u s.v c d) := by
  have transverse {p q r z : ℤ} (he : x * p + y * q = 0) (hd : p * z ≠ r * q) :
      p ≠ 0 ∧ q ≠ 0 := by
    constructor
    · rintro rfl
      simp [hy] at he
      simp [he] at hd
    · rintro rfl
      simp [hx] at he
      simp [he] at hd
  rw [repair_product]
  split
  · rename_i hs
    obtain ⟨ha, hc⟩ := transverse (ex.trans hs) det
    by_cases hd : d = 0
    · have hb : b ≠ 0 := by rintro rfl; simp [hd] at det
      rw [mul_comm]
      exact Nat.mul_le_mul (mixed red ha hb) (red.first_minimum c d (.inl hc))
    exact Nat.mul_le_mul (red.first_minimum a b (.inl ha)) (mixed red hc hd)
  split
  · rename_i hs
    obtain ⟨hb, hd⟩ := transverse (ey.trans hs) det.symm
    by_cases hc : c = 0
    · have ha : a ≠ 0 := by rintro rfl; simp [hc] at det
      rw [mul_comm]
      exact Nat.mul_le_mul (mixed red ha hb) (red.second_minimum c d hd)
    exact Nat.mul_le_mul (red.second_minimum a b hb) (mixed red hc hd)
  exact minimum red a b c d det

/-- Track the coordinate identities alongside the unimodular matrix. -/
theorem change_of_basis (r : Rebased s t) :
    ∃ a b c d, (a * d - b * c : ℤ).natAbs = 1 ∧
      t.u = combine s.u s.v a b ∧ t.v = combine s.u s.v c d ∧
      t.x * a + t.y * c = s.x ∧ t.x * b + t.y * d = s.y := by
  induction r with
  | refl =>
    exact ⟨1, 0, 0, 1, by decide, by funext i; simp [combine],
      by funext i; simp [combine], by simp, by simp⟩
  | swap _ ih =>
    obtain ⟨a, b, c, d, hd, hu, hv, hx, hy⟩ := ih
    exact ⟨b, a, d, c, by rw [← neg_sub, Int.natAbs_neg, hd],
      hu.trans (by funext i; exact add_comm _ _), hv.trans (by funext i; exact add_comm _ _),
      hy, hx⟩
  | shift k _ ih =>
    obtain ⟨a, b, c, d, hd, hu, hv, hx, hy⟩ := ih
    have he : (a + k * b) * d - b * (c + k * d) = a * d - b * c := by ring
    simp only [Terms.shift] at hx hy
    refine ⟨a + k * b, b, c + k * d, d, by rw [he, hd], hu.trans ?_, hv.trans ?_,
      by rw [← hy] at hx; linarith only [hx], hy⟩ <;>
      funext i <;> simp only [Terms.shift, combine] <;> ring

theorem repair_le_rebased (red : Reduced h s.u s.v) (r : Rebased s t)
    (hx : t.x ≠ 0) (hy : t.y ≠ 0) : (repair h s).product h ≤ t.product h := by
  obtain ⟨a, b, c, d, hd, hu, hv, ex, ey⟩ := change_of_basis r
  unfold Terms.product
  rw [hu, hv]
  exact repair_minimum red _ _ _ _ _ _ (by intro he; simp [he] at hd) hx hy ex ey

theorem chain {p : Terms} (r : Rebased s t) (q : Rebased t p) : Rebased s p := by
  induction r with
  | refl => exact q
  | swap _ ih => exact .swap (ih q)
  | shift k _ ih => exact .shift k (ih q)

/-- Competitors can be expressed in the original basis before reduction. -/
theorem rebased_minimum (r : Rebased s t) (red : Reduced h t.u t.v) (a b c d x y : ℤ)
    (det : a * d ≠ b * c) (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : x * a + y * c = s.x) (ey : x * b + y * d = s.y) :
    (repair h t).product h ≤ cost h (combine s.u s.v a b) * cost h (combine s.u s.v c d) := by
  induction r generalizing a b c d with
  | refl => exact repair_minimum red _ _ _ _ _ _ det hx hy ex ey
  | @swap s t _ ih =>
    have eq (p q : ℤ) : combine s.swap.u s.swap.v q p = combine s.u s.v p q := by
      funext i
      exact add_comm _ _
    simpa only [eq] using ih red b a d c det.symm ey ex
  | @shift s t k _ ih =>
    have eq (p q : ℤ) : combine (s.shift k).u (s.shift k).v (p - k * q) q =
        combine s.u s.v p q := by
      funext i
      simp only [Terms.shift, combine]
      ring
    have hd : (a - k * b) * d ≠ b * (c - k * d) := by
      intro he
      exact det (by linarith only [he])
    have he : x * (a - k * b) + y * (c - k * d) = (s.shift k).x := by
      simp only [Terms.shift, ← ex, ← ey]
      ring
    simpa only [eq] using ih red _ _ _ _ hd he ey

/-- The product test is exact if the additional condition on the exponents
is met by the repaired minimizer. -/
theorem constrained_iff (r : Rebased s t) (red : Reduced h t.u t.v)
    (hg : Int.gcd s.x s.y = 1) (J : ℕ) (P : ℤ → ℤ → Prop)
    (hp : P (repair h t).x (repair h t).y) :
    (repair h t).product h ≤ J ↔
      ∃ a b c d x y : ℤ, (a * d - b * c).natAbs = 1 ∧
        x ≠ 0 ∧ y ≠ 0 ∧ x * a + y * c = s.x ∧ x * b + y * d = s.y ∧ P x y ∧
        cost h (combine s.u s.v a b) * cost h (combine s.u s.v c d) ≤ J := by
  constructor
  · intro hj
    obtain ⟨hr, hx, hy⟩ := repair_spec (h := h) (r.gcd.trans hg)
    obtain ⟨a, b, c, d, hd, hu, hv, ex, ey⟩ := change_of_basis (chain r hr)
    exact ⟨a, b, c, d, _, _, hd, hx, hy, ex, ey, hp, by rw [← hu, ← hv]; exact hj⟩
  · rintro ⟨a, b, c, d, x, y, hd, hx, hy, ex, ey, _, hj⟩
    exact (rebased_minimum r red _ _ _ _ _ _ (by intro he; simp [he] at hd)
      hx hy ex ey).trans hj

/-- Exact decision for the product budget alone with both exponents mandatory. -/
theorem product_iff (h : Fin 4 → ℕ) (s : Terms) (hg : Int.gcd s.x s.y = 1) (J : ℕ) :
    (repair h (reduce h s).terms).product h ≤ J ↔
      ∃ a b c d x y : ℤ, (a * d - b * c).natAbs = 1 ∧
        x ≠ 0 ∧ y ≠ 0 ∧ x * a + y * c = s.x ∧ x * b + y * d = s.y ∧
        cost h (combine s.u s.v a b) * cost h (combine s.u s.v c d) ≤ J := by
  obtain ⟨r, red⟩ := reduce_spec h s
  simpa only [true_and] using constrained_iff r red hg J (fun _ _ => True) trivial

/-- Joint mathematical feasibility on the given lattice, before any width checks. -/
def Feasible (h : Fin 4 → ℕ) (s : Terms) (E J : ℕ) : Prop :=
  ∃ a b c d x y : ℤ, (a * d - b * c).natAbs = 1 ∧
    x ≠ 0 ∧ y ≠ 0 ∧ x * a + y * c = s.x ∧ x * b + y * d = s.y ∧
    max x.natAbs y.natAbs ≤ E ∧
    cost h (combine s.u s.v a b) * cost h (combine s.u s.v c d) ≤ J

theorem feasible_iff (r : Rebased s t) (red : Reduced h t.u t.v)
    (hg : Int.gcd s.x s.y = 1) {E J : ℕ} (he : max t.x.natAbs t.y.natAbs ≤ E) :
    Feasible h s E J ↔ (repair h t).product h ≤ J :=
  (constrained_iff r red hg J (fun x y => max x.natAbs y.natAbs ≤ E)
    ((repair_max h t).trans_le he)).symm

/-- For a primitive axial relation both exponents attain the smallest possible
absolute value, so the decision is exact for every pair of budgets. -/
theorem axial_iff (r : Rebased s t) (red : Reduced h t.u t.v)
    (hg : Int.gcd s.x s.y = 1) (axis : t.x = 0 ∨ t.y = 0) (E J : ℕ) :
    Feasible h s E J ↔ 0 < E ∧ (repair h t).product h ≤ J := by
  have one : max t.x.natAbs t.y.natAbs = 1 := by
    have ht := r.gcd.trans hg
    rcases axis with hx | hy
    · simpa [hx] using ht
    · simpa [hy] using ht
  by_cases he : 0 < E
  · rw [feasible_iff r red hg (one.trans_le he), and_iff_right he]
  simp only [he, false_and, iff_false]
  rintro ⟨_, _, _, _, x, _, _, hx, _, _, _, hcap, _⟩
  exact he ((Int.natAbs_pos.mpr hx).trans_le (le_trans (le_max_left _ _) hcap))

/-- Even a saturated coordinate plane can have an unbounded ratio
between the mandatory two-exponent product and the unrestricted product. -/
theorem axial_gap (n : ℕ) (hn : 0 < n) (E J : ℕ) :
    let h : Fin 4 → ℕ := ![1, n, 1, 1]
    let s : Terms := ⟨![1, 0, 0, 0], ![0, 1, 0, 0], 1, 0⟩
    Reduced h s.u s.v ∧ s.product h = n ∧
      (Feasible h s E J ↔ 0 < E ∧ n * (1 + n) ≤ J) := by
  intro h s
  have red : Reduced h s.u s.v := by
    constructor <;> simp [cost, h, s]
    omega
  refine ⟨red, by simp [Terms.product, h, s, cost], ?_⟩
  rw [axial_iff (.refl s) red (by decide) (.inr rfl), repair_product]
  simp [h, s, diagonal, cost]

/-- Tightening the exponent cap on a nonaxial relation can also cost
an unbounded factor. For c = (1,n+1), cap one forces product at least n+1.
The columns (1,n) and (0,1) attain it. -/
theorem exponent_gap (n J : ℕ) :
    let h : Fin 4 → ℕ := fun _ => 1
    let s : Terms := ⟨![1, 0, 0, 0], ![0, 1, 0, 0], 1, n + 1⟩
    Reduced h s.u s.v ∧ (repair h s).product h = 1 ∧
      (Feasible h s 1 J ↔ n + 1 ≤ J) := by
  intro h s
  refine ⟨by constructor <;> simp [s, h, cost], ?_, ?_⟩
  · rw [repair_fixed (by simp [s]) (by simp [s]; omega)]
    rfl
  constructor
  · rintro ⟨a, b, c, d, x, y, hd, hx, hy, ex, ey, hcap, hj⟩
    have first : 1 ≤ a.natAbs + b.natAbs := by
      by_contra! hlt
      simp [show a = 0 by omega, show b = 0 by omega] at hd
    have second : 1 ≤ c.natAbs + d.natAbs := by
      by_contra! hlt
      simp [show c = 0 by omega, show d = 0 by omega] at hd
    have cost_le (p q : ℤ) : (x * p + y * q).natAbs ≤ p.natAbs + q.natAbs := by
      have hl := Int.natAbs_add_le (x * p) (y * q)
      rwa [Int.natAbs_mul, Int.natAbs_mul, show x.natAbs = 1 by omega,
        show y.natAbs = 1 by omega, one_mul, one_mul] at hl
    have h₁ := cost_le a c
    have h₂ := cost_le b d
    rw [ex] at h₁
    rw [ey] at h₂
    simp only [s] at h₁ h₂
    simp [h, s, cost, combine] at hj
    refine le_trans ?_ hj
    have hsum : n + 2 ≤ (a.natAbs + b.natAbs) + (c.natAbs + d.natAbs) := by omega
    nlinarith only [hsum, first, second]
  · intro hj
    refine ⟨1, n, 0, 1, 1, 1, by simp, one_ne_zero, one_ne_zero, by simp [s],
      by simp [s], by decide, ?_⟩
    simpa [s, h, cost, combine, add_comm] using hj

-- On these saturated planes choosing the wrong sign doubles the product.
#guard
  let h : Fin 4 → ℕ := fun _ => 1
  let s : Terms := ⟨![1, 1, 0, 0], ![1, 0, 1, 0], 0, -1⟩
  let t := repair h s
  t.product h == 4 && (s.shift 1).product h == 8 && t.x == -1 && t.y == -1

#guard
  let h : Fin 4 → ℕ := fun _ => 1
  let s : Terms := ⟨![1, 1, 0, 0], ![-1, 0, 1, 0], -1, 0⟩
  let t := repair h s
  t.product h == 4 && (s.swap.shift (-1)).product h == 8 && t.x == 1 && t.y == -1

-- A tie with a large aspect ratio exercises the shortest-axis branch.
#guard
  let n := 10 ^ 100
  let h : Fin 4 → ℕ := ![1, n, 1, 1]
  let s : Terms := ⟨![1, 0, 0, 0], ![0, 1, 0, 0], 1, 0⟩
  let t := repair h s
  t.product h == n * (1 + n) && t.x == -1 && t.y == 1

end Max.Arithmetic.FourLogNonaxial
