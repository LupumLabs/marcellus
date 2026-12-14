import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Dimensions

/-! Green identity on one rectangle in cell-local monomial coefficients, for every degree.
Field arrays `A, B` (first and second component) have degrees `a, b ≤ n`, with the padding
`A a n = 0` and `B n b = 0` of `RT_{n-1}`; the test array `V` has degrees `e, d < q`. In monomial
moment formulas, the work `h_y ∫∫ A ∂_X v + h_x ∫∫ B ∂_Y v` equals `-h_x h_y ∫∫ (div) v` plus the
four signed side terms.
Also the reindexing of padded field and scalar coefficients as nested sums. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Finset

theorem sum_range_mul (m n : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ range (m * n), f j = ∑ i ∈ range m, ∑ l ∈ range n, f (i * n + l) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem mul_add_lt {x y m n : ℕ} (hx : x < m) (hy : y < n) : x * n + y < m * n :=
  calc x * n + y < x * n + n := by omega
    _ = (x + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right _ hx

/-- Padded field coefficient at `(r, c, a, b)`: when `r < 5`, `c < 2`, `a < k + 2` and
`b < k + 2`, the entry of `ξ` at `((r * 2 + c) * (k + 2) + a) * (k + 2) + b`; otherwise `0`. -/
def fc {k : ℕ} (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r c a b : ℕ) : ℚ :=
  if h : r < 5 ∧ c < 2 ∧ a < k + 2 ∧ b < k + 2 then
    ξ ⟨((r * 2 + c) * (k + 2) + a) * (k + 2) + b,
      mul_add_lt (mul_add_lt (mul_add_lt h.1 h.2.1) h.2.2.1) h.2.2.2⟩
  else 0

/-- Scalar coefficient at `(ρ, e, d)`: when `ρ < m`, `e < p + 1` and `d < p + 1`, the entry of `v`
at `(ρ * (p + 1) + e) * (p + 1) + d`; otherwise `0`. -/
def sc {m p : ℕ} (v : Fin (scalarSize m p) → ℚ) (ρ e d : ℕ) : ℚ :=
  if h : ρ < m ∧ e < p + 1 ∧ d < p + 1 then
    v ⟨(ρ * (p + 1) + e) * (p + 1) + d, mul_add_lt (mul_add_lt h.1 h.2.1) h.2.2⟩
  else 0

/-- `fc` is zero as soon as one coordinate is out of range. -/
theorem fc_eq_zero {k : ℕ} (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r c a b : ℕ)
    (h : ¬ (r < 5 ∧ c < 2 ∧ a < k + 2 ∧ b < k + 2)) : fc ξ r c a b = 0 :=
  dif_neg h

/-- `sc` is zero as soon as one coordinate is out of range. -/
theorem sc_eq_zero {m p : ℕ} (v : Fin (scalarSize m p) → ℚ) (ρ e d : ℕ)
    (h : ¬ (ρ < m ∧ e < p + 1 ∧ d < p + 1)) : sc v ρ e d = 0 :=
  dif_neg h

/-- Control at `k = 0`: `(0, 0, 1, 0)` and the out-of-range `(0, 0, 0, 2)` have the same flat
offset `2`; `fc` reads `1` at the first and `0` at the second. -/
theorem fc_out_of_range_control :
    fc (k := 0) (toVec _ [(2, 1)]) 0 0 1 0 = 1 ∧ fc (k := 0) (toVec _ [(2, 1)]) 0 0 0 2 = 0 := by
  decide +kernel

/-- Control at `p = 0`: `(1, 0, 0)` and the out-of-range `(0, 0, 1)` have the same flat offset `1`;
`sc` reads `1` at the first and `0` at the second. -/
theorem sc_out_of_range_control :
    sc (m := 5) (p := 0) (toVec _ [(1, 1)]) 1 0 0 = 1 ∧
      sc (m := 5) (p := 0) (toVec _ [(1, 1)]) 0 0 1 = 0 := by
  decide +kernel

theorem decodeField_encode (k r c a b : ℕ) (hc : c < 2) (ha : a < k + 2) (hb : b < k + 2) :
    decodeField k (((r * 2 + c) * (k + 2) + a) * (k + 2) + b) = (r, c, a, b) := by
  have hk : 0 < k + 2 := by omega
  have e1 : (((r * 2 + c) * (k + 2) + a) * (k + 2) + b) / (k + 2) = (r * 2 + c) * (k + 2) + a := by
    rw [Nat.add_comm _ b, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hb, zero_add]
  have e2 : ((r * 2 + c) * (k + 2) + a) / (k + 2) = r * 2 + c := by
    rw [Nat.add_comm _ a, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ha, zero_add]
  have e3 : (r * 2 + c) / 2 = r := by omega
  simp only [decodeField]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show _ / (2 * (k + 2) * (k + 2)) = r
    rw [show 2 * (k + 2) * (k + 2) = (k + 2) * (k + 2) * 2 by ring, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, e1, e2, e3]
  · show _ / ((k + 2) * (k + 2)) % 2 = c
    rw [← Nat.div_div_eq_div_mul, e1, e2]
    omega
  · show _ / (k + 2) % (k + 2) = a
    rw [e1, Nat.add_comm _ a, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · show _ % (k + 2) = b
    rw [Nat.add_comm _ b, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem decodeScalar_encode (p ρ e d : ℕ) (he : e < p + 1) (hd : d < p + 1) :
    decodeScalar p ((ρ * (p + 1) + e) * (p + 1) + d) = (ρ, e, d) := by
  have hp : 0 < p + 1 := by omega
  have e1 : ((ρ * (p + 1) + e) * (p + 1) + d) / (p + 1) = ρ * (p + 1) + e := by
    rw [Nat.add_comm _ d, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hd, zero_add]
  have e2 : (ρ * (p + 1) + e) / (p + 1) = ρ := by
    rw [Nat.add_comm _ e, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt he, zero_add]
  simp only [decodeScalar]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show _ / ((p + 1) * (p + 1)) = ρ
    rw [← Nat.div_div_eq_div_mul, e1, e2]
  · show _ / (p + 1) % (p + 1) = e
    rw [e1, Nat.add_comm _ e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  · show _ % (p + 1) = d
    rw [Nat.add_comm _ d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]

/-- A sum over padded field coefficients as a nested sum over cells, components and degrees. -/
theorem sum_field (k : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℚ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    ∑ j : Fin (fieldSize five.rects.length k),
      (match decodeField k j.val with | (r, c, a, b) => F r c a b) * ξ j =
      ∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
        F r c a b * fc ξ r c a b := by
  let g : ℕ → ℚ := fun j => if h : j < fieldSize five.rects.length k then
    (match decodeField k j with | (r, c, a, b) => F r c a b) * ξ ⟨j, h⟩ else 0
  have hg : ∀ j : Fin (fieldSize five.rects.length k),
      (match decodeField k j.val with | (r, c, a, b) => F r c a b) * ξ j = g j.val := by
    intro j
    simp only [g, dif_pos j.isLt]
  rw [Finset.sum_congr rfl (fun j _ => hg j), Fin.sum_univ_eq_sum_range g,
    show fieldSize five.rects.length k = 5 * 2 * (k + 2) * (k + 2) from rfl,
    sum_range_mul, sum_range_mul, sum_range_mul]
  apply sum_congr rfl; intro r hr
  apply sum_congr rfl; intro c hc
  apply sum_congr rfl; intro a ha
  apply sum_congr rfl; intro b hb
  rw [mem_range] at hr hc ha hb
  have hlt : ((r * 2 + c) * (k + 2) + a) * (k + 2) + b < fieldSize five.rects.length k := by
    show _ < 5 * 2 * (k + 2) * (k + 2)
    exact mul_add_lt (mul_add_lt (mul_add_lt hr hc) ha) hb
  simp only [g, fc, dif_pos hlt, dif_pos (show r < 5 ∧ c < 2 ∧ a < k + 2 ∧ b < k + 2 from
    ⟨hr, hc, ha, hb⟩), decodeField_encode k r c a b hc ha hb]

/-- A sum over scalar coefficients on `m` rectangles as a nested sum. -/
theorem sum_scalar (m p : ℕ) (F : ℕ → ℕ → ℕ → ℚ) (v : Fin (scalarSize m p) → ℚ) :
    ∑ s : Fin (scalarSize m p), (match decodeScalar p s.val with | (ρ, e, d) => F ρ e d) * v s =
      ∑ ρ ∈ range m, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1), F ρ e d * sc v ρ e d := by
  let g : ℕ → ℚ := fun j => if h : j < scalarSize m p then
    (match decodeScalar p j with | (ρ, e, d) => F ρ e d) * v ⟨j, h⟩ else 0
  have hg : ∀ s : Fin (scalarSize m p),
      (match decodeScalar p s.val with | (ρ, e, d) => F ρ e d) * v s = g s.val := by
    intro s
    simp only [g, dif_pos s.isLt]
  rw [Finset.sum_congr rfl (fun s _ => hg s), Fin.sum_univ_eq_sum_range g,
    show scalarSize m p = m * (p + 1) * (p + 1) from rfl, sum_range_mul, sum_range_mul]
  apply sum_congr rfl; intro ρ hρ
  apply sum_congr rfl; intro e he
  apply sum_congr rfl; intro d hd
  rw [mem_range] at hρ he hd
  have hlt : (ρ * (p + 1) + e) * (p + 1) + d < scalarSize m p := by
    show _ < m * (p + 1) * (p + 1)
    exact mul_add_lt (mul_add_lt hρ he) hd
  simp only [g, sc, dif_pos hlt, dif_pos (show ρ < m ∧ e < p + 1 ∧ d < p + 1 from ⟨hρ, he, hd⟩),
    decodeScalar_encode p ρ e d he hd]


private theorem ratio_split (a e b d : ℕ) :
    (e : ℚ) / ((a + e) * (b + d + 1)) =
      1 / ((b : ℚ) + d + 1) - (if a = 0 then (if e = 0 then 1 / ((b : ℚ) + d + 1) else 0) else 0) -
        (a : ℚ) / ((a + e) * (b + d + 1)) := by
  have hw : ((b : ℚ) + d + 1) ≠ 0 := by positivity
  by_cases ha : a = 0
  · by_cases he : e = 0
    · subst ha; subst he; simp
    · have hae : ((a : ℚ) + e) ≠ 0 := by
        have : (0 : ℚ) < e := by exact_mod_cast Nat.pos_of_ne_zero he
        rw [ha, Nat.cast_zero, zero_add]; exact this.ne'
      simp only [ha, he, if_true, if_false, Nat.cast_zero, zero_div, sub_zero, zero_add]
      field_simp
  · have hae : ((a : ℚ) + e) ≠ 0 := by
      have : (0 : ℚ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      positivity
    simp only [ha, if_false]
    field_simp
    ring

/-- Separation of a four-fold sum with a factor in `(b, d)` only. -/
theorem sum4_separate (n q : ℕ) (A V G : ℕ → ℕ → ℚ) :
    ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q, A a b * V e d * G b d =
      ∑ b ∈ range (n + 1), ∑ d ∈ range q, (∑ a ∈ range (n + 1), A a b) * (∑ e ∈ range q, V e d) * G b d := by
  rw [sum_comm]
  apply sum_congr rfl; intro b _
  rw [sum_congr rfl (fun a _ => sum_comm), sum_comm]
  apply sum_congr rfl; intro d _
  rw [sum_mul_sum, sum_mul]
  apply sum_congr rfl; intro a _
  rw [sum_mul]

/-- The `a = 0, e = 0` slice of a four-fold sum. -/
theorem sum4_corner (n q : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
      (if a = 0 then (if e = 0 then F a b e d else 0) else 0) =
      ∑ b ∈ range (n + 1), ∑ d ∈ range q, (if 0 < q then F 0 b 0 d else 0) := by
  rw [sum_range_succ', sum_eq_zero (fun a _ => by simp), zero_add]
  simp only [if_true]
  apply sum_congr rfl; intro b _
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  · rw [sum_comm, show q = (q - 1) + 1 by omega]
    apply sum_congr rfl; intro d _
    rw [sum_range_succ', sum_eq_zero (fun e _ => by simp), zero_add]
    simp [show 0 < q - 1 + 1 by omega]

/-- The `a + 1` shift of a four-fold sum carrying the factor `a`. -/
theorem sum4_shift (n q : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q, (a : ℚ) * F a b e d =
      ∑ a ∈ range n, ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
        ((a : ℚ) + 1) * F (a + 1) b e d := by
  rw [sum_range_succ']
  rw [show (∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q, ((0 : ℕ) : ℚ) * F 0 b e d) = 0 by
    simp, add_zero]
  push_cast
  rfl

/-- Dropping the top index when its term vanishes. -/
theorem sum_range_succ_zero (n : ℕ) (f : ℕ → ℚ) (h : f n = 0) :
    ∑ b ∈ range (n + 1), f b = ∑ b ∈ range n, f b := by
  rw [sum_range_succ, h, add_zero]

/-- One component of the cell Green identity: `h ∫∫ A ∂_X v` with `A a n = 0` for `a ≤ n`. -/
theorem green_one (n q : ℕ) (h : ℚ) (A V : ℕ → ℕ → ℚ) (hA : ∀ a < n + 1, A a n = 0) :
    ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
      A a b * V e d * (h * e / ((a + e) * (b + d + 1))) =
    h * ∑ b ∈ range n, (∑ a ∈ range (n + 1), A a b) * ∑ d ∈ range q, (∑ e ∈ range q, V e d) / (b + d + 1)
      - h * ∑ b ∈ range n, A 0 b * ∑ d ∈ range q, V 0 d / (b + d + 1)
      - h * ∑ a ∈ range n, ∑ b ∈ range n, ((a : ℚ) + 1) * A (a + 1) b *
          ∑ e ∈ range q, ∑ d ∈ range q, V e d / ((a + e + 1) * (b + d + 1)) := by
  have hterm : ∀ a b e d : ℕ, A a b * V e d * (h * e / ((a + e) * (b + d + 1))) =
      h * (A a b * V e d * (1 / ((b : ℚ) + d + 1))) -
        h * (if a = 0 then (if e = 0 then A a b * V e d * (1 / ((b : ℚ) + d + 1)) else 0) else 0) -
        h * ((a : ℚ) * (A a b * V e d * (1 / (((a : ℚ) + e) * (b + d + 1))))) := by
    intro a b e d
    rw [mul_div_assoc, ratio_split a e b d]
    split_ifs <;> ring
  have h1 : ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
      A a b * V e d * (1 / ((b : ℚ) + d + 1)) =
      ∑ b ∈ range (n + 1), ∑ d ∈ range q, (∑ a ∈ range (n + 1), A a b) * (∑ e ∈ range q, V e d) *
        (1 / ((b : ℚ) + d + 1)) := sum4_separate n q A V (fun b d => 1 / ((b : ℚ) + d + 1))
  have h2 : ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
      (if a = 0 then (if e = 0 then A a b * V e d * (1 / ((b : ℚ) + d + 1)) else 0) else 0) =
      ∑ b ∈ range (n + 1), ∑ d ∈ range q,
        (if 0 < q then A 0 b * V 0 d * (1 / ((b : ℚ) + d + 1)) else 0) :=
    sum4_corner n q (fun a b e d => A a b * V e d * (1 / ((b : ℚ) + d + 1)))
  have h3 : ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
      (a : ℚ) * (A a b * V e d * (1 / (((a : ℚ) + e) * (b + d + 1)))) =
      ∑ a ∈ range n, ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
        ((a : ℚ) + 1) * (A (a + 1) b * V e d * (1 / ((((a + 1 : ℕ) : ℚ) + e) * (b + d + 1)))) :=
    sum4_shift n q (fun a b e d => A a b * V e d * (1 / (((a : ℚ) + e) * (b + d + 1))))
  have hsplit : ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
      A a b * V e d * (h * e / ((a + e) * (b + d + 1))) =
      h * (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
        A a b * V e d * (1 / ((b : ℚ) + d + 1))) -
      h * (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
        (if a = 0 then (if e = 0 then A a b * V e d * (1 / ((b : ℚ) + d + 1)) else 0) else 0)) -
      h * (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
        (a : ℚ) * (A a b * V e d * (1 / (((a : ℚ) + e) * (b + d + 1))))) := by
    simp only [hterm, sum_sub_distrib, mul_sum]
  rw [hsplit, h1, h2, h3]
  congr 2
  · congr 1
    rw [sum_range_succ_zero _ _ (sum_eq_zero (fun d _ => by
      rw [sum_eq_zero (fun a ha => by rw [hA a (mem_range.mp ha)]), zero_mul, zero_mul]))]
    apply sum_congr rfl; intro b _
    rw [mul_sum]
    apply sum_congr rfl; intro d _
    ring
  · congr 1
    rw [sum_range_succ_zero _ _ (sum_eq_zero (fun d _ => by
      rw [hA 0 (by omega)]; split_ifs <;> simp))]
    apply sum_congr rfl; intro b _
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp
    · simp only [hq, if_true, mul_sum]
      apply sum_congr rfl; intro d _
      ring
  · apply sum_congr rfl; intro a ha
    rw [sum_range_succ_zero _ _ (sum_eq_zero (fun e _ => sum_eq_zero (fun d _ => by
      rw [hA (a + 1) (by rw [mem_range] at ha; omega)]; ring)))]
    apply sum_congr rfl; intro b _
    rw [mul_sum]
    apply sum_congr rfl; intro e _
    rw [mul_sum]
    apply sum_congr rfl; intro d _
    push_cast
    ring

/-- Coefficient of `XᵃYᵇ` in `div` of the field `(A, B)` with physical scaling. -/
def divC (hx hy : ℚ) (A B : ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  ((a : ℚ) + 1) / hx * A (a + 1) b + ((b : ℚ) + 1) / hy * B a (b + 1)

/-- Green identity on one rectangle, for every degree. -/
theorem cell_green (n q : ℕ) (hx hy : ℚ) (hx0 : hx ≠ 0) (hy0 : hy ≠ 0) (A B V : ℕ → ℕ → ℚ)
    (hA : ∀ a < n + 1, A a n = 0) (hB : ∀ b < n + 1, B n b = 0) :
    ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
      (A a b * V e d * (hy * e / ((a + e) * (b + d + 1))) +
        B a b * V e d * (hx * d / ((a + e + 1) * (b + d)))) =
    -(hx * hy) * ∑ a ∈ range n, ∑ b ∈ range n, divC hx hy A B a b *
        ∑ e ∈ range q, ∑ d ∈ range q, V e d / ((a + e + 1) * (b + d + 1))
      + hy * ∑ b ∈ range n, (∑ a ∈ range (n + 1), A a b) * ∑ d ∈ range q, (∑ e ∈ range q, V e d) / (b + d + 1)
      - hy * ∑ b ∈ range n, A 0 b * ∑ d ∈ range q, V 0 d / (b + d + 1)
      + hx * ∑ a ∈ range n, (∑ b ∈ range (n + 1), B a b) * ∑ e ∈ range q, (∑ d ∈ range q, V e d) / (a + e + 1)
      - hx * ∑ a ∈ range n, B a 0 * ∑ e ∈ range q, V e 0 / (a + e + 1) := by
  have h1 := green_one n q hy A V hA
  have h2 := green_one n q hx (fun a b => B b a) (fun e d => V d e) hB
  have hc2 : ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
      B a b * V e d * (hx * d / ((a + e + 1) * (b + d))) =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ e ∈ range q, ∑ d ∈ range q,
        B b a * V d e * (hx * e / ((a + e) * (b + d + 1))) := by
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    apply sum_congr rfl; intro d _
    ring
  have hd2 : ∑ a ∈ range n, ∑ b ∈ range n, ((a : ℚ) + 1) * B b (a + 1) *
        ∑ e ∈ range q, ∑ d ∈ range q, V d e / ((a + e + 1) * (b + d + 1)) =
      ∑ a ∈ range n, ∑ b ∈ range n, ((b : ℚ) + 1) * B a (b + 1) *
        ∑ e ∈ range q, ∑ d ∈ range q, V e d / ((a + e + 1) * (b + d + 1)) := by
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    apply sum_congr rfl; intro d _
    ring
  have hdiv : -(hx * hy) * ∑ a ∈ range n, ∑ b ∈ range n, divC hx hy A B a b *
        ∑ e ∈ range q, ∑ d ∈ range q, V e d / ((a + e + 1) * (b + d + 1)) =
      -(hy * ∑ a ∈ range n, ∑ b ∈ range n, ((a : ℚ) + 1) * A (a + 1) b *
        ∑ e ∈ range q, ∑ d ∈ range q, V e d / ((a + e + 1) * (b + d + 1))) -
      hx * ∑ a ∈ range n, ∑ b ∈ range n, ((b : ℚ) + 1) * B a (b + 1) *
        ∑ e ∈ range q, ∑ d ∈ range q, V e d / ((a + e + 1) * (b + d + 1)) := by
    simp only [divC, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro e _
    apply sum_congr rfl; intro d _
    field_simp
    ring
  rw [sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => sum_congr rfl (fun e _ =>
    sum_add_distrib))), sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => sum_add_distrib)),
    sum_congr rfl (fun a _ => sum_add_distrib), sum_add_distrib, h1, hc2, h2, hd2, hdiv]
  ring

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
