import Max.Arithmetic.FourLogGeometry

/-!
. Sharp maximum-minor bound for weighted reduced columns.

Multiply each column by the cost of the other. The two masses now equal
t = C(u) C(v), and each weighted minor has been multiplied by t.
Group rows by the sign of the product of their entries. One class must
contain more than half of both masses if every minor is too small. Split
this class again by which entry has larger magnitude. The three resulting
groups give two possible splits of the four rows and a square for each.
All the calculations use integers, including the comparison with half
of a column mass.
-/

namespace Max.Arithmetic.FourLogExtremal

open FourLogProjection FourLogDescent FourLogMinors FourLogReduction FourLogGeometry

set_option autoImplicit false

/-- When the opposite sign class has two rows, the square is (3x - t)². -/
private lemma two_rows {t x y : ℤ} (ht : 0 ≤ t) (hx : 0 < x) (hxt : x ≤ t)
    (hyt : y ≤ t) (hp : t ^ 2 ≤ 9 * x * y) :
    (2 * t - x - y) * (2 * t ^ 2) + (x - y) * (4 * t ^ 2) ≤
      9 * x * (t ^ 2 - x * y) := by
  rcases le_total (9 * x ^ 2) (6 * t ^ 2) with h | h
  · apply le_of_mul_le_mul_left _ hx
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h),
      sq_nonneg (t * (3 * x - t))]
  linarith only [mul_nonneg (sub_nonneg.mpr hyt) (sub_nonneg.mpr h),
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hxt)) (show 0 ≤ 9 * x + 2 * t by omega)]

/-- When the opposite sign class has one row, the square is (3x - 2t)². -/
private lemma one_row {t x y : ℤ} (hx : 0 < x) (hxt : x ≤ t) (hyt : y ≤ t)
    (hp : t ^ 2 ≤ 3 * x * y) :
    (2 * t - x - y) * (4 * t ^ 2) + (x - y) * (4 * t ^ 2) ≤
      9 * x * (t ^ 2 - x * y) := by
  rcases le_total (9 * x ^ 2) (8 * t ^ 2) with h | h
  · apply le_of_mul_le_mul_left _ hx
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h),
      sq_nonneg (t * (3 * x - 2 * t))]
  linarith only [mul_nonneg (sub_nonneg.mpr hyt) (sub_nonneg.mpr h),
    mul_nonneg (mul_nonneg (show 0 ≤ t by omega) (sub_nonneg.mpr hxt)) hx.le]

/-- The first class has masses X,Y with t/2 < Y ≤ X. Its two parts
have masses (X-c,b) and (c,Y-b), so the cancellation is b+c.
J is the determinant between the two parts. K and C are the determinants
of the first part and the whole class against its complement.

Writing x = 2X - t and y = 2Y - t gives 2C = t² - xy. The key identity is

    (2t - x - y) J + (x - y) K - x C = (t - 2b - 2c) C.

The diagonal test makes the right side nonnegative. Since x ≥ y, we
can substitute the upper bounds on J and K. The bound on C then gives
the lower bound on xy needed for the corresponding square. -/
private lemma three_groups {t D X Y b c : ℤ} {m n k : ℕ}
    (ht : 0 < t) (hD : 0 ≤ D) (hsmall : 9 * D < t ^ 2)
    (hY : t < 2 * Y) (hord : Y ≤ X) (hX : X ≤ t)
    (hcap : 2 * (b + c) ≤ t) (hm : 0 < m) (hn : 0 < n) (hcard : m + n + k = 4)
    (hJ : (X - c) * (Y - b) - b * c ≤ m * (n : ℤ) * D)
    (hK : (X - c) * (t - Y) + b * (t - X) ≤ m * (k : ℤ) * D)
    (hC : X * (t - Y) + Y * (t - X) ≤ ↑(m + n) * (k : ℤ) * D) :
    False := by
  let x := 2 * X - t
  let y := 2 * Y - t
  let J := (X - c) * (Y - b) - b * c
  let K := (X - c) * (t - Y) + b * (t - X)
  let C := X * (t - Y) + Y * (t - X)
  have hx : 0 < x := by unfold x; omega
  have hxy : 0 ≤ x - y := by unfold x y; omega
  have hxt : x ≤ t := by unfold x; omega
  have hyt : y ≤ t := by unfold y; omega
  have he : t ^ 2 - x * y = 2 * C := by unfold x y C; ring
  have hC₀ : 0 ≤ C := add_nonneg (mul_nonneg (by omega) (by omega))
    (mul_nonneg (by omega) (by omega))
  -- If the complement has zero mass, J alone is at least half of t².
  have hpos : 0 < 2 * t - x - y := by
    by_contra! hh
    have h₁ : X = t := by unfold x y at hh; omega
    have h₂ : Y = t := by unfold x y at hh; omega
    have hmn : (m : ℤ) * n ≤ 4 := by
      have hs : (m : ℤ) + n ≤ 4 := by omega
      linarith only [sq_nonneg ((m : ℤ) - n),
        mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 4 + (m : ℤ) + n by omega)]
    rw [h₁, h₂] at hJ
    linarith only [hJ, hsmall, hD, mul_le_mul_of_nonneg_right hmn hD,
      mul_le_mul_of_nonneg_right hcap ht.le]
  have hlink : x * C ≤ (2 * t - x - y) * J + (x - y) * K := by
    have hh := mul_le_mul_of_nonneg_right hcap hC₀
    unfold C at hh
    unfold x y J K C
    linarith only [hh]
  have hk : k ≠ 0 := by
    intro hk
    rw [hk] at hC
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hC
    have hleft : 0 ≤ Y * (t - X) := mul_nonneg (by omega) (by omega)
    have htx : 0 < t - Y := by unfold x y at hpos; omega
    exact (not_lt_of_ge hC) (add_pos_of_pos_of_nonneg
      (mul_pos (by omega) htx) hleft)
  have hmul : (m : ℤ) * k ≤ 2 := by
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> push_cast <;> omega
  have hK' : 9 * K ≤ 2 * t ^ 2 := by
    unfold K
    linarith only [hK, mul_le_mul_of_nonneg_right hmul hD, hsmall]
  -- The bound on 18J is either 2t² or 4t², according to the group sizes.
  have hcontra {z : ℤ} (hj : 18 * J < z)
      (hs : (2 * t - x - y) * z + (x - y) * (4 * t ^ 2) ≤ 9 * x * (t ^ 2 - x * y)) :
      False := by
    rw [he] at hs
    linarith only [hlink, hs, mul_lt_mul_of_pos_left hj hpos, mul_le_mul_of_nonneg_left hK' hxy]
  rcases (show k = 1 ∨ k = 2 by omega) with hk | hk
  · have hmn : (m : ℤ) * n = 2 := by
      rcases (show m = 1 ∧ n = 2 ∨ m = 2 ∧ n = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num
    apply hcontra _ (one_row hx hxt hyt ?_)
    · unfold J
      rw [hmn] at hJ
      omega
    · rw [hk, show m + n = 3 by omega] at hC
      norm_num at hC
      change C ≤ 3 * D at hC
      linarith only [he, hsmall, hC]
  · apply hcontra _ (two_rows ht.le hx hxt hyt ?_)
    · unfold J
      rw [show m = 1 by omega, show n = 1 by omega] at hJ
      norm_num at hJ
      omega
    · rw [hk, show m + n = 2 by omega] at hC
      norm_num at hC
      change C ≤ 4 * D at hC
      linarith only [he, hsmall, hC]

private abbrev Rows := Finset (Fin 4)

private def mass (a : Vector4) (P : Rows) : ℤ := ∑ i ∈ P, |a i|

private lemma mass_nonneg (a : Vector4) (P : Rows) : 0 ≤ mass a P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma mass_split (a : Vector4) (P : Rows) :
    mass a P + mass a Pᶜ = mass a Finset.univ :=
  Finset.sum_add_sum_compl P _

private lemma block_bound {f : Fin 4 → Fin 4 → ℤ} {U V : Rows} {D : ℤ}
    (hf : ∀ i ∈ U, ∀ j ∈ V, f i j ≤ D) :
    (∑ i ∈ U, ∑ j ∈ V, f i j) ≤ U.card * (V.card : ℤ) * D := by
  have hh := Finset.sum_le_sum fun i hi =>
    Finset.sum_le_sum fun j hj => hf i hi j hj
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hh

private lemma within {a b : Vector4} {D : ℤ}
    (hD : ∀ i j, |a i| * |b j| - |b i| * |a j| ≤ D) (U V : Rows) :
    mass a U * mass b V - mass b U * mass a V ≤ U.card * (V.card : ℤ) * D := by
  have hb := block_bound (U := U) (V := V) (f := fun i j => |a i| * |b j| - |b i| * |a j|)
    fun i _ j _ => hD i j
  simpa only [mass, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] using hb

private lemma across {a b : Vector4} {D : ℤ} {U V : Rows}
    (hD : ∀ i ∈ U, ∀ j ∈ V, |a i| * |b j| + |b i| * |a j| ≤ D) :
    mass a U * mass b V + mass b U * mass a V ≤ U.card * (V.card : ℤ) * D := by
  have hb := block_bound (U := U) (V := V) (f := fun i j => |a i| * |b j| + |b i| * |a j|) hD
  simpa only [mass, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] using hb

/-- Both halves of the dominant class must be nonempty. Otherwise
its smaller column mass would already exceed the cancellation budget. -/
private lemma dominant_ordered {a b : Vector4} {P : Rows} {t D : ℤ}
    (ht : 0 < t) (hd : 0 ≤ D) (hs : 9 * D < t ^ 2)
    (ha : mass a Finset.univ = t) (hb : mass b Finset.univ = t)
    (hY : t < 2 * mass b P) (hord : mass b P ≤ mass a P)
    (hcap : 2 * (∑ i ∈ P, min |a i| |b i|) ≤ t)
    (hD : ∀ i j, |a i| * |b j| - |b i| * |a j| ≤ D)
    (hmix : ∀ i ∈ P, ∀ j ∈ Pᶜ, |a i| * |b j| + |b i| * |a j| ≤ D) :
    False := by
  let q := fun i => |b i| ≤ |a i|
  let U := P.filter q
  let V := P.filter fun i => ¬ q i
  have hU (i) (hi : i ∈ U) : |b i| ≤ |a i| := (Finset.mem_filter.mp hi).2
  have hV (i) (hi : i ∈ V) : |a i| ≤ |b i| := le_of_not_ge (Finset.mem_filter.mp hi).2
  have hsplit (f : Vector4) : mass f U + mass f V = mass f P :=
    Finset.sum_filter_add_sum_filter_not P q _
  have hcap' : 2 * (mass b U + mass a V) ≤ t := by
    rw [← Finset.sum_filter_add_sum_filter_not P q] at hcap
    have eu : (∑ i ∈ U, min |a i| |b i|) = mass b U :=
      Finset.sum_congr rfl fun i hi => min_eq_right (hU i hi)
    have ev : (∑ i ∈ V, min |a i| |b i|) = mass a V :=
      Finset.sum_congr rfl fun i hi => min_eq_left (hV i hi)
    rwa [← eu, ← ev]
  have hx : mass a Pᶜ = t - mass a P := by have := mass_split a P; omega
  have hy : mass b Pᶜ = t - mass b P := by have := mass_split b P; omega
  have hu : mass a U = mass a P - mass a V := by have := hsplit a; omega
  have hv : mass b V = mass b P - mass b U := by have := hsplit b; omega
  have hm : 0 < U.card := by
    by_contra! hz
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    have he' : mass a U = 0 := by simp [mass, he]
    have := mass_nonneg b U
    omega
  have hn : 0 < V.card := by
    by_contra! hz
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    have he' : mass b V = 0 := by simp [mass, he]
    have := mass_nonneg a V
    omega
  have hp : U.card + V.card = P.card := Finset.card_filter_add_card_filter_not q
  have hcard : U.card + V.card + Pᶜ.card = 4 := by
    rw [hp, Finset.card_add_card_compl, Fintype.card_fin]
  have hJ := within hD U V
  have hK := across (U := U) (V := Pᶜ) (a := a) (b := b)
    (fun i hi => hmix i (Finset.filter_subset q P hi))
  have hC := across hmix
  rw [hu, hv] at hJ
  rw [hu, hx, hy] at hK
  rw [hx, hy, ← hp] at hC
  exact three_groups ht hd hs hY hord (by have := mass_nonneg a Pᶜ; omega)
    hcap' hm hn hcard hJ hK hC

/-- At most four pairs cross the sign classes. Their total is strictly
below t²/2, so the same sign class carries a majority of both columns. -/
private lemma dominant {a b : Vector4} {P : Rows} {t D : ℤ}
    (ht : 0 < t) (hd : 0 ≤ D) (hs : 9 * D < t ^ 2)
    (ha : mass a Finset.univ = t) (hb : mass b Finset.univ = t)
    (hX : t ≤ 2 * mass a P)
    (hcap : 2 * (∑ i ∈ P, min |a i| |b i|) ≤ t)
    (hD : ∀ i j, |a i| * |b j| - |b i| * |a j| ≤ D)
    (hmix : ∀ i ∈ P, ∀ j ∈ Pᶜ, |a i| * |b j| + |b i| * |a j| ≤ D) :
    False := by
  have hC := across hmix
  have hcard : (P.card : ℤ) * Pᶜ.card ≤ 4 := by
    have hc : (P.card : ℤ) + Pᶜ.card = 4 := by
      exact_mod_cast (Finset.card_add_card_compl P).trans (Fintype.card_fin 4)
    nlinarith only [sq_nonneg ((P.card : ℤ) - Pᶜ.card), congrArg (fun z => z ^ 2) hc]
  rw [show mass a Pᶜ = t - mass a P by have := mass_split a P; omega,
    show mass b Pᶜ = t - mass b P by have := mass_split b P; omega] at hC
  have hp : 0 < (2 * mass a P - t) * (2 * mass b P - t) := by
    linarith only [hC, mul_le_mul_of_nonneg_right hcard hd, hs, hd]
  have hY : t < 2 * mass b P := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hX)
      (sub_nonpos.mpr hh))) hp
  have hX' : t < 2 * mass a P := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh)
      (sub_nonneg.mpr hY.le))) hp
  rcases le_total (mass b P) (mass a P) with ho | ho
  · exact dominant_ordered ht hd hs ha hb hY ho hcap hD hmix
  apply dominant_ordered ht hd hs hb ha hX' ho
  · simpa only [min_comm] using hcap
  · intro i j
    simpa only [mul_comm] using hD j i
  · intro i hi j hj
    rw [add_comm]
    exact hmix i hi j hj

private lemma same_sign {a b : ℤ} (h : 0 ≤ a * b) :
    |a - b| + 2 * min |a| |b| = |a| + |b| := by
  simp only [← Int.natCast_natAbs]
  rcases mul_nonneg_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma opposite {a b : ℤ} (h : a * b ≤ 0) : |a - b| = |a| + |b| := by
  simp only [← Int.natCast_natAbs]
  rcases mul_nonpos_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- The diagonal controls cancellation in its own sign class. The
opposite class contributes exactly its full mass to the diagonal. -/
private lemma dominant_signed {a b : Vector4} {P : Rows} {t D : ℤ}
    (ht : 0 < t) (hd : 0 ≤ D) (hs : 9 * D < t ^ 2)
    (ha : mass a Finset.univ = t) (hb : mass b Finset.univ = t)
    (hdiag : t ≤ mass (a - b) Finset.univ)
    (hD : ∀ i j, |minor a b i j| ≤ D)
    (hX : t ≤ 2 * mass a P)
    (hp : ∀ i ∈ P, 0 ≤ a i * b i) (hn : ∀ i ∈ Pᶜ, a i * b i ≤ 0) : False := by
  apply dominant ht hd hs ha hb hX
  · have hh : mass (a - b) P + 2 * (∑ i ∈ P, min |a i| |b i|) = mass a P + mass b P := by
      simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => same_sign (hp i hi)
    have he : mass (a - b) Pᶜ = mass a Pᶜ + mass b Pᶜ := by
      simp only [mass, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => opposite (hn i hi)
    rw [← mass_split (a - b) P, he] at hdiag
    rw [← mass_split a P] at ha
    rw [← mass_split b P] at hb
    omega
  · intro i j
    have hh := (abs_sub_abs_le_abs_sub (a i * b j) (a j * b i)).trans (hD i j)
    rwa [abs_mul, abs_mul, mul_comm |a j|] at hh
  · intro i hi j hj
    have hm : a i * b j * (a j * b i) ≤ 0 := by
      rw [show a i * b j * (a j * b i) = a i * b i * (a j * b j) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (hp i hi) (hn j hj)
    have hh := hD i j
    rwa [minor, opposite hm, abs_mul, abs_mul, mul_comm |a j|] at hh

private lemma mass_neg (a : Vector4) : mass (-a) Finset.univ = mass a Finset.univ := by
  simp [mass]

private lemma normalized {a b : Vector4} {t D : ℤ}
    (ht : 0 < t) (hd : 0 ≤ D)
    (ha : mass a Finset.univ = t) (hb : mass b Finset.univ = t)
    (hplus : t ≤ mass (a + b) Finset.univ)
    (hminus : t ≤ mass (a - b) Finset.univ)
    (hD : ∀ i j, |minor a b i j| ≤ D) : t ^ 2 ≤ 9 * D := by
  by_contra! hs
  let P := Finset.univ.filter fun i => 0 ≤ a i * b i
  have hp (i) (hi : i ∈ P) : 0 ≤ a i * b i := (Finset.mem_filter.mp hi).2
  have hn (i) (hi : i ∈ Pᶜ) : a i * b i ≤ 0 := by
    exact le_of_not_ge (fun h => Finset.mem_compl.mp hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  by_cases hX : t ≤ 2 * mass a P
  · exact dominant_signed ht hd hs ha hb hminus hD hX hp hn
  have hY : t ≤ 2 * mass a Pᶜ := by have := mass_split a P; omega
  apply dominant_signed ht hd hs ha ((mass_neg b).trans hb) _ _ hY
  · intro i hi
    rw [Pi.neg_apply, mul_neg]
    exact neg_nonneg.mpr (hn i hi)
  · intro i hi
    rw [compl_compl] at hi
    rw [Pi.neg_apply, mul_neg]
    exact neg_nonpos.mpr (hp i hi)
  · rwa [sub_neg_eq_add]
  · intro i j
    rw [show minor a (-b) i j = -minor a b i j by simp [minor]; ring, abs_neg]
    exact hD i j

private def dilate (k : ℤ) (a : Vector4) : Vector4 := fun i => k * a i

private lemma mass_dilate {k : ℤ} (hk : 0 ≤ k) (a : Vector4) :
    mass (dilate k a) Finset.univ = k * mass a Finset.univ := by
  simp only [mass, dilate, abs_mul, abs_of_nonneg hk, Finset.mul_sum]

private lemma triangle (a b : Vector4) :
    mass (a + b) Finset.univ ≤ mass a Finset.univ + mass b Finset.univ := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (a i) (b i)

/-- Enlarging the shorter column to match the longer one preserves the
diagonal tests, by the triangle inequality applied to the missing multiple. -/
private lemma scale_diagonal {A B : ℤ} {a b : Vector4}
    (ha : 0 ≤ A) (ho : A ≤ B) (hb : mass b Finset.univ = B)
    (hh : B ≤ mass (a + b) Finset.univ) :
    A * B ≤ mass (dilate B a + dilate A b) Finset.univ := by
  have hB := ha.trans ho
  have h := triangle (dilate B a + dilate A b) (dilate (B - A) b)
  rw [show dilate B a + dilate A b + dilate (B - A) b = dilate B (a + b) by
    funext i; simp only [Pi.add_apply, dilate]; ring, mass_dilate hB,
    mass_dilate (sub_nonneg.mpr ho), hb] at h
  linarith only [h, mul_le_mul_of_nonneg_left hh hB]

private def weighted (h : Fin 4 → ℕ) (u : Vector4) : Vector4 := fun i => u i * h i

private lemma mass_weighted (h : Fin 4 → ℕ) (u : Vector4) :
    mass (weighted h u) Finset.univ = cost h u := by
  simp only [mass, Fin.sum_univ_four, weighted, cost, Nat.cast_add, Nat.cast_mul,
    Int.natCast_natAbs, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  ac_rfl

/-- The sharp weighted maximum-minor bound, allowing zero weights. -/
theorem product_le_nine_mul {h : Fin 4 → ℕ} {u v : Vector4} (r : Reduced h u v) {D : ℕ}
    (hD : ∀ i j, (weightedMinor h u v i j).natAbs ≤ D) :
    cost h u * cost h v ≤ 9 * D := by
  let A : ℤ := cost h u
  let B : ℤ := cost h v
  let a := weighted h u
  let b := weighted h v
  have ha : 0 ≤ A := Int.natCast_nonneg _
  have hb : 0 ≤ B := Int.natCast_nonneg _
  have ho : A ≤ B := Int.ofNat_le.mpr r.ordered
  have hu : mass a Finset.univ = A := mass_weighted h u
  have hv : mass b Finset.univ = B := mass_weighted h v
  have hp : B ≤ mass (a + b) Finset.univ := by
    rw [show a + b = weighted h (u + v) by funext i; exact (add_mul _ _ _).symm, mass_weighted]
    exact Int.ofNat_le.mpr r.plus
  have hm : B ≤ mass (a + -b) Finset.univ := by
    rw [← sub_eq_add_neg, show a - b = weighted h (u - v) by funext i; exact (sub_mul _ _ _).symm,
      mass_weighted]
    exact Int.ofNat_le.mpr r.minus
  have hplus := scale_diagonal ha ho hv hp
  have hminus := scale_diagonal ha ho ((mass_neg b).trans hv) hm
  rw [show dilate A (-b) = -dilate A b by funext i; simp [dilate], ← sub_eq_add_neg] at hminus
  have hbound (i j) : |minor (dilate B a) (dilate A b) i j| ≤ A * B * D := by
    have he : minor (dilate B a) (dilate A b) i j = A * B * weightedMinor h u v i j := by
      rw [weightedMinor_eq]
      simp only [minor, dilate, a, b, weighted]
      ring
    rw [he, abs_mul, abs_of_nonneg (mul_nonneg ha hb)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hb)
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hD i j)
  suffices A * B ≤ 9 * (D : ℤ) by unfold A B at this; exact_mod_cast this
  rcases (mul_nonneg ha hb).eq_or_lt with hz | ht
  · rw [← hz]
    exact mul_nonneg (by decide) (Int.natCast_nonneg _)
  have hsq := normalized ht (mul_nonneg ht.le (Int.natCast_nonneg D))
    ((mass_dilate hb a).trans (by rw [hu, mul_comm]))
    ((mass_dilate ha b).trans (by rw [hv])) hplus hminus hbound
  apply le_of_mul_le_mul_left _ ht
  linarith only [hsq]

/-- Unit weights attain equality. The saturated examples approaching
the same ratio are given by `FourLogGeometry.nine_family`. -/
theorem product_le_nine_mul_sharp :
    let h : Fin 4 → ℕ := fun _ => 1
    let u : Vector4 := ![2, 2, 4, 4]
    let v : Vector4 := ![-5, 3, -2, -2]
    Reduced h u v ∧ (∀ i j, (weightedMinor h u v i j).natAbs ≤ 16) ∧
      (weightedMinor h u v 0 1).natAbs = 16 ∧ cost h u * cost h v = 9 * 16 := by
  exact ⟨by constructor <;> decide, by decide, by decide, by decide⟩

end Max.Arithmetic.FourLogExtremal
