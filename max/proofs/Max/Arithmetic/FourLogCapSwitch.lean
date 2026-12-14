import Max.Arithmetic.FourLogMinors

/-!. Obstruction to alternating strict improvements on two Farey runs. -/

namespace Max.Arithmetic.FourLogCapSwitch

open FourLogProjection FourLogDescent

set_option autoImplicit false

variable {h : Fin 4 → ℕ} {u v w y z c m : Vector4} {p q a b r s E F : ℤ}

/-- A strict product drop from the preceding index on a primary or sibling run.
The fixed step is u and the new moving column is y. -/
def Drop (h : Fin 4 → ℕ) (u y : Vector4) : Prop :=
  cost h u * cost h y < cost h u * cost h (y - u) ∨
  cost h (y - u) * cost h y < cost h (y - u) * cost h (y - u - u)

private lemma triangle {k d e : ℤ} (h : Fin 4 → ℕ)
    (he : ∀ i, k * w i = d * u i + e * v i) :
    k.natAbs * cost h w ≤ d.natAbs * cost h u + e.natAbs * cost h v := by
  have each (i) : k.natAbs * ((w i).natAbs * h i) ≤
      d.natAbs * ((u i).natAbs * h i) + e.natAbs * ((v i).natAbs * h i) := by
    have hh := Int.natAbs_add_le (d * u i) (e * v i)
    rw [← he i, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at hh
    simpa only [add_mul, mul_assoc] using Nat.mul_le_mul_right (h i) hh
  unfold cost
  linarith only [each 0, each 1, each 2, each 3]

private lemma midpoint (h : Fin 4 → ℕ) (u y : Vector4) :
    2 * cost h (y - u) ≤ cost h y + cost h (y - u - u) := by
  have hh := triangle (w := y - u) (u := y) (v := y - u - u)
    (k := 2) (d := 1) (e := 1) h (by intro i; simp only [Pi.sub_apply]; ring)
  change 2 * cost h (y - u) ≤ 1 * cost h y + 1 * cost h (y - u - u) at hh
  simpa only [one_mul] using hh

theorem Drop.two (hd : Drop h u y) : cost h y < cost h (y - u - u) := by
  rcases hd with hd | hd
  · have h1 : cost h y < cost h (y - u) := by
      exact lt_of_not_ge (fun he => hd.not_ge (Nat.mul_le_mul_left _ he))
    have := midpoint h u y
    omega
  exact lt_of_not_ge (fun he => hd.not_ge (Nat.mul_le_mul_left _ he))

private lemma gap {D K δ : ℤ} (ha : 0 < a) (hb : 0 < b) (he : a + b < E)
    (hd : D ≠ 0) (hs : δ.natAbs = 1) (hk : a * K = E * D - b * δ) :
    (K - 2 * D).natAbs + 2 ≤ K.natAbs := by
  have hδ : -b ≤ b * δ ∧ b * δ ≤ b := by
    rcases show δ = -1 ∨ δ = 1 by omega with rfl | rfl <;> simp <;> omega
  rcases lt_or_gt_of_ne hd with hD | hD
  · have hK : K < D := by
      apply lt_of_mul_lt_mul_left _ ha.le
      have ht := mul_le_mul_of_nonneg_left (show D ≤ -1 by omega) (show 0 ≤ E - a by omega)
      rw [sub_mul, mul_neg_one] at ht
      omega
    omega
  · have hK : D < K := by
      apply lt_of_mul_lt_mul_left _ ha.le
      have ht := mul_le_mul_of_nonneg_left (show 1 ≤ D by omega) (show 0 ≤ E - a by omega)
      rw [mul_one, sub_mul] at ht
      omega
    omega

/-- A late strict improvement forces a shorter fixed column than any other
direction with denominator below the preceding moving denominator. -/
theorem cheaper (ha : 0 < a) (hb : 0 < b) (he : a + b < E)
    (hs : (a * r - E * p).natAbs = 1) (hd : a * q - b * p ≠ 0)
    (drop : Drop h (combine c m p a) (combine c m r E)) :
    cost h (combine c m p a) < cost h (combine c m q b) := by
  let D := a * q - b * p
  let K := E * q - b * r
  let δ := a * r - E * p
  let U := combine c m p a
  let W := combine c m q b
  let Y := combine c m r E
  have hK : (K - 2 * D).natAbs + 2 ≤ K.natAbs :=
    gap ha hb he hd hs (by unfold K; ring)
  have h₁ : K.natAbs * cost h U ≤ D.natAbs * cost h Y + cost h W := by
    have ht := triangle (w := U) (u := Y) (v := W) (k := K) (d := D) (e := -δ) h (by
      intro i
      simp only [U, W, Y, D, K, δ, combine]
      ring)
    rwa [Int.natAbs_neg, show δ.natAbs = 1 from hs, one_mul] at ht
  have h₂ : D.natAbs * cost h (Y - U - U) ≤ (K - 2 * D).natAbs * cost h U + cost h W := by
    have ht := triangle (w := Y - U - U) (u := U) (v := W)
      (k := D) (d := K - 2 * D) (e := δ) h (by
        intro i
        simp only [U, W, Y, D, K, δ, combine, Pi.sub_apply]
        ring)
    rwa [show δ.natAbs = 1 from hs, one_mul] at ht
  have h₃ : D.natAbs * cost h Y < D.natAbs * cost h (Y - U - U) :=
    Nat.mul_lt_mul_of_pos_left drop.two (Int.natAbs_pos.mpr hd)
  have h₄ := Nat.mul_le_mul_right (cost h U) hK
  rw [add_mul] at h₄
  change cost h U < cost h W
  omega

/-- After the sum of their two fixed denominators, distinct Farey
directions cannot both make strict drops, even at different caps. -/
theorem parallel (ha : 0 < a) (hb : 0 < b) (he : a + b < E) (hf : a + b < F)
    (hs : (a * r - E * p).natAbs = 1) (ht : (b * s - F * q).natAbs = 1)
    (du : Drop h (combine c m p a) (combine c m r E))
    (dw : Drop h (combine c m q b) (combine c m s F)) : a * q - b * p = 0 := by
  by_contra hd
  exact (cheaper ha hb he hs hd du).not_ge (cheaper hb ha (by omega) ht (by omega) dw).le

private lemma denominator (ha : 0 < a) (hb : 0 < b)
    (hs : (a * r - E * p).natAbs = 1) (hd : a * q - b * p = 0) : a ≤ b := by
  have he : b * (a * r - E * p) = a * (b * r - E * q) := by
    calc
      _ = a * (b * r - E * q) + E * (a * q - b * p) := by ring
      _ = _ := by rw [hd, mul_zero, add_zero]
  have hh := congrArg Int.natAbs he
  rw [Int.natAbs_mul, hs, mul_one, Int.natAbs_mul] at hh
  have hk : 1 ≤ (b * r - E * q).natAbs := by
    by_contra! h
    rw [show (b * r - E * q).natAbs = 0 by omega, mul_zero] at hh
    omega
  have := Nat.mul_le_mul_left a.natAbs hk
  omega

private lemma opposite (ha : 0 < a) (he : 2 * a ≤ E + F)
    (hy : Drop h u y) (hz : ∀ i, a * (y i + z i) = (E + F) * u i) :
    cost h y < cost h z := by
  by_contra! hle
  have h₁ := triangle (w := y - u - u) (u := y) (v := z)
    (k := E + F) (d := E + F - 2 * a) (e := -(2 * a)) h (by
      intro i
      simp only [Pi.sub_apply]
      calc
        _ = (E + F) * y i - 2 * ((E + F) * u i) := by ring
        _ = _ := by rw [← hz i]; ring)
  have h₂ := Nat.mul_le_mul_left (-(2 * a)).natAbs hle
  have h₃ := Nat.mul_lt_mul_of_pos_left hy.two (show 0 < (E + F).natAbs by omega)
  have h₄ : (E + F - 2 * a).natAbs + (-(2 * a)).natAbs = (E + F).natAbs := by omega
  have h₅ := congrArg (· * cost h y) h₄
  rw [add_mul] at h₅
  omega

/-- Late improving runs have identical fixed columns, lie on the same side,
and visit the same arithmetic progression of moving denominators. -/
theorem common_grid (ha : 0 < a) (hb : 0 < b) (he : a + b < E) (hf : a + b < F)
    (hs : (a * r - E * p).natAbs = 1) (ht : (b * s - F * q).natAbs = 1)
    (du : Drop h (combine c m p a) (combine c m r E))
    (dw : Drop h (combine c m q b) (combine c m s F)) :
    a = b ∧ p = q ∧ a * r - E * p = b * s - F * q ∧ a ∣ E - F := by
  have hd := parallel ha hb he hf hs ht du dw
  have hab := (denominator ha hb hs hd).antisymm (denominator (q := p) hb ha ht (by omega))
  subst b
  have hpq := mul_left_cancel₀ ha.ne' (show a * p = a * q by omega)
  subst q
  have side : a * r - E * p = a * s - F * p := by
    by_contra hn
    have hu : ∀ i, a * (combine c m r E i + combine c m s F i) = (E + F) * combine c m p a i := by
      intro i
      have hx : a * (r + s) = (E + F) * p := by rw [mul_add, add_mul]; omega
      simp only [combine]
      calc
        _ = (a * (r + s)) * c i + (E + F) * (a * m i) := by ring
        _ = _ := by rw [hx]; ring
    have hu' : ∀ i, a * (combine c m s F i + combine c m r E i) = (E + F) * combine c m p a i :=
      fun i => by rw [add_comm (combine c m s F i)]; exact hu i
    have hu₁ := opposite ha (show 2 * a ≤ E + F by omega) du hu
    exact hu₁.not_ge (opposite ha (show 2 * a ≤ E + F by omega) dw hu').le
  refine ⟨rfl, rfl, side, ?_⟩
  have heq : (E - F) * (a * r - E * p) = a * (E * s - F * r) := by
    calc
      _ = a * (E * s - F * r) + E * ((a * r - E * p) - (a * s - F * p)) := by ring
      _ = _ := by rw [side, sub_self, mul_zero, add_zero]
  rcases show a * r - E * p = 1 ∨ a * r - E * p = -1 by omega with hp | hp
  · rw [hp, mul_one] at heq
    exact ⟨_, heq⟩
  · rw [hp, mul_neg_one] at heq
    exact ⟨-(E * s - F * r), by rw [mul_neg, ← heq, neg_neg]⟩

/-- Once both runs are late, taking the last available denominator below
one common cap gives exactly the same pair of coefficient columns. -/
theorem same_last {R : ℤ} (ha : 0 < a) (hb : 0 < b) (he : a + b < E) (hf : a + b < F)
    (le : E ≤ R ∧ R < E + a) (lf : F ≤ R ∧ R < F + b)
    (hs : (a * r - E * p).natAbs = 1) (ht : (b * s - F * q).natAbs = 1)
    (du : Drop h (combine c m p a) (combine c m r E))
    (dw : Drop h (combine c m q b) (combine c m s F)) :
    a = b ∧ p = q ∧ E = F ∧ r = s := by
  obtain ⟨rfl, rfl, hδ, hd⟩ := common_grid ha hb he hf hs ht du dw
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  have hef : E = F := by omega
  subst F
  exact ⟨rfl, rfl, rfl, mul_left_cancel₀ ha.ne' (by omega)⟩

/-- If a run has any later strict improvement, the primary is strictly
cheaper than its sibling at every earlier moving denominator above a.
The comparison concerns their products, independently of replay feasibility. -/
theorem primary_before (ha : 0 < a) (he : a < E) (hf : E < F)
    (hs : (a * r - E * p).natAbs = 1) (ht : (a * s - F * p).natAbs = 1)
    (dw : Drop h (combine c m p a) (combine c m s F)) :
    let U := combine c m p a
    let Y := combine c m r E
    cost h U * cost h Y < cost h (Y - U) * cost h Y := by
  intro U Y
  have hd : a * (r - p) - (E - a) * p ≠ 0 := by rw [mul_sub, sub_mul]; omega
  have hl : cost h U < cost h (Y - U) := by
    have eq : Y - U = combine c m (r - p) (E - a) := by
      funext i
      simp only [U, Y, combine, Pi.sub_apply]
      ring
    rw [eq]
    exact cheaper ha (by omega) (by omega) ht hd dw
  have hpos : 0 < cost h Y := by
    have hm := triangle (k := 1) (d := 1) (e := -1) (w := Y - U) (u := Y) (v := U) h
      (by intro i; simp [sub_eq_add_neg])
    change 1 * cost h (Y - U) ≤ 1 * cost h Y + 1 * cost h U at hm
    omega
  exact Nat.mul_lt_mul_of_pos_right hl hpos

/-- A late drop at which the sibling even ties the primary rules out
any later drop from another run with small enough fixed denominator. -/
theorem no_return (ha : 0 < a) (hb : 0 < b) (he : a + b < E) (hf : E < F)
    (hs : (a * r - E * p).natAbs = 1) (ht : (b * s - F * q).natAbs = 1)
    (du : Drop h (combine c m p a) (combine c m r E))
    (dw : Drop h (combine c m q b) (combine c m s F)) :
    let U := combine c m p a
    let Y := combine c m r E
    cost h U * cost h Y < cost h (Y - U) * cost h Y := by
  obtain ⟨rfl, rfl, _, _⟩ := common_grid ha hb he (he.trans hf) hs ht du dw
  exact primary_before ha (by omega) hf hs ht dw

/-- Equality is possible at the sum of the fixed denominators.
The two unit-denominator columns have costs three and two, their mediant one. -/
theorem sharp :
    let c : Vector4 := ![3, -2, 0, 0]
    let m : Vector4 := ![-2, 1, 0, 0]
    let h : Fin 4 → ℕ := fun _ => 1
    FourLogMinors.content c m = 1 ∧
    Drop h (combine c m 0 1) (combine c m 1 2) ∧
    Drop h (combine c m 1 1) (combine c m 1 2) := by
  unfold Drop
  decide

end Max.Arithmetic.FourLogCapSwitch
