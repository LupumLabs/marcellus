import Max.Arithmetic.FourLogShear

/-!
. If three swaps succeed in a row, the first one cuts the cost
by more than half. Only the final two swaps can fail to halve it.
The argument uses no initial ordering or positivity of weights.
-/

namespace Max.Arithmetic.FourLogContraction

open FourLogProjection FourLogDescent FourLogShear

set_option autoImplicit false

variable {h : Fin 4 → ℕ} {u v w z q : Vector4}

private lemma triangle {k a b : ℤ} (h : Fin 4 → ℕ)
    (he : ∀ i, k * w i = a * u i + b * v i) :
    k.natAbs * cost h w ≤ a.natAbs * cost h u + b.natAbs * cost h v := by
  have each (i) : k.natAbs * ((w i).natAbs * h i) ≤
      a.natAbs * ((u i).natAbs * h i) + b.natAbs * ((v i).natAbs * h i) := by
    have hh := Int.natAbs_add_le (a * u i) (b * v i)
    rw [← he i, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at hh
    simpa only [add_mul, mul_assoc] using Nat.mul_le_mul_right (h i) hh
  unfold cost
  linarith only [each 0, each 1, each 2, each 3]

private lemma diagonal (hw : w = combine u v (shear h u v) 1) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : cost h w ≤ cost h (combine w u s 1) := by
  have hh := shear_min h u v (shear h u v + s)
  have he : combine w u s 1 = fun i => s * combine u v (shear h u v + s) 1 i := by
    rw [hw]
    funext i
    rcases hs with rfl | rfl <;> simp only [combine] <;> ring
  rw [← hw] at hh
  rw [he]
  rcases hs with rfl | rfl <;> simpa [cost] using hh

/-- If the middle shear is 2s for s = ±1 and the next shear is c, then
q = c u + (1 + 2sc) w. When sc is nonnegative this identity forces a
halving directly. Otherwise c (u + s w) = q - (1 + sc) w would contradict
the first shear's diagonal test. -/
private lemma middle_two {s c : ℤ} (hs : s = 1 ∨ s = -1)
    (hd : cost h w ≤ cost h (combine w u s 1))
    (he : ∀ i, q i = c * u i + (1 + 2 * s * c) * w i)
    (hq : cost h q < cost h w) : 2 * cost h w < cost h u := by
  rcases le_or_gt 0 (s * c) with hc | hc
  · have he' (i) : (1 + 2 * s * c) * w i = 1 * q i + (-c) * u i := by rw [he]; ring
    have hh := triangle h he'
    have habs : (1 + 2 * s * c).natAbs = 1 + 2 * c.natAbs := by
      rcases hs with rfl | rfl <;> simp at hc ⊢ <;> omega
    rw [habs, Int.natAbs_neg, Int.natAbs_one, one_mul] at hh
    by_contra! hn
    linarith only [hh, hq, Nat.mul_le_mul_left c.natAbs hn]
  · have he' (i) : c * combine w u s 1 i = 1 * q i + (-(1 + s * c)) * w i := by
      rw [he, combine]
      ring
    have hh := triangle h he'
    have habs : (1 + s * c).natAbs + 1 = c.natAbs := by
      rcases hs with rfl | rfl <;> simp at hc ⊢ <;> omega
    rw [Int.natAbs_neg, Int.natAbs_one, one_mul] at hh
    have hle := Nat.mul_le_mul_left c.natAbs hd
    rw [← habs] at hh hle
    linarith only [hh, hq, hle]

/-- In three consecutive strict drops, the first new column already
costs less than half the original first column. -/
theorem three_swaps (hw : w = combine u v (shear h u v) 1)
    (hz : z = combine w u (shear h w u) 1)
    (hq : q = combine z w (shear h z w) 1)
    (dw : cost h w < cost h u) (dz : cost h z < cost h w) (dq : cost h q < cost h z) :
    2 * cost h w < cost h u := by
  let b := shear h w u
  let c := shear h z w
  have hb : 2 ≤ b.natAbs := by
    by_contra! hn
    rcases (show b = 0 ∨ b = 1 ∨ b = -1 by omega) with hzero | hs
    · change z = combine w u b 1 at hz
      rw [hzero, show combine w u 0 1 = u by funext i; simp [combine]] at hz
      rw [hz] at dz
      omega
    exact (not_lt_of_ge (diagonal hw hs)) (hz ▸ dz)
  rcases hb.eq_or_lt with htwo | hlarge
  · obtain ⟨s, hs, he⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ b = 2 * s := by
      rcases (show b = 2 ∨ b = -2 by omega) with h | h
      · exact ⟨1, .inl rfl, by omega⟩
      · exact ⟨-1, .inr rfl, by omega⟩
    apply middle_two (c := c) hs (diagonal hw hs) _ (dq.trans dz)
    intro i
    change q = combine z w c 1 at hq
    change z = combine w u b 1 at hz
    rw [hq, hz, he]
    simp only [combine]
    ring
  -- For |b| ≥ 3, the triangle inequality gives 3 C(w) ≤ C(z) + C(u).
  have he (i) : b * w i = 1 * z i + (-1) * u i := by
    change z = combine w u b 1 at hz
    rw [hz, combine]
    ring
  have hh := triangle h he
  simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at hh
  have h3 := Nat.mul_le_mul_right (cost h w) (show 3 ≤ b.natAbs by omega)
  omega

private lemma second_cost (n : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let h : Fin 4 → ℕ := fun _ => 1
    let d : ℤ := n + 2
    let u : Vector4 := ![2 * d, 0, 0, 0]
    let w : Vector4 := ![s * d, n, 0, 0]
    cost h (combine w u (shear h w u) 1) = 2 * n := by
  intro h d u w
  have he (k : ℤ) : cost h (combine w u k 1) =
      (k * s + 2).natAbs * (n + 2) + k.natAbs * n := by
    have ht : k * (s * d) + 2 * d = (k * s + 2) * d := by ring
    have hd : d.natAbs = n + 2 := by unfold d; omega
    simp [cost, combine, w, u, h, ht, Int.natAbs_mul, hd]
  have hl (k : ℤ) : 2 * n ≤ cost h (combine w u k 1) := by
    rw [he]
    have hsum : 2 ≤ (k * s + 2).natAbs + k.natAbs := by
      rcases hs with rfl | rfl <;> simp <;> omega
    rw [mul_add, add_right_comm]
    exact (Nat.mul_le_mul_right n hsum).trans (by rw [add_mul]; omega)
  refine le_antisymm ((shear_min h w u (-2 * s)).trans ?_) (hl _)
  rw [he]
  rcases hs with rfl | rfl <;> simp

/-- Two successful swaps alone give no uniform contraction factor,
even for ordered columns and unit weights. Each cost drops by just two. -/
theorem two_swaps_slow (n : ℕ) :
    let h : Fin 4 → ℕ := fun _ => 1
    let d : ℤ := n + 2
    let u : Vector4 := ![2 * d, 0, 0, 0]
    let v : Vector4 := ![3 * d, n, 0, 0]
    let w := combine u v (shear h u v) 1
    let z := combine w u (shear h w u) 1
    cost h u ≤ cost h v ∧ cost h u = 2 * n + 4 ∧
      cost h w = 2 * n + 2 ∧ cost h z = 2 * n := by
  intro h d u v w z
  let k := shear h u v
  have hc (j : ℤ) : cost h (combine u v j 1) =
      (2 * j + 3).natAbs * (n + 2) + n := by
    have ht : j * (2 * d) + 3 * d = (2 * j + 3) * d := by ring
    have hd : d.natAbs = n + 2 := by unfold d; omega
    simp [cost, combine, u, v, h, ht, Int.natAbs_mul, hd]
  have hm := shear_min h u v (-1)
  rw [hc, hc] at hm
  have hs : 2 * k + 3 = 1 ∨ 2 * k + 3 = -1 := by
    have he : (2 * k + 3).natAbs ≤ 1 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n + 2 by omega)
      exact Nat.le_of_add_le_add_right hm
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cost, h, u, v, d]; omega
  · simp [cost, h, u, d]; omega
  · change cost h (combine u v k 1) = _
    rw [hc, show (2 * k + 3).natAbs = 1 by omega]
    omega
  · have hw : w = ![(2 * k + 3) * d, n, 0, 0] := by
      funext i
      change combine u v k 1 i = _
      fin_cases i <;> simp [combine, u, v]
      ring
    dsimp only [z]
    rw [hw]
    exact second_cost n _ hs

end Max.Arithmetic.FourLogContraction
