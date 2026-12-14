import Max.Arithmetic.FourLogWordBounds

/-!. A sharp gap between exact and signed-word reconstruction. -/

namespace Max.Arithmetic.FourLogWidth

open FourLogProjection FourLogDescent FourLogMinors FourLogProducer

set_option autoImplicit false

def weights : Fin 4 → ℕ := fun _ => 1
def axis : Vector4 := ![0, 1, -2, 0]
def skew (n : ℕ) : Vector4 := ![1, -(n : ℤ), 0, 0]
def target (n : ℕ) : Vector4 := ![-2, 2 * (n : ℤ) - 3, 6, 0]

/-- Membership in the rational plane, with denominators cleared. -/
def InFamily (n : ℕ) (z : Vector4) : Prop :=
  ∃ m t k : ℤ, m ≠ 0 ∧ ∀ i, m * z i = combine axis (skew n) t k i

variable {n : ℕ} {u v : Vector4} {x y : ℤ}

theorem inverse (n : ℕ) :
    LeftInverse axis (skew n) ![(n : ℤ), 1, 0, 0] ![1, 0, 0, 0] := by
  constructor <;> simp [axis, skew, dot]

theorem InFamily.integral (hu : InFamily n u) :
    ∃ t k, u = combine axis (skew n) t k := by
  obtain ⟨m, t, k, hm, he⟩ := hu
  exact ⟨_, _, (inverse n).saturated u hm he⟩

theorem costs (t k : ℤ) (n : ℕ) :
    cost weights (combine axis (skew n) t k) =
      k.natAbs + (t - k * n).natAbs + t.natAbs * 2 := by
  simp [cost, weights, axis, skew, combine, Int.natAbs_mul, sub_eq_add_neg]

/-- The spare term forces a zero shear at the least transverse cost. -/
theorem transverse (t k : ℤ) (n : ℕ) :
    k.natAbs * (n + 1) + t.natAbs ≤ cost weights (combine axis (skew n) t k) := by
  have h := Int.natAbs_sub_le t (t - k * n)
  rw [sub_sub_cancel, Int.natAbs_mul, Int.natAbs_natCast] at h
  rw [costs, Nat.mul_add, Nat.mul_one]
  omega

private lemma short (hn : 3 ≤ n) (hu : InFamily n u) (hz : u ≠ 0) :
    3 ≤ cost weights u ∧ (cost weights u ≤ 3 → u = axis ∨ u = -axis) := by
  obtain ⟨t, k, rfl⟩ := hu.integral
  by_cases hk : k = 0
  · subst k
    have ht : t ≠ 0 := by
      intro he
      apply hz
      funext i
      simp [he, combine]
    rw [costs]
    simp only [zero_mul, sub_zero, Int.natAbs_zero]
    refine ⟨by omega, fun h => ?_⟩
    rcases show t = 1 ∨ t = -1 by omega with rfl | rfl
    · left; funext i; simp [combine]
    · right; funext i; simp [combine]
  have h := transverse t k n
  have hm := Nat.mul_le_mul_right (n + 1) (Int.natAbs_pos.mpr hk)
  omega

private lemma long (hv : InFamily n v) (hz : v 0 ≠ 0) :
    n + 1 ≤ cost weights v ∧ (cost weights v ≤ n + 1 → v = skew n ∨ v = -skew n) := by
  obtain ⟨t, k, rfl⟩ := hv.integral
  have hk : k ≠ 0 := by simpa [axis, skew, combine] using hz
  have h := transverse t k n
  have hm := Nat.mul_le_mul_right (n + 1) (Int.natAbs_pos.mpr hk)
  refine ⟨by omega, fun hc => ?_⟩
  have h1 : k.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right (by omega) (show 0 < n + 1 by omega)
  have ht : t = 0 := by omega
  rcases show k = 1 ∨ k = -1 by omega with rfl | rfl
  · left; funext i; simp [ht, combine]
  · right; funext i; simp [ht, combine]

/-- Orient the pair by putting a transverse column second. No index or
primitivity assumption on the two columns is needed. -/
theorem rigid (hn : 3 ≤ n) (hu : InFamily n u) (hv : InFamily n v)
    (hz : u ≠ 0) (hk : v 0 ≠ 0)
    (cap : cost weights u * cost weights v < 3 * (n + 2)) :
    (u = axis ∨ u = -axis) ∧ (v = skew n ∨ v = -skew n) := by
  obtain ⟨hl, hs⟩ := short hn hu hz
  obtain ⟨ht, hw⟩ := long hv hk
  have hb := (Nat.mul_le_mul_right (cost weights v) hl).trans_lt cap
  refine ⟨hs ?_, hw (by omega)⟩
  by_contra! h
  have := (Nat.mul_le_mul (show 4 ≤ cost weights u by omega) ht).trans_lt cap
  omega

private lemma forced (hn : 3 ≤ n) (hu : InFamily n u) (hv : InFamily n v)
    (hz : u ≠ 0) (hk : v 0 ≠ 0)
    (cap : cost weights u * cost weights v < 3 * (n + 2))
    (he : x * u 0 + y * v 0 = -2) : y * v 1 = 2 * (n : ℤ) := by
  obtain ⟨ha, hb⟩ := rigid hn hu hv hz hk cap
  have h0 : u 0 = 0 := by rcases ha with rfl | rfl <;> rfl
  simp only [h0, mul_zero, zero_add] at he
  have h1 : v 1 = v 0 * -(n : ℤ) := by
    rcases hb with rfl | rfl <;> simp [skew]
  rw [h1, ← mul_assoc, he]
  ring

/-- The first coordinate already forces one of the second-coordinate
multiplications. Arbitrary signs, column order and exponents are allowed. -/
theorem forced_product (hn : 3 ≤ n) (hu : InFamily n u) (hv : InFamily n v)
    (huz : u ≠ 0) (hvz : v ≠ 0)
    (cap : cost weights u * cost weights v < 3 * (n + 2))
    (he : target n = combine u v x y) :
    x * u 1 = 2 * (n : ℤ) ∨ y * v 1 = 2 * (n : ℤ) := by
  have h : x * u 0 + y * v 0 = -2 := congrFun he.symm 0
  by_cases hk : v 0 = 0
  · have hu0 : u 0 ≠ 0 := by intro h0; simp [hk, h0] at h
    exact .inl (forced hn hv hu hvz hu0 (by rw [mul_comm]; exact cap) (by rw [add_comm]; exact h))
  exact .inr (forced hn hu hv huz hk cap h)

def N : ℕ := 2 ^ 126
def J : ℕ := 3 * (N + 1)
def original : Terms := ⟨axis, skew N, -3, -2⟩

/-- All data fit. The exact witness even has a word-sized integral left inverse. -/
theorem feasible :
    (∀ i, fits (target N i) ∧ 0 < weights i ∧ weights i < 2 ^ 128) ∧
    3 < (2 : ℕ) ^ 128 ∧ J < 2 ^ 128 ∧
    original.relation = target N ∧ Primitive (target N) ∧
    (∀ i, fits (original.u i) ∧ fits (original.v i)) ∧
    fits original.x ∧ fits original.y ∧
    0 < original.x.natAbs ∧ 0 < original.y.natAbs ∧
    max original.x.natAbs original.y.natAbs ≤ 3 ∧
    Nat.Coprime original.x.natAbs original.y.natAbs ∧ original.product weights = J ∧
    content original.u original.v = 1 ∧
    ∃ a b, LeftInverse original.u original.v a b ∧ ∀ i, fits (a i) ∧ fits (b i) := by
  have he : original.relation = target N := by funext i; fin_cases i <;> decide
  refine ⟨by decide, by decide, by decide, he, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, content_eq_one_iff.mpr ⟨_, _, inverse N⟩,
    _, _, inverse N, by decide⟩
  rw [← he]
  intro d hd
  exact (inverse N).primitive (x := -3) (y := -2) (by decide) hd

/-- At exponent cap three the least exact product budget is J. -/
theorem exact_threshold (j : ℕ) :
    (∃ s : Terms, InFamily N s.u ∧ InFamily N s.v ∧ content s.u s.v = 1 ∧
      s.relation = target N ∧ 0 < s.x.natAbs ∧ 0 < s.y.natAbs ∧
      max s.x.natAbs s.y.natAbs ≤ 3 ∧ Nat.Coprime s.x.natAbs s.y.natAbs ∧
      s.product weights ≤ j) ↔ J ≤ j := by
  constructor
  · rintro ⟨s, hu, hv, hs, he, _, _, _, _, hj⟩
    obtain ⟨_, _, hi⟩ := content_eq_one_iff.mp hs
    have hu0 : s.u ≠ 0 := by intro hz; have := hi.au; simp [hz, dot] at this
    have hv0 : s.v ≠ 0 := by intro hz; have := hi.bv; simp [hz, dot] at this
    have hn : 3 ≤ N := by decide
    apply le_trans _ hj
    unfold Terms.product
    by_cases hk : s.v 0 = 0
    · have h0 : s.u 0 ≠ 0 := by
        intro hz
        have := congrFun he 0
        simp [Terms.relation, combine, target, hz, hk] at this
      rw [mul_comm]
      exact Nat.mul_le_mul (short hn hv hv0).1 (long hu h0).1
    exact Nat.mul_le_mul (short hn hu hu0).1 (long hv hk).1
  · intro hj
    obtain ⟨_, _, _, he, _, _, _, _, hx, hy, hm, hg, hp, hc, _⟩ := feasible
    exact ⟨original, ⟨1, 1, 0, by decide, by decide⟩, ⟨1, 0, 1, by decide, by decide⟩,
      hc, he, hx, hy, hm, hg, hp.le.trans hj⟩

/-- The overflow persists at budgets J+1 and J+2, even without a cap on
the exponents or a restriction on the certificate of rank. -/
theorem i128_gap (hu : InFamily N u) (hv : InFamily N v) (huz : u ≠ 0) (hvz : v ≠ 0)
    (cap : cost weights u * cost weights v < J + 3)
    (he : target N = combine u v x y) :
    x * u 1 = 2 ^ 127 ∨ y * v 1 = 2 ^ 127 := by
  exact forced_product (by decide : 3 ≤ N) hu hv huz hvz cap he

end Max.Arithmetic.FourLogWidth
