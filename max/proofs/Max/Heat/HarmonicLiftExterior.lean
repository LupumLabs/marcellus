import Max.Heat.HarmonicLiftSeparation

/-!
# Binary probes with one or two free terminals

Keep X at one and Z at zero. Any positive two-edge exterior can hit at
most one word of a given length. Its total conductance can be arbitrary.

Free X as well as Y. Three positive edges to the same binary electrodes
suffice to test any prefix. The only free nodes are X, Y and the original
ladder nodes. Every node must lie on the same dyadic grid.
-/

namespace Max.HarmonicLiftExterior

open HarmonicLiftSeparation

set_option autoImplicit false

/-- Joint grid at X, Y and all internal nodes, with Z grounded. -/
private def Joint (w : List Bool) (x y : ℚ) : Prop :=
  ∃ (k : ℕ) (a b : ℤ), ((2^k : ℤ) : ℚ) * x = a ∧ ((2^k : ℤ) : ℚ) * y = b ∧
    OnGrid (2^k) w (harmonic w x y 0)

private theorem coprime (w : List Bool) (k : ℕ) : IsCoprime (modulus w) (2^k) :=
  (show IsCoprime (5 : ℤ) 2 from Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).pow

/-- Once X and Y are dyadic, extra bits cannot help the internal nodes. -/
private theorem joint_iff (w : List Bool) (x y : ℚ) (k : ℕ) (a b : ℤ)
    (hx : ((2^k : ℤ) : ℚ) * x = a) (hy : ((2^k : ℤ) : ℚ) * y = b) :
    Joint w x y ↔ DyadicLift w a b 0 := by
  rw [dyadic_iff]
  constructor
  · rintro ⟨l, c, d, hc, hd, hg⟩
    rw [grid_iff w x y 0 (2^l) c d 0 hc hd (by simp)] at hg
    apply (coprime w l).dvd_of_dvd_mul_left
    have eq : (2^l : ℤ) * numerator w a b 0 = 2^k * numerator w c d 0 := by
      apply Int.cast_injective (α := ℚ)
      simp only [numerator, Int.cast_mul, Int.cast_add, ← hx, ← hy, ← hc, ← hd]
      ring
    rw [eq]
    exact dvd_mul_of_dvd_right hg _
  · intro hg
    exact ⟨k, a, b, hx, hy, (grid_iff w x y 0 (2^k) a b 0 hx hy (by simp)).mpr hg⟩

private theorem exterior_joint {g h : ℤ} {w : List Bool} (hw : ExteriorLift w g h) :
    ∃ y : ℚ, ((3 + 3 * (w.length : ℤ) + g + h : ℤ) : ℚ) * y = ((3 + g : ℤ) : ℚ) ∧
      Joint w 1 y := by
  obtain ⟨y, s, hs, he, k, b, hb, hg⟩ := hw
  rw [balanced_iff] at hs
  subst s
  exact ⟨y, (exterior_balance _ _ _ _).mp he, k, 2^k, b, mul_one _, hb, hg⟩

/-- No normalization of the conductance sum is required. -/
theorem exterior_unique {g h : ℤ} (hg : 0 < g) (hh : 0 < h) {v w : List Bool}
    (len : v.length = w.length) (hv : ExteriorLift v g h) (hw : ExteriorLift w g h) :
    v = w := by
  obtain ⟨y, ey, gy⟩ := exterior_joint hv
  obtain ⟨z, ez, gz⟩ := exterior_joint hw
  rw [← len] at ez
  have same : z = y := mul_left_cancel₀ (by positivity) (ez.trans ey.symm)
  subst z
  obtain ⟨k, a, b, ha, hb, hg'⟩ := gy
  rw [mul_one, Int.cast_inj] at ha
  subst a
  have hv' := (grid_iff v 1 y 0 (2^k) (2^k) b 0 (mul_one _) hb (by simp)).mp hg'
  rw [joint_iff _ _ _ k (2^k) b (mul_one _) hb, dyadic_iff,
    show modulus w = modulus v by rw [modulus, modulus, len]] at gz
  simp only [numerator, mul_zero, add_zero] at hv' gz
  have unit : IsCoprime (modulus v) b := by
    obtain ⟨r, hr⟩ := hv'
    exact ((coprime v k).add_mul_left_right (-r)).of_isCoprime_of_dvd_right
      ⟨-code v, by linarith⟩
  apply (code_separates len).mp
  apply unit.dvd_of_dvd_mul_right
  rw [sub_mul]
  simpa only [add_sub_add_left_eq_sub] using dvd_sub hv' gz

/-- Exterior edges from one to X, X to ground, and Y to ground. -/
structure Divider where
  source : ℤ
  sink : ℤ
  shunt : ℤ
  source_pos : 0 < source
  sink_pos : 0 < sink
  shunt_pos : 0 < shunt

/-- Kirchhoff balance uses the actual ladder currents at both free ports. -/
def Lift (d : Divider) (w : List Bool) : Prop :=
  ∃ (x y : ℚ) (s : State w), Balanced w x y 0 s ∧
    (current w x y 0 s).1 + d.source * (x - 1) + d.sink * x = 0 ∧
    (current w x y 0 s).2.1 + d.shunt * y = 0 ∧
    ∃ (k : ℕ) (a b : ℤ), ((2^k : ℤ) : ℚ) * x = a ∧ ((2^k : ℤ) : ℚ) * y = b ∧
      OnGrid (2^k) w s

private def Rows (n : ℕ) (d : Divider) (x y : ℚ) : Prop :=
  (d.source + d.sink + 6 : ℚ) * x - 3 * y = d.source ∧
    (3 + 3 * n + d.shunt : ℚ) * y = 3 * x

private theorem lift_iff (d : Divider) (w : List Bool) :
    Lift d w ↔ ∃ x y, Rows w.length d x y ∧ Joint w x y := by
  simp only [Lift, balanced_iff, exists_eq_left, current_harmonic, response, Rows, Joint]
  refine exists_congr fun x => exists_congr fun y => ?_
  rw [and_assoc]
  exact and_congr (by constructor <;> intro h <;> linarith)
    (and_congr_left' (by constructor <;> intro h <;> linarith))

private theorem rows_unique {n : ℕ} {d : Divider} {x y x' y' : ℚ}
    (h : Rows n d x y) (h' : Rows n d x' y') : x = x' ∧ y = y' := by
  let a := (d.source + d.sink + 6 : ℚ)
  let b := (3 + 3 * n + d.shunt : ℚ)
  have det : 0 < a * b - 9 := by
    have ha : 6 < a := by
      unfold a
      linarith [show (0 : ℚ) < d.source by exact_mod_cast d.source_pos,
        show (0 : ℚ) < d.sink by exact_mod_cast d.sink_pos]
    have hb : 3 < b := by
      unfold b
      linarith [show (0 : ℚ) < d.shunt by exact_mod_cast d.shunt_pos, Nat.cast_nonneg (α := ℚ) n]
    nlinarith
  have elim {u v : ℚ} (e : Rows n d u v) : (a * b - 9) * v = 3 * d.source := by
    change a * u - 3 * v = d.source ∧ b * v = 3 * u at e
    linear_combination 3 * e.1 + a * e.2
  have eq := mul_left_cancel₀ det.ne' ((elim h).trans (elim h').symm)
  subst y'
  exact ⟨by linarith [h.2, h'.2], rfl⟩

private theorem drive_of_rows {d : Divider} {x y : ℚ} {k : ℕ} {a b : ℤ}
    {w : List Bool} (h : Rows w.length d x y)
    (hx : ((2^k : ℤ) : ℚ) * x = a) (hy : ((2^k : ℤ) : ℚ) * y = b) :
    Lift d w ↔ DyadicLift w a b 0 := by
  rw [lift_iff, ← joint_iff _ x y k a b hx hy]
  constructor
  · rintro ⟨x', y', h', hg⟩
    obtain ⟨rfl, rfl⟩ := rows_unique h h'
    exact hg
  · exact fun hg => ⟨x, y, h, hg⟩

/-- At a fixed length, one integer drive simulates every nonempty test.
An empty test is possible even at length zero, unlike an integer drive. -/
theorem divider_drive (n : ℕ) (d : Divider) :
    (∃ a b c : ℤ, ∀ v : List Bool, v.length = n → (Lift d v ↔ DyadicLift v a b c)) ∨
      (∀ v : List Bool, v.length = n → ¬ Lift d v) := by
  by_cases hit : ∃ w : List Bool, w.length = n ∧ Lift d w
  · obtain ⟨w, hw, hit⟩ := hit
    obtain ⟨x, y, h, k, a, b, hx, hy, _⟩ := (lift_iff _ _).mp hit
    exact Or.inl ⟨a, b, 0, fun v hv =>
      drive_of_rows (by rw [hv, ← hw]; exact h) hx hy⟩
  · exact Or.inr fun v hv hv' => hit ⟨v, hv, hv'⟩

private theorem code_append (u v : List Bool) :
    code (u ++ v) = code u + modulus u * code v := by
  induction u with
  | nil => simp [code, modulus]
  | cons t u ih =>
    simp only [List.cons_append, code, ih, modulus, List.length_cons, pow_succ]
    ring

private theorem code_prefix (p w : List Bool) (le : p.length ≤ w.length) :
    modulus p ∣ code w - code p ↔ w.take p.length = p := by
  let u := w.take p.length
  have len : u.length = p.length := by simp [u, List.length_take, le]
  have same : modulus u = modulus p := by rw [modulus, len, modulus]
  have split : code w - code p = code u - code p + modulus p * code (w.drop p.length) := by
    have e := code_append u (w.drop p.length)
    rw [same, show u ++ w.drop p.length = w from List.take_append_drop _ _] at e
    linarith
  rw [split, dvd_add_left (dvd_mul_right _ _), ← same, code_separates len]

/-- A positive odd voltage ratio encoding the negated prefix. -/
private theorem ratio (n : ℕ) (p : List Bool) :
    ∃ r : ℤ, n + 1 < r ∧ r ≤ (2 * n + 7) * modulus p ∧
      IsCoprime r 2 ∧ modulus p ∣ r + code p := by
  have h : 0 < modulus p := pow_pos (by decide) _
  obtain ⟨u, v, uv⟩ := coprime p 1
  rw [pow_one] at uv
  let b : ℤ := 2 * n + 5
  let t := -(b + code p) * v
  let r := b + 2 * (t % modulus p)
  have lo := Int.emod_nonneg t h.ne'
  have hi := Int.emod_lt_of_pos t h
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · unfold r b
    omega
  · unfold r b
    nlinarith [Int.natCast_nonneg n]
  · exact ⟨1, -(n + 2 + t % modulus p), by unfold r b; ring⟩
  · refine ⟨(b + code p) * u - 2 * (t / modulus p), ?_⟩
    unfold r
    rw [Int.emod_def]
    unfold t
    linear_combination -(b + code p) * uv

private theorem power_bound (n : ℕ) :
    7 * (2 * (n : ℤ) + 7) * 5^n < 2^(4 * n + 6) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 4 * (n + 1) + 6 = 4 * n + 6 + 4 by omega,
      pow_add (2 : ℤ) (4 * n + 6) 4, pow_succ (5 : ℤ), Int.natCast_succ]
    nlinarith [pow_pos (by decide : (0 : ℤ) < 5) n, Int.natCast_nonneg n]

/-- With M = 5^(n−|p|) the voltages rM/D and M/D leave exactly |p| digits. -/
private theorem scaled_test (p w : List Bool) (le : p.length ≤ w.length)
    {r : ℤ} (hr : modulus p ∣ r + code p) :
    let m := (5 : ℤ) ^ (w.length - p.length)
    DyadicLift w (r * m) m 0 ↔ w.take p.length = p := by
  intro m
  have pos : 0 < m := pow_pos (by decide) _
  have e : modulus w = m * modulus p := by
    rw [modulus, modulus, show m = 5 ^ (w.length - p.length) from rfl, ← pow_add,
      Nat.sub_add_cancel le]
  rw [dyadic_iff, e, numerator, mul_zero, add_zero,
    show r * m + code w * m = m * ((r + code p) + (code w - code p)) by ring,
    mul_dvd_mul_iff_left pos.ne', dvd_add_right hr, code_prefix p w le]

/-- Choose the source current by solving tD ≡ −3 mod r. Then the two
free port rows hold with integer conductances, all smaller than D. -/
private theorem realize (n k : ℕ) (r m : ℤ) (hm : 0 < m) (hr : n + 1 < r)
    (odd : IsCoprime r 2) (large : r * (m + 6) < 2^k) :
    ∃ d : Divider, d.source < 2^k ∧ d.sink < 2^k ∧ d.shunt < 2^k ∧
      ∀ w : List Bool, w.length = n → (Lift d w ↔ DyadicLift w (r * m) m 0) := by
  let D := (2 : ℤ)^k
  have rp : 0 < r := by omega
  have dp : 0 < D := pow_pos (by decide) _
  obtain ⟨u, v, uv⟩ := odd.pow_right (n := k)
  let e := -3 * v - 1
  let t := 1 + e % r
  let q := 3 * u - D * (e / r)
  have tp : 1 ≤ t := le_add_of_nonneg_right (Int.emod_nonneg _ rp.ne')
  have tr : t ≤ r := by
    unfold t
    have := Int.emod_lt_of_pos e rp
    omega
  have eq : r * q = t * D + 3 := by
    unfold q t
    rw [Int.emod_def]
    unfold e D
    linear_combination 3 * uv
  have hp : 0 < m * t := mul_pos hm (by omega)
  have hq : 0 < q - m * t - 6 := by
    apply pos_of_mul_pos_right _ rp.le
    change r * (m + 6) < D at large
    linarith [mul_le_mul_of_nonneg_left tp rp.le,
      mul_lt_mul_of_pos_right large (show 0 < t by omega)]
  let d : Divider := ⟨m * t, q - m * t - 6, 3 * (r - 1 - n), hp, hq, by omega⟩
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · change m * t < D
    change r * (m + 6) < D at large
    linarith [mul_le_mul_of_nonneg_left tr hm.le]
  · change q - m * t - 6 < D
    apply (mul_lt_mul_iff_right₀ rp).mp
    linarith [mul_le_mul_of_nonneg_right tr dp.le, mul_pos rp hp]
  · change 3 * (r - 1 - n) < 2^k
    linarith [mul_pos rp hm, Int.natCast_nonneg n]
  intro w hw
  have dn : (D : ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  let x := ((r * m : ℤ) : ℚ) / D
  let y := (m : ℚ) / D
  have hx : (D : ℚ) * x = ((r * m : ℤ) : ℚ) := mul_div_cancel₀ _ dn
  have hy : (D : ℚ) * y = m := mul_div_cancel₀ _ dn
  refine drive_of_rows (k := k) ?_ hx hy
  rw [hw, Rows]
  have xrow : (d.source + d.sink + 6) * (r * m) - 3 * m = D * d.source := by
    dsimp [d]
    linear_combination m * eq
  have yrow : (3 + 3 * n + d.shunt) * m = 3 * (r * m) := by
    dsimp [d]
    ring
  rw [← Int.cast_inj (α := ℚ)] at xrow yrow
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat] at xrow yrow hx
  constructor
  · apply mul_left_cancel₀ dn
    rw [mul_sub, mul_left_comm (D : ℚ) _ x, mul_left_comm (D : ℚ) _ y, hx, hy]
    exact xrow
  · apply mul_left_cancel₀ dn
    rw [mul_left_comm (D : ℚ) _ y, mul_left_comm (D : ℚ) _ x, hx, hy]
    exact yrow

/-- Each conductance needs at most 4n+6 bits, uniformly in prefix length. -/
theorem bounded_divider_selects (n : ℕ) (p : List Bool) (hp : p.length ≤ n) :
    ∃ d : Divider, d.source < 2^(4*n+6) ∧ d.sink < 2^(4*n+6) ∧ d.shunt < 2^(4*n+6) ∧
      ∀ v : List Bool, v.length = n → (Lift d v ↔ v.take p.length = p) := by
  obtain ⟨r, hr, bound, odd, test⟩ := ratio n p
  let m := (5 : ℤ) ^ (n - p.length)
  have hm : 0 < m := pow_pos (by decide) _
  have size : r * (m + 6) < 2^(4*n+6) := by
    calc
      _ ≤ ((2 * n + 7 : ℤ) * modulus p) * (7 * m) :=
        mul_le_mul bound (by omega) (by omega) (by omega)
      _ = 7 * (2 * n + 7 : ℤ) * 5^n := by
        have e : modulus p * m = 5^n := by
          unfold modulus m
          rw [← pow_add, Nat.add_sub_of_le hp]
        rw [← e]
        ring
      _ < _ := power_bound n
  obtain ⟨d, h₁, h₂, h₃, select⟩ := realize _ _ _ _ hm hr odd size
  refine ⟨d, h₁, h₂, h₃, fun v hv => (select v hv).trans ?_⟩
  simpa only [hv] using scaled_test p v (hv.symm ▸ hp) test

/-- One fixed binary drive and three edges implement any prefix test. -/
theorem divider_selects (n : ℕ) (p : List Bool) (hp : p.length ≤ n) :
    ∃ d : Divider, ∀ v : List Bool, v.length = n → (Lift d v ↔ v.take p.length = p) := by
  obtain ⟨d, _, _, _, select⟩ := bounded_divider_selects n p hp
  exact ⟨d, select⟩

end Max.HarmonicLiftExterior
