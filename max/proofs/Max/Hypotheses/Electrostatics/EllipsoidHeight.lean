import Max.Hypotheses.Electrostatics.Ellipsoid

/-! # Exact vertical bisection on the balanced graph

Compare two sums of positive square roots by squaring, isolating one
radical, then checking its sign before squaring again. This removes any
precision parameter from sign decisions. Only the enclosure width
depends on the number of bisections.
-/

namespace Max.Hypotheses.Electrostatics.Balanced.Ellipsoid

set_option autoImplicit false

/-- Test whether `sqrt B ≤ d + sqrt A`. -/
def radicalLE (d A B : ℚ) : Bool :=
  if 0 ≤ d then
    decide (B - A - d ^ 2 ≤ 0 ∨ (B - A - d ^ 2) ^ 2 ≤ 4 * d ^ 2 * A)
  else
    decide (0 ≤ A - B - d ^ 2 ∧ 4 * d ^ 2 * B ≤ (A - B - d ^ 2) ^ 2)

theorem radicalLE_iff {d A B : ℚ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : u ^ 2 = A) (hb : v ^ 2 = B) :
    radicalLE d A B = true ↔ v ≤ (d : ℝ) + u := by
  unfold radicalLE
  split
  next hd =>
    have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
    have hr : (2 * (d : ℝ) * u) ^ 2 = 4 * d ^ 2 * (A : ℝ) := by
      rw [← ha]; ring
    have he : v ≤ (d : ℝ) + u ↔ (B : ℝ) - A - d ^ 2 ≤ 2 * (d : ℝ) * u := by
      rw [← sq_le_sq₀ hv (add_nonneg hd' hu)]
      constructor <;> intro h <;> linarith
    rw [he, decide_eq_true_eq]
    have ht : (0 : ℝ) ≤ 2 * (d : ℝ) * u := by positivity
    constructor
    · rintro (h | h)
      · exact le_trans (by exact_mod_cast h) ht
      · apply le_of_sq_le_sq _ ht
        rw [hr]
        exact_mod_cast h
    · intro h
      rcases le_total ((B : ℝ) - A - d ^ 2) 0 with hl | hl
      · left; exact_mod_cast hl
      · right
        have hh := pow_le_pow_left₀ hl h 2
        rw [hr] at hh
        exact_mod_cast hh
  next hd =>
    have hd' : (d : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hd
    have hr : (2 * (-(d : ℝ)) * v) ^ 2 = 4 * d ^ 2 * (B : ℝ) := by
      rw [← hb]; ring
    have he : v ≤ (d : ℝ) + u ↔ 2 * (-(d : ℝ)) * v ≤ (A : ℝ) - B - d ^ 2 := by
      rw [← sub_le_iff_le_add', ← sq_le_sq₀ (sub_nonneg.mpr (hd'.le.trans hv)) hu]
      constructor <;> intro h <;> linarith
    rw [he, decide_eq_true_eq]
    have ht : (0 : ℝ) ≤ 2 * (-(d : ℝ)) * v :=
      mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hd'.le)) hv
    constructor
    · rintro ⟨h, k⟩
      apply le_of_sq_le_sq _ (show (0 : ℝ) ≤ (A : ℝ) - B - d ^ 2 by exact_mod_cast h)
      rw [hr]
      exact_mod_cast k
    · intro h
      have hh := pow_le_pow_left₀ ht h 2
      rw [hr] at hh
      exact ⟨by exact_mod_cast ht.trans h, by exact_mod_cast hh⟩

def sumLE (x y z t : ℚ) : Bool :=
  radicalLE (x + y - (z + t)) (4 * x * y) (4 * z * t)

theorem sumLE_iff {x y z t : ℚ} {X Y Z T : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (ht : 0 ≤ T)
    (ex : X ^ 2 = x) (ey : Y ^ 2 = y) (ez : Z ^ 2 = z) (et : T ^ 2 = t) :
    sumLE x y z t = true ↔ Z + T ≤ X + Y := by
  have h {a b : ℝ} {p q : ℚ} (ha : a ^ 2 = p) (hb : b ^ 2 = q) :
      (2 * a * b) ^ 2 = ((4 * p * q : ℚ) : ℝ) := by
    push_cast
    rw [← ha, ← hb]
    ring
  rw [sumLE, radicalLE_iff (by positivity) (by positivity) (h ex ey) (h ez et),
    ← sq_le_sq₀ (add_nonneg hz ht) (add_nonneg hx hy)]
  push_cast
  constructor <;> intro hh <;> linarith

def nonnegJ (a b c : ℚ) : Bool :=
  sumLE ((((c + a) / 2) ^ 3)⁻¹) ((((c - a) / 2) ^ 3)⁻¹)
    ((((1 - c + b) / 2) ^ 3)⁻¹) ((((1 - c - b) / 2) ^ 3)⁻¹)

theorem nonnegJ_iff {a b c : ℚ} (ha : |a| < c) (hb : |b| < 1 - c) :
    nonnegJ a b c = true ↔ 0 ≤ J (coords a b c) := by
  have h (x : ℚ) (hx : 0 < x) :
      (0 : ℝ) ≤ (x : ℝ) ^ (-3 / 2 : ℝ) ∧
      ((x : ℝ) ^ (-3 / 2 : ℝ)) ^ 2 = (((x ^ 3)⁻¹ : ℚ) : ℝ) := by
    have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx.le
    refine ⟨Real.rpow_nonneg hx' _, ?_⟩
    rw [← Real.rpow_mul_natCast hx',
      show (-3 / 2 : ℝ) * ↑(2 : ℕ) = -↑(3 : ℕ) by norm_num,
      Real.rpow_neg hx', Real.rpow_natCast, Rat.cast_inv, Rat.cast_pow]
  rw [abs_lt] at ha hb
  have h0 := h ((c + a) / 2) (by linarith)
  have h1 := h ((c - a) / 2) (by linarith)
  have h2 := h ((1 - c + b) / 2) (by linarith)
  have h3 := h ((1 - c - b) / 2) (by linarith)
  rw [nonnegJ, sumLE_iff h0.1 h1.1 h2.1 h3.1 h0.2 h1.2 h2.2 h3.2]
  simp [J, coords, sub_sub, sub_nonneg]

private theorem decreasing {a b c d : ℝ} (hc : |a| < c) (hd : |b| < 1 - d) (lt : c < d) :
    J (coords a b d) < J (coords a b c) := by
  rw [abs_lt] at hc hd
  have rev {x y : ℝ} (hx : 0 < x) (hy : x < y) :
      y ^ (-3 / 2 : ℝ) < x ^ (-3 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_neg hx hy (by norm_num)
  simp [J, coords]
  exact sub_lt_sub (sub_lt_sub (add_lt_add
    (rev (by linarith) (by linarith)) (rev (by linarith) (by linarith)))
    (rev (by linarith) (by linarith))) (rev (by linarith) (by linarith))

private theorem nonnegJ_height {a b c : ℚ} (ha : |a| < c) (hb : |b| < 1 - c) :
    nonnegJ a b c = true ↔ (c : ℝ) ≤ height a b := by
  rw [nonnegJ_iff ha hb]
  have ha' : |(a : ℝ)| < c := by exact_mod_cast ha
  have hb' : |(b : ℝ)| < 1 - c := by exact_mod_cast hb
  obtain ⟨hl, hr, he⟩ := graph_iff.mp (graph_height (a := a) (b := b) (by linarith))
  constructor
  · intro h
    exact le_of_not_gt fun lt => (decreasing hl hb' lt).not_ge (he.le.trans h)
  · intro h
    rcases h.eq_or_lt with e | lt
    · rw [e, he]
    · exact he.ge.trans (decreasing ha' hr lt).le

def bisect (a b : ℚ) : ℕ → Span → Span
  | 0, s => s
  | n + 1, s =>
    if nonnegJ a b s.mid then bisect a b n ⟨s.mid, s.hi⟩
    else bisect a b n ⟨s.lo, s.mid⟩

private theorem bisect_covers (a b : ℚ) (steps : ℕ) (s : Span)
    (ha : |a| ≤ s.lo) (hb : s.hi ≤ 1 - |b|) (hl : s.lo < s.hi)
    (hc : s.Covers (height a b)) : (bisect a b steps s).Covers (height a b) := by
  induction steps generalizing s with
  | zero => exact hc
  | succ n ih =>
    have h1 : s.lo < s.mid := by unfold Span.mid; linarith
    have h2 : s.mid < s.hi := by unfold Span.mid; linarith
    have he := nonnegJ_height (ha.trans_lt h1) (b := b) (by linarith)
    rw [bisect]
    split
    next h => exact ih _ (ha.trans h1.le) hb h2 ⟨he.mp h, hc.2⟩
    next h => exact ih _ ha (h2.le.trans hb) h1 ⟨hc.1, le_of_not_ge (mt he.mpr h)⟩

def scalarHeight (steps : ℕ) (a b : ℚ) : Span :=
  if |a| = |b| then Span.point (1/2)
  else bisect a b steps ⟨|a|, 1 - |b|⟩

theorem scalarHeight_covers (steps : ℕ) {a b : ℚ} (hd : |(a : ℝ)| + |(b : ℝ)| < 1) :
    (scalarHeight steps a b).Covers (height a b) := by
  unfold scalarHeight
  split
  next e =>
    have he : |(a : ℝ)| = |(b : ℝ)| := by exact_mod_cast e
    have hg : Graph a b (1/2) := by
      rw [graph_iff]
      refine ⟨by linarith, by linarith, ?_⟩
      rcases abs_eq_abs.mp he with h | h <;>
        simp [J, coords, h] <;> ring_nf
    rw [hg.height_eq, Span.Covers, Span.point]
    norm_num
  next =>
    obtain ⟨ha, hb, _⟩ := graph_iff.mp (graph_height hd)
    apply bisect_covers _ _ _ _ le_rfl le_rfl
    · exact_mod_cast (lt_sub_iff_add_lt.mpr hd)
    · simp only [Span.Covers, Rat.cast_abs, Rat.cast_sub, Rat.cast_one]
      exact ⟨ha.le, by linarith⟩

def heightBounds (steps : ℕ) (a b : Span) : Span :=
  let s := scalarHeight steps a.mid b.mid
  let δ := max a.radius b.radius
  ⟨s.lo - δ, s.hi + δ⟩

def inside (a b : Span) : Bool := decide (a.magnitude + b.magnitude < 1)

theorem mem_diamond {a b : Span} {x y : ℝ} (hd : inside a b) (ha : a.Covers x)
    (hb : b.Covers y) : (x, y) ∈ diamond := by
  rw [inside, decide_eq_true_eq] at hd
  exact (add_le_add ha.abs hb.abs).trans_lt (by exact_mod_cast hd)

theorem heightBounds_covers (steps : ℕ) {a b : Span} {x y : ℝ} (hd : inside a b)
    (ha : a.Covers x) (hb : b.Covers y) :
    (heightBounds steps a b).Covers (height x y) := by
  have hs := scalarHeight_covers steps (a := a.mid) (b := b.mid) (mem_diamond hd ha.mid hb.mid)
  have h := height_lipschitz.dist_le_mul _ (mem_diamond hd ha hb)
    _ (mem_diamond hd ha.mid hb.mid)
  rw [NNReal.coe_one, one_mul, Prod.dist_eq] at h
  have ht := h.trans (max_le_max ha.radius hb.radius)
  rw [Real.dist_eq, abs_le] at ht
  simp only [heightBounds, Span.Covers, Rat.cast_add, Rat.cast_sub, Rat.cast_max]
  constructor <;> linarith [hs.1, hs.2]

def Form.bounds (f : Form) (steps : ℕ) (a b : Span) : Span :=
  f.range a b (heightBounds steps a b)

theorem Form.bounds_covers (f : Form) (steps : ℕ) {a b : Span} {x y : ℝ} (hd : inside a b)
    (ha : a.Covers x) (hb : b.Covers y) :
    (f.bounds steps a b).Covers (restrict f.Q (x, y)) :=
  f.range_covers ha hb (heightBounds_covers steps hd ha hb)

end Max.Hypotheses.Electrostatics.Balanced.Ellipsoid
