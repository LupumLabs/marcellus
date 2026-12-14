import Max.Hypotheses.Electrostatics.SymmetryField
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # No uniform bound in one gap after breaking mirror symmetry

A unit positive charge at height 1 has its partner weakened by any
`u ∈ [d/2,d]` with `0 < d ≤ 1/2`. A much smaller matched pair bounds the gap from below.
Each equatorial shell carries two equal charges proportional to the square
of its radius. Their combined field is large at that radius but small far
above or below it. Separated scales furnish disjoint intervals of roots.

The geometry and the other charges depend on `d` and on the requested
number of roots. The resulting lower bound in a single gap is linear in
the total number of sites.
-/

namespace Max.Hypotheses.Electrostatics.Symmetry.Shells

set_option autoImplicit false
noncomputable section

open Set

/-- There are `n+1` shells, each forcing a rise and a fall in the field. -/
structure Layout where
  n : ℕ
  d : ℝ
  pos : 0 < d
  small : d ≤ 1 / 2

abbrev Space := EuclideanSpace ℝ (Fin 3)

namespace Layout

variable (L : Layout)

def M : ℝ := 256 * (L.n + 1 : ℝ)
def r (k : ℕ) : ℝ := (L.d / 100) / (L.M ^ 2) ^ k
def valley (k : ℕ) := L.r k / L.M
def a := L.r (L.n + 1)

theorem big : 256 ≤ L.M := by unfold M; linarith [Nat.cast_nonneg (α := ℝ) L.n]
theorem M_pos : 0 < L.M := by linarith [L.big]
theorem r_pos (k : ℕ) : 0 < L.r k := by
  have := L.pos
  unfold r
  have hm := L.M_pos
  positivity

theorem r_le (k : ℕ) : L.r k ≤ L.d / 100 :=
  div_le_self (by linarith [L.pos]) (one_le_pow₀ (one_le_pow₀ (by linarith [L.big])))

theorem separated {i j : ℕ} (h : i < j) : L.r j * L.M ^ 2 ≤ L.r i := by
  have hM : 1 ≤ L.M := by linarith [L.big]
  calc
    L.r j * L.M ^ 2 ≤ L.r (i + 1) * L.M ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact div_le_div_of_nonneg_left (by linarith [L.pos]) (by have := L.M_pos; positivity)
        (pow_le_pow_right₀ (one_le_pow₀ hM) h)
    _ = L.r i := by
      have := L.M_pos
      unfold r
      rw [pow_succ]
      field_simp

theorem before (i : ℕ) : L.valley i < L.r i :=
  (div_lt_self (L.r_pos i) (by linarith [L.big]))

theorem after {i j : ℕ} (h : i < j) : L.r j < L.valley i := by
  rw [valley, lt_div_iff₀ L.M_pos]
  exact (mul_lt_mul_of_pos_left (by nlinarith [L.big] : L.M < L.M ^ 2) (L.r_pos _)).trans_le
    (L.separated h)

theorem inner (i : Fin (L.n + 1)) : 10 * L.a ≤ L.valley i := by
  rw [valley, le_div_iff₀ L.M_pos]
  have h := L.separated i.isLt
  have hb : 10 * L.M ≤ L.M ^ 2 := by nlinarith [L.big]
  unfold a
  linarith only [mul_le_mul_of_nonneg_left hb (L.r_pos (L.n + 1)).le, h]

theorem a_pos : 0 < L.a := L.r_pos _
theorem a_lt : L.a < 1 := by unfold a; linarith [L.r_le (L.n + 1), L.small]

def cloud : Cloud (Fin (L.n + 1) × Bool) Space where
  e := EuclideanSpace.single 2 1
  unit := by simp
  p b := if b.2 then EuclideanSpace.single 0 (L.r b.1)
    else -EuclideanSpace.single 0 (L.r b.1)
  q b := 8 * L.d * L.r b.1 ^ 2
  away := by
    rintro ⟨i, b⟩
    apply norm_pos_iff.mp
    cases b <;> simp [(L.r_pos i).ne']
  pos := by
    intro i
    have := L.pos
    have := L.r_pos i.1
    positivity
  equator := by
    rintro ⟨i, b⟩
    cases b <;> simp [EuclideanSpace.inner_single_left]
  balanced := by
    intro f
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro i _
    simp

def shell (k : ℕ) (z : ℝ) : ℝ :=
  16 * L.d * L.r k ^ 2 * z / √(z ^ 2 + L.r k ^ 2) ^ 3

theorem background (z : ℝ) :
    L.cloud.background.B z * z = ∑ i : Fin (L.n + 1), L.shell i z := by
  simp only [Cloud.background, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [cloud, shell]
  ring

theorem peak (i : Fin (L.n + 1)) : 2 * L.d ≤ L.cloud.background.B (L.r i) * L.r i := by
  rw [L.background]
  have hp := L.r_pos i
  have hd := L.pos
  have hle : √(L.r i ^ 2 + L.r i ^ 2) ≤ 2 * L.r i :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  apply le_trans _ (Finset.single_le_sum (f := fun j : Fin (L.n + 1) => L.shell j (L.r i))
    (fun j _ => by unfold shell; positivity) (Finset.mem_univ i))
  rw [shell, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 3) hd.le]

private theorem tail (k : ℕ) {z : ℝ} (hz : 0 < z)
    (h : z * L.M ≤ L.r k ∨ L.r k * L.M ≤ z) : L.shell k z ≤ 16 * L.d / L.M := by
  have hr := L.r_pos k
  have hd := L.pos
  have hm := L.M_pos
  rw [shell, div_le_div_iff₀ (by positivity) hm]
  rcases h with h | h
  · have hle : L.r k ≤ √(z ^ 2 + L.r k ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (L.r k))
    have h2 := pow_le_pow_left₀ hr.le hle 3
    have h3 : L.r k ^ 2 * z * L.M ≤ √(z ^ 2 + L.r k ^ 2) ^ 3 :=
      by linarith only [h1, h2]
    linarith only [mul_le_mul_of_nonneg_left h3 hd.le]
  · have hle : z ≤ √(z ^ 2 + L.r k ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have h1 := pow_le_pow_left₀ (by positivity) h 2
    have hm2 : L.M ≤ L.M ^ 2 := by nlinarith [L.big]
    have h2 : L.r k ^ 2 * L.M ≤ z ^ 2 :=
      by linarith only [h1, mul_le_mul_of_nonneg_left hm2 (sq_nonneg (L.r k))]
    have h3 : L.r k ^ 2 * z * L.M ≤ √(z ^ 2 + L.r k ^ 2) ^ 3 :=
      by linarith only [mul_le_mul_of_nonneg_right h2 hz.le, pow_le_pow_left₀ hz.le hle 3]
    linarith only [mul_le_mul_of_nonneg_left h3 hd.le]

theorem trough (i : Fin (L.n + 1)) :
    L.cloud.background.B (L.valley i) * L.valley i ≤ L.d / 16 := by
  rw [L.background]
  calc
    _ ≤ ∑ _j : Fin (L.n + 1), 16 * L.d / L.M := by
      apply Finset.sum_le_sum
      intro j _
      apply L.tail (z := L.valley i) j (div_pos (L.r_pos _) L.M_pos)
      rcases le_or_gt j.val i.val with h | h
      · left
        rw [valley, div_mul_cancel₀ _ L.M_pos.ne']
        rcases h.eq_or_lt with he | hl
        · rw [he]
        · exact ((L.after hl).trans (L.before j)).le
      · right
        rw [valley, le_div_iff₀ L.M_pos, mul_assoc, ← sq]
        exact L.separated h
    _ = L.d / 16 := by
      simp [M]
      field_simp
      ring

def height (b : Bool) : ℝ := if b then L.a else 1
def mass (b : Bool) : ℝ := if b then L.d * L.a ^ 2 else 1
/-- Vary only the charge at height -1 after fixing the layout. -/
def weakened (u : ℝ) (b : Bool) : ℝ := if b then L.d * L.a ^ 2 else 1 - u
def lowerMass (b : Bool) := L.weakened L.d b

def inside (z : ℝ) := L.d * L.a ^ 2 / (z - L.a) ^ 2 + L.d * L.a ^ 2 / (z + L.a) ^ 2
def outer (u z : ℝ) := 4 * z / (1 - z ^ 2) ^ 2 + u / (1 + z) ^ 2
def profileAt (u z : ℝ) := L.cloud.background.B z * z + L.inside z - outer u z
def outside (z : ℝ) := outer L.d z
def profile (z : ℝ) := L.profileAt L.d z

variable {u : ℝ}

/-- Clear just the two singular denominators on the closed gap.
At either pole exactly one term survives with a definite sign. -/
private def regular (u z : ℝ) :=
  (L.cloud.background.B z * z + L.d * L.a ^ 2 / (z + L.a) ^ 2 - u / (1 + z) ^ 2) *
    (z - L.a) ^ 2 * (1 - z ^ 2) ^ 2 +
    L.d * L.a ^ 2 * (1 - z ^ 2) ^ 2 - 4 * z * (z - L.a) ^ 2

private theorem regular_cont : ContinuousOn (L.regular u) (Icc L.a 1) := by
  intro z hz
  have ha := L.a_pos
  have h0 := ha.trans_le hz.1
  have hc := L.cloud.background.cont
  apply ContinuousAt.continuousWithinAt
  unfold regular
  fun_prop (disch := positivity)

private theorem regular_eq {z : ℝ} (hz : z ∈ Ioo L.a 1) :
    ∃ c : ℝ, 0 < c ∧ L.regular u z = L.profileAt u z * c := by
  have ha := L.a_pos
  have h0 := ha.trans hz.1
  have h1 := sub_pos.mpr hz.1
  have h2 : 0 < 1 - z ^ 2 := by nlinarith [hz.2]
  refine ⟨(z - L.a) ^ 2 * (1 - z ^ 2) ^ 2, by positivity, ?_⟩
  unfold regular profileAt inside outer
  field_simp
  ring

private theorem regular_low : 0 < L.regular u L.a := by
  have hd := L.pos
  have ha := L.a_pos
  have hn : 0 < 1 - L.a ^ 2 := by nlinarith [L.a_lt]
  simp only [regular, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add, sub_zero]
  positivity

private theorem regular_high : L.regular u 1 < 0 := by
  have h := sub_pos.mpr L.a_lt
  simp only [regular, one_pow, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add,
    sub_neg]
  positivity

private theorem inside_le {z : ℝ} (hz : 10 * L.a ≤ z) : L.inside z ≤ L.d / 16 := by
  have ha := L.a_pos
  have hd := L.pos
  have h (x : ℝ) (hx : 9 * L.a ≤ x) : L.d * L.a ^ 2 / x ^ 2 ≤ L.d / 32 := by
    rw [div_le_iff₀ (pow_pos (by linarith : 0 < x) _)]
    have he : 32 * L.a ^ 2 ≤ x ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left he hd.le]
  unfold inside
  linarith only [h (z - L.a) (by linarith), h (z + L.a) (by linarith)]

private theorem outside_le (hu : u ≤ L.d) {z : ℝ} (hz : 0 < z) (h : z ≤ L.d / 100) :
    outer u z < 2 * L.d := by
  have h1 : 1 / 2 ≤ 1 - z ^ 2 := by nlinarith [L.small]
  have h2 : 4 * z / (1 - z ^ 2) ^ 2 ≤ 16 * z := by
    rw [div_le_iff₀ (pow_pos (by linarith : 0 < 1 - z ^ 2) _)]
    have h3 : 1 / 4 ≤ (1 - z ^ 2) ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h3 hz.le]
  have h4 : L.d / (1 + z) ^ 2 ≤ L.d := div_le_self L.pos.le (one_le_pow₀ (by linarith))
  have := div_le_div_of_nonneg_right hu (sq_nonneg (1 + z))
  unfold outer
  linarith [L.pos]

theorem peakAt (hu : u ≤ L.d) (i : Fin (L.n + 1)) : 0 < L.profileAt u (L.r i) := by
  have hd := L.pos
  have hi : 0 ≤ L.inside (L.r i) := by unfold inside; positivity
  rw [profileAt, sub_pos]
  exact (L.outside_le hu (L.r_pos _) (L.r_le _)).trans_le (le_add_of_le_of_nonneg (L.peak i) hi)

theorem troughAt (hu : L.d / 2 ≤ u) (i : Fin (L.n + 1)) : L.profileAt u (L.valley i) < 0 := by
  let z := L.valley i
  have hp : 0 < z := div_pos (L.r_pos _) L.M_pos
  have hz : z < 1 := by
    have h := (L.before i).trans_le (L.r_le i)
    change L.valley i < 1
    linarith [L.small]
  have ho : L.d / 8 < outer u z := by
    have h : L.d / 8 < u / (1 + z) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hu, mul_lt_mul_of_pos_left (show (1 + z) ^ 2 < 4 by nlinarith) L.pos]
    exact lt_add_of_nonneg_of_lt (by positivity) h
  rw [profileAt, sub_neg]
  apply lt_of_le_of_lt _ ho
  linarith only [L.trough i, L.inside_le (L.inner i)]

theorem profile_peak (i : Fin (L.n + 1)) : 0 < L.profile (L.r i) := L.peakAt le_rfl i

theorem profile_trough (i : Fin (L.n + 1)) : L.profile (L.valley i) < 0 :=
  L.troughAt (by linarith [L.pos]) i

theorem field_profileAt (u : ℝ) {z : ℝ} (hz : z ∈ Ioo L.a 1) :
    field (L.cloud.sites L.height) (L.cloud.charges L.mass (L.weakened u)) (z • L.cloud.e) =
      L.profileAt u z • L.cloud.e := by
  have ha := L.a_pos
  have hp := ha.trans hz.1
  have hn := sub_pos.mpr hz.1
  have hm := sub_neg.mpr hz.2
  have ht : Cloud.axialTerm 1 1 (1 - u) z = -outer u z := by
    rw [Cloud.axialTerm, abs_of_neg hm, abs_of_pos (by positivity : 0 < z + 1),
      outer, add_comm (1 : ℝ) z, show 1 - z ^ 2 = -(z - 1) * (z + 1) by ring]
    field_simp [hm.ne]
    ring
  have hs : Cloud.axialTerm L.a (L.d * L.a ^ 2) (L.d * L.a ^ 2) z = L.inside z := by
    rw [Cloud.axialTerm, abs_of_pos hn, abs_of_pos (by positivity : 0 < z + L.a), inside]
    field_simp
  rw [L.cloud.field_axis, abs_of_pos hp, Fintype.sum_bool]
  simp only [height, mass, weakened, ↓reduceIte, Bool.false_eq_true, ht, hs]
  congr 1
  unfold profileAt
  ring

theorem field_profile {z : ℝ} (hz : z ∈ Ioo L.a 1) :
    field (L.cloud.sites L.height) (L.cloud.charges L.mass L.lowerMass) (z • L.cloud.e) =
      L.profile z • L.cloud.e := L.field_profileAt _ hz

abbrev Index := (Fin (L.n + 1) × Bool) ⊕ Bool ⊕ Bool

theorem distinct_sites : Function.Injective (L.cloud.sites L.height) := by
  have hp (i : Bool) : 0 < L.height i := by cases i <;> simp [height, L.a_pos]
  have ha : Function.Injective L.height := by
    intro i j
    cases i <;> cases j <;> simp [height, L.a_lt.ne, L.a_lt.ne']
  have hc : Function.Injective L.cloud.p := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hnorm (k : Fin (L.n + 1)) (t : Bool) : ‖L.cloud.p (k, t)‖ = L.r k := by
      cases t <;> simp [cloud, abs_of_pos (L.r_pos k)]
    have he := congrArg norm h
    rw [hnorm, hnorm] at he
    have ha' : StrictAnti L.r := fun k _ hk => (L.after hk).trans (L.before k)
    have hij : i = j := Fin.ext (ha'.injective he)
    subst j
    have hx := congrArg (fun v : Space => v 0) h
    cases b <;> cases c <;> first | rfl | (simp [cloud] at hx; linarith [L.r_pos i])
  have off (i : Fin (L.n + 1) × Bool) (z : ℝ) : z • L.cloud.e ≠ L.cloud.p i := by
    have h := norm_pos_iff.mpr (L.cloud.away i)
    rw [← dist_pos, L.cloud.dist_equator]
    positivity
  have eq (x y : ℝ) (h : x • L.cloud.e = y • L.cloud.e) : x = y := by
    have ht := L.cloud.dist_axis x y
    rw [h, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at ht
    exact ht
  rintro (i | (i | i)) (j | (j | j)) h
  · exact congrArg Sum.inl (hc h)
  · exact (off i _ h.symm).elim
  · exact (off i _ h.symm).elim
  · exact (off j _ h).elim
  · rw [ha (eq _ _ h)]
  · exact ((hp i).not_ge ((eq _ _ h).trans_le (neg_nonpos.mpr (hp j).le))).elim
  · exact (off j _ h).elim
  · exact ((hp j).not_ge ((eq _ _ h.symm).trans_le (neg_nonpos.mpr (hp i).le))).elim
  · rw [ha (neg_injective (eq _ _ h))]

theorem mass_pos (i : Bool) : 0 < L.mass i := by
  have hd := L.pos
  have ha := L.a_pos
  cases i <;> simp [mass]
  positivity

theorem positiveAt (hu : u < 1) (i : L.Index) :
    0 < L.cloud.charges L.mass (L.weakened u) i := by
  rcases i with i | (i | i)
  · exact L.cloud.pos i
  · exact L.mass_pos i
  · cases i
    · exact sub_pos.mpr hu
    · exact L.mass_pos true

theorem all_positive (i : L.Index) :
    0 < L.cloud.charges L.mass L.lowerMass i ∧ 0 < L.cloud.charges L.mass L.mass i := by
  refine ⟨L.positiveAt (by linarith [L.small]) i, ?_⟩
  rcases i with i | (i | i)
  · exact L.cloud.pos i
  · exact L.mass_pos i
  · exact L.mass_pos i

theorem differenceAt (u : ℝ) (i : L.Index) :
    L.cloud.charges L.mass L.mass i - L.cloud.charges L.mass (L.weakened u) i =
      if i = Sum.inr (Sum.inr false) then u else 0 := by
  rcases i with i | (i | i) <;> simp [Cloud.charges]
  cases i <;> simp [mass, weakened]

theorem difference (i : L.Index) :
    L.cloud.charges L.mass L.mass i - L.cloud.charges L.mass L.lowerMass i =
      if i = Sum.inr (Sum.inr false) then L.d else 0 := L.differenceAt _ i

theorem matched :
    ∃! z, z ∈ Ioo L.a 1 ∧ Equilibrium (L.cloud.sites L.height)
      (L.cloud.charges L.mass L.mass) (z • L.cloud.e) := by
  let P : Pairs Bool := {
    a := L.height
    m := L.mass
    ha := by intro i; cases i <;> simp [height, L.a_pos]
    hm := L.mass_pos }
  exact L.cloud.interlace P true false L.a_lt (by intro i; cases i <;> simp [P, height])

def equilibriumAt (u z : ℝ) : Prop :=
  Equilibrium (L.cloud.sites L.height) (L.cloud.charges L.mass (L.weakened u)) (z • L.cloud.e)

def balancedAt (z : ℝ) := L.equilibriumAt L.d z

private theorem root {z : ℝ} (hz : z ∈ Ioo L.a 1) (h : L.profileAt u z = 0) : L.equilibriumAt u z := by
  rw [equilibriumAt, Equilibrium, L.cloud.off_sites, L.field_profileAt u hz, h, zero_smul]
  refine ⟨?_, rfl⟩
  intro i
  cases i
  · exact ⟨hz.2.ne, (by change z ≠ -(1 : ℝ); linarith [hz.1, L.a_pos])⟩
  · exact ⟨hz.1.ne', (by change z ≠ -L.a; linarith [hz.1, L.a_pos])⟩

private theorem low (i : Fin (L.n + 1)) : L.a < L.valley i := by
  linarith [L.a_pos, L.inner i]

private theorem high (i : Fin (L.n + 1)) : L.r i < 1 := by
  linarith [L.r_le i, L.small]

private theorem regular_peak (hu : u ≤ L.d) (i : Fin (L.n + 1)) : 0 < L.regular u (L.r i) := by
  obtain ⟨c, hc, h⟩ := L.regular_eq (u := u) (z := L.r i)
    ⟨(L.low i).trans (L.before i), L.high i⟩
  rw [h]
  exact mul_pos (L.peakAt hu i) hc

private theorem regular_trough (hu : L.d / 2 ≤ u) (i : Fin (L.n + 1)) : L.regular u (L.valley i) < 0 := by
  obtain ⟨c, hc, h⟩ := L.regular_eq (u := u) (z := L.valley i)
    ⟨L.low i, (L.before i).trans (L.high i)⟩
  rw [h]
  exact mul_neg_of_neg_of_pos (L.troughAt hu i) hc

private theorem change_sign {x y : ℝ} (hx : L.a ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (sign : L.regular u x < 0 ∧ 0 < L.regular u y ∨ L.regular u y < 0 ∧ 0 < L.regular u x) :
    ∃ z ∈ Ioo x y, L.equilibriumAt u z := by
  have hc := (L.regular_cont (u := u)).mono (Icc_subset_Icc hx hy)
  have hz : (0 : ℝ) ∈ L.regular u '' Ioo x y := by
    rcases sign with h | h
    · exact intermediate_value_Ioo hxy.le hc h
    · exact intermediate_value_Ioo' hxy.le hc h
  obtain ⟨z, h, he⟩ := hz
  have hgap : z ∈ Ioo L.a 1 := ⟨hx.trans_lt h.1, h.2.trans_le hy⟩
  obtain ⟨c, hc', eq⟩ := L.regular_eq (u := u) hgap
  exact ⟨z, h, L.root hgap ((mul_eq_zero.mp (eq.symm.trans he)).resolve_right hc'.ne')⟩

theorem crossingAt (hu : u ∈ Icc (L.d / 2) L.d) (i : Fin (L.n + 1)) :
    ∃ z ∈ Ioo (L.valley i) (L.r i), L.equilibriumAt u z :=
  L.change_sign (L.low i).le (L.before i) (L.high i).le
    (Or.inl ⟨L.regular_trough hu.1 i, L.regular_peak hu.2 i⟩)

/-- Each intervening interval supplies another equilibrium. For the final
shell its lower boundary is the pole itself, since `r (n+1) = a`. -/
theorem betweenAt (hu : u ∈ Icc (L.d / 2) L.d) (i : Fin (L.n + 1)) :
    ∃ z ∈ Ioo (L.r (i.val + 1)) (L.valley i), L.equilibriumAt u z := by
  have hr : StrictAnti L.r := fun k _ h => (L.after h).trans (L.before k)
  refine L.change_sign (hr.antitone i.isLt) (L.after (Nat.lt_succ_self i.val))
    ((L.before i).trans (L.high i)).le (Or.inr ⟨L.regular_trough hu.1 i, ?_⟩)
  rcases (show i.val + 1 ≤ L.n + 1 from i.isLt).eq_or_lt with h | h
  · rw [h]
    exact L.regular_low
  · exact L.regular_peak hu.2 ⟨i.val + 1, h⟩

/-- The largest shell also forces a crossing before the upper pole. -/
theorem upperAt (hu : u ≤ L.d) : ∃ z ∈ Ioo (L.r 0) 1, L.equilibriumAt u z :=
  L.change_sign ((L.low 0).trans (L.before 0)).le (L.high 0) le_rfl
    (Or.inr ⟨L.regular_high, L.regular_peak hu 0⟩)

/-- The witnesses combine into an injection of `2n+3` distinct
points in the same gap for just `2n+6` positive point charges. -/
theorem combinedAt (hu : u ∈ Icc (L.d / 2) L.d) :
    Fintype.card L.Index = 2 * L.n + 6 ∧
    ∃ f : Fin (2 * L.n + 3) → ℝ, Function.Injective (fun i => f i • L.cloud.e) ∧
      ∀ i, f i ∈ Ioo L.a 1 ∧ L.equilibriumAt u (f i) := by
  constructor
  · simp [Index, Fintype.card_sum, Fintype.card_prod]
    omega
  choose f hf he using L.crossingAt hu
  choose g hg hg' using L.betweenAt hu
  obtain ⟨w, hw, heb⟩ := L.upperAt hu.2
  have hr : StrictAnti L.r := fun i _ h => (L.after h).trans (L.before i)
  have hv : StrictAnti L.valley := fun _ j h => (L.before j).trans (L.after h)
  have hfg (i : Fin (L.n + 1)) (j : Fin (L.n + 1)) : f i ≠ g j := by
    rcases le_or_gt i.val j.val with h | h
    · exact ((hg j).2.trans ((hv.antitone h).trans_lt (hf i).1)).ne'
    · exact ((hf i).2.trans ((hr.antitone h).trans_lt (hg j).1)).ne
  have hf' : StrictAnti f := fun i j h => (hf j).2.trans ((L.after h).trans (hf i).1)
  have hg'' : StrictAnti g := by
    intro i j h
    exact (hg j).2.trans ((L.before j).trans_le
      ((hr.antitone (show i.val + 1 ≤ j.val from h)).trans (hg i).1.le))
  have hu : Function.Injective (Sum.elim f g) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hf'.injective h)
    · exact (hfg i j h).elim
    · exact (hfg j i h.symm).elim
    · exact congrArg Sum.inr (hg''.injective h)
  have below (i : Fin (L.n + 1) ⊕ Fin (L.n + 1)) :
      Sum.elim f g i ∈ Ioo L.a (L.r 0) ∧ L.equilibriumAt u (Sum.elim f g i) := by
    rcases i with i | i
    · exact ⟨⟨(L.low i).trans (hf i).1,
        (hf i).2.trans_le (hr.antitone (Nat.zero_le _))⟩, he i⟩
    · exact ⟨⟨(hr.antitone i.isLt).trans_lt (hg i).1,
        ((hg i).2.trans (L.before i)).trans_le (hr.antitone (Nat.zero_le _))⟩, hg' i⟩
  let H : Option (Fin (L.n + 1) ⊕ Fin (L.n + 1)) → ℝ := fun i => i.elim w (Sum.elim f g)
  have hi : Function.Injective H := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (((below j).1.2.trans hw.1).ne' h).elim
    · exact (((below i).1.2.trans hw.1).ne h).elim
    · exact congrArg some (hu h)
  have hH (i) : H i ∈ Ioo L.a 1 ∧ L.equilibriumAt u (H i) := by
    cases i with
    | none => exact ⟨⟨((L.low 0).trans (L.before 0)).trans hw.1, hw.2⟩, heb⟩
    | some j => exact ⟨⟨(below j).1.1, (below j).1.2.trans (L.high 0)⟩, (below j).2⟩
  let e : Fin (2 * L.n + 3) ≃ Option (Fin (L.n + 1) ⊕ Fin (L.n + 1)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sum]; omega)
  refine ⟨fun i => H (e i), ?_, fun i => hH (e i)⟩
  intro i j h
  apply e.injective
  apply hi
  have ht := L.cloud.dist_axis (H (e i)) (H (e j))
  dsimp only at h
  rw [h, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at ht
  exact ht

private theorem nominal : L.d ∈ Icc (L.d / 2) L.d := ⟨by linarith [L.pos], le_rfl⟩

theorem crossing (i : Fin (L.n + 1)) :
    ∃ z ∈ Ioo (L.valley i) (L.r i), L.balancedAt z :=
  L.crossingAt L.nominal i

/-- Arbitrarily many distinct full equilibria on a single open gap,
compared with exactly one on the same gap for the matched charges. -/
theorem many :
    ∃ f : Fin (L.n + 1) → ℝ, StrictAnti f ∧
      ∀ i, f i ∈ Ioo L.a 1 ∧ L.balancedAt (f i) := by
  choose f hf he using L.crossing
  refine ⟨f, ?_, fun i => ⟨⟨(L.low i).trans (hf i).1, (hf i).2.trans (L.high i)⟩, he i⟩⟩
  intro i j hij
  exact (hf j).2.trans ((L.after hij).trans (hf i).1)

theorem between (i : Fin (L.n + 1)) :
    ∃ z ∈ Ioo (L.r (i.val + 1)) (L.valley i), L.balancedAt z :=
  L.betweenAt L.nominal i

theorem upper : ∃ z ∈ Ioo (L.r 0) 1, L.balancedAt z :=
  L.upperAt le_rfl

theorem combined :
    Fintype.card L.Index = 2 * L.n + 6 ∧
    ∃ f : Fin (2 * L.n + 3) → ℝ, Function.Injective (fun i => f i • L.cloud.e) ∧
      ∀ i, f i ∈ Ioo L.a 1 ∧ L.balancedAt (f i) :=
  L.combinedAt L.nominal

end Layout
end
end Max.Hypotheses.Electrostatics.Symmetry.Shells
