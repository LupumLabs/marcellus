import Navier.Semantics.UnitSign.Decision.Search.Variants
import Navier.Semantics.UnitSign.Language
import Navier.Semantics.UnitSign.Heredity
import Navier.Semantics.UnitSign.OneCircle

/-! The stage-indexed search and its totality (T1).

Stage `N` holds when accept evidence exists at depth `N` (every leaf of the uniform tiling of
depth `N` passes for the claim's cofactor at its native degree) or restricted refute evidence
exists at denominator `2^N` (`Witness.Refutes`). Cofactors: `Positive`, `p` itself;
`FirstContact`, `p / (1 - X)^β` with `β` the multiplicity of the root `1`, by repeated exact
division (no gcd); `Nonnegative`, the cofactor `h` of a decomposition
`p = X^α (1 - X)^β s^2 h` with `h` squarefree and nonzero at `0` and `1`, fixed by choice for
`p ≠ 0`, and `1` for `p = 0`. For `p ≠ 0` with `p ≥ 0` on `[0, 1]` every such decomposition
has `h > 0` there (`decomposition_cofactor_pos`). Both sides are monotone in `N` (heredity of
the leaf test, lifting of dyadic indices), so the least stage determines all stages. Accept stages are sound by `passes_pos`, refute stages by D4;
`uniform_complete` and `Witness.complete` bring each claim to a stage. -/

namespace Navier.Semantics.UnitSign.Decision.Search

open Polynomial UniqueFactorizationMonoid

set_option autoImplicit false

noncomputable section

/-! ### Accept evidence -/

/-- Accept evidence for a cofactor `h` at depth `N`: every leaf of the uniform tiling of depth
`N` passes for `h` at its native degree. -/
def Accepts (N : ℕ) (h : ℚ[X]) : Prop :=
  ∀ l ∈ uniform N, LeafPositive h.natDegree (h.map (algebraMap ℚ ℝ)) l

theorem natDegree_map_le' (h : ℚ[X]) : (h.map (algebraMap ℚ ℝ)).natDegree ≤ h.natDegree :=
  (natDegree_map _).le

theorem Accepts.pos {N : ℕ} {h : ℚ[X]} (hA : Accepts N h) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u h := by
  intro u hu
  obtain ⟨l, hl, hul⟩ := (uniform_tiling N).covers u hu
  rw [aeval_eq_map]
  exact passes_pos (natDegree_map_le' h) (hA l hl) u hul

/-- Heredity: accept evidence at depth `N` is accept evidence at depth `N + k`. -/
theorem Accepts.lift {N : ℕ} {h : ℚ[X]} (hA : Accepts N h) (k : ℕ) : Accepts (N + k) h := by
  intro l hl
  obtain ⟨hd, hi⟩ := mem_uniform.mp hl
  have hk : (0 : ℕ) < 2 ^ k := by positivity
  obtain ⟨q, hqdef⟩ : ∃ q, q = l.index / 2 ^ k := ⟨_, rfl⟩
  have hq : q < 2 ^ N := by
    rw [hqdef]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_add, add_comm]; exact hi)
  have hpar : (⟨N, q⟩ : Leaf) ∈ uniform N := mem_uniform.mpr ⟨rfl, hq⟩
  have hqle : q * 2 ^ k ≤ l.index := by rw [hqdef]; exact Nat.div_mul_le_self _ _
  have hqlt : l.index + 1 ≤ (q + 1) * 2 ^ k := by
    rw [add_mul, one_mul, hqdef]
    exact Nat.lt_div_mul_add hk
  have e (r : ℕ) : (r : ℝ) / 2 ^ N = ((r * 2 ^ k : ℕ) : ℝ) / 2 ^ (N + k) :=
    (dyadic_lift N k r).symm
  have h2 : (0 : ℝ) < 2 ^ (N + k) := by positivity
  refine leafPositive_sub (natDegree_map_le' h) (hA _ hpar) ?_ ?_
  · simp only [Leaf.low, hd]
    rw [e q]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hqle) h2.le
  · rw [Leaf.high_eq, Leaf.high_eq, hd]
    have e1 : ((q : ℝ) + 1) / 2 ^ N = (((q + 1) * 2 ^ k : ℕ) : ℝ) / 2 ^ (N + k) := by
      rw [← e (q + 1)]
      push_cast
      ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hqlt) h2.le

theorem Accepts.mono {N M : ℕ} (hNM : N ≤ M) {h : ℚ[X]} (hA : Accepts N h) : Accepts M h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  exact hA.lift k

/-- Positivity on `[0, 1]` gives accept evidence at some depth (`uniform_complete`). -/
theorem accepts_of_pos {h : ℚ[X]} (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u h) :
    ∃ N, Accepts N h := by
  obtain ⟨D, hD⟩ := uniform_complete (h.map (algebraMap ℚ ℝ))
    (fun u hu => by rw [← aeval_eq_map]; exact hpos u hu)
  exact ⟨D, hD _ (natDegree_map_le' h)⟩

/-- Explicit depth from a floor: `δ ≤ h` on `[0, 1]` and `∑ |h_j| 2^j < 2^N δ`. -/
theorem accepts_of_floor {h : ℚ[X]} {δ : ℝ}
    (hfloor : ∀ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ aeval u h) {N : ℕ}
    (hM : ∑ j ∈ Finset.range (h.natDegree + 1), |(h.coeff j : ℝ)| * 2 ^ j < 2 ^ N * δ) :
    Accepts N h := by
  intro l hl
  refine uniform_of_floor (natDegree_map_le' h) (δ := δ)
    (fun u hu => by rw [← aeval_eq_map]; exact hfloor u hu) ?_ l hl
  rw [natDegree_map]
  simpa only [coeff_map, eq_ratCast] using hM

/-- Explicit depth from root geometry (one circle): `h > 0` on `[0, 1]` and every non-real root
`z` of `h` has `1 ≤ 2^(N+1) |Im z|`. -/
theorem accepts_of_im {h : ℚ[X]} (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u h) {N : ℕ}
    (him : ∀ z : ℂ, aeval z h = 0 → z.im ≠ 0 → 1 ≤ 2 ^ (N + 1) * |z.im|) :
    Accepts N h := by
  intro l hl
  obtain ⟨hd, hi⟩ := mem_uniform.mp hl
  have hw : l.width = 1 / 2 ^ N := by rw [Leaf.width, hd]
  have hlow0 : 0 ≤ l.low := by unfold Leaf.low; positivity
  have hhigh1 : l.high ≤ 1 := by
    rw [Leaf.high_eq, hd, div_le_one (by positivity)]
    exact_mod_cast hi
  have hlow1 : l.low ≤ 1 := (le_of_lt (by unfold Leaf.high; linarith [l.width_pos])).trans
    hhigh1
  have hmem (u : ℝ) (h0 : l.low ≤ u) (h1 : u ≤ l.high) : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hlow0.trans h0, h1.trans hhigh1⟩
  refine leafPositive_of_disc_free (natDegree_map_le' h) l ?_ ?_ ?_
  · rw [← aeval_eq_map]
    exact hpos _ (hmem _ le_rfl (by unfold Leaf.high; linarith [l.width_pos]))
  · rw [← aeval_eq_map]
    exact hpos _ (hmem _ (by unfold Leaf.high; linarith [l.width_pos]) le_rfl)
  · intro z hz
    have hz' : aeval z h = 0 := by
      rw [IsRoot.def, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map,
        ← aeval_def] at hz
      exact hz
    set c : ℝ := l.low + l.width / 2 with hc
    by_cases him0 : z.im = 0
    · -- a real root lies outside the leaf, where `h > 0`
      have hzr : z = ((z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him0]
      have hre : aeval z.re h = 0 := by
        have h2 : aeval ((z.re : ℂ)) h = 0 := by rw [← hzr]; exact hz'
        rw [show ((z.re : ℂ)) = algebraMap ℝ ℂ z.re from rfl, aeval_algebraMap_apply] at h2
        exact (map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).mp h2
      have hout : z.re < l.low ∨ l.high < z.re := by
        by_contra hin
        push Not at hin
        exact (hpos _ (hmem _ hin.1 hin.2)).ne' hre
      have hdist : l.width / 2 ≤ |z.re - c| := by
        unfold Leaf.high at hout
        rcases hout with h1 | h1
        · rw [abs_of_neg (by linarith [l.width_pos])]; linarith
        · rw [abs_of_pos (by linarith [l.width_pos])]; linarith
      calc l.width / 2 ≤ |z.re - c| := hdist
        _ = ‖z - (c : ℂ)‖ := by
          rw [hzr]
          simp [Complex.norm_real, ← Complex.ofReal_sub, Real.norm_eq_abs]
    · have h1 := him z hz' him0
      have hw2 : l.width / 2 = 1 / 2 ^ (N + 1) := by rw [hw, pow_succ]; field_simp
      calc l.width / 2 = 1 / 2 ^ (N + 1) := hw2
        _ ≤ |z.im| := by rw [div_le_iff₀ (by positivity)]; linarith
        _ = |(z - (c : ℂ)).im| := by simp
        _ ≤ ‖z - (c : ℂ)‖ := Complex.abs_im_le_norm _


/-! ### Cofactors -/

/-- The `FirstContact` cofactor: `p = (1 - X)^β * contactCofactor p`, `β` the multiplicity of the
root `1`. Repeated exact division by `X - 1`; no gcd. -/
def contactCofactor (p : ℚ[X]) : ℚ[X] :=
  C ((-1) ^ p.rootMultiplicity 1) * (p /ₘ (X - C 1) ^ p.rootMultiplicity 1)

theorem sub_one_pow (b : ℕ) : (X - C 1 : ℚ[X]) ^ b = C ((-1) ^ b) * (1 - X) ^ b := by
  rw [show (X - C 1 : ℚ[X]) = C (-1) * (1 - X) by simp only [map_neg, map_one]; ring, mul_pow,
    ← C_pow]

theorem neg_one_pow_sq (b : ℕ) : C ((-1 : ℚ) ^ b) * C ((-1) ^ b) = 1 := by
  rw [← C_mul, ← mul_pow, show ((-1 : ℚ) * -1) = 1 by norm_num, one_pow, C_1]

theorem contact_factor (p : ℚ[X]) : p = (1 - X) ^ p.rootMultiplicity 1 * contactCofactor p := by
  have h := pow_mul_divByMonic_rootMultiplicity_eq p 1
  unfold contactCofactor
  set q := p /ₘ (X - C 1) ^ p.rootMultiplicity 1
  rw [sub_one_pow] at h
  calc p = C ((-1) ^ p.rootMultiplicity 1) * (1 - X) ^ p.rootMultiplicity 1 * q := h.symm
    _ = _ := by ring

theorem contactCofactor_eval_one {p : ℚ[X]} (hp : p ≠ 0) :
    (contactCofactor p).eval 1 ≠ 0 := by
  unfold contactCofactor
  rw [eval_mul, eval_C]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hp)

/-- The cofactor is determined: `p = (1 - X)^b * q` with `q 1 ≠ 0` gives
`contactCofactor p = q`. -/
theorem contactCofactor_eq {p q : ℚ[X]} {b : ℕ} (hpq : p = (1 - X) ^ b * q)
    (hq : q.eval 1 ≠ 0) :
    contactCofactor p = q := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hfac : p = (X - C 1) ^ b * (C ((-1) ^ b) * q) := by
    rw [hpq, sub_one_pow]
    linear_combination (-((1 - X) ^ b * q)) * neg_one_pow_sq b
  have hnr : ¬ (C ((-1 : ℚ) ^ b) * q).IsRoot 1 := by
    rw [IsRoot.def, eval_mul, eval_C]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hq
  have hmult : p.rootMultiplicity 1 = b := by
    have hne : (X - C 1) ^ b * (C ((-1 : ℚ) ^ b) * q) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1))
        (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hq0)
    rw [hfac, rootMultiplicity_mul hne, rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hnr,
      add_zero]
  unfold contactCofactor
  rw [hmult, hfac, mul_divByMonic_cancel_left _ ((monic_X_sub_C 1).pow b), ← mul_assoc,
    neg_one_pow_sq, one_mul]

/-- `FirstContact` holds iff `p 1 = 0` and the cofactor is positive on `[0, 1]`. -/
theorem firstContact_iff_cofactor (p : ℚ[X]) :
    Claim.firstContact.Holds p ↔
      p.IsRoot 1 ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (contactCofactor p) := by
  have hval (u : ℝ) :
      aeval u p = (1 - u) ^ p.rootMultiplicity 1 * aeval u (contactCofactor p) := by
    conv_lhs => rw [contact_factor p]
    simp
  constructor
  · rintro ⟨hpos, hone⟩
    have hp : p ≠ 0 := by
      rintro rfl
      simpa using hpos 0 ⟨le_rfl, zero_lt_one⟩
    have hr : p.IsRoot 1 := isRoot_one_of_aeval hone
    have hlt (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) : 0 < aeval u (contactCofactor p) := by
      have := hpos u hu
      rw [hval] at this
      exact pos_of_mul_pos_right this (pow_pos (sub_pos.mpr hu.2) _).le
    have h1 : aeval (1 : ℝ) (contactCofactor p) ≠ 0 := by
      rw [aeval_one_cast]
      exact_mod_cast contactCofactor_eval_one hp
    have hnn := nonneg_of_finite_exceptions (g := contactCofactor p) (Set.finite_singleton 1)
      (fun u hu hu1 => (hlt u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩).le)
    refine ⟨hr, fun u hu => ?_⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact lt_of_le_of_ne (hnn 1 hu) h1.symm
    · exact hlt u ⟨hu.1, hu1⟩
  · rintro ⟨hr, hpos⟩
    have hb : 1 ≤ p.rootMultiplicity 1 := by
      have hp : p ≠ 0 := by
        rintro rfl
        have := hpos 1 ⟨zero_le_one, le_rfl⟩
        rw [contactCofactor, map_mul, aeval_C] at this
        simp at this
      exact (rootMultiplicity_pos hp).mpr hr
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [hval]
      exact mul_pos (pow_pos (sub_pos.mpr hu.2) _) (hpos u ⟨hu.1, hu.2.le⟩)
    · rw [hval, sub_self, zero_pow (by omega), zero_mul]

/-- A `Nonnegative` decomposition: `p = X^α (1 - X)^β s^2 h`, `h` squarefree, `h 0 ≠ 0`,
`h 1 ≠ 0`. -/
structure Decomposition (p : ℚ[X]) where
  alpha : ℕ
  beta : ℕ
  square : ℚ[X]
  cofactor : ℚ[X]
  factor : p = X ^ alpha * (1 - X) ^ beta * square ^ 2 * cofactor
  squarefree : Squarefree cofactor
  zero : cofactor.eval 0 ≠ 0
  one : cofactor.eval 1 ≠ 0

/-- `p = s^2 h` with `h` squarefree, for `p ≠ 0`. -/
theorem exists_sq_mul_squarefree {p : ℚ[X]} (hp : p ≠ 0) :
    ∃ s h : ℚ[X], p = s ^ 2 * h ∧ Squarefree h := by
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  by_cases hsq : Squarefree p
  · exact ⟨1, p, by ring, hsq⟩
  simp only [Squarefree, not_forall] at hsq
  obtain ⟨x, ⟨q, hq⟩, hx⟩ := hsq
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_mul] at hq
    exact hp hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp hq
  have hxdeg : 0 < x.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hx0 hx)
  have hdeg : q.natDegree < n := by
    rw [← hn, hq, natDegree_mul (mul_ne_zero hx0 hx0) hq0, natDegree_mul hx0 hx0]
    omega
  obtain ⟨s, h, hs, hh⟩ := ih _ hdeg hq0 rfl
  exact ⟨x * s, h, by rw [hq, hs]; ring, hh⟩

theorem exists_decomposition (p : ℚ[X]) : Nonempty (Decomposition p) := by
  by_cases hp : p = 0
  · exact ⟨⟨0, 0, 0, 1, by simp [hp], squarefree_one, by simp, by simp⟩⟩
  obtain ⟨s, h₀, hs, hsq⟩ := exists_sq_mul_squarefree hp
  have h₀0 : h₀ ≠ 0 := hsq.ne_zero
  obtain ⟨h₁, e₁, n₁⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h₀ h₀0 0
  have h₁0 : h₁ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at e₁
    exact h₀0 e₁
  obtain ⟨h₂, e₂, n₂⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h₁ h₁0 1
  have h₂1 : h₂.eval 1 ≠ 0 := fun h => n₂ (dvd_iff_isRoot.mpr h)
  have h₁0' : h₁.eval 0 ≠ 0 := fun h => n₁ (dvd_iff_isRoot.mpr h)
  have h₂0 : h₂.eval 0 ≠ 0 := by
    intro h
    apply h₁0'
    rw [e₂, eval_mul, h, mul_zero]
  set α := h₀.rootMultiplicity 0
  set β := h₁.rootMultiplicity 1
  have hu := neg_one_pow_sq β
  have hsq₂ : Squarefree h₂ := hsq.squarefree_of_dvd ⟨(X - C 0) ^ α * (X - C 1) ^ β, by
    rw [e₁, e₂]; ring⟩
  refine ⟨⟨α, β, s, C ((-1) ^ β) * h₂, ?_, ?_, ?_, ?_⟩⟩
  · rw [hs, e₁, e₂, sub_one_pow, C_0, sub_zero]
    ring
  · exact hsq₂.squarefree_of_dvd ⟨C ((-1) ^ β), by linear_combination (-h₂) * hu⟩
  · rw [eval_mul, eval_C]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h₂0
  · rw [eval_mul, eval_C]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h₂1

/-- Every decomposition of a nonzero `p ≥ 0` on `[0, 1]` has its cofactor positive on `[0, 1]`:
it is `≥ 0` off finitely many points, nonzero at `0` and `1`, and a root inside would be simple
(squarefree), where it changes sign. -/
theorem decomposition_cofactor_pos {p : ℚ[X]} (hp : p ≠ 0) (d : Decomposition p)
    (hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u d.cofactor := by
  have hs0 : d.square ≠ 0 := by
    intro h
    apply hp
    rw [d.factor, h]
    ring
  have hval (u : ℝ) : aeval u p =
      u ^ d.alpha * (1 - u) ^ d.beta * aeval u d.square ^ 2 * aeval u d.cofactor := by
    conv_lhs => rw [d.factor]
    simp
  have hge : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u d.cofactor := by
    refine nonneg_of_finite_exceptions
      ((rootSet_finite d.square ℝ).union (Set.toFinite {0, 1})) fun u hu hS => ?_
    have hu0 : u ≠ 0 := fun h => hS (Or.inr (Or.inl h))
    have hu1 : u ≠ 1 := fun h => hS (Or.inr (Or.inr h))
    have hsu : aeval u d.square ≠ 0 := fun h => hS (Or.inl ((mem_rootSet').mpr
      ⟨(Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hs0, h⟩))
    have hpre : 0 < u ^ d.alpha * (1 - u) ^ d.beta * aeval u d.square ^ 2 :=
      mul_pos (mul_pos (pow_pos (lt_of_le_of_ne hu.1 (Ne.symm hu0)) _)
        (pow_pos (sub_pos.mpr (lt_of_le_of_ne hu.2 hu1)) _))
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hsu)))
    have := hnn u hu
    rw [hval] at this
    exact nonneg_of_mul_nonneg_right this hpre
  intro u hu
  refine lt_of_le_of_ne (hge u hu) (Ne.symm fun hz => ?_)
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [aeval_zero_cast] at hz
    exact d.zero (by exact_mod_cast hz)
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [aeval_one_cast] at hz
    exact d.one (by exact_mod_cast hz)
  obtain ⟨N, n, hn, hv⟩ := odd_point d.squarefree.ne_zero ⟨hu0, hu1⟩
    (by rw [squarefree_rootMultiplicity d.squarefree hz]; exact odd_one)
  have hmem : ((n : ℝ) / 2 ^ N) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (real_dyadic_lt_one.mpr hn).le⟩
  have := hge _ hmem
  rw [aeval_eq_map, ← eval_dyadic] at this
  exact (not_lt.mpr (by exact_mod_cast this)) hv

open scoped Classical in
/-- The fixed `Nonnegative` cofactor: `1` for `p = 0`, else the cofactor of a chosen
decomposition. -/
def nonnegCofactor (p : ℚ[X]) : ℚ[X] :=
  if p = 0 then 1 else (Classical.choice (exists_decomposition p)).cofactor

/-! ### Stages -/

/-- Accept evidence at depth `N`. -/
def Accept (N : ℕ) : Claim → ℚ[X] → Prop
  | .nonnegative, p => Accepts N (nonnegCofactor p)
  | .positive, p => Accepts N p
  | .firstContact, p => p.IsRoot 1 ∧ Accepts N (contactCofactor p)

/-- Refute evidence at denominator `2 ^ N`. -/
def Refute (N : ℕ) (c : Claim) (p : ℚ[X]) : Prop := ∃ w : Witness, w.Refutes N p c

/-- Stage `N` of the search: accept evidence at depth `N` or refute evidence at denominator
`2 ^ N`. -/
def Stage (N : ℕ) (c : Claim) (p : ℚ[X]) : Prop := Accept N c p ∨ Refute N c p

theorem Accept.sound {N : ℕ} {c : Claim} {p : ℚ[X]} (h : Accept N c p) : c.Holds p := by
  cases c
  · by_cases hp : p = 0
    · intro u _
      simp [hp]
    have hA : Accepts N (Classical.choice (exists_decomposition p)).cofactor := by
      have := h
      simp only [Accept, nonnegCofactor, if_neg hp] at this
      exact this
    set d := Classical.choice (exists_decomposition p)
    intro u hu
    have hval : aeval u p =
        u ^ d.alpha * (1 - u) ^ d.beta * aeval u d.square ^ 2 * aeval u d.cofactor := by
      conv_lhs => rw [d.factor]
      simp
    rw [hval]
    have := hA.pos u hu
    have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have h0 := hu.1
    positivity
  · exact h.pos
  · exact (firstContact_iff_cofactor p).mpr ⟨h.1, h.2.pos⟩

theorem Refute.sound {N : ℕ} {c : Claim} {p : ℚ[X]} (h : Refute N c p) : ¬ c.Holds p := by
  obtain ⟨w, hw⟩ := h
  exact hw.sound

/-- Accept completeness: a claim that holds has accept evidence at some depth. -/
theorem accept_complete {c : Claim} {p : ℚ[X]} (h : c.Holds p) : ∃ N, Accept N c p := by
  cases c
  · by_cases hp : p = 0
    · obtain ⟨N, hN⟩ := accepts_of_pos (h := 1) (fun u _ => by simp)
      refine ⟨N, ?_⟩
      simp only [Accept, nonnegCofactor, if_pos hp]
      exact hN
    obtain ⟨N, hN⟩ := accepts_of_pos
      (decomposition_cofactor_pos hp (Classical.choice (exists_decomposition p)) h)
    refine ⟨N, ?_⟩
    simp only [Accept, nonnegCofactor, if_neg hp]
    exact hN
  · exact accepts_of_pos h
  · obtain ⟨hr, hpos⟩ := (firstContact_iff_cofactor p).mp h
    obtain ⟨N, hN⟩ := accepts_of_pos hpos
    exact ⟨N, hr, hN⟩

/-- T1: the search is total; every claim and every `p : ℚ[X]` reach a stage. -/
theorem stage_total (c : Claim) (p : ℚ[X]) : ∃ N, Stage N c p := by
  by_cases h : c.Holds p
  · obtain ⟨N, hN⟩ := accept_complete h
    exact ⟨N, Or.inl hN⟩
  · obtain ⟨N, w, hw⟩ := Witness.complete h
    exact ⟨N, Or.inr ⟨w, hw⟩⟩

/-- Accept and refute evidence never coexist, at any pair of depths. -/
theorem stage_exclusive {N M : ℕ} {c : Claim} {p : ℚ[X]} :
    ¬ (Accept N c p ∧ Refute M c p) := fun ⟨ha, hr⟩ => hr.sound ha.sound

theorem Accept.mono {N M : ℕ} (hNM : N ≤ M) {c : Claim} {p : ℚ[X]} (h : Accept N c p) :
    Accept M c p := by
  cases c
  · exact Accepts.mono hNM h
  · exact Accepts.mono hNM h
  · exact ⟨h.1, Accepts.mono hNM h.2⟩

theorem Stage.mono {N M : ℕ} (hNM : N ≤ M) {c : Claim} {p : ℚ[X]} (h : Stage N c p) :
    Stage M c p := by
  rcases h with ha | hr
  · exact Or.inl (ha.mono hNM)
  · exact Or.inr (refutes_mono hNM hr)

open scoped Classical in
/-- The least stage: `Nat.find` on classically decided stages; it does not reduce. -/
def leastStage (c : Claim) (p : ℚ[X]) : ℕ := Nat.find (stage_total c p)

theorem stage_iff_leastStage_le (c : Claim) (p : ℚ[X]) (N : ℕ) :
    Stage N c p ↔ leastStage c p ≤ N := by
  classical
  constructor
  · intro h
    exact Nat.find_min' (stage_total c p) h
  · intro h
    exact (Nat.find_spec (stage_total c p)).mono h

/-- Which side the least stage takes is the truth of the claim. -/
theorem leastStage_spec (c : Claim) (p : ℚ[X]) :
    (c.Holds p → Accept (leastStage c p) c p) ∧
      (¬ c.Holds p → Refute (leastStage c p) c p) := by
  have hs := (stage_iff_leastStage_le c p _).mpr le_rfl
  refine ⟨fun h => hs.resolve_right fun hr => hr.sound h,
    fun h => hs.resolve_left fun ha => h ha.sound⟩


/-! ### Accept stages are certificates -/

/-- An accepting stage is a valid certificate: scale `1`, native degree, the uniform tiling of
depth `N`, of the claim's shape. -/
theorem Accept.certificate {N : ℕ} {c : Claim} {p : ℚ[X]} (h : Accept N c p) :
    ∃ cert : Certificate, cert.Valid p ∧ cert.scale = 1 ∧ cert.leaves = uniform N ∧
      cert.degree = cert.cofactor.natDegree ∧ (c = .positive → cert.PositiveShape) ∧
      (c = .firstContact → cert.FirstContactShape) := by
  have valid {α β : ℕ} {s q : ℚ[X]} (hfac : p = X ^ α * (1 - X) ^ β * s ^ 2 * q)
      (hq : Accepts N q) : (Certificate.ofFactor α β s q N).Valid p :=
    ⟨one_pos, by simp [Certificate.ofFactor, hfac], le_rfl, uniform_tiling N, hq⟩
  cases c
  · by_cases hp : p = 0
    · have hq : Accepts N 1 := by
        have := h
        simp only [Accept, nonnegCofactor, if_pos hp] at this
        exact this
      refine ⟨_, valid (α := 0) (β := 0) (s := 0) (by simp [hp]) hq, rfl, rfl, rfl, ?_,
        ?_⟩ <;>
        intro h <;> cases h
    · have hq : Accepts N (Classical.choice (exists_decomposition p)).cofactor := by
        have := h
        simp only [Accept, nonnegCofactor, if_neg hp] at this
        exact this
      refine ⟨_, valid (Classical.choice (exists_decomposition p)).factor hq, rfl, rfl, rfl,
        ?_, ?_⟩ <;>
        intro h <;> cases h
  · refine ⟨_, valid (α := 0) (β := 0) (s := 1) (by ring) h, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, natDegree_one, one_ne_zero⟩, ?_⟩
    intro h
    cases h
  · obtain ⟨hr, hq⟩ := h
    have hfac : p = X ^ 0 * (1 - X) ^ p.rootMultiplicity 1 * 1 ^ 2 * contactCofactor p := by
      conv_lhs => rw [contact_factor p]
      ring
    have hp : p ≠ 0 := by
      intro hp0
      have h1 := hq.pos 1 ⟨zero_le_one, le_rfl⟩
      rw [hp0, contactCofactor, zero_divByMonic, mul_zero, map_zero] at h1
      exact lt_irrefl 0 h1
    refine ⟨_, valid hfac hq, rfl, rfl, rfl, ?_,
      fun _ => ⟨rfl, (rootMultiplicity_pos hp).mpr hr, natDegree_one, one_ne_zero⟩⟩
    intro h
    cases h

/-! ### Explicit stages from root geometry -/

/-- The claim's cofactor, the polynomial the accept side tiles. -/
def cofactor : Claim → ℚ[X] → ℚ[X]
  | .nonnegative, p => nonnegCofactor p
  | .positive, p => p
  | .firstContact, p => contactCofactor p

/-- A claim that holds has a cofactor positive on `[0, 1]`. -/
theorem cofactor_pos {c : Claim} {p : ℚ[X]} (h : c.Holds p) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (cofactor c p) := by
  cases c
  · by_cases hp : p = 0
    · simp [cofactor, nonnegCofactor, hp]
    simp only [cofactor, nonnegCofactor, if_neg hp]
    exact decomposition_cofactor_pos hp _ h
  · exact h
  · exact ((firstContact_iff_cofactor p).mp h).2

theorem accept_of_accepts {N : ℕ} {c : Claim} {p : ℚ[X]} (h : c.Holds p)
    (hA : Accepts N (cofactor c p)) : Accept N c p := by
  cases c
  · exact hA
  · exact hA
  · exact ⟨((firstContact_iff_cofactor p).mp h).1, hA⟩

/-- Accept side, for a claim that holds: explicit depth from the minimum of the cofactor,
`δ ≤ h` on `[0, 1]` and `∑ |h_j| 2^j < 2^N δ`. -/
theorem stage_of_floor {c : Claim} {p : ℚ[X]} (h : c.Holds p) {δ : ℝ}
    (hfloor : ∀ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ aeval u (cofactor c p)) {N : ℕ}
    (hM : ∑ j ∈ Finset.range ((cofactor c p).natDegree + 1),
      |((cofactor c p).coeff j : ℝ)| * 2 ^ j < 2 ^ N * δ) : Stage N c p :=
  Or.inl (accept_of_accepts h (accepts_of_floor hfloor hM))

/-- Accept side, for a claim that holds: explicit depth from the non-real roots of the cofactor
(one circle), `1 ≤ 2^(N+1) |Im z|` for each. -/
theorem stage_of_im {c : Claim} {p : ℚ[X]} (h : c.Holds p) {N : ℕ}
    (him : ∀ z : ℂ, aeval z (cofactor c p) = 0 → z.im ≠ 0 → 1 ≤ 2 ^ (N + 1) * |z.im|) :
    Stage N c p :=
  Or.inl (accept_of_accepts h (accepts_of_im (cofactor_pos h) him))

/-- No root between two points: the values have one sign. -/
theorem same_sign {G : ℝ[X]} {x y : ℝ} (h : ∀ t ∈ Set.uIcc x y, G.eval t ≠ 0) :
    0 < G.eval x * G.eval y := by
  have hx := h x Set.left_mem_uIcc
  have hy := h y Set.right_mem_uIcc
  by_contra hle
  have hneg : G.eval x * G.eval y < 0 :=
    lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero hx hy)
  have h0 : (0 : ℝ) ∈ Set.uIcc (G.eval x) (G.eval y) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2.le, h1.le⟩
    · exact Or.inl ⟨h1.le, h2.le⟩
  obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc G.continuous.continuousOn h0
  exact h t ht ht0

theorem uIcc_sub {x y l r : ℝ} (hx : x ∈ Set.Ioo l r) (hy : y ∈ Set.Ioo l r) :
    Set.uIcc x y ⊆ Set.Ioo l r := by
  intro t ht
  rw [Set.mem_uIcc] at ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hx.1.trans_le h1, h2.trans_lt hy.2⟩
  · exact ⟨hy.1.trans_le h1, h2.trans_lt hx.2⟩

/-- Refute side, explicit denominator from a negative value: `p u < 0` at `u ∈ [0, 1)`, no root
of `p` in `(u - g, u]`, and `1 < 2^N g`. The point is `⌊u 2^N⌋ / 2^N`. -/
theorem stage_of_neg_gap {p : ℚ[X]} {u g : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hneg : aeval u p < 0) (hgap : ∀ t ∈ Set.Ioc (u - g) u, aeval t p ≠ 0) {N : ℕ}
    (hN : 1 < 2 ^ N * g) (c : Claim) : Stage N c p := by
  have h2 := two_pow_pos' N
  set n := ⌊u * 2 ^ N⌋₊
  have hn1 : (n : ℝ) ≤ u * 2 ^ N := Nat.floor_le (mul_nonneg hu.1 h2.le)
  have hn2 : u * 2 ^ N < n + 1 := Nat.lt_floor_add_one _
  have hnlt : n < 2 ^ N :=
    (Nat.floor_lt (mul_nonneg hu.1 h2.le)).mpr (by push_cast; nlinarith [hu.2])
  set x : ℝ := (n : ℝ) / 2 ^ N
  have hx1 : x ≤ u := by rw [div_le_iff₀ h2]; exact hn1
  have hx2 : u - g < x := by
    rw [lt_div_iff₀ h2]
    nlinarith
  have hs := same_sign (G := p.map (algebraMap ℚ ℝ)) (x := x) (y := u) fun t ht => by
    rw [← aeval_eq_map]
    rw [Set.uIcc_of_le hx1] at ht
    exact hgap t ⟨hx2.trans_le ht.1, ht.2⟩
  rw [← aeval_eq_map, ← aeval_eq_map] at hs
  have hxneg : aeval x p < 0 := by
    by_contra hx
    exact (mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hx) hneg.le).not_gt hs
  rw [aeval_eq_map, ← eval_dyadic_neg] at hxneg
  exact Or.inr ⟨_, point_of_neg hnlt hxneg c⟩

/-- Refute side, explicit denominator from the root gap: an interior zero `z` of `p ≠ 0` with no
other root of `p` within `g`, and `1 < 2^N g`. The radical has opposite signs at
`(⌈z 2^N⌉ - 1) / 2^N` and `(⌊z 2^N⌋ + 1) / 2^N`. -/
theorem stage_of_root_gap {p : ℚ[X]} (hp : p ≠ 0) {z g : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : aeval z p = 0) (hgap : ∀ t, t ≠ z → |t - z| < g → aeval t p ≠ 0) {N : ℕ}
    (hN : 1 < 2 ^ N * g) {c : Claim} (hc : c ≠ .nonnegative) : Stage N c p := by
  have h2 := two_pow_pos' N
  set G := (radical p).map (algebraMap ℚ ℝ)
  have hG : G ≠ 0 := map_ne_zero' radical_ne_zero _
  have hmul : Odd (G.rootMultiplicity z) := by
    have h := radical_rootMultiplicity hp (algebraMap ℚ ℝ) z
    rw [if_pos (by rwa [IsRoot.def, ← aeval_eq_map])] at h
    rw [h]
    exact odd_one
  obtain ⟨δ, hδ, hsign⟩ := odd_sign_local hG hmul
  have hg : 0 < g := by
    by_contra hg
    exact absurd hN (not_lt.mpr (by nlinarith [not_lt.mp hg]))
  set ε := min δ g / 2 with hεdef
  have hm : 0 < min δ g := lt_min hδ hg
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεδ : ε < δ := by rw [hεdef]; linarith [min_le_left δ g]
  have hεg : ε < g := by rw [hεdef]; linarith [min_le_right δ g]
  have hG0 (t : ℝ) (ht : t ≠ z) (htg : |t - z| < g) : G.eval t ≠ 0 := by
    rw [← aeval_eq_map, Ne, radical_aeval_eq_zero_iff hp]
    exact hgap t ht htg
  set t := z * 2 ^ N
  have ht0 : 0 < t := mul_pos hz.1 h2
  have hc1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht0).ne'
  set a := ⌈t⌉₊ - 1
  set b := ⌊t⌋₊ + 1
  have ha_cast : (a : ℝ) = ⌈t⌉₊ - 1 := by rw [Nat.cast_sub hc1, Nat.cast_one]
  have ha1 : (a : ℝ) < t := by rw [ha_cast]; linarith [Nat.ceil_lt_add_one ht0.le]
  have ha2 : t - 1 ≤ a := by rw [ha_cast]; linarith [Nat.le_ceil t]
  have hb1 : t < b := by push_cast [b]; exact Nat.lt_floor_add_one t
  have hb2 : (b : ℝ) ≤ t + 1 := by push_cast [b]; linarith [Nat.floor_le ht0.le]
  have hbN : b ≤ 2 ^ N := by
    have : ⌊t⌋₊ < 2 ^ N := (Nat.floor_lt ht0.le).mpr (by
      push_cast; exact mul_lt_of_lt_one_left h2 hz.2)
    omega
  have hinv : 1 / 2 ^ N < g := by rw [div_lt_iff₀ h2]; linarith
  set x : ℝ := (a : ℝ) / 2 ^ N
  set y : ℝ := (b : ℝ) / 2 ^ N
  have hx1 : x < z := by rw [div_lt_iff₀ h2]; exact ha1
  have hx2 : z - g < x := by
    have : z - 1 / 2 ^ N ≤ x := by
      rw [le_div_iff₀ h2, sub_mul, div_mul_cancel₀ _ h2.ne']
      exact ha2
    linarith
  have hy1 : z < y := by rw [lt_div_iff₀ h2]; exact hb1
  have hy2 : y < z + g := by
    have : y ≤ z + 1 / 2 ^ N := by
      rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
      exact hb2
    linarith
  have hleft : ∀ s ∈ Set.Ioo (z - g) z, G.eval s ≠ 0 := fun s hs =>
    hG0 s hs.2.ne (by rw [abs_sub_comm, abs_of_pos (by linarith [hs.2])]; linarith [hs.1])
  have hright : ∀ s ∈ Set.Ioo z (z + g), G.eval s ≠ 0 := fun s hs =>
    hG0 s hs.1.ne' (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2])
  have hxa := same_sign (G := G) (x := x) (y := z - ε) fun s hs =>
    hleft s (uIcc_sub ⟨hx2, hx1⟩ ⟨by linarith, by linarith⟩ hs)
  have hyb := same_sign (G := G) (x := y) (y := z + ε) fun s hs =>
    hright s (uIcc_sub ⟨hy1, hy2⟩ ⟨by linarith, by linarith⟩ hs)
  have hab := hsign (z - ε) ⟨by linarith, by linarith⟩ (z + ε) ⟨by linarith, by linarith⟩
  have hxy : G.eval x * G.eval y < 0 := by
    have hprod : 0 < (G.eval x * G.eval (z - ε)) * (G.eval y * G.eval (z + ε)) :=
      mul_pos hxa hyb
    have e : (G.eval x * G.eval (z - ε)) * (G.eval y * G.eval (z + ε)) =
        (G.eval x * G.eval y) * (G.eval (z - ε) * G.eval (z + ε)) := by ring
    rw [e] at hprod
    by_contra hge
    exact (mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hge) hab.le).not_gt hprod
  have hablt : a < b := by
    have : (a : ℝ) < b := by linarith
    exact_mod_cast this
  refine Or.inr ⟨.bracket a b, ?_⟩
  have hw : Witness.Refutes N p .positive (.bracket a b) :=
    ⟨hablt, hbN, (eval_dyadic_mul_neg _ N a b).mpr hxy⟩
  cases c
  · exact absurd rfl hc
  · exact hw
  · exact hw

end

end Navier.Semantics.UnitSign.Decision.Search

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.Accepts.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.Accepts.lift

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.accepts_of_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.accepts_of_im

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.decomposition_cofactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.decomposition_cofactor_pos

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.stage_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.stage_total

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.stage_iff_leastStage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.stage_iff_leastStage_le

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.Accept.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.Accept.certificate

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.stage_of_neg_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.stage_of_neg_gap

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.stage_of_root_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.stage_of_root_gap
