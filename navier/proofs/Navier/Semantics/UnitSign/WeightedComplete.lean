import Navier.Semantics.UnitSign.WeightedBridge
import Navier.Semantics.UnitSign.Language
import Navier.Semantics.UnitSign.OneCircle

/-! Completeness of weighted-square certificates.

* Real completeness (Markov and Lukács, list form): a real polynomial nonnegative on `[0, 1]` is
  an offset-free core at every formal degree `n ≥ deg`, with real data (`Weighted.real_complete`).
  Induction on real factors: a real root outside `(0, 1)`, an interior root (of multiplicity at
  least two, splitting off `(X - x)^2`), or a conjugate pair; products of cores are cores
  (`Weighted.Cone.mul`).
* Rational completeness for `Positive` (`Weighted.rat_positive_complete`): with `d = deg p`,
  `μ = min p` and `B = d / 2 + 1`, subtract a rational offset `0 < E < μ / 2` and a buffer
  `η ∑_{i < B} X^(2i)` with `0 < η < μ / (2B)`, take real squares, round their coefficients to
  rationals so that every residual coefficient has absolute value `≤ η / 2`, and write the exact
  residual plus buffer with squares `X^i`, `X^(i+1)`, `(1 - X) X^i`.
* `Nonnegative` and `FirstContact` through the landed factorization and endpoint extraction, and
  the characterizations `weighted_nonnegative_iff`, `weighted_positive_iff`,
  `weighted_firstContact_iff`.

Scope. The real theorem is the list form (weighted sums of real squares per block); one square per
block over `ℝ` is not formalized. Rational completeness is qualitative: no height or dyadic
exponent bound is stated. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial

set_option autoImplicit false

noncomputable section

namespace Weighted

section Product

variable {K : Type*} [Field K]

/-- Pairwise products of two lists, square polynomials multiplied by `h`. -/
def prodList (h : K[X]) (l₁ l₂ : List (K × K[X])) : List (K × K[X]) :=
  l₁.flatMap fun a => l₂.map fun b => (a.1 * b.1, h * a.2 * b.2)

theorem sumSq_map_mul (c : K) (F : K[X]) (l : List (K × K[X])) :
    sumSq (l.map fun b => (c * b.1, F * b.2)) = C c * F ^ 2 * sumSq l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, sumSq_cons, ih, map_mul]
    ring

theorem sumSq_prodList (h : K[X]) (l₁ l₂ : List (K × K[X])) :
    sumSq (prodList h l₁ l₂) = h ^ 2 * sumSq l₁ * sumSq l₂ := by
  induction l₁ with
  | nil => simp [prodList]
  | cons a l ih =>
    simp only [prodList, List.flatMap_cons, sumSq_append, sumSq_cons] at ih ⊢
    rw [ih]
    have := sumSq_map_mul a.1 (h * a.2) l₂
    simp only [mul_assoc] at this ⊢
    rw [this]
    ring

theorem weights_prodList [LinearOrder K] [IsStrictOrderedRing K] {h : K[X]}
    {l₁ l₂ : List (K × K[X])} (h₁ : Weights l₁) (h₂ : Weights l₂) :
    Weights (prodList h l₁ l₂) := by
  intro e he
  obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
  exact mul_nonneg (h₁ a ha) (h₂ b hb)

theorem natDegree_prodList {h : K[X]} {l₁ l₂ : List (K × K[X])} :
    ∀ e ∈ prodList h l₁ l₂, ∃ a ∈ l₁, ∃ b ∈ l₂,
      e.2.natDegree ≤ h.natDegree + a.2.natDegree + b.2.natDegree := by
  intro e he
  obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
  exact ⟨a, ha, b, hb, natDegree_mul_le.trans (add_le_add natDegree_mul_le le_rfl)⟩

theorem Cone.mul_even_even [LinearOrder K] [IsStrictOrderedRing K] {a b : ℕ} {f g : K[X]}
    (hf : Cone (2 * a) f) (hg : Cone (2 * b) g) : Cone (2 * a + 2 * b) (f * g) := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hcf, rfl⟩ := hf
  obtain ⟨G₁, G₂, hG₁, hG₂, hcg, rfl⟩ := hg
  rw [caps_even] at hcf hcg
  rw [show 2 * a + 2 * b = 2 * (a + b) by ring]
  have hw := natDegree_mul_le (p := (X : K[X])) (q := 1 - X)
  have hX := natDegree_X_le (R := K)
  have hY := natDegree_one_sub_X_le (R := K)
  refine ⟨prodList 1 F₁ G₁ ++ prodList (X * (1 - X)) F₂ G₂,
    prodList 1 F₁ G₂ ++ prodList 1 F₂ G₁,
    weights_append (weights_prodList hF₁ hG₁) (weights_prodList hF₂ hG₂),
    weights_append (weights_prodList hF₁ hG₂) (weights_prodList hF₂ hG₁), ?_, ?_⟩
  · rw [caps_even]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.1 x hx
        have := hcg.1 y hy
        simp only [natDegree_one] at hd
        omega
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.2 x hx
        have := hcg.2 y hy
        omega
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.1 x hx
        have := hcg.2 y hy
        simp only [natDegree_one] at hd
        omega
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.2 x hx
        have := hcg.1 y hy
        simp only [natDegree_one] at hd
        omega
  · rw [core_even, core_even, core_even, sumSq_append, sumSq_append, sumSq_prodList,
      sumSq_prodList, sumSq_prodList, sumSq_prodList]
    simp only [C_0, zero_add]
    ring

theorem Cone.mul_even_odd [LinearOrder K] [IsStrictOrderedRing K] {a b : ℕ} {f g : K[X]}
    (hf : Cone (2 * a) f) (hg : Cone (2 * b + 1) g) : Cone (2 * a + (2 * b + 1)) (f * g) := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hcf, rfl⟩ := hf
  obtain ⟨G₁, G₂, hG₁, hG₂, hcg, rfl⟩ := hg
  rw [caps_even] at hcf
  rw [caps_odd] at hcg
  rw [show 2 * a + (2 * b + 1) = 2 * (a + b) + 1 by ring]
  have hX := natDegree_X_le (R := K)
  have hY := natDegree_one_sub_X_le (R := K)
  refine ⟨prodList 1 F₁ G₁ ++ prodList (1 - X) F₂ G₂, prodList 1 F₁ G₂ ++ prodList X F₂ G₁,
    weights_append (weights_prodList hF₁ hG₁) (weights_prodList hF₂ hG₂),
    weights_append (weights_prodList hF₁ hG₂) (weights_prodList hF₂ hG₁), ?_, ?_⟩
  · rw [caps_odd]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.1 x hx
        have := hcg.1 y hy
        simp only [natDegree_one] at hd
        omega
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.2 x hx
        have := hcg.2 y hy
        omega
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.1 x hx
        have := hcg.2 y hy
        simp only [natDegree_one] at hd
        omega
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.2 x hx
        have := hcg.1 y hy
        omega
  · rw [core_even, core_odd, core_odd, sumSq_append, sumSq_append, sumSq_prodList,
      sumSq_prodList, sumSq_prodList, sumSq_prodList]
    simp only [C_0, zero_add]
    ring

theorem Cone.mul_odd_odd [LinearOrder K] [IsStrictOrderedRing K] {a b : ℕ} {f g : K[X]}
    (hf : Cone (2 * a + 1) f) (hg : Cone (2 * b + 1) g) :
    Cone (2 * a + 1 + (2 * b + 1)) (f * g) := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hcf, rfl⟩ := hf
  obtain ⟨G₁, G₂, hG₁, hG₂, hcg, rfl⟩ := hg
  rw [caps_odd] at hcf hcg
  rw [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring]
  have hX := natDegree_X_le (R := K)
  have hY := natDegree_one_sub_X_le (R := K)
  refine ⟨prodList X F₁ G₁ ++ prodList (1 - X) F₂ G₂, prodList 1 F₁ G₂ ++ prodList 1 F₂ G₁,
    weights_append (weights_prodList hF₁ hG₁) (weights_prodList hF₂ hG₂),
    weights_append (weights_prodList hF₁ hG₂) (weights_prodList hF₂ hG₁), ?_, ?_⟩
  · rw [caps_even]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.1 x hx
        have := hcg.1 y hy
        omega
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.2 x hx
        have := hcg.2 y hy
        omega
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.1 x hx
        have := hcg.2 y hy
        simp only [natDegree_one] at hd
        omega
      · obtain ⟨x, hx, y, hy, hd⟩ := natDegree_prodList e he
        have := hcf.2 x hx
        have := hcg.1 y hy
        simp only [natDegree_one] at hd
        omega
  · rw [core_odd, core_odd, core_even, sumSq_append, sumSq_append, sumSq_prodList,
      sumSq_prodList, sumSq_prodList, sumSq_prodList]
    simp only [C_0, zero_add]
    ring

/-- Products of cores are cores, formal degrees adding. With `w = X (1 - X)`: even times even
`(S₁ + w S₂)(T₁ + w T₂) = S₁T₁ + w² S₂T₂ + w (S₁T₂ + S₂T₁)`; even times odd uses
`w X = (1 - X) X²` and `w (1 - X) = X (1 - X)²`; odd times odd is
`X² S₁T₁ + (1 - X)² S₂T₂ + w (S₁T₂ + S₂T₁)`. -/
theorem Cone.mul [LinearOrder K] [IsStrictOrderedRing K] {a b : ℕ} {f g : K[X]} (hf : Cone a f)
    (hg : Cone b g) : Cone (a + b) (f * g) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' b
  · exact Cone.mul_even_even hf hg
  · exact Cone.mul_even_odd hf hg
  · have h := Cone.mul_even_odd hg hf
    rwa [mul_comm g f, show 2 * k + (2 * m + 1) = 2 * m + 1 + 2 * k by ring] at h
  · exact Cone.mul_odd_odd hf hg

end Product

section Real

/-- Nonnegativity on an open interval extends to its closure. -/
theorem eval_nonneg_of_Ioo {g : ℝ[X]} {a b : ℝ} (hab : a < b)
    (h : ∀ u ∈ Set.Ioo a b, 0 ≤ g.eval u) : ∀ u ∈ Set.Icc a b, 0 ≤ g.eval u := by
  have hclosed : IsClosed {u : ℝ | 0 ≤ g.eval u} := isClosed_le continuous_const g.continuous
  intro u hu
  rw [← closure_Ioo hab.ne] at hu
  exact closure_minimal h hclosed hu

theorem Cone.linear_left {x : ℝ} (hx : x ≤ 0) : Cone 1 (X - C x) := by
  have h := (Cone.first_odd (m := 0) (sub_nonneg.mpr (hx.trans zero_le_one))
    (F := (1 : ℝ[X])) (by simp)).add
    (Cone.second_odd (m := 0) (neg_nonneg.mpr hx) (G := (1 : ℝ[X])) (by simp))
  convert h using 1
  simp only [map_sub, map_one, map_neg, one_pow, mul_one]
  ring

theorem Cone.linear_right {x : ℝ} (hx : 1 ≤ x) : Cone 1 (C x - X) := by
  have h := (Cone.first_odd (m := 0) (sub_nonneg.mpr hx) (F := (1 : ℝ[X])) (by simp)).add
    (Cone.second_odd (m := 0) (zero_le_one.trans hx) (G := (1 : ℝ[X])) (by simp))
  convert h using 1
  simp only [map_sub, map_one, one_pow, mul_one]
  ring

theorem Cone.sq_linear (x : ℝ) : Cone 2 ((X - C x) ^ 2) := by
  have h := Cone.first_even (m := 1) zero_le_one (F := X - C x) (natDegree_X_sub_C_le x)
  simpa using h

theorem Cone.quadratic {a s : ℝ} (h : 0 ≤ s - a ^ 2) : Cone 2 (X ^ 2 - C (2 * a) * X + C s) := by
  have h₁ := Cone.first_even (m := 1) zero_le_one (F := X - C a) (natDegree_X_sub_C_le a)
  have h₂ := Cone.const (K := ℝ) 2 h
  convert h₁.add h₂ using 1
  simp only [map_one, one_mul, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- Real completeness at the exact degree, by induction on real factors. -/
theorem real_cone (d : ℕ) : ∀ q : ℝ[X], q.natDegree = d →
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval u) → Cone d q := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro q hd hnn
  by_cases hq0 : q = 0
  · subst hq0
    exact Cone.zero d
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0
    have hc := eq_C_of_natDegree_eq_zero hd
    have := hnn 0 ⟨le_rfl, zero_le_one⟩
    rw [hc, eval_C] at this
    rw [hc]
    exact Cone.const 0 this
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q
    (by rw [degree_eq_natDegree hq0, hd]; exact_mod_cast h0.ne')
  by_cases him : z.im = 0
  · set x := z.re
    have hroot : q.eval x = 0 := OneCircle.eval_eq_zero_of_aeval hz him
    obtain ⟨r, hqr⟩ : ∃ r, q = (X - C x) * r :=
      ⟨q /ₘ (X - C x), (mul_divByMonic_eq_iff_isRoot.mpr hroot).symm⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hqr
      exact hq0 hqr
    have hdr : d = 1 + r.natDegree := by
      rw [← hd, hqr, natDegree_mul (X_sub_C_ne_zero x) hr0, natDegree_X_sub_C]
    have hval (u : ℝ) : q.eval u = (u - x) * r.eval u := by
      rw [hqr, eval_mul, eval_sub, eval_X, eval_C]
    rcases le_or_gt x 0 with hx | hx
    · have hr : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r.eval u := by
        refine eval_nonneg_of_Ioo zero_lt_one fun u hu => ?_
        have := hnn u (Set.Ioo_subset_Icc_self hu)
        rw [hval] at this
        exact (mul_nonneg_iff_of_pos_left (by linarith [hu.1])).mp this
      have h := (Cone.linear_left hx).mul (ih r.natDegree (by omega) r rfl hr)
      rw [hqr, hdr]
      exact h
    rcases le_or_gt 1 x with hx1 | hx1
    · have hr : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (-r).eval u := by
        refine eval_nonneg_of_Ioo zero_lt_one fun u hu => ?_
        have := hnn u (Set.Ioo_subset_Icc_self hu)
        rw [hval] at this
        rw [eval_neg]
        nlinarith [hu.2]
      have h := (Cone.linear_right hx1).mul
        (ih (-r).natDegree (by rw [natDegree_neg]; omega) (-r) rfl hr)
      rw [natDegree_neg] at h
      rw [show q = (C x - X) * -r by rw [hqr]; ring, hdr]
      exact h
    · have hrx : r.eval x = 0 := by
        have h1 : 0 ≤ r.eval x := by
          refine eval_nonneg_of_Ioo hx1 (fun u hu => ?_) x ⟨le_rfl, hx1.le⟩
          have := hnn u ⟨hx.le.trans hu.1.le, hu.2.le⟩
          rw [hval] at this
          exact (mul_nonneg_iff_of_pos_left (by linarith [hu.1])).mp this
        have h2 : 0 ≤ (-r).eval x := by
          refine eval_nonneg_of_Ioo hx (fun u hu => ?_) x ⟨hx.le, le_rfl⟩
          have := hnn u ⟨hu.1.le, hu.2.le.trans hx1.le⟩
          rw [hval] at this
          rw [eval_neg]
          nlinarith [hu.2]
        rw [eval_neg] at h2
        linarith
      obtain ⟨r', hrr⟩ : ∃ r', r = (X - C x) * r' :=
        ⟨r /ₘ (X - C x), (mul_divByMonic_eq_iff_isRoot.mpr hrx).symm⟩
      have hr'0 : r' ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hrr
        exact hr0 hrr
      have hdr' : r.natDegree = 1 + r'.natDegree := by
        rw [hrr, natDegree_mul (X_sub_C_ne_zero x) hr'0, natDegree_X_sub_C]
      have hval' (u : ℝ) : q.eval u = (u - x) ^ 2 * r'.eval u := by
        rw [hval, hrr, eval_mul, eval_sub, eval_X, eval_C]
        ring
      have hpos (u : ℝ) (hu : u ≠ x) (hu' : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ r'.eval u := by
        have := hnn u hu'
        rw [hval'] at this
        exact (mul_nonneg_iff_of_pos_left
          (by have : u - x ≠ 0 := sub_ne_zero.mpr hu; positivity)).mp this
      have hr' : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r'.eval u := by
        intro u hu
        rcases le_total u x with hux | hux
        · exact eval_nonneg_of_Ioo hx (fun v hv => hpos v hv.2.ne
            ⟨hv.1.le, hv.2.le.trans hx1.le⟩) u ⟨hu.1, hux⟩
        · exact eval_nonneg_of_Ioo hx1 (fun v hv => hpos v hv.1.ne'
            ⟨hx.le.trans hv.1.le, hv.2.le⟩) u ⟨hux, hu.2⟩
      have h := (Cone.sq_linear x).mul (ih r'.natDegree (by omega) r' rfl hr')
      rw [show q = (X - C x) ^ 2 * r' by rw [hqr, hrr]; ring, show d = 2 + r'.natDegree by omega]
      exact h
  · obtain ⟨r, hqr⟩ := q.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
    set Q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) with hQdef
    have hQ : Q.natDegree = 2 := by
      rw [hQdef]
      compute_degree!
    have hQ0 : Q ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hQ
      exact absurd hQ (by norm_num)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hqr
      exact hq0 hqr
    have hdr : d = 2 + r.natDegree := by
      rw [← hd, hqr, natDegree_mul hQ0 hr0, hQ]
    have hs : ‖z‖ ^ 2 - z.re ^ 2 = z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hQpos (u : ℝ) : 0 < Q.eval u := by
      rw [hQdef]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
      have : 0 < z.im ^ 2 := by positivity
      nlinarith [sq_nonneg (u - z.re)]
    have hr : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r.eval u := by
      intro u hu
      have := hnn u hu
      rw [hqr, eval_mul] at this
      exact (mul_nonneg_iff_of_pos_left (hQpos u)).mp this
    have hQc : Cone 2 Q := Cone.quadratic (by rw [hs]; positivity)
    have h := hQc.mul (ih r.natDegree (by omega) r rfl hr)
    rw [hqr, hdr]
    exact h

/-- Real completeness (Markov and Lukács, list form): a real polynomial nonnegative on `[0, 1]`
is an offset-free core at every formal degree `n ≥ deg q`, with nonnegative real weights and
the natural degree caps. -/
theorem real_complete {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n)
    (hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval u) : Cone n q :=
  (real_cone q.natDegree q rfl hnn).mono hq

end Real

section Multipliers

variable {R : Type*} [CommRing R]

/-- The multiplier of the first block at formal degree `n`: `1` or `X`. -/
def mult₁ (n : ℕ) : R[X] := if n % 2 = 0 then 1 else X

/-- The multiplier of the second block at formal degree `n`: `X (1 - X)` or `1 - X`. -/
def mult₂ (n : ℕ) : R[X] := if n % 2 = 0 then X * (1 - X) else 1 - X

theorem core_zero (n : ℕ) (l₁ l₂ : List (R × R[X])) :
    core n 0 l₁ l₂ = mult₁ n * sumSq l₁ + mult₂ n * sumSq l₂ := by
  unfold core mult₁ mult₂
  split_ifs <;> simp

theorem mult₁_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (mult₁ n : R[X]).map f = mult₁ n := by
  unfold mult₁
  split_ifs <;> simp

theorem mult₂_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (mult₂ n : R[X]).map f = mult₂ n := by
  unfold mult₂
  split_ifs <;> simp

end Multipliers

theorem abs_coeff_mult₁ (n i : ℕ) : |(mult₁ n : ℝ[X]).coeff i| ≤ 1 := by
  unfold mult₁
  split_ifs
  · rw [coeff_one]
    split_ifs <;> norm_num
  · rw [coeff_X]
    split_ifs <;> norm_num

theorem abs_coeff_mult₂ (n i : ℕ) : |(mult₂ n : ℝ[X]).coeff i| ≤ 1 := by
  unfold mult₂
  split_ifs
  · rw [show (X * (1 - X) : ℝ[X]) = X - X ^ 2 by ring, coeff_sub, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num
  · rw [coeff_sub, coeff_one, coeff_X]
    split_ifs <;> norm_num

theorem natDegree_sumSq_le {K : Type*} [Field K] {l : List (K × K[X])} {b : ℕ}
    (h : ∀ e ∈ l, e.2.natDegree ≤ b) : (sumSq l).natDegree ≤ 2 * b := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [sumSq_cons]
    refine (natDegree_add_le _ _).trans
      (max_le ?_ (ih fun e' h' => h e' (List.mem_cons_of_mem _ h')))
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    have := h e (List.mem_cons_self ..)
    omega

theorem natDegree_sumSq_le' {K : Type*} [Field K] {l : List (K × K[X])} {m : ℕ}
    (h : ∀ e ∈ l, e.2.natDegree + 1 ≤ m) : (X * (1 - X) * sumSq l).natDegree ≤ 2 * m := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [sumSq_cons, mul_add]
    refine (natDegree_add_le _ _).trans
      (max_le ?_ (ih fun e' h' => h e' (List.mem_cons_of_mem _ h')))
    have := h e (List.mem_cons_self ..)
    have hw := natDegree_mul_le (p := (X : K[X])) (q := 1 - X)
    have h1 := natDegree_X_le (R := K)
    have h2 := natDegree_one_sub_X_le (R := K)
    refine natDegree_mul_le.trans ?_
    have h3 := natDegree_C_mul_le e.1 (e.2 ^ 2)
    have h4 := natDegree_pow_le (p := e.2) (n := 2)
    omega

/-- A core with natural caps has degree at most its formal degree. -/
theorem natDegree_core_le {K : Type*} [Field K] {n : ℕ} {l₁ l₂ : List (K × K[X])}
    (h : Caps n l₁ l₂) : (core n 0 l₁ l₂).natDegree ≤ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [caps_even] at h
    rw [core_even, C_0, zero_add]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_sumSq_le h.1) (natDegree_sumSq_le' h.2))
  · rw [caps_odd] at h
    rw [core_odd, C_0, zero_add]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have := natDegree_sumSq_le h.1
      have := natDegree_mul_le (p := (X : K[X])) (q := sumSq l₁)
      have := natDegree_X_le (R := K)
      omega
    · have := natDegree_sumSq_le h.2
      have := natDegree_mul_le (p := (1 - X : K[X])) (q := sumSq l₂)
      have := natDegree_one_sub_X_le (R := K)
      omega

/-- Coefficient bound for a product; only coefficients up to `j` enter. -/
theorem abs_coeff_mul_le {f g : ℝ[X]} {A B : ℝ} {j : ℕ} (hf : ∀ i ≤ j, |f.coeff i| ≤ A)
    (hg : ∀ i ≤ j, |g.coeff i| ≤ B) : |(f * g).coeff j| ≤ (j + 1) * (A * B) := by
  rw [coeff_mul]
  calc |∑ x ∈ antidiagonal j, f.coeff x.1 * g.coeff x.2|
      ≤ ∑ x ∈ antidiagonal j, |f.coeff x.1 * g.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ antidiagonal j, A * B := by
        refine Finset.sum_le_sum fun x hx => ?_
        have h1 := Finset.antidiagonal.fst_le hx
        have h2 := Finset.antidiagonal.snd_le hx
        rw [abs_mul]
        exact mul_le_mul (hf _ h1) (hg _ h2) (abs_nonneg _) ((abs_nonneg _).trans (hf _ h1))
    _ = (j + 1) * (A * B) := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring

/-- Rounding one real square: rational coefficients within `ρ` keep every coefficient of the
square up to `D` within `ε`. -/
theorem approx_sq (D : ℕ) (F : ℝ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℚ[X], G.natDegree ≤ F.natDegree ∧
      ∀ j ≤ D, |(F ^ 2 - (G.map (algebraMap ℚ ℝ)) ^ 2).coeff j| ≤ ε := by
  set N := F.natDegree
  set M : ℝ := ∑ i ∈ range (N + 1), |F.coeff i| with hMdef
  have hM (i : ℕ) : |F.coeff i| ≤ M := by
    by_cases hi : i ≤ N
    · exact Finset.single_le_sum (f := fun j => |F.coeff j|) (fun j _ => abs_nonneg _)
        (mem_range.mpr (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
      exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set ρ : ℝ := min 1 (ε / ((D + 1) * (2 * M + 1))) with hρdef
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hex : ∀ i : ℕ, ∃ r : ℚ, |F.coeff i - r| < ρ := fun i => by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show F.coeff i - ρ < F.coeff i + ρ by linarith)
    exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose r hr using hex
  set G : ℚ[X] := ∑ i ∈ range (N + 1), C (r i) * X ^ i with hGdef
  have hGd : G.natDegree ≤ N := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.lt_succ_iff.mp (mem_range.mp hi)
  set Gr := G.map (algebraMap ℚ ℝ) with hGrdef
  have hGrc (i : ℕ) : Gr.coeff i = if i < N + 1 then (r i : ℝ) else 0 := by
    rw [hGrdef, coeff_map, hGdef, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      mem_range]
    split_ifs <;> simp
  have hΔ (i : ℕ) : |(F - Gr).coeff i| ≤ ρ := by
    rw [coeff_sub, hGrc]
    split_ifs with hi
    · exact (hr i).le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero, abs_zero]
      exact hρ.le
  have hS (i : ℕ) : |(F + Gr).coeff i| ≤ 2 * M + 1 := by
    rw [coeff_add]
    have hG : |Gr.coeff i| ≤ M + 1 := by
      rw [hGrc]
      split_ifs
      · have h1 := (hr i).le
        have h2 := hM i
        calc |(r i : ℝ)| = |F.coeff i - (F.coeff i - r i)| := by ring_nf
          _ ≤ |F.coeff i| + |F.coeff i - r i| := abs_sub _ _
          _ ≤ M + 1 := by linarith
      · rw [abs_zero]
        linarith
    calc |F.coeff i + Gr.coeff i| ≤ |F.coeff i| + |Gr.coeff i| := abs_add_le _ _
      _ ≤ 2 * M + 1 := by linarith [hM i]
  refine ⟨G, hGd, fun j hj => ?_⟩
  rw [show F ^ 2 - Gr ^ 2 = (F - Gr) * (F + Gr) by ring]
  have hb := abs_coeff_mul_le (j := j) (fun i _ => hΔ i) (fun i _ => hS i)
  have hj' : (j : ℝ) + 1 ≤ D + 1 := by
    have : (j : ℝ) ≤ D := by exact_mod_cast hj
    linarith
  have hρε : ρ * ((D + 1) * (2 * M + 1)) ≤ ε := by
    have : ρ ≤ ε / ((D + 1) * (2 * M + 1)) := min_le_right _ _
    calc ρ * ((D + 1) * (2 * M + 1)) ≤ ε / ((D + 1) * (2 * M + 1)) * ((D + 1) * (2 * M + 1)) :=
          by gcongr
      _ = ε := by field_simp
  calc |((F - Gr) * (F + Gr)).coeff j| ≤ (j + 1) * (ρ * (2 * M + 1)) := hb
    _ ≤ (D + 1) * (ρ * (2 * M + 1)) := by gcongr
    _ = ρ * ((D + 1) * (2 * M + 1)) := by ring
    _ ≤ ε := hρε

/-- Rounding a list of real weighted squares to rational squares of weight `1`. -/
theorem approx_list (D : ℕ) (L : List (ℝ × ℝ[X])) (hL : Weights L) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : List (ℚ × ℚ[X]), Weights M ∧ (∀ e ∈ M, ∃ e' ∈ L, e.2.natDegree ≤ e'.2.natDegree) ∧
      ∀ j ≤ D, |(sumSq L - (sumSq M).map (algebraMap ℚ ℝ)).coeff j| ≤ ε := by
  induction L generalizing ε with
  | nil => exact ⟨[], weights_nil, by simp, fun j _ => by simpa using hε.le⟩
  | cons e L ih =>
    have he := hL e (List.mem_cons_self ..)
    obtain ⟨M, hM, hMd, hMe⟩ := ih (fun e' h => hL e' (List.mem_cons_of_mem _ h)) (half_pos hε)
    obtain ⟨G, hGd, hGe⟩ := approx_sq D (C (Real.sqrt e.1) * e.2) (half_pos hε)
    refine ⟨(1, G) :: M, ?_, ?_, fun j hj => ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | h
      · exact zero_le_one
      · exact hM e' h
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | h
      · exact ⟨e, List.mem_cons_self .., hGd.trans (natDegree_C_mul_le _ _)⟩
      · obtain ⟨e'', h'', hd⟩ := hMd e' h
        exact ⟨e'', List.mem_cons_of_mem _ h'', hd⟩
    · have hsq : C e.1 * e.2 ^ 2 = (C (Real.sqrt e.1) * e.2) ^ 2 := by
        rw [mul_pow, ← C_pow, Real.sq_sqrt he]
      have : sumSq (e :: L) - (sumSq ((1, G) :: M)).map (algebraMap ℚ ℝ) =
          ((C (Real.sqrt e.1) * e.2) ^ 2 - (G.map (algebraMap ℚ ℝ)) ^ 2) +
            (sumSq L - (sumSq M).map (algebraMap ℚ ℝ)) := by
        rw [sumSq_cons, sumSq_cons, hsq]
        simp only [Polynomial.map_add, Polynomial.map_pow, map_one, one_mul]
        ring
      rw [this, coeff_add]
      calc _ ≤ |((C (Real.sqrt e.1) * e.2) ^ 2 - (G.map (algebraMap ℚ ℝ)) ^ 2).coeff j| +
            |(sumSq L - (sumSq M).map (algebraMap ℚ ℝ)).coeff j| := abs_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (hGe j hj) (hMe j hj)
        _ = ε := by ring

theorem caps_of_le {K L : Type*} [Field K] [Field L] {n : ℕ} {l₁ l₂ : List (K × K[X])}
    {m₁ m₂ : List (L × L[X])} (h : Caps n l₁ l₂)
    (h₁ : ∀ e ∈ m₁, ∃ e' ∈ l₁, e.2.natDegree ≤ e'.2.natDegree)
    (h₂ : ∀ e ∈ m₂, ∃ e' ∈ l₂, e.2.natDegree ≤ e'.2.natDegree) : Caps n m₁ m₂ := by
  unfold Caps at h ⊢
  split_ifs at h ⊢
  · refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨e', he', hd⟩ := h₁ e he
      exact hd.trans (h.1 e' he')
    · obtain ⟨e', he', hd⟩ := h₂ e he
      have := h.2 e' he'
      omega
  · refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨e', he', hd⟩ := h₁ e he
      exact hd.trans (h.1 e' he')
    · obtain ⟨e', he', hd⟩ := h₂ e he
      exact hd.trans (h.2 e' he')

/-- Rounding a real core: a rational polynomial whose image is a real core at formal degree `n`
is within `δ` of a rational core, coefficientwise. -/
theorem approx_cone {n : ℕ} {q : ℚ[X]} (hq : Cone n (q.map (algebraMap ℚ ℝ))) {δ : ℚ}
    (hδ : 0 < δ) : ∃ f : ℚ[X], Cone n f ∧ ∀ j, |(q - f).coeff j| ≤ δ := by
  obtain ⟨L₁, L₂, hL₁, hL₂, hcaps, hqe⟩ := hq
  have hε : (0 : ℝ) < δ / (2 * (n + 1)) := by
    have : (0 : ℝ) < δ := by exact_mod_cast hδ
    positivity
  obtain ⟨M₁, hM₁, hM₁d, hM₁e⟩ := approx_list n L₁ hL₁ hε
  obtain ⟨M₂, hM₂, hM₂d, hM₂e⟩ := approx_list n L₂ hL₂ hε
  have hcM : Caps n M₁ M₂ := caps_of_le hcaps hM₁d hM₂d
  refine ⟨core n 0 M₁ M₂, ⟨M₁, M₂, hM₁, hM₂, hcM, rfl⟩, fun j => ?_⟩
  have hqd : q.natDegree ≤ n := by
    have := natDegree_core_le hcaps
    rwa [← hqe, natDegree_map] at this
  have hdeg : (q - core n 0 M₁ M₂).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hqd (natDegree_core_le hcM))
  by_cases hj : j ≤ n
  · have key : (((q - core n 0 M₁ M₂).coeff j : ℚ) : ℝ) =
        (mult₁ n * (sumSq L₁ - (sumSq M₁).map (algebraMap ℚ ℝ)) +
          mult₂ n * (sumSq L₂ - (sumSq M₂).map (algebraMap ℚ ℝ))).coeff j := by
      have h1 : (((q - core n 0 M₁ M₂).coeff j : ℚ) : ℝ) =
          ((q - core n 0 M₁ M₂).map (algebraMap ℚ ℝ)).coeff j := by
        rw [coeff_map, eq_ratCast]
      rw [h1, Polynomial.map_sub, hqe, core_zero, core_zero, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_mul, mult₁_map, mult₂_map]
      congr 1
      ring
    have b₁ := abs_coeff_mul_le (j := j) (fun i _ => abs_coeff_mult₁ n i)
      (fun i hi => hM₁e i (hi.trans hj))
    have b₂ := abs_coeff_mul_le (j := j) (fun i _ => abs_coeff_mult₂ n i)
      (fun i hi => hM₂e i (hi.trans hj))
    have hj' : (j : ℝ) + 1 ≤ n + 1 := by
      have : (j : ℝ) ≤ n := by exact_mod_cast hj
      linarith
    rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, key, coeff_add]
    have hn : (0 : ℝ) < n + 1 := by positivity
    calc _ ≤ |(mult₁ n * (sumSq L₁ - (sumSq M₁).map (algebraMap ℚ ℝ))).coeff j| +
          |(mult₂ n * (sumSq L₂ - (sumSq M₂).map (algebraMap ℚ ℝ))).coeff j| := abs_add_le _ _
      _ ≤ (j + 1) * (1 * ((δ : ℝ) / (2 * (n + 1)))) +
          (j + 1) * (1 * ((δ : ℝ) / (2 * (n + 1)))) := add_le_add b₁ b₂
      _ ≤ (n + 1) * (1 * ((δ : ℝ) / (2 * (n + 1)))) +
          (n + 1) * (1 * ((δ : ℝ) / (2 * (n + 1)))) := by
          gcongr
      _ = (δ : ℝ) := by
          field_simp
          ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    exact hδ.le

section Repair

variable {K : Type*} [Field K] [LinearOrder K]

theorem Cone.natDegree_le {n : ℕ} {f : K[X]} (hf : Cone n f) : f.natDegree ≤ n := by
  obtain ⟨l₁, l₂, -, -, hc, rfl⟩ := hf
  exact natDegree_core_le hc

/-- One odd monomial with any sign, paid by the even monomial below it:
`c X^(2i+1) + |c| X^(2i)` is a core at every formal degree `n ≥ 2i + 1`. For `c < 0` it is
`|c| X^(2i) (1 - X)`; for `c ≥ 0` even `n` uses `X^(2i+1) = X (1 - X) X^(2i) + X^(2i+2)`. -/
theorem Cone.odd_monomial [IsStrictOrderedRing K] {n i : ℕ} (hi : 2 * i + 1 ≤ n) (c : K) :
    Cone n (C c * X ^ (2 * i + 1) + C |c| * X ^ (2 * i)) := by
  have hXi := natDegree_X_pow_le (R := K) i
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases le_or_gt 0 c with hc | hc
    · rw [abs_of_nonneg hc]
      have h1 := Cone.second_even (m := m) hc (G := X ^ i) (by omega)
      have h2 := Cone.first_even (m := m) hc (F := X ^ (i + 1))
        ((natDegree_X_pow_le _).trans (by omega))
      have h3 := Cone.even_monomial (n := 2 * m) (i := i) (by omega) hc
      convert (h1.add h2).add h3 using 1
      ring
    · rw [abs_of_neg hc]
      have hc' : 0 ≤ -c := by linarith
      have h1 := Cone.first_even (m := m) hc' (F := (1 - X) * X ^ i)
        (natDegree_mul_le.trans (by have := natDegree_one_sub_X_le (R := K); omega))
      have h2 := Cone.second_even (m := m) hc' (G := X ^ i) (by omega)
      convert h1.add h2 using 1
      simp only [map_neg]
      ring
  · rcases le_or_gt 0 c with hc | hc
    · rw [abs_of_nonneg hc]
      have h1 := Cone.first_odd (m := m) hc (F := X ^ i) (by omega)
      have h3 := Cone.even_monomial (n := 2 * m + 1) (i := i) (by omega) hc
      convert h1.add h3 using 1
      ring
    · rw [abs_of_neg hc]
      have h1 := Cone.second_odd (m := m) (by linarith : 0 ≤ -c) (G := X ^ i) (by omega)
      convert h1 using 1
      simp only [map_neg]
      ring

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∑ j ∈ range (2 * k), g j = ∑ i ∈ range k, (g (2 * i) + g (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- Exact repair: a residual whose coefficients are at most `η / 2` in size, plus the buffer
`η ∑_{i ≤ n/2} X^(2i)`, is a core at formal degree `n`. Each even monomial pays for its own
coefficient and for the odd one above it (`Cone.odd_monomial`). -/
theorem Cone.repair [IsStrictOrderedRing K] (n : ℕ) {η : K} {e : K[X]} (hd : e.natDegree ≤ n)
    (he : ∀ j, |e.coeff j| ≤ η / 2) :
    Cone n (C η * ∑ i ∈ range (n / 2 + 1), X ^ (2 * i) + e) := by
  have hsplit : e = ∑ i ∈ range (n / 2 + 1),
      (C (e.coeff (2 * i)) * X ^ (2 * i) + C (e.coeff (2 * i + 1)) * X ^ (2 * i + 1)) := by
    conv_lhs => rw [as_sum_range' e (2 * (n / 2 + 1)) (by omega)]
    rw [sum_range_two_mul]
    simp only [← C_mul_X_pow_eq_monomial]
  have hpiece : ∀ i ∈ range (n / 2 + 1), Cone n (C η * X ^ (2 * i) +
      (C (e.coeff (2 * i)) * X ^ (2 * i) + C (e.coeff (2 * i + 1)) * X ^ (2 * i + 1))) := by
    intro i hi
    have hiK : i ≤ n / 2 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hb : |e.coeff (2 * i)| + |e.coeff (2 * i + 1)| ≤ η := by
      linarith [he (2 * i), he (2 * i + 1)]
    have hlow := neg_abs_le (e.coeff (2 * i))
    by_cases hodd : 2 * i + 1 ≤ n
    · have h1 := Cone.even_monomial hiK
        (c := η + e.coeff (2 * i) - |e.coeff (2 * i + 1)|) (by linarith)
      have h2 := Cone.odd_monomial hodd (e.coeff (2 * i + 1))
      convert h1.add h2 using 1
      simp only [map_add, map_sub]
      ring
    · have h0 : e.coeff (2 * i + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 := Cone.even_monomial hiK (c := η + e.coeff (2 * i))
        (by linarith [abs_nonneg (e.coeff (2 * i + 1))])
      convert h1 using 1
      rw [h0, C_0, zero_mul, add_zero, map_add]
      ring
  have hsum : ∑ i ∈ range (n / 2 + 1), (C η * X ^ (2 * i) +
      (C (e.coeff (2 * i)) * X ^ (2 * i) + C (e.coeff (2 * i + 1)) * X ^ (2 * i + 1))) =
      C η * ∑ i ∈ range (n / 2 + 1), X ^ (2 * i) + e := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, ← hsplit]
  rw [← hsum]
  exact Cone.sum _ _ hpiece

end Repair

/-- Rational completeness for `Positive`: a rational polynomial positive on `[0, 1]` is a
positive rational offset plus a rational offset-free core at its natural degree. -/
theorem rat_positive_complete (p : ℚ[X]) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ E : ℚ, 0 < E ∧ Cone p.natDegree (p - C E) := by
  set d := p.natDegree with hddef
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one' ℝ)) (p.continuous_aeval.continuousOn)
  set μ := aeval u₀ p with hμdef
  have hμ : 0 < μ := hpos u₀ hu₀
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ ≤ aeval u p := fun u hu => hmin hu
  obtain ⟨E, hE0, hE⟩ := exists_rat_btwn (half_pos hμ)
  set B : ℕ := d / 2 + 1 with hBdef
  have hB : (0 : ℝ) < B := by positivity
  obtain ⟨η, hη0, hη⟩ := exists_rat_btwn (show (0 : ℝ) < μ / (2 * B) by positivity)
  set r : ℚ[X] := ∑ i ∈ range B, X ^ (2 * i) with hrdef
  have hr (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : aeval u r ≤ B := by
    simp only [hrdef, map_sum, map_pow, aeval_X]
    calc ∑ i ∈ range B, u ^ (2 * i) ≤ ∑ _i ∈ range B, (1 : ℝ) :=
          sum_le_sum fun i _ => pow_le_one₀ hu.1 hu.2
      _ = B := by simp
  have hr0 (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ aeval u r := by
    simp only [hrdef, map_sum, map_pow, aeval_X]
    exact sum_nonneg fun i _ => pow_nonneg hu.1 _
  set q : ℚ[X] := p - C E - C η * r with hqdef
  have hq : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (q.map (algebraMap ℚ ℝ)).eval u := by
    intro u hu
    rw [← aeval_eq_eval_map]
    simp only [hqdef, map_sub, map_mul, aeval_C, eq_ratCast]
    have h1 := hle u hu
    have h2 := hr u hu
    have h3 := hr0 u hu
    have hη' : (η : ℝ) * B < μ / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * B)).mp hη
      linarith
    have : (η : ℝ) * aeval u r ≤ η * B := mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hη0.le)
    linarith
  have hrd : r.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_X_pow_le _).trans (by have := mem_range.mp hi; omega)
  have hqd : q.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le le_rfl
      (by simp))) ((natDegree_C_mul_le _ _).trans hrd))
  have hreal : Cone d (q.map (algebraMap ℚ ℝ)) := real_complete (by rwa [natDegree_map]) hq
  have hη0' : (0 : ℚ) < η := by exact_mod_cast hη0
  obtain ⟨f, hf, hfe⟩ := approx_cone hreal (half_pos hη0')
  have hed : (q - f).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le hqd hf.natDegree_le)
  have hrep := Cone.repair d hed hfe
  refine ⟨E, by exact_mod_cast hE0, ?_⟩
  convert hrep.add hf using 1
  rw [hqdef, hrdef]
  ring

/-- A factorization `k p = X^α (1 - X)^β s² h` with `h > 0` on `[0, 1]` becomes a weighted
certificate with the same scale, endpoint exponents and square factor, and a positive offset. -/
theorem of_factor {p s h : ℚ[X]} {k : ℚ} {α β : ℕ} (hk : 0 < k) (hs : s ≠ 0)
    (hfac : C k * p = X ^ α * (1 - X) ^ β * s ^ 2 * h)
    (hh : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u h) :
    ∃ c : WeightedCertificate, c.Valid p ∧ 0 < c.offset ∧ c.scale = k ∧ c.alpha = α ∧
      c.beta = β ∧ c.square = s := by
  obtain ⟨E, hE, F, G, hF, hG, hcaps, hcore⟩ := rat_positive_complete h hh
  have hh0 : h ≠ 0 := by
    rintro rfl
    have := hh 0 ⟨le_rfl, zero_le_one⟩
    simp at this
  have hne1 : (1 - X : ℚ[X]) ≠ 0 := by
    intro h1
    have := congrArg natDegree h1
    rw [natDegree_one_sub_X, natDegree_zero] at this
    exact one_ne_zero this
  have hdeg : p.natDegree = α + β + 2 * s.natDegree + h.natDegree := by
    have := congrArg natDegree hfac
    rw [natDegree_C_mul hk.ne', natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ hne1)) (pow_ne_zero _ hs)) hh0, natDegree_mul (mul_ne_zero
      (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hne1)) (pow_ne_zero _ hs),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hne1), natDegree_X_pow,
      natDegree_pow, natDegree_one_sub_X, natDegree_pow] at this
    omega
  have hn : WeightedCertificate.coreDegree ⟨k, α, β, s, E, F, G⟩ p = h.natDegree := by
    simp only [WeightedCertificate.coreDegree, hdeg]
    omega
  refine ⟨⟨k, α, β, s, E, F, G⟩, ⟨hk, hs, hE.le, hF, hG, by simp only [hdeg]; omega,
    by rw [hn]; exact hcaps, ?_⟩, hE, rfl, rfl, rfl, rfl⟩
  rw [WeightedCertificate.core, hn, hfac]
  congr 1
  rw [core_offset, ← hcore]
  ring

end Weighted

open Weighted

/-- Markov and Lukács over `ℝ`, even formal degree `2m`, list form: a real polynomial of degree
`≤ 2m` nonnegative on `[0, 1]` is `∑ c F² + X (1 - X) ∑ d G²` with `c, d ≥ 0`, `deg F ≤ m`,
`deg G ≤ m - 1` (no `G` when `m = 0`). -/
theorem real_interval_even {m : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ 2 * m)
    (hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval u) :
    ∃ A B : List (ℝ × ℝ[X]), (∀ e ∈ A ++ B, 0 ≤ e.1) ∧ (∀ e ∈ A, e.2.natDegree ≤ m) ∧
      (∀ e ∈ B, e.2.natDegree + 1 ≤ m) ∧
      q = (A.map fun e => C e.1 * e.2 ^ 2).sum +
        X * (1 - X) * (B.map fun e => C e.1 * e.2 ^ 2).sum := by
  obtain ⟨A, B, hA, hB, hc, hq⟩ := real_complete hq hnn
  rw [caps_even] at hc
  rw [core_even, C_0, zero_add] at hq
  exact ⟨A, B, weights_append hA hB, hc.1, hc.2, hq⟩

/-- Markov and Lukács over `ℝ`, odd formal degree `2m + 1`, list form: a real polynomial of
degree `≤ 2m + 1` nonnegative on `[0, 1]` is `X ∑ c F² + (1 - X) ∑ d G²` with `c, d ≥ 0` and
`deg F, deg G ≤ m`. -/
theorem real_interval_odd {m : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ 2 * m + 1)
    (hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval u) :
    ∃ A B : List (ℝ × ℝ[X]), (∀ e ∈ A ++ B, 0 ≤ e.1) ∧ (∀ e ∈ A, e.2.natDegree ≤ m) ∧
      (∀ e ∈ B, e.2.natDegree ≤ m) ∧
      q = X * (A.map fun e => C e.1 * e.2 ^ 2).sum +
        (1 - X) * (B.map fun e => C e.1 * e.2 ^ 2).sum := by
  obtain ⟨A, B, hA, hB, hc, hq⟩ := real_complete hq hnn
  rw [caps_odd] at hc
  rw [core_odd, C_0, zero_add] at hq
  exact ⟨A, B, weights_append hA hB, hc.1, hc.2, hq⟩

/-- Completeness for `Nonnegative`: every rational polynomial nonnegative on `[0, 1]` has a
weighted certificate; a nonzero one has one with positive offset. -/
theorem complete_weighted_nonneg (p : ℚ[X]) (hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p) :
    ∃ c : WeightedCertificate, c.Valid p ∧ (p ≠ 0 → 0 < c.offset) := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨WeightedCertificate.flat 0 [] [], WeightedCertificate.flat_valid le_rfl weights_nil
      weights_nil ?_ ?_, fun h => absurd rfl h⟩
    · rw [natDegree_zero, show (0 : ℕ) = 2 * 0 from rfl, caps_even]
      simp
    · rw [natDegree_zero, show (0 : ℕ) = 2 * 0 from rfl, core_even]
      simp
  obtain ⟨α, β, s, h, hfac, hh⟩ := factorization_complete p hp hnn
  have hs : s ≠ 0 := by
    rintro rfl
    apply hp
    rw [hfac]
    ring
  obtain ⟨c, hc, hE, -⟩ := of_factor one_pos hs (by rw [C_1, one_mul, ← hfac]) hh
  exact ⟨c, hc, fun _ => hE⟩

/-- Completeness for `Positive`, at the natural degrees: scale `1`, no endpoint powers, `S = 1`. -/
theorem complete_weighted_pos (p : ℚ[X]) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ c : WeightedCertificate, c.Valid p ∧ c.PositiveShape ∧ c.scale = 1 ∧ c.square = 1 := by
  obtain ⟨c, hc, hE, hk, hα, hβ, hs⟩ := of_factor (p := p) (s := 1) (h := p) (α := 0) (β := 0)
    one_pos one_ne_zero (by rw [C_1]; ring) hpos
  exact ⟨c, hc, ⟨hE, hα, hβ, by rw [hs, natDegree_one]⟩, hk, hs⟩

/-- Completeness for `FirstContact`: the full power of `1 - X` in the wrapper, a constant square
and a positive core. -/
theorem complete_weighted_firstContact (p : ℚ[X])
    (hpos : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) (hone : aeval (1 : ℝ) p = 0) :
    ∃ c : WeightedCertificate, c.Valid p ∧ c.FirstContactShape := by
  obtain ⟨c₀, hc₀, ⟨hα, hβ, hd, hne⟩, -⟩ := complete_firstContact p hpos hone
  obtain ⟨c, hc, hE, -, hcα, hcβ, hcs⟩ :=
    of_factor hc₀.scale_pos hne hc₀.factor hc₀.cofactor_pos
  exact ⟨c, hc, hE, hcα.trans hα, hcβ ▸ hβ, by rw [hcs, hd]⟩

/-- `Nonnegative` characterized by weighted certificates: soundness and completeness. -/
theorem weighted_nonnegative_iff (p : ℚ[X]) :
    (∃ c : WeightedCertificate, c.Valid p) ↔ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p :=
  ⟨fun ⟨_, hc⟩ => hc.nonneg, fun hnn =>
    let ⟨c, hc, _⟩ := complete_weighted_nonneg p hnn
    ⟨c, hc⟩⟩

/-- `Positive` characterized by weighted certificates. -/
theorem weighted_positive_iff (p : ℚ[X]) :
    (∃ c : WeightedCertificate, c.Valid p ∧ c.PositiveShape) ↔
      ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p :=
  ⟨fun ⟨_, hc, hs⟩ => hc.pos hs, fun hpos =>
    let ⟨c, hc, hs, _⟩ := complete_weighted_pos p hpos
    ⟨c, hc, hs⟩⟩

/-- `FirstContact` characterized by weighted certificates. -/
theorem weighted_firstContact_iff (p : ℚ[X]) :
    (∃ c : WeightedCertificate, c.Valid p ∧ c.FirstContactShape) ↔
      (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0 :=
  ⟨fun ⟨_, hc, hs⟩ => hc.firstContact hs, fun ⟨hpos, hone⟩ =>
    complete_weighted_firstContact p hpos hone⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Weighted.Cone.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.Cone.mul

/-- info: 'Navier.Semantics.UnitSign.Weighted.real_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.real_complete

/-- info: 'Navier.Semantics.UnitSign.real_interval_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.real_interval_even

/-- info: 'Navier.Semantics.UnitSign.real_interval_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.real_interval_odd

/-- info: 'Navier.Semantics.UnitSign.Weighted.approx_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.approx_cone

/-- info: 'Navier.Semantics.UnitSign.Weighted.Cone.repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.Cone.repair

/-- info: 'Navier.Semantics.UnitSign.Weighted.rat_positive_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.rat_positive_complete

/-- info: 'Navier.Semantics.UnitSign.Weighted.of_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.of_factor

/-- info: 'Navier.Semantics.UnitSign.complete_weighted_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.complete_weighted_nonneg

/-- info: 'Navier.Semantics.UnitSign.complete_weighted_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.complete_weighted_pos

/-- info: 'Navier.Semantics.UnitSign.complete_weighted_firstContact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.complete_weighted_firstContact

/-- info: 'Navier.Semantics.UnitSign.weighted_nonnegative_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_nonnegative_iff

/-- info: 'Navier.Semantics.UnitSign.weighted_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_positive_iff

/-- info: 'Navier.Semantics.UnitSign.weighted_firstContact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_firstContact_iff
