import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Gronwall

/-! # Uniform quadratic growth of the action

Terms `vᵀ Sᵢ v / mᵢ(x)` with free PSD forms `Sᵢ` and affine masses `mᵢ` (an abstract class, not
the landed RT₀ cells). `L = Σᵢ vᵀ Sᵢ v / mᵢ(x)`, `G(x) = Σᵢ Sᵢ / mᵢ(x)`, and `variation x v d w`
is the explicit first-variation formula for `L_x·d + L_v·w`.
* Bregman identity, with all masses positive at `x` and `y`:
  `L(y, u) - L(x, v) - variation x v (y - x) (u - v) = Σᵢ qᵢ(u - ρᵢ v)/mᵢ(y)`,
  `ρᵢ = mᵢ(y)/mᵢ(x)`: the perspective gap, exact, with no Hessian.
* Schur completion, with PSD forms and positive masses at `y`: if `G(y) ũ = (G(y) - G(x)) v`
  then the right side is at least `(w + ũ)ᵀ G(y) (w + ũ)`, `w = u - v`. This replaces the
  Hessian step of the report (`D²L ≥ 2 (w + T d)ᵀ G (w + T d)`) by its integrated form.
* `‖ũ‖ ≤ (L_G V/λ) ‖y - x‖` when `|zᵀ(G(y) - G(x))z'| ≤ L_G ‖y - x‖ ‖z‖ ‖z'‖`, `‖v‖ ≤ V` and
  `G(y) ≥ λ > 0`.
* With `d(0) = 0`, `‖d(t)‖ ≤ ∫₀ᵗ ‖d'‖`, and the `L²` Gronwall bound gives the form of (8.1)
  proved in `coercivity`: `λ e^{-2ah} ‖ṽ - v‖₂² ≤ ∫₀ʰ (L(r̃, ṽ) - L(r, v) - variation r v d d')`,
  `d = r̃ - r`, `a = L_G V/λ`, for two `C¹` paths with a common start in a set `K` where all
  masses are positive, the forms are PSD, `G ≥ λ > 0` and `G` satisfies the `L_G` bound
  above, provided `L_G, V, h ≥ 0` and the base speed satisfies `‖v(t)‖ ≤ V` on `[0, h]`.
  Identifying the integral of `variation` with the derivative of the action `DA(r)[d]`, which
  needs differentiation under the integral, is a separate step not taken here. The rate cone and
  the state polygon are not used.
Norms on velocities and states here are Euclidean, `euclid z = √(z₁² + z₂²)`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

open PotentialLower (Coord)

noncomputable section

/-- The Euclidean norm on `Coord`. -/
def euclid (z : Coord) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

theorem euclid_nonneg (z : Coord) : 0 ≤ euclid z := Real.sqrt_nonneg _

theorem euclid_sq (z : Coord) : euclid z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem dot_le (z y : Coord) : z.1 * y.1 + z.2 * y.2 ≤ euclid z * euclid y := by
  have h : (z.1 * y.1 + z.2 * y.2) ^ 2 ≤ (euclid z * euclid y) ^ 2 := by
    rw [mul_pow, euclid_sq, euclid_sq]
    nlinarith [sq_nonneg (z.1 * y.2 - z.2 * y.1)]
  exact (abs_le_of_sq_le_sq' h (mul_nonneg (euclid_nonneg _) (euclid_nonneg _))).2

theorem euclid_add (z y : Coord) : euclid (z + y) ≤ euclid z + euclid y := by
  have d := dot_le z y
  have h : euclid (z + y) ^ 2 ≤ (euclid z + euclid y) ^ 2 := by
    rw [euclid_sq, add_sq, euclid_sq, euclid_sq]
    simp only [Prod.fst_add, Prod.snd_add]
    nlinarith
  exact (abs_le_of_sq_le_sq' h (add_nonneg (euclid_nonneg _) (euclid_nonneg _))).2

theorem euclid_neg (z : Coord) : euclid (-z) = euclid z := by
  simp [euclid]

theorem euclid_sub_ge (z y : Coord) : euclid z - euclid y ≤ euclid (z + y) := by
  have := euclid_add (z + y) (-y)
  rw [add_neg_cancel_right, euclid_neg] at this
  linarith

theorem euclid_smul (c : ℝ) (z : Coord) : euclid (c • z) = |c| * euclid z := by
  unfold euclid
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * z.1) ^ 2 + (c * z.2) ^ 2 = c ^ 2 * (z.1 ^ 2 + z.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-! ## Terms -/

/-- `vᵀ S v / m(x)` with `S = [[s₁₁, s₁₂], [s₁₂, s₂₂]]` and `m(x) = m₀ + b₁ x₁ + b₂ x₂`. -/
structure MassTerm where
  s₁₁ : ℝ
  s₁₂ : ℝ
  s₂₂ : ℝ
  m₀ : ℝ
  b₁ : ℝ
  b₂ : ℝ

namespace MassTerm

/-- The polarized form `uᵀ S v`. -/
def form (T : MassTerm) (u v : Coord) : ℝ :=
  T.s₁₁ * u.1 * v.1 + T.s₁₂ * (u.1 * v.2 + u.2 * v.1) + T.s₂₂ * u.2 * v.2

def mass (T : MassTerm) (x : Coord) : ℝ := T.m₀ + T.b₁ * x.1 + T.b₂ * x.2

/-- `S` is positive semidefinite. -/
def PSD (T : MassTerm) : Prop := 0 ≤ T.s₁₁ ∧ 0 ≤ T.s₂₂ ∧ T.s₁₂ ^ 2 ≤ T.s₁₁ * T.s₂₂

theorem form_self_nonneg {T : MassTerm} (h : T.PSD) (z : Coord) : 0 ≤ T.form z z := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  unfold form
  rcases h₁.lt_or_eq with p | p
  · have e : T.s₁₁ * (T.s₁₁ * z.1 * z.1 + T.s₁₂ * (z.1 * z.2 + z.2 * z.1) + T.s₂₂ * z.2 * z.2) =
        (T.s₁₁ * z.1 + T.s₁₂ * z.2) ^ 2 + (T.s₁₁ * T.s₂₂ - T.s₁₂ ^ 2) * z.2 ^ 2 := by ring
    have : 0 ≤ T.s₁₁ * (T.s₁₁ * z.1 * z.1 + T.s₁₂ * (z.1 * z.2 + z.2 * z.1) +
        T.s₂₂ * z.2 * z.2) := by
      rw [e]; nlinarith [sq_nonneg (T.s₁₁ * z.1 + T.s₁₂ * z.2), sq_nonneg z.2]
    exact (mul_nonneg_iff_of_pos_left p).1 this
  · have : T.s₁₂ = 0 := by nlinarith [sq_nonneg T.s₁₂]
    rw [← p, this]
    nlinarith [sq_nonneg z.2]

theorem form_symm (T : MassTerm) (u v : Coord) : T.form u v = T.form v u := by
  unfold form; ring

end MassTerm

variable {ι : Type*} [Fintype ι]

/-- `L(x, v) = Σᵢ vᵀ Sᵢ v / mᵢ(x)`. -/
def lagrangian (T : ι → MassTerm) (x v : Coord) : ℝ := ∑ i, (T i).form v v / (T i).mass x

/-- `L_x(x, v)·d + L_v(x, v)·w`. -/
def variation (T : ι → MassTerm) (x v d w : Coord) : ℝ :=
  ∑ i, (2 * (T i).form v w / (T i).mass x -
    (T i).form v v * ((T i).b₁ * d.1 + (T i).b₂ * d.2) / (T i).mass x ^ 2)

/-- `zᵀ G(x) z'`. -/
def metric (T : ι → MassTerm) (x z z' : Coord) : ℝ := ∑ i, (T i).form z z' / (T i).mass x

theorem metric_expand (T : ι → MassTerm) (x z z' : Coord) :
    metric T x z z' = z.1 * z'.1 * (∑ i, (T i).s₁₁ / (T i).mass x) +
      (z.1 * z'.2 + z.2 * z'.1) * (∑ i, (T i).s₁₂ / (T i).mass x) +
      z.2 * z'.2 * (∑ i, (T i).s₂₂ / (T i).mass x) := by
  simp only [metric, MassTerm.form, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- S1, Bregman identity of one term (perspective gap), for positive masses at `x` and `y`. -/
theorem term_bregman (T : MassTerm) {x y v u : Coord} (hx : 0 < T.mass x) (hy : 0 < T.mass y) :
    T.form u u / T.mass y - T.form v v / T.mass x -
        (2 * T.form v (u - v) / T.mass x -
          T.form v v * (T.b₁ * (y - x).1 + T.b₂ * (y - x).2) / T.mass x ^ 2) =
      T.form (u - (T.mass y / T.mass x) • v) (u - (T.mass y / T.mass x) • v) / T.mass y := by
  have e : T.mass y = T.mass x + (T.b₁ * (y - x).1 + T.b₂ * (y - x).2) := by
    simp only [MassTerm.mass, Prod.fst_sub, Prod.snd_sub]; ring
  rw [show T.b₁ * (y - x).1 + T.b₂ * (y - x).2 = T.mass y - T.mass x by linarith]
  simp only [MassTerm.form, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  field_simp
  ring

/-- S1, Bregman identity of the action density, for positive masses at `x` and `y`. -/
theorem bregman_eq (T : ι → MassTerm) {x y v u : Coord} (hx : ∀ i, 0 < (T i).mass x)
    (hy : ∀ i, 0 < (T i).mass y) :
    lagrangian T y u - lagrangian T x v - variation T x v (y - x) (u - v) =
      ∑ i, (T i).form (u - ((T i).mass y / (T i).mass x) • v)
        (u - ((T i).mass y / (T i).mass x) • v) / (T i).mass y := by
  simp only [lagrangian, variation, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => term_bregman (T i) (hx i) (hy i)

/-- S1, Schur completion. With PSD forms and positive masses at `y`, if
`Σᵢ (Sᵢ(ũ, z) + cᵢ Sᵢ(v, z))/mᵢ(y) = 0` for every `z`, then
`Σᵢ qᵢ(w - cᵢ v)/mᵢ(y) ≥ (w + ũ)ᵀ G(y) (w + ũ)`. -/
theorem schur (T : ι → MassTerm) {y v w u : Coord} {c : ι → ℝ} (hy : ∀ i, 0 < (T i).mass y)
    (psd : ∀ i, (T i).PSD)
    (hu : ∀ z, ∑ i, ((T i).form u z + c i * (T i).form v z) / (T i).mass y = 0) :
    metric T y (w + u) (w + u) ≤
      ∑ i, (T i).form (w - c i • v) (w - c i • v) / (T i).mass y := by
  have term (i : ι) : (T i).form (w - c i • v) (w - c i • v) / (T i).mass y =
      (T i).form (w + u) (w + u) / (T i).mass y +
        (T i).form (u + c i • v) (u + c i • v) / (T i).mass y -
        2 * (((T i).form u w + c i * (T i).form v w) / (T i).mass y) -
        2 * (((T i).form u u + c i * (T i).form v u) / (T i).mass y) := by
    simp only [MassTerm.form, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => term i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu w, hu u]
  have : 0 ≤ ∑ i, (T i).form (u + c i • v) (u + c i • v) / (T i).mass y :=
    Finset.sum_nonneg fun i _ => div_nonneg ((T i).form_self_nonneg (psd i) _) (hy i).le
  simp only [metric]
  linarith

/-- A positive definite `2 × 2` system is solvable. -/
theorem solve_two {g₁₁ g₁₂ g₂₂ ψ₁ ψ₂ lam : ℝ} (hlam : 0 < lam)
    (ell : ∀ z : Coord, lam * (z.1 ^ 2 + z.2 ^ 2) ≤
      z.1 * z.1 * g₁₁ + (z.1 * z.2 + z.2 * z.1) * g₁₂ + z.2 * z.2 * g₂₂) :
    ∃ u : Coord, g₁₁ * u.1 + g₁₂ * u.2 = ψ₁ ∧ g₁₂ * u.1 + g₂₂ * u.2 = ψ₂ := by
  have h₁ : lam * (1 ^ 2 + 0 ^ 2) ≤ 1 * 1 * g₁₁ + (1 * 0 + 0 * 1) * g₁₂ + 0 * 0 * g₂₂ :=
    ell (1, 0)
  have h₂ : lam * ((-g₁₂) ^ 2 + g₁₁ ^ 2) ≤
      -g₁₂ * -g₁₂ * g₁₁ + (-g₁₂ * g₁₁ + g₁₁ * -g₁₂) * g₁₂ + g₁₁ * g₁₁ * g₂₂ := ell (-g₁₂, g₁₁)
  have g0 : 0 < g₁₁ := by nlinarith
  have det : 0 < g₁₁ * g₂₂ - g₁₂ ^ 2 := by
    have q : 0 < lam * ((-g₁₂) ^ 2 + g₁₁ ^ 2) := mul_pos hlam (by positivity)
    have : 0 < g₁₁ * (g₁₁ * g₂₂ - g₁₂ ^ 2) := by nlinarith
    exact (mul_pos_iff_of_pos_left g0).1 this
  have hd := det.ne'
  refine ⟨((g₂₂ * ψ₁ - g₁₂ * ψ₂) / (g₁₁ * g₂₂ - g₁₂ ^ 2),
    (g₁₁ * ψ₂ - g₁₂ * ψ₁) / (g₁₁ * g₂₂ - g₁₂ ^ 2)), ?_, ?_⟩
  · change g₁₁ * ((g₂₂ * ψ₁ - g₁₂ * ψ₂) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) +
      g₁₂ * ((g₁₁ * ψ₂ - g₁₂ * ψ₁) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) = ψ₁
    rw [show g₁₁ * ((g₂₂ * ψ₁ - g₁₂ * ψ₂) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) +
      g₁₂ * ((g₁₁ * ψ₂ - g₁₂ * ψ₁) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) =
      ψ₁ * ((g₁₁ * g₂₂ - g₁₂ ^ 2) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) by ring, div_self hd, mul_one]
  · change g₁₂ * ((g₂₂ * ψ₁ - g₁₂ * ψ₂) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) +
      g₂₂ * ((g₁₁ * ψ₂ - g₁₂ * ψ₁) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) = ψ₂
    rw [show g₁₂ * ((g₂₂ * ψ₁ - g₁₂ * ψ₂) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) +
      g₂₂ * ((g₁₁ * ψ₂ - g₁₂ * ψ₁) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) =
      ψ₂ * ((g₁₁ * g₂₂ - g₁₂ ^ 2) / (g₁₁ * g₂₂ - g₁₂ ^ 2)) by ring, div_self hd, mul_one]

/-- The pointwise growth bound. With `λ > 0`, `L_G ≥ 0`, positive masses at `x` and `y`, PSD
forms, `λ`-ellipticity of `G(y)`, the `L_G` bound between `G(y)` and `G(x)`, and `‖v‖ ≤ V`
(Euclidean), the Bregman density is at least `λ (‖u - v‖ - (L_G V/λ) ‖y - x‖)⁺²`. -/
theorem pointwise_growth (T : ι → MassTerm) {x y v u : Coord} {lam LG V : ℝ} (hlam : 0 < lam)
    (hx : ∀ i, 0 < (T i).mass x) (hy : ∀ i, 0 < (T i).mass y) (psd : ∀ i, (T i).PSD)
    (ell : ∀ z, lam * (z.1 ^ 2 + z.2 ^ 2) ≤ metric T y z z)
    (lip : ∀ z z', |metric T y z z' - metric T x z z'| ≤ LG * euclid (y - x) * euclid z * euclid z')
    (hv : euclid v ≤ V) (hLG : 0 ≤ LG) :
    lam * max 0 (euclid (u - v) - LG * V / lam * euclid (y - x)) ^ 2 ≤
      lagrangian T y u - lagrangian T x v - variation T x v (y - x) (u - v) := by
  rw [bregman_eq T hx hy]
  set ψ : Coord → ℝ := fun z => metric T y v z - metric T x v z
  obtain ⟨ũ, e₁, e₂⟩ := solve_two (ψ₁ := ψ (1, 0)) (ψ₂ := ψ (0, 1)) hlam (fun z => by
    rw [← metric_expand T y z z]; exact ell z)
  have ψlin (z : Coord) : ψ z = z.1 * ψ (1, 0) + z.2 * ψ (0, 1) := by
    simp only [ψ, metric_expand]; ring
  have mũ (z : Coord) : metric T y ũ z = ψ z := by
    rw [metric_expand, ψlin z, ← e₁, ← e₂]; ring
  -- The Schur hypothesis with `cᵢ = mᵢ(y)/mᵢ(x) - 1`.
  set c : ι → ℝ := fun i => (T i).mass y / (T i).mass x - 1
  have hu (z : Coord) : ∑ i, ((T i).form ũ z + c i * (T i).form v z) / (T i).mass y = 0 := by
    have split : ∑ i, ((T i).form ũ z + c i * (T i).form v z) / (T i).mass y =
        metric T y ũ z + (metric T x v z - metric T y v z) := by
      simp only [metric, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hx i).ne'
      have := (hy i).ne'
      simp only [c]
      field_simp
    rw [split, mũ]
    simp only [ψ]
    ring
  have recast (i : ι) : u - ((T i).mass y / (T i).mass x) • v = (u - v) - c i • v := by
    simp only [c, sub_smul, one_smul]
    abel
  have sch := schur T (w := u - v) hy psd hu
  simp only [← recast] at sch
  -- `λ ‖w + ũ‖² ≤ (w + ũ)ᵀ G(y) (w + ũ)`.
  have growth := (ell (u - v + ũ)).trans sch
  rw [← euclid_sq] at growth
  -- `‖ũ‖ ≤ (L_G V/λ) ‖y - x‖`.
  have ub : euclid ũ ≤ LG * V / lam * euclid (y - x) := by
    have e1 : lam * euclid ũ ^ 2 ≤ ψ ũ := by rw [euclid_sq, ← mũ]; exact ell ũ
    have e2 : ψ ũ ≤ LG * euclid (y - x) * V * euclid ũ := by
      have := lip v ũ
      calc ψ ũ ≤ |ψ ũ| := le_abs_self _
        _ ≤ LG * euclid (y - x) * euclid v * euclid ũ := by
            change |metric T y v ũ - metric T x v ũ| ≤ _
            exact this
        _ ≤ LG * euclid (y - x) * V * euclid ũ := by
            gcongr
            all_goals first | exact euclid_nonneg _ | exact mul_nonneg hLG (euclid_nonneg _)
    rcases (euclid_nonneg ũ).lt_or_eq with p | p
    · have h3 : lam * euclid ũ ≤ LG * euclid (y - x) * V := by
        have := e1.trans e2
        nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      nlinarith [h3]
    · rw [← p]
      exact mul_nonneg (div_nonneg (mul_nonneg hLG (le_trans (euclid_nonneg v) hv)) hlam.le)
        (euclid_nonneg _)
  have tri : euclid (u - v) - LG * V / lam * euclid (y - x) ≤ euclid (u - v + ũ) := by
    have := euclid_sub_ge (u - v + ũ) (-ũ)
    rw [euclid_neg, add_neg_cancel_right] at this
    have := euclid_sub_ge (u - v) ũ
    linarith
  have mx : max 0 (euclid (u - v) - LG * V / lam * euclid (y - x)) ≤ euclid (u - v + ũ) :=
    max_le (euclid_nonneg _) tri
  have sq := pow_le_pow_left₀ (le_max_left _ _) mx 2
  nlinarith

/-- For `d` with derivative `w` at every point of `[0, t]`, `w` continuous there, `t ≥ 0` and
`d(0) = 0`: `‖d(t)‖ ≤ ∫₀ᵗ ‖w‖` (Euclidean). -/
theorem euclid_le_integral {d w : ℝ → Coord} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt d (w s) s) (cw : ContinuousOn w (Icc 0 t)) (d0 : d 0 = 0) :
    euclid (d t) ≤ ∫ s in (0 : ℝ)..t, euclid (w s) := by
  have u : uIcc 0 t = Icc 0 t := uIcc_of_le ht
  have c₁ : ContinuousOn (fun s => (w s).1) (uIcc 0 t) := by
    rw [u]; exact continuous_fst.comp_continuousOn cw
  have c₂ : ContinuousOn (fun s => (w s).2) (uIcc 0 t) := by
    rw [u]; exact continuous_snd.comp_continuousOn cw
  have ce : ContinuousOn (fun s => euclid (w s)) (uIcc 0 t) := by
    rw [u]
    exact Real.continuous_sqrt.comp_continuousOn
      (((continuous_fst.comp_continuousOn cw).pow 2).add
        ((continuous_snd.comp_continuousOn cw).pow 2))
  have f₁ : (d t).1 = ∫ s in (0 : ℝ)..t, (w s).1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (d s).1)
      (fun s hs => hasDerivAt_first (hd s (by rwa [u] at hs))) c₁.intervalIntegrable, d0]
    simp
  have f₂ : (d t).2 = ∫ s in (0 : ℝ)..t, (w s).2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (d s).2)
      (fun s hs => hasDerivAt_second (hd s (by rwa [u] at hs))) c₂.intervalIntegrable, d0]
    simp
  have sq : euclid (d t) ^ 2 ≤ euclid (d t) * ∫ s in (0 : ℝ)..t, euclid (w s) := by
    have e : euclid (d t) ^ 2 = ∫ s in (0 : ℝ)..t, ((d t).1 * (w s).1 + (d t).2 * (w s).2) := by
      rw [intervalIntegral.integral_add (c₁.intervalIntegrable.const_mul _)
        (c₂.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, ← f₁, ← f₂, euclid_sq]
      ring
    rw [e, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht
      ((c₁.intervalIntegrable.const_mul _).add (c₂.intervalIntegrable.const_mul _))
      (ce.intervalIntegrable.const_mul _) fun s _ => dot_le (d t) (w s)
  rcases (euclid_nonneg (d t)).lt_or_eq with p | p
  · nlinarith
  · rw [← p]
    exact intervalIntegral.integral_nonneg ht fun s _ => euclid_nonneg _

private theorem continuousOn_comp_fst {v : ℝ → Coord} {s : Set ℝ} (cv : ContinuousOn v s) :
    ContinuousOn (fun t => (v t).1) s := continuous_fst.comp_continuousOn cv

private theorem continuousOn_comp_snd {v : ℝ → Coord} {s : Set ℝ} (cv : ContinuousOn v s) :
    ContinuousOn (fun t => (v t).2) s := continuous_snd.comp_continuousOn cv

theorem MassTerm.form_continuousOn (T : MassTerm) {v u : ℝ → Coord} {s : Set ℝ}
    (cv : ContinuousOn v s)
    (cu : ContinuousOn u s) : ContinuousOn (fun t => T.form (v t) (u t)) s := by
  have a₁ := continuousOn_comp_fst cv
  have a₂ := continuousOn_comp_snd cv
  have b₁ := continuousOn_comp_fst cu
  have b₂ := continuousOn_comp_snd cu
  unfold MassTerm.form
  exact (((continuousOn_const.mul a₁).mul b₁).add (continuousOn_const.mul
    ((a₁.mul b₂).add (a₂.mul b₁)))).add ((continuousOn_const.mul a₂).mul b₂)

theorem MassTerm.mass_continuousOn (T : MassTerm) {r : ℝ → Coord} {s : Set ℝ}
    (cr : ContinuousOn r s) :
    ContinuousOn (fun t => T.mass (r t)) s := by
  unfold MassTerm.mass
  exact (continuousOn_const.add (continuousOn_const.mul (continuousOn_comp_fst cr))).add
    (continuousOn_const.mul (continuousOn_comp_snd cr))

theorem bregman_continuousOn (T : ι → MassTerm) {r r' v v' : ℝ → Coord} {s : Set ℝ}
    (cr : ContinuousOn r s) (cr' : ContinuousOn r' s) (cv : ContinuousOn v s)
    (cv' : ContinuousOn v' s) (m : ∀ t ∈ s, ∀ i, 0 < (T i).mass (r t))
    (m' : ∀ t ∈ s, ∀ i, 0 < (T i).mass (r' t)) :
    ContinuousOn (fun t => lagrangian T (r' t) (v' t) - lagrangian T (r t) (v t) -
      variation T (r t) (v t) (r' t - r t) (v' t - v t)) s := by
  have cd : ContinuousOn (fun t => r' t - r t) s := cr'.sub cr
  have cw : ContinuousOn (fun t => v' t - v t) s := cv'.sub cv
  unfold lagrangian variation
  refine ((continuousOn_finsetSum _ fun i _ => ?_).sub (continuousOn_finsetSum _ fun i _ => ?_)).sub
    (continuousOn_finsetSum _ fun i _ => ?_)
  · exact ((T i).form_continuousOn cv' cv').div ((T i).mass_continuousOn cr')
      fun t ht => (m' t ht i).ne'
  · exact ((T i).form_continuousOn cv cv).div ((T i).mass_continuousOn cr)
      fun t ht => (m t ht i).ne'
  · refine ((continuousOn_const.mul ((T i).form_continuousOn cv cw)).div
      ((T i).mass_continuousOn cr) fun t ht => (m t ht i).ne').sub
      ((((T i).form_continuousOn cv cv).mul ((continuousOn_const.mul
        (continuousOn_comp_fst cd)).add (continuousOn_const.mul (continuousOn_comp_snd cd)))).div
        (((T i).mass_continuousOn cr).pow 2) fun t ht => pow_ne_zero 2 (m t ht i).ne')

/-- S1 (eq. 8.1, with `variation` written out). Uniform quadratic growth of the action along
any two `C¹` paths on `[0, h]` with a common start in a set `K` where the masses are positive,
`G ≥ λ`, and `G` satisfies the `L_G` bound, with PSD forms, `h, L_G, V ≥ 0`, `λ > 0`, and base
speed at most `V`: the integral of `L(r̃, ṽ) - L(r, v) - variation T r v (r̃ - r) (ṽ - v)`
is at least `λ e^{-2ah} ∫₀ʰ ‖ṽ - v‖²`, `a = L_G V/λ`. -/
theorem coercivity (T : ι → MassTerm) {K : Set Coord} {r r' v v' : ℝ → Coord} {h lam LG V : ℝ}
    (hh : 0 ≤ h) (hlam : 0 < lam) (hLG : 0 ≤ LG) (hV : 0 ≤ V)
    (hr : ∀ t ∈ Icc 0 h, HasDerivAt r (v t) t) (hr' : ∀ t ∈ Icc 0 h, HasDerivAt r' (v' t) t)
    (cv : ContinuousOn v (Icc 0 h)) (cv' : ContinuousOn v' (Icc 0 h)) (start : r' 0 = r 0)
    (inK : ∀ t ∈ Icc 0 h, r t ∈ K ∧ r' t ∈ K)
    (wet : ∀ x ∈ K, ∀ i, 0 < (T i).mass x) (psd : ∀ i, (T i).PSD)
    (elliptic : ∀ x ∈ K, ∀ z, lam * (z.1 ^ 2 + z.2 ^ 2) ≤ metric T x z z)
    (lipschitz : ∀ x ∈ K, ∀ y ∈ K, ∀ z z',
      |metric T y z z' - metric T x z z'| ≤ LG * euclid (y - x) * euclid z * euclid z')
    (speed : ∀ t ∈ Icc 0 h, euclid (v t) ≤ V) :
    lam * Real.exp (-(2 * (LG * V / lam) * h)) * ∫ t in (0 : ℝ)..h, euclid (v' t - v t) ^ 2 ≤
      ∫ t in (0 : ℝ)..h, (lagrangian T (r' t) (v' t) - lagrangian T (r t) (v t) -
        variation T (r t) (v t) (r' t - r t) (v' t - v t)) := by
  have u : uIcc 0 h = Icc 0 h := uIcc_of_le hh
  set a := LG * V / lam with ha
  have a0 : 0 ≤ a := div_nonneg (mul_nonneg hLG hV) hlam.le
  have cr : ContinuousOn r (Icc 0 h) := fun t ht => (hr t ht).continuousAt.continuousWithinAt
  have cr' : ContinuousOn r' (Icc 0 h) := fun t ht => (hr' t ht).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun t => euclid (v' t - v t) with hg
  have cg : ContinuousOn g (Icc 0 h) :=
    Real.continuous_sqrt.comp_continuousOn
      (((continuousOn_comp_fst (cv'.sub cv)).pow 2).add
        ((continuousOn_comp_snd (cv'.sub cv)).pow 2))
  set W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s with hW
  have cW : ContinuousOn W (Icc 0 h) := by
    rw [← u]
    exact intervalIntegral.continuousOn_primitive_interval (by rw [u]; exact cg.integrableOn_Icc)
  set f : ℝ → ℝ := fun t => max 0 (g t - a * W t) with hf
  have cf : ContinuousOn f (Icc 0 h) :=
    continuousOn_const.sup (cg.sub (continuousOn_const.mul cW))
  have gron := l2_gronwall a0 hh cg cf (fun t _ => euclid_nonneg _) (fun t _ => le_max_left _ _)
    (fun t _ => by
      change g t ≤ max 0 (g t - a * W t) + a * W t
      linarith [le_max_right 0 (g t - a * W t)])
  -- Pointwise growth along the paths.
  have point : ∀ t ∈ Icc 0 h, lam * f t ^ 2 ≤ lagrangian T (r' t) (v' t) -
      lagrangian T (r t) (v t) - variation T (r t) (v t) (r' t - r t) (v' t - v t) := by
    intro t ht
    obtain ⟨hK, hK'⟩ := inK t ht
    have pg := pointwise_growth T hlam (wet _ hK) (wet _ hK') psd (elliptic _ hK')
      (lipschitz _ hK _ hK') (speed t ht) hLG (u := v' t)
    have disp : euclid (r' t - r t) ≤ W t :=
      euclid_le_integral ht.1 (fun s hs => (hr' s ⟨hs.1, hs.2.trans ht.2⟩).sub
        (hr s ⟨hs.1, hs.2.trans ht.2⟩)) ((cv'.sub cv).mono (Icc_subset_Icc le_rfl ht.2))
        (by change r' 0 - r 0 = 0; rw [start, sub_self])
    have mono : f t ≤ max 0 (euclid (v' t - v t) - a * euclid (r' t - r t)) :=
      max_le_max le_rfl (by
        change g t - a * W t ≤ g t - a * euclid (r' t - r t)
        nlinarith [mul_le_mul_of_nonneg_left disp a0])
    have sq := pow_le_pow_left₀ (le_max_left _ _) mono 2
    calc lam * f t ^ 2 ≤ lam * max 0 (euclid (v' t - v t) - a * euclid (r' t - r t)) ^ 2 :=
          mul_le_mul_of_nonneg_left sq hlam.le
      _ ≤ _ := pg
  have cB := bregman_continuousOn T cr cr' cv cv' (fun t ht => wet _ (inK t ht).1)
    (fun t ht => wet _ (inK t ht).2)
  have iB : IntervalIntegrable (fun t => lagrangian T (r' t) (v' t) - lagrangian T (r t) (v t) -
      variation T (r t) (v t) (r' t - r t) (v' t - v t)) volume 0 h := by
    rw [← u] at cB; exact cB.intervalIntegrable
  have iF : IntervalIntegrable (fun t => lam * f t ^ 2) volume 0 h := by
    rw [← u] at cf; exact (continuousOn_const.mul (cf.pow 2)).intervalIntegrable
  have lower := intervalIntegral.integral_mono_on hh iF iB point
  rw [intervalIntegral.integral_const_mul] at lower
  have inv : Real.exp (-(2 * a * h)) * Real.exp (2 * a * h) = 1 := by
    rw [← Real.exp_add]; simp
  have step : Real.exp (-(2 * a * h)) * ∫ t in (0 : ℝ)..h, g t ^ 2 ≤
      ∫ t in (0 : ℝ)..h, f t ^ 2 := by
    have := mul_le_mul_of_nonneg_left gron (Real.exp_pos (-(2 * a * h))).le
    rwa [← mul_assoc, inv, one_mul] at this
  calc lam * Real.exp (-(2 * a * h)) * ∫ t in (0 : ℝ)..h, g t ^ 2
      = lam * (Real.exp (-(2 * a * h)) * ∫ t in (0 : ℝ)..h, g t ^ 2) := by ring
    _ ≤ lam * ∫ t in (0 : ℝ)..h, f t ^ 2 := mul_le_mul_of_nonneg_left step hlam.le
    _ ≤ _ := lower

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
