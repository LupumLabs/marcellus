import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PotentialLower

/-! # Endpoint support and the slab value (L15, L16)

A slab is `[a, b]`, `a ≤ b`, with a state set `K` and a rate set `C`. A path is admissible from
`A` to `B` if it is absolutely continuous, starts at `A`, ends at `B`, stays in `K`, has rates in
`C` almost everywhere and integrable action. The slab value `W(A, B)` is the infimum of the action
(the real `sInf`: `0` when no path is admissible or the costs are unbounded below; the infimum
when the cost set is nonempty and bounded below, for instance for `L ≥ 0` on `K × C`).

A costate system for `r` is an absolutely continuous `P` with `P' - f` in the normal cone of `K`
at `r` and `P - M` in the normal cone of `C` at `r'`, almost everywhere; `(f, M)` is a subgradient
of `L` at `(r, r')` relative to `K × C`. For the polygon `nⱼ · x ≤ cⱼ` and the quadrant these are
the multiplier equations of the model (`state_of_densities`, `cone_of_quadrant`).

The endpoint inequality `A(r~) - A(r) ≥ -P(a)·(A~ - A) + P(b)·(B~ - B)` integrates
`(P·(r~ - r))'`. With equal endpoints it is sufficiency. Convexity of `W` uses convex
combinations of paths; the Lipschitz bound applies the endpoint inequality in both directions.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard

open PotentialLower (Coord dot rate AC)

noncomputable section

/-- Action of a path on `[a, b]`. -/
def cost (L : Coord → Coord → ℝ) (r : ℝ → Coord) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (r t) (rate r t)

/-- Admissible slab paths from `A` to `B` on `[a, b]`, `a ≤ b`. -/
structure Admissible (L : Coord → Coord → ℝ) (K C : Set Coord) (a b : ℝ) (A B : Coord)
    (r : ℝ → Coord) : Prop where
  ordered : a ≤ b
  ac : AC r a b
  start : r a = A
  finish : r b = B
  states : ∀ t ∈ Icc a b, r t ∈ K
  rates : ∀ᵐ t ∂volume.restrict (Ioc a b), rate r t ∈ C
  finite : IntegrableOn (fun t => L (r t) (rate r t)) (Ioc a b)

/-- The slab value: the real `sInf` of the action over admissible paths. It is `0` when no path is
admissible or the costs are unbounded below, and the infimum when they are nonempty and bounded
below. -/
def value (L : Coord → Coord → ℝ) (K C : Set Coord) (a b : ℝ) (A B : Coord) : ℝ :=
  sInf ((fun r => cost L r a b) '' {r | Admissible L K C a b A B r})

/-- `(f t, M t)` is a subgradient of `L` at `(r t, r' t)` relative to `K × C`, a.e. on `(a, b]`.
For `L` jointly convex on convex `K × C` and differentiable at `(r t, r' t) ∈ K × C` it holds with
`f = ∇ₓL` and `M = ∇ᵥL`. -/
def Supports (L : Coord → Coord → ℝ) (K C : Set Coord) (r f M : ℝ → Coord) (a b : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ y ∈ K, ∀ w ∈ C,
    L (r t) (rate r t) + dot (f t) (y - r t) + dot (M t) (w - rate r t) ≤ L y w

/-- A normal costate system for `r` on `[a, b]`: `P` absolutely continuous, `P' - f` in the normal
cone of `K` at `r`, and `P - M` in the normal cone of `C` at `r'`, almost everywhere. -/
structure CostateSystem (K C : Set Coord) (r f M P : ℝ → Coord) (a b : ℝ) : Prop where
  ac : AC P a b
  state : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ y ∈ K, dot (rate P t - f t) (y - r t) ≤ 0
  cone : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ w ∈ C, dot (P t - M t) (w - rate r t) ≤ 0

/-- The nonnegative quadrant of rates. -/
def quadrant : Set Coord := {w | 0 ≤ w.1 ∧ 0 ≤ w.2}

theorem dot_sum {ι : Type*} (s : Finset ι) (ρ : ι → ℝ) (n : ι → Coord) (x : Coord) :
    dot (∑ j ∈ s, ρ j • n j) x = ∑ j ∈ s, ρ j * dot (n j) x := by
  simp only [dot, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Polygon form of the state condition: `P' = f + Σⱼ ρⱼ nⱼ` with `ρⱼ ≥ 0` vanishing unless
`r` lies on the line `nⱼ · x = cⱼ`, and `K = {x | nⱼ · x ≤ cⱼ for all j}`. -/
theorem state_of_densities {ι : Type*} [Fintype ι] {n : ι → Coord} {c : ι → ℝ}
    {r f P : ℝ → Coord} {ρ : ι → ℝ → ℝ} {a b : ℝ}
    (euler : ∀ᵐ t ∂volume.restrict (Ioc a b), rate P t = f t + ∑ j, ρ j t • n j)
    (nonneg : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ j, 0 ≤ ρ j t)
    (onFace : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ j, ρ j t ≠ 0 → dot (n j) (r t) = c j) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ y ∈ {y : Coord | ∀ j, dot (n j) y ≤ c j},
      dot (rate P t - f t) (y - r t) ≤ 0 := by
  filter_upwards [euler, nonneg, onFace] with t he hn ho y hy
  rw [he, add_sub_cancel_left, dot_sum]
  refine Finset.sum_nonpos fun j _ => ?_
  by_cases hρ : ρ j t = 0
  · simp [hρ]
  · have hy' := hy j
    have e : dot (n j) (y - r t) = dot (n j) y - dot (n j) (r t) := by
      simp only [dot, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e, ho j hρ]
    exact mul_nonpos_of_nonneg_of_nonpos (hn j) (by linarith)

/-- Quadrant form of the cone condition: `P ≤ M` coordinatewise with `vᵢ (Pᵢ - Mᵢ) = 0`. -/
theorem cone_of_quadrant {p m v : Coord} (h₁ : p.1 ≤ m.1) (h₂ : p.2 ≤ m.2)
    (s₁ : v.1 * (p.1 - m.1) = 0) (s₂ : v.2 * (p.2 - m.2) = 0) :
    ∀ w ∈ quadrant, dot (p - m) (w - v) ≤ 0 := by
  intro w hw
  have e : dot (p - m) (w - v) = (p.1 - m.1) * w.1 + (p.2 - m.2) * w.2 := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    linear_combination -s₁ - s₂
  rw [e]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw.1)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw.2)

/-! ## The endpoint supporting inequality -/

private theorem pairing_deriv {P d : ℝ → Coord} {t : ℝ}
    (h₁ : DifferentiableAt ℝ (fun u => (P u).1) t) (h₂ : DifferentiableAt ℝ (fun u => (P u).2) t)
    (h₃ : DifferentiableAt ℝ (fun u => (d u).1) t) (h₄ : DifferentiableAt ℝ (fun u => (d u).2) t) :
    deriv (fun u => dot (P u) (d u)) t = dot (rate P t) (d t) + dot (P t) (rate d t) := by
  have h := (h₁.hasDerivAt.fun_mul h₃.hasDerivAt).fun_add (h₂.hasDerivAt.fun_mul h₄.hasDerivAt)
  change deriv (fun u => (P u).1 * (d u).1 + (P u).2 * (d u).2) t = _
  rw [h.deriv]
  simp only [dot, rate]
  ring

private theorem rate_sub {r r' : ℝ → Coord} {t : ℝ}
    (h₁ : DifferentiableAt ℝ (fun u => (r u).1) t) (h₂ : DifferentiableAt ℝ (fun u => (r u).2) t)
    (h₃ : DifferentiableAt ℝ (fun u => (r' u).1) t)
    (h₄ : DifferentiableAt ℝ (fun u => (r' u).2) t) :
    rate (fun u => r' u - r u) t = rate r' t - rate r t := by
  change (deriv (fun u => (r' u).1 - (r u).1) t, deriv (fun u => (r' u).2 - (r u).2) t) = _
  rw [(h₃.hasDerivAt.fun_sub h₁.hasDerivAt).deriv, (h₄.hasDerivAt.fun_sub h₂.hasDerivAt).deriv]
  rfl

/-- G1 (L15, eq. 7.1). An admissible path `r` with a supporting plane `(f, M)` and a costate
system `P` is compared with every admissible `r~` from `A~` to `B~` in the same slab:
`A(r) - P(a)·(A~ - A) + P(b)·(B~ - B) ≤ A(r~)`. -/
theorem endpoint_support {L : Coord → Coord → ℝ} {K C : Set Coord} {r r' f M P : ℝ → Coord}
    {a b : ℝ} {A B A' B' : Coord} (hab : a ≤ b) (hr : Admissible L K C a b A B r)
    (hs : Supports L K C r f M a b) (hP : CostateSystem K C r f M P a b)
    (hr' : Admissible L K C a b A' B' r') :
    cost L r a b - dot (P a) (A' - A) + dot (P b) (B' - B) ≤ cost L r' a b := by
  let d : ℝ → Coord := fun t => r' t - r t
  let g : ℝ → ℝ := fun t => dot (P t) (d t)
  have gac : AbsolutelyContinuousOnInterval g a b :=
    (hP.ac.first.mul (hr'.ac.first.sub hr.ac.first)).add
      (hP.ac.second.mul (hr'.ac.second.sub hr.ac.second))
  have ends : g b - g a = dot (P b) (B' - B) - dot (P a) (A' - A) := by
    simp only [g, d, hr.start, hr.finish, hr'.start, hr'.finish]
  have point : ∀ᵐ t ∂volume.restrict (Ioc a b),
      deriv g t ≤ L (r' t) (rate r' t) - L (r t) (rate r t) := by
    have hu (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact Ioc_subset_Icc_self ht
    filter_upwards [ae_restrict_of_ae hP.ac.first.ae_differentiableAt,
      ae_restrict_of_ae hP.ac.second.ae_differentiableAt,
      ae_restrict_of_ae hr.ac.first.ae_differentiableAt,
      ae_restrict_of_ae hr.ac.second.ae_differentiableAt,
      ae_restrict_of_ae hr'.ac.first.ae_differentiableAt,
      ae_restrict_of_ae hr'.ac.second.ae_differentiableAt, hs, hP.state, hP.cone, hr'.rates,
      ae_restrict_mem measurableSet_Ioc] with t p₁ p₂ q₁ q₂ q₁' q₂' hst hsa hco hra ht
    have i := hu t ht
    have dd := rate_sub (q₁ i) (q₂ i) (q₁' i) (q₂' i)
    have dg : deriv g t = dot (rate P t) (d t) + dot (P t) (rate d t) :=
      pairing_deriv (p₁ i) (p₂ i) ((q₁' i).sub (q₁ i)) ((q₂' i).sub (q₂ i))
    have hy : r' t ∈ K := hr'.states t (Ioc_subset_Icc_self ht)
    have X := hsa (r' t) hy
    have Y := hco (rate r' t) hra
    have Z := hst (r' t) hy (rate r' t) hra
    have key : deriv g t = dot (rate P t - f t) (r' t - r t) +
        dot (P t - M t) (rate r' t - rate r t) + dot (f t) (r' t - r t) +
        dot (M t) (rate r' t - rate r t) := by
      rw [dg, dd]
      simp only [d, dot, Prod.fst_sub, Prod.snd_sub]
      ring
    linarith
  have mono : ∫ t in a..b, deriv g t ≤
      ∫ t in a..b, (L (r' t) (rate r' t) - L (r t) (rate r t)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_mono_ae gac.intervalIntegrable_deriv.1 (hr'.finite.sub hr.finite) point
  rw [gac.integral_deriv_eq_sub, ends, intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hr'.finite)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hr.finite)] at mono
  unfold cost
  linarith

/-- Sufficiency: with equal endpoints the certified path is a minimizer. -/
theorem Admissible.minimal {L : Coord → Coord → ℝ} {K C : Set Coord} {r r' f M P : ℝ → Coord}
    {a b : ℝ} {A B : Coord} (hab : a ≤ b) (hr : Admissible L K C a b A B r)
    (hs : Supports L K C r f M a b) (hP : CostateSystem K C r f M P a b)
    (hr' : Admissible L K C a b A B r') : cost L r a b ≤ cost L r' a b := by
  simpa [dot] using endpoint_support hab hr hs hP hr'

/-- A certified path attains the slab value. -/
theorem value_eq {L : Coord → Coord → ℝ} {K C : Set Coord} {r f M P : ℝ → Coord} {a b : ℝ}
    {A B : Coord} (hab : a ≤ b) (hr : Admissible L K C a b A B r)
    (hs : Supports L K C r f M a b) (hP : CostateSystem K C r f M P a b) :
    value L K C a b A B = cost L r a b :=
  IsLeast.csInf_eq ⟨⟨r, hr, rfl⟩, by
    rintro _ ⟨r', hr', rfl⟩
    exact hr.minimal hab hs hP hr'⟩

/-- Eq. 7.1 for the value: for `r` certified from `A` to `B`,
`W(A, B) - P(a)·(A~ - A) + P(b)·(B~ - B) ≤ W(A~, B~)` whenever `(A~, B~)` has an admissible
path. -/
theorem value_support {L : Coord → Coord → ℝ} {K C : Set Coord} {r f M P : ℝ → Coord}
    {a b : ℝ} {A B A' B' : Coord} (hab : a ≤ b) (hr : Admissible L K C a b A B r)
    (hs : Supports L K C r f M a b) (hP : CostateSystem K C r f M P a b)
    (ne : ∃ r', Admissible L K C a b A' B' r') :
    value L K C a b A B - dot (P a) (A' - A) + dot (P b) (B' - B) ≤ value L K C a b A' B' := by
  rw [value_eq hab hr hs hP]
  obtain ⟨r', hr'⟩ := ne
  exact le_csInf ⟨_, r', hr', rfl⟩ (by
    rintro _ ⟨r'', h, rfl⟩
    exact endpoint_support hab hr hs hP h)

/-! ## Lipschitz continuity of the value -/

/-- A certified endpoint pair: an admissible path with a supporting plane and a costate system
whose end values have `|P₁| + |P₂| ≤ bound`. -/
def Certified (L : Coord → Coord → ℝ) (K C : Set Coord) (a b bound : ℝ) (A B : Coord) : Prop :=
  ∃ r f M P : ℝ → Coord, Admissible L K C a b A B r ∧ Supports L K C r f M a b ∧
    CostateSystem K C r f M P a b ∧ |(P a).1| + |(P a).2| ≤ bound ∧
    |(P b).1| + |(P b).2| ≤ bound

theorem abs_dot_le (p d : Coord) : |dot p d| ≤ (|p.1| + |p.2|) * ‖d‖ := by
  have h₁ : |d.1| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_fst_le d
  have h₂ : |d.2| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_snd_le d
  calc |dot p d| ≤ |p.1| * |d.1| + |p.2| * |d.2| := by
        simpa only [dot, abs_mul] using abs_add_le (p.1 * d.1) (p.2 * d.2)
    _ ≤ |p.1| * ‖d‖ + |p.2| * ‖d‖ := by gcongr
    _ = _ := by ring

private theorem value_lower {L : Coord → Coord → ℝ} {K C : Set Coord} {a b bound : ℝ}
    (hab : a ≤ b) {p q : Coord × Coord} (hp : Certified L K C a b bound p.1 p.2)
    (hq : Certified L K C a b bound q.1 q.2) :
    value L K C a b p.1 p.2 - bound * (‖q.1 - p.1‖ + ‖q.2 - p.2‖) ≤
      value L K C a b q.1 q.2 := by
  obtain ⟨r, f, M, P, hr, hs, hP, ha, hb⟩ := hp
  obtain ⟨r', _, _, _, hr', _⟩ := hq
  have h := value_support hab hr hs hP ⟨r', hr'⟩
  have e₁ := abs_dot_le (P a) (q.1 - p.1)
  have e₂ := abs_dot_le (P b) (q.2 - p.2)
  have n₁ : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
  have n₂ : 0 ≤ ‖q.2 - p.2‖ := norm_nonneg _
  have f₁ : (|(P a).1| + |(P a).2|) * ‖q.1 - p.1‖ ≤ bound * ‖q.1 - p.1‖ :=
    mul_le_mul_of_nonneg_right ha n₁
  have f₂ : (|(P b).1| + |(P b).2|) * ‖q.2 - p.2‖ ≤ bound * ‖q.2 - p.2‖ :=
    mul_le_mul_of_nonneg_right hb n₂
  have g₁ := (abs_le.mp e₁).2
  have g₂ := (abs_le.mp e₂).1
  nlinarith

/-- G2, Lipschitz part (L16, eq. 7.2). On endpoint pairs certified with costate end values
bounded by `bound`, the value is `bound`-Lipschitz for the sum of the two endpoint gaps. -/
theorem value_lipschitz {L : Coord → Coord → ℝ} {K C : Set Coord} {a b bound : ℝ}
    (hab : a ≤ b) {p q : Coord × Coord} (hp : Certified L K C a b bound p.1 p.2)
    (hq : Certified L K C a b bound q.1 q.2) :
    |value L K C a b q.1 q.2 - value L K C a b p.1 p.2| ≤
      bound * (‖q.1 - p.1‖ + ‖q.2 - p.2‖) := by
  have h₁ := value_lower hab hp hq
  have h₂ := value_lower hab hq hp
  rw [norm_sub_rev p.1, norm_sub_rev p.2] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Convexity of the value -/

/-- Rates of a combination of paths are the combination of the rates where both are
differentiable. -/
theorem rate_combo {r₁ r₂ : ℝ → Coord} {θ₁ θ₂ t : ℝ}
    (h₁ : DifferentiableAt ℝ (fun u => (r₁ u).1) t)
    (h₂ : DifferentiableAt ℝ (fun u => (r₁ u).2) t)
    (h₃ : DifferentiableAt ℝ (fun u => (r₂ u).1) t)
    (h₄ : DifferentiableAt ℝ (fun u => (r₂ u).2) t) :
    rate (fun u => θ₁ • r₁ u + θ₂ • r₂ u) t = θ₁ • rate r₁ t + θ₂ • rate r₂ t := by
  change (deriv (fun u => θ₁ * (r₁ u).1 + θ₂ * (r₂ u).1) t,
    deriv (fun u => θ₁ * (r₁ u).2 + θ₂ * (r₂ u).2) t) = _
  rw [((h₁.hasDerivAt.const_mul θ₁).fun_add (h₃.hasDerivAt.const_mul θ₂)).deriv,
    ((h₂.hasDerivAt.const_mul θ₁).fun_add (h₄.hasDerivAt.const_mul θ₂)).deriv]
  rfl

/-- The action density of an absolutely continuous path is a.e. strongly measurable on `(a, b]`
when `L` is measurable. -/
theorem density_measurable {L : Coord → Coord → ℝ}
    (hm : Measurable (fun p : Coord × Coord => L p.1 p.2)) {r : ℝ → Coord} {a b : ℝ}
    (hab : a ≤ b) (hr : AC r a b) :
    AEStronglyMeasurable (fun t => L (r t) (rate r t)) (volume.restrict (Ioc a b)) := by
  have cont : ContinuousOn r (Icc a b) := by
    have h := hr.first.continuousOn.prodMk hr.second.continuousOn
    rwa [uIcc_of_le hab] at h
  have route : AEMeasurable r (volume.restrict (Ioc a b)) :=
    (cont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have velocity : Measurable (rate r) :=
    (measurable_deriv (fun t => (r t).1)).prodMk (measurable_deriv (fun t => (r t).2))
  exact (hm.comp_aemeasurable (route.prodMk velocity.aemeasurable)).aestronglyMeasurable

/-- A convex combination of admissible paths is admissible between the combined endpoints, and
its action is at most the combination of the actions. -/
theorem Admissible.combo {L : Coord → Coord → ℝ} {K C : Set Coord} {a b : ℝ} (hab : a ≤ b)
    (hK : Convex ℝ K) (hC : Convex ℝ C) (hL : ConvexOn ℝ (K ×ˢ C) (fun p => L p.1 p.2))
    (hpos : ∀ x ∈ K, ∀ v ∈ C, 0 ≤ L x v) (hm : Measurable (fun p : Coord × Coord => L p.1 p.2))
    {r₁ r₂ : ℝ → Coord} {A₁ B₁ A₂ B₂ : Coord} {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂)
    (h : θ₁ + θ₂ = 1) (hr₁ : Admissible L K C a b A₁ B₁ r₁)
    (hr₂ : Admissible L K C a b A₂ B₂ r₂) :
    Admissible L K C a b (θ₁ • A₁ + θ₂ • A₂) (θ₁ • B₁ + θ₂ • B₂)
        (fun t => θ₁ • r₁ t + θ₂ • r₂ t) ∧
      cost L (fun t => θ₁ • r₁ t + θ₂ • r₂ t) a b ≤ θ₁ * cost L r₁ a b + θ₂ * cost L r₂ a b := by
  let r : ℝ → Coord := fun t => θ₁ • r₁ t + θ₂ • r₂ t
  have hu (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact Ioc_subset_Icc_self ht
  have ac : AC r a b :=
    ⟨(hr₁.ac.first.const_mul θ₁).add (hr₂.ac.first.const_mul θ₂),
      (hr₁.ac.second.const_mul θ₁).add (hr₂.ac.second.const_mul θ₂)⟩
  have hrate : ∀ᵐ t ∂volume.restrict (Ioc a b), rate r t = θ₁ • rate r₁ t + θ₂ • rate r₂ t := by
    filter_upwards [ae_restrict_of_ae hr₁.ac.first.ae_differentiableAt,
      ae_restrict_of_ae hr₁.ac.second.ae_differentiableAt,
      ae_restrict_of_ae hr₂.ac.first.ae_differentiableAt,
      ae_restrict_of_ae hr₂.ac.second.ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioc] with t d₁ d₂ d₃ d₄ ht
    exact rate_combo (d₁ (hu t ht)) (d₂ (hu t ht)) (d₃ (hu t ht)) (d₄ (hu t ht))
  have states : ∀ t ∈ Icc a b, r t ∈ K := fun t ht =>
    hK (hr₁.states t ht) (hr₂.states t ht) h₁ h₂ h
  have rates : ∀ᵐ t ∂volume.restrict (Ioc a b), rate r t ∈ C := by
    filter_upwards [hrate, hr₁.rates, hr₂.rates] with t e c₁ c₂
    rw [e]
    exact hC c₁ c₂ h₁ h₂ h
  have bound : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖L (r t) (rate r t)‖ ≤
      θ₁ * L (r₁ t) (rate r₁ t) + θ₂ * L (r₂ t) (rate r₂ t) := by
    filter_upwards [hrate, hr₁.rates, hr₂.rates, rates, ae_restrict_mem measurableSet_Ioc]
      with t e c₁ c₂ c ht
    have hx := states t (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos _ hx _ c)]
    have := hL.2 (x := (r₁ t, rate r₁ t)) (y := (r₂ t, rate r₂ t))
      ⟨hr₁.states t (Ioc_subset_Icc_self ht), c₁⟩ ⟨hr₂.states t (Ioc_subset_Icc_self ht), c₂⟩
      h₁ h₂ h
    rw [e]
    simpa only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] using this
  have finite : IntegrableOn (fun t => L (r t) (rate r t)) (Ioc a b) :=
    ((hr₁.finite.const_mul θ₁).add (hr₂.finite.const_mul θ₂)).mono'
      (density_measurable hm hab ac) bound
  refine ⟨⟨hab, ac, by simp [hr₁.start, hr₂.start], by simp [hr₁.finish, hr₂.finish], states,
    rates, finite⟩, ?_⟩
  unfold cost
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hr₁.finite.const_mul θ₁) (hr₂.finite.const_mul θ₂)]
  exact integral_mono_ae finite ((hr₁.finite.const_mul θ₁).add (hr₂.finite.const_mul θ₂))
    (bound.mono fun t ht => (le_abs_self _).trans (by rwa [← Real.norm_eq_abs]))

theorem cost_nonneg {L : Coord → Coord → ℝ} {K C : Set Coord} {a b : ℝ} {A B : Coord}
    {r : ℝ → Coord} (hab : a ≤ b) (hpos : ∀ x ∈ K, ∀ v ∈ C, 0 ≤ L x v)
    (hr : Admissible L K C a b A B r) : 0 ≤ cost L r a b := by
  unfold cost
  rw [intervalIntegral.integral_of_le hab]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hr.rates, ae_restrict_mem measurableSet_Ioc] with t c ht
  exact hpos _ (hr.states t (Ioc_subset_Icc_self ht)) _ c

/-- With a nonnegative integrand the value is at most the action of every admissible path. -/
theorem value_le_cost {L : Coord → Coord → ℝ} {K C : Set Coord} {a b : ℝ} {A B : Coord}
    {r : ℝ → Coord} (hab : a ≤ b) (hpos : ∀ x ∈ K, ∀ v ∈ C, 0 ≤ L x v)
    (hr : Admissible L K C a b A B r) : value L K C a b A B ≤ cost L r a b := by
  refine csInf_le ⟨0, ?_⟩ ⟨r, hr, rfl⟩
  rintro _ ⟨r', hr', rfl⟩
  exact cost_nonneg hab hpos hr'

private theorem le_combo_inf {S₁ S₂ : Set ℝ} {c θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂)
    (ne₁ : S₁.Nonempty) (ne₂ : S₂.Nonempty) (h : ∀ u ∈ S₁, ∀ w ∈ S₂, c ≤ θ₁ * u + θ₂ * w) :
    c ≤ θ₁ * sInf S₁ + θ₂ * sInf S₂ := by
  have step (w : ℝ) (hw : w ∈ S₂) : c - θ₂ * w ≤ θ₁ * sInf S₁ := by
    rcases h₁.eq_or_lt with e | p
    · obtain ⟨u, hu⟩ := ne₁
      have := h u hu w hw
      rw [← e] at this ⊢
      linarith
    · rw [← div_le_iff₀' p]
      exact le_csInf ne₁ fun u hu => by
        rw [div_le_iff₀' p]
        linarith [h u hu w hw]
  rcases h₂.eq_or_lt with e | p
  · obtain ⟨w, hw⟩ := ne₂
    have := step w hw
    rw [← e] at this ⊢
    linarith
  · have : (c - θ₁ * sInf S₁) / θ₂ ≤ sInf S₂ :=
      le_csInf ne₂ fun w hw => by
        rw [div_le_iff₀' p]
        linarith [step w hw]
    rw [div_le_iff₀' p] at this
    linarith

/-- G2, convexity part (L16). For convex `K`, `C` and `L` measurable on `ℝ² × ℝ²`, jointly convex
and nonnegative on `K × C`, the slab value is convex on the set of endpoint pairs joined by an
admissible path. -/
theorem value_convexOn {L : Coord → Coord → ℝ} {K C : Set Coord} {a b : ℝ} (hab : a ≤ b)
    (hK : Convex ℝ K) (hC : Convex ℝ C) (hL : ConvexOn ℝ (K ×ˢ C) (fun p => L p.1 p.2))
    (hpos : ∀ x ∈ K, ∀ v ∈ C, 0 ≤ L x v) (hm : Measurable (fun p : Coord × Coord => L p.1 p.2)) :
    ConvexOn ℝ {p : Coord × Coord | ∃ r, Admissible L K C a b p.1 p.2 r}
      (fun p => value L K C a b p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨r₁, hr₁⟩ q ⟨r₂, hr₂⟩ θ₁ θ₂ h₁ h₂ h
    exact ⟨_, (hr₁.combo hab hK hC hL hpos hm h₁ h₂ h hr₂).1⟩
  · rintro p ⟨r₁, hr₁⟩ q ⟨r₂, hr₂⟩ θ₁ θ₂ h₁ h₂ h
    simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    refine le_combo_inf h₁ h₂ ⟨_, r₁, hr₁, rfl⟩ ⟨_, r₂, hr₂, rfl⟩ ?_
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    obtain ⟨adm, le⟩ := hs₁.combo hab hK hC hL hpos hm h₁ h₂ h hs₂
    exact (value_le_cost hab hpos adm).trans le

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard
