import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Transversality
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Duality

/-! # Equality in the time-only dual (G6; report 7.6)

A certified path `r` (admissible, subgradient `(f, M)` of `L`, costate system `P`) gives at almost
every time `p·w - L(x, w) ≤ p·v - L(r, v) - f·(x - r)` for states `x ∈ K` and rates `w ∈ C`: the
Hamiltonian `H₊(x, p) = sup_{w ∈ C} p·w - L(x, w)` obeys `H₊(x, P) ≤ H₊(r, P) - f·(x - r)` with
`H₊(r, P)` attained at `r'`. With `P' - f` a normal of `K` at `r`, the state `r(t)` maximizes
`x ↦ P'·x + H₊(x, P)` over `K`. The read-off envelope `Q = P'·r + P·r' - L(r, r')` is therefore
almost everywhere the least envelope of `DualArc.piece_bound`, which holds with equality.

On two slabs joined at `τ` with `J = P₂(τ) - P₁(τ)` in the normal cone of the guard set `Z` at
the contact `z`, the least charge `sup_{x ∈ Z} J·x` is `J·z` and the dual value of the pair is the
action (`dual_eq_cost`). Through `DualArc.chain_bound`, whose envelopes are asked almost
everywhere, the value bounds every competitor of the two-slab class (`dual_lower`). When the score
sets `{P'(s)·x + P(s)·w - L(x, w)}` are bounded above at every time of the open slabs the pair also
satisfies every hypothesis of the pointwise `DualArc.weak_duality` (`certified_feasible_pointwise`),
which holds for bounded states and an integrand with a quadratic lower bound
`λ|w|² - c ≤ L(x, w)`, `λ > 0` (`score_bddAbove`). Feasibility (`FeasibleAE`, `FeasiblePointwise`)
guarantees that the dual formula `dualValue` is a lower bound; an infeasible pair can overestimate
the primal minimum.

For a perspective integrand `∑ vᵀSᵢv / mᵢ(x)`, forward rates, `K` in the positive-mass region and
a costate system for the perspective gradients, the evidence `zᵢ = r'/mᵢ(r)` has residual
`P - 2∑ Sᵢzᵢ ≤ 0` almost everywhere, and the affine per-term expression
`P'·x + ∑ mᵢ(x) zᵢᵀSᵢzᵢ` is maximal over `K` at `r`, where it equals the read-off envelope
(`terms_readoff`). For positive semidefinite forms that expression bounds the score
`P'·x + P·w - L(x, w)` for forward `w` (`DualArc.test_bound_forward`). Landed cells are such terms
(`DualArc.action_eq_integrand`).
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard

open PotentialLower (Coord dot rate AC)
open DualArc (Term integrand metric wet testResidual testValue anchorTests tangentSlope forward)

noncomputable section

/-! ## Pointwise -/

/-- G6, Hamiltonian inequality: `p·w - L(x, w) ≤ p·v - L(x₀, v) - f·(x - x₀)` for `x ∈ K`,
`w ∈ C`, when `(f, M)` is a subgradient of `L` at `(x₀, v)` relative to `K × C` and
`p - M ∈ N_C(v)`. -/
theorem hamiltonian_le {L : Coord → Coord → ℝ} {K C : Set Coord} {x₀ v f M p : Coord}
    (supp : ∀ y ∈ K, ∀ w ∈ C, L x₀ v + dot f (y - x₀) + dot M (w - v) ≤ L y w)
    (cone : ∀ w ∈ C, dot (p - M) (w - v) ≤ 0) {x w : Coord} (hx : x ∈ K) (hw : w ∈ C) :
    dot p w - L x w ≤ dot p v - L x₀ v - dot f (x - x₀) := by
  have h₁ := supp x hx w hw
  have h₂ := cone w hw
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at h₁ h₂ ⊢
  nlinarith

/-- G6, state maximization as an upper bound: with also `p' - f ∈ N_K(x₀)`,
`p'·x + p·w - L(x, w) ≤ p'·x₀ + p·v - L(x₀, v)` for `x ∈ K`, `w ∈ C`. The bound is attained, a
maximum over `K × C`, when `x₀ ∈ K` and `v ∈ C`. -/
theorem state_max {L : Coord → Coord → ℝ} {K C : Set Coord} {x₀ v f M p p' : Coord}
    (supp : ∀ y ∈ K, ∀ w ∈ C, L x₀ v + dot f (y - x₀) + dot M (w - v) ≤ L y w)
    (cone : ∀ w ∈ C, dot (p - M) (w - v) ≤ 0) (state : ∀ y ∈ K, dot (p' - f) (y - x₀) ≤ 0)
    {x w : Coord} (hx : x ∈ K) (hw : w ∈ C) :
    dot p' x + dot p w - L x w ≤ dot p' x₀ + dot p v - L x₀ v := by
  have h₁ := hamiltonian_le supp cone hx hw
  have h₂ := state x hx
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at h₁ h₂ ⊢
  nlinarith

/-! ## One slab -/

/-- The envelope read off a certified path: `P'·r + P·r' - L(r, r')`. -/
def readEnvelope (L : Coord → Coord → ℝ) (r P : ℝ → Coord) (t : ℝ) : ℝ :=
  dot (rate P t) (r t) + dot (P t) (rate r t) - L (r t) (rate r t)

private theorem readEnvelope_ae {L : Coord → Coord → ℝ} {r P : ℝ → Coord} {a b : ℝ} (hab : a ≤ b)
    (hr : AC r a b) (hP : AC P a b) :
    AbsolutelyContinuousOnInterval (fun t => dot (P t) (r t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), readEnvelope L r P t =
        deriv (fun u => dot (P u) (r u)) t - L (r t) (rate r t) := by
  obtain ⟨ac, d⟩ := DualArc.costate_chain hab hP hr
  refine ⟨ac, d.mono fun t ht => ?_⟩
  rw [ht, readEnvelope]

/-- G6 on one slab: the read-off envelope dominates `P'·x + P·w - L(x, w)` on `K × C` almost
everywhere, is interval integrable, and makes `DualArc.piece_bound` an equality at `r`. -/
theorem piece_attained {L : Coord → Coord → ℝ} {K C : Set Coord} {r f M P : ℝ → Coord}
    {a b : ℝ} {A B : Coord} (hab : a ≤ b) (hr : Admissible L K C a b A B r)
    (hs : Supports L K C r f M a b) (hP : CostateSystem K C r f M P a b) :
    IntervalIntegrable (readEnvelope L r P) volume a b ∧
      (∀ᵐ t ∂volume.restrict (Ioc a b), ∀ x ∈ K, ∀ w ∈ C,
        dot (rate P t) x + dot (P t) w - L x w ≤ readEnvelope L r P t) ∧
      dot (P b) B - dot (P a) A - ∫ t in a..b, readEnvelope L r P t = cost L r a b := by
  obtain ⟨ac, e⟩ := readEnvelope_ae (L := L) hab hr.ac hP.ac
  have hL : IntervalIntegrable (fun t => L (r t) (rate r t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hr.finite
  have e' : ∀ᵐ t ∂volume, t ∈ uIoc a b →
      readEnvelope L r P t = deriv (fun u => dot (P u) (r u)) t - L (r t) (rate r t) := by
    rw [uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).1 e
  have int : IntervalIntegrable (readEnvelope L r P) volume a b :=
    (ac.intervalIntegrable_deriv.sub hL).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (e'.mono fun t h ht => (h ht).symm))
  refine ⟨int, ?_, ?_⟩
  · filter_upwards [hs, hP.state, hP.cone, hr.rates, ae_restrict_mem measurableSet_Ioc]
      with t hst hsa hco hra ht x hx w hw
    have := state_max hst hco hsa hx hw (p' := rate P t)
    exact this.trans_eq (by rw [readEnvelope])
  · rw [intervalIntegral.integral_congr_ae e', intervalIntegral.integral_sub
      ac.intervalIntegrable_deriv hL, ac.integral_deriv_eq_sub, hr.start, hr.finish]
    unfold cost
    ring

/-- G1 as an instance of `DualArc.piece_bound`: the bound for a competitor `r~` with the read-off
envelope of `r`, minus the equality at `r`, is the endpoint inequality of `endpoint_support`. -/
theorem endpoint_support_of_piece {L : Coord → Coord → ℝ} {K C : Set Coord}
    {r r' f M P : ℝ → Coord} {a b : ℝ} {A B A' B' : Coord} (hab : a ≤ b)
    (hr : Admissible L K C a b A B r) (hs : Supports L K C r f M a b)
    (hP : CostateSystem K C r f M P a b) (hr' : Admissible L K C a b A' B' r') :
    cost L r a b - dot (P a) (A' - A) + dot (P b) (B' - B) ≤ cost L r' a b := by
  obtain ⟨int, env, eq⟩ := piece_attained hab hr hs hP
  have h := DualArc.piece_bound hab hP.ac int env hr'.ac
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hr'.states t (Ioc_subset_Icc_self ht))
    hr'.rates hr'.finite
  rw [hr'.start, hr'.finish] at h
  unfold cost at eq ⊢
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at h eq ⊢
  linarith

/-! ## Two slabs -/

/-- The least envelope of a costate on a slab: the real `sSup` of the score set
`{P'(s)·x + P(s)·w - L(x, w) | x ∈ K, w ∈ C}`; Mathlib returns `0` when that set is unbounded
above. -/
def leastEnvelope (L : Coord → Coord → ℝ) (K C : Set Coord) (P : ℝ → Coord) (s : ℝ) : ℝ :=
  sSup {y | ∃ x ∈ K, ∃ w ∈ C, y = dot (rate P s) x + dot (P s) w - L x w}

/-- The least charge of a jump on the guard set: the real `sSup` of `{J·x | x ∈ Z}`. -/
def leastCharge (Z : Set Coord) (J : Coord) : ℝ := sSup ((fun x => dot J x) '' Z)

/-- The time-only dual formula of a pair: `P₂` on `[τ, b]` in `K₂`, `P₁` on `[a, τ]` in `K₁`,
endpoints `A`, `B`, least envelopes and the least charge at `τ`. A raw formula: dual feasibility on
ordered slabs `a ≤ τ ≤ b` guarantees that it is a lower bound (`FeasibleAE.lower`,
`FeasiblePointwise.lower`); for an infeasible pair the real `sSup` of an unbounded score set is `0`
and the formula can exceed the primal minimum. -/
def dualValue (L : Coord → Coord → ℝ) (C K₁ K₂ Z : Set Coord) (A B : Coord) (a τ b : ℝ)
    (P₁ P₂ : ℝ → Coord) : ℝ :=
  dot (P₂ b) B - dot (P₁ a) A - (∫ s in a..τ, leastEnvelope L K₁ C P₁ s) -
    (∫ s in τ..b, leastEnvelope L K₂ C P₂ s) - leastCharge Z (P₂ τ - P₁ τ)

private theorem least_eq {L : Coord → Coord → ℝ} {K C : Set Coord} {r f M P : ℝ → Coord}
    {a b : ℝ} {A B : Coord} (hr : Admissible L K C a b A B r)
    (hs : Supports L K C r f M a b) (hP : CostateSystem K C r f M P a b) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), leastEnvelope L K C P t = readEnvelope L r P t := by
  filter_upwards [hs, hP.state, hP.cone, hr.rates, ae_restrict_mem measurableSet_Ioc]
    with t hst hsa hco hra ht
  refine IsGreatest.csSup_eq ⟨⟨r t, hr.states t (Ioc_subset_Icc_self ht), rate r t, hra, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, w, hw, rfl⟩
  exact (state_max hst hco hsa hx hw (p' := rate P t)).trans_eq (by rw [readEnvelope])

private theorem least_integral {L : Coord → Coord → ℝ} {K C : Set Coord} {r f M P : ℝ → Coord}
    {a b : ℝ} {A B : Coord} (hab : a ≤ b) (hr : Admissible L K C a b A B r)
    (hs : Supports L K C r f M a b) (hP : CostateSystem K C r f M P a b) :
    IntervalIntegrable (leastEnvelope L K C P) volume a b ∧
      ∫ t in a..b, leastEnvelope L K C P t = dot (P b) B - dot (P a) A - cost L r a b := by
  obtain ⟨int, -, eq⟩ := piece_attained hab hr hs hP
  have e := least_eq hr hs hP
  have e' : ∀ᵐ t ∂volume, t ∈ uIoc a b → leastEnvelope L K C P t = readEnvelope L r P t := by
    rw [uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).1 e
  refine ⟨int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
    (e'.mono fun t h ht => (h ht).symm)), ?_⟩
  · rw [intervalIntegral.integral_congr_ae e']
    linarith

private theorem charge_eq {Z : Set Coord} {J z : Coord} (hz : z ∈ Z)
    (hJ : ∀ x ∈ Z, dot J (x - z) ≤ 0) : leastCharge Z J = dot J z := by
  refine IsGreatest.csSup_eq ⟨⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have := hJ x hx
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at this ⊢
  linarith

/-- G6, two slabs (report 7.6). Certified paths `r₁` on `[a, τ]` in `K₁` from `A` to `z` and `r₂`
on `[τ, b]` in `K₂` from `z` to `B`, with costate systems `P₁`, `P₂`; `z ∈ Z` and
`J = P₂(τ) - P₁(τ)` in the normal cone of `Z` at `z`. Then the dual value of the pair is the
action `A(r₁) + A(r₂)`. -/
theorem dual_eq_cost {L : Coord → Coord → ℝ} {K₁ K₂ C Z : Set Coord}
    {r₁ r₂ f₁ M₁ f₂ M₂ P₁ P₂ : ℝ → Coord} {a τ b : ℝ} {A B z : Coord} (ha : a ≤ τ) (hb : τ ≤ b)
    (hr₁ : Admissible L K₁ C a τ A z r₁) (hs₁ : Supports L K₁ C r₁ f₁ M₁ a τ)
    (hP₁ : CostateSystem K₁ C r₁ f₁ M₁ P₁ a τ)
    (hr₂ : Admissible L K₂ C τ b z B r₂) (hs₂ : Supports L K₂ C r₂ f₂ M₂ τ b)
    (hP₂ : CostateSystem K₂ C r₂ f₂ M₂ P₂ τ b)
    (hz : z ∈ Z) (hJ : ∀ x ∈ Z, dot (P₂ τ - P₁ τ) (x - z) ≤ 0) :
    dualValue L C K₁ K₂ Z A B a τ b P₁ P₂ = cost L r₁ a τ + cost L r₂ τ b := by
  rw [dualValue, (least_integral ha hr₁ hs₁ hP₁).2, (least_integral hb hr₂ hs₂ hP₂).2,
    charge_eq hz hJ]
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Almost-everywhere dual feasibility of a pair on ordered slabs `[a, τ]` and `[τ, b]`,
`a ≤ τ ≤ b`, the contract of `DualArc.chain_bound`: absolutely continuous costates, least envelopes
interval integrable and dominating the scores almost everywhere, least charge dominating the jump
on `Z`. -/
structure FeasibleAE (L : Coord → Coord → ℝ) (C K₁ K₂ Z : Set Coord) (a τ b : ℝ)
    (P₁ P₂ : ℝ → Coord) : Prop where
  costate₁ : AC P₁ a τ
  costate₂ : AC P₂ τ b
  integrable₁ : IntervalIntegrable (leastEnvelope L K₁ C P₁) volume a τ
  integrable₂ : IntervalIntegrable (leastEnvelope L K₂ C P₂) volume τ b
  envelope₁ : ∀ᵐ s ∂volume.restrict (Ioc a τ), ∀ x ∈ K₁, ∀ w ∈ C,
    dot (rate P₁ s) x + dot (P₁ s) w - L x w ≤ leastEnvelope L K₁ C P₁ s
  envelope₂ : ∀ᵐ s ∂volume.restrict (Ioc τ b), ∀ x ∈ K₂, ∀ w ∈ C,
    dot (rate P₂ s) x + dot (P₂ s) w - L x w ≤ leastEnvelope L K₂ C P₂ s
  charge : ∀ x ∈ Z, dot (P₂ τ - P₁ τ) x ≤ leastCharge Z (P₂ τ - P₁ τ)
  first_le : a ≤ τ
  le_last : τ ≤ b

/-- Pointwise dual feasibility, the contract of `DualArc.weak_duality`: as `FeasibleAE`, ordered
slabs included, with the domination at every time of the open slabs. -/
structure FeasiblePointwise (L : Coord → Coord → ℝ) (C K₁ K₂ Z : Set Coord) (a τ b : ℝ)
    (P₁ P₂ : ℝ → Coord) : Prop where
  costate₁ : AC P₁ a τ
  costate₂ : AC P₂ τ b
  integrable₁ : IntervalIntegrable (leastEnvelope L K₁ C P₁) volume a τ
  integrable₂ : IntervalIntegrable (leastEnvelope L K₂ C P₂) volume τ b
  envelope₁ : ∀ s ∈ Ioo a τ, ∀ x ∈ K₁, ∀ w ∈ C,
    dot (rate P₁ s) x + dot (P₁ s) w - L x w ≤ leastEnvelope L K₁ C P₁ s
  envelope₂ : ∀ s ∈ Ioo τ b, ∀ x ∈ K₂, ∀ w ∈ C,
    dot (rate P₂ s) x + dot (P₂ s) w - L x w ≤ leastEnvelope L K₂ C P₂ s
  charge : ∀ x ∈ Z, dot (P₂ τ - P₁ τ) x ≤ leastCharge Z (P₂ τ - P₁ τ)
  first_le : a ≤ τ
  le_last : τ ≤ b

/-- The dual formula of an almost-everywhere feasible pair bounds, through `DualArc.chain_bound`
(`N = 2`), every `ρ` absolutely continuous on `[a, b]` with states in `K₁` on `[a, τ]` and in `K₂`
on `[τ, b]`, `ρ(τ) ∈ Z`, rates in `C` almost everywhere and integrable action. -/
theorem FeasibleAE.lower {L : Coord → Coord → ℝ} {K₁ K₂ C Z : Set Coord} {P₁ P₂ : ℝ → Coord}
    {a τ b : ℝ} (ha : a ≤ τ) (hb : τ ≤ b) (h : FeasibleAE L C K₁ K₂ Z a τ b P₁ P₂)
    {ρ : ℝ → Coord} (hρ : AC ρ a b) (first : ∀ s ∈ Icc a τ, ρ s ∈ K₁)
    (second : ∀ s ∈ Icc τ b, ρ s ∈ K₂) (contact : ρ τ ∈ Z)
    (rates₁ : ∀ᵐ s ∂volume.restrict (Ioc a τ), rate ρ s ∈ C)
    (rates₂ : ∀ᵐ s ∂volume.restrict (Ioc τ b), rate ρ s ∈ C)
    (finite : IntegrableOn (fun s => L (ρ s) (rate ρ s)) (Ioc a b)) :
    dot (P₂ b) (ρ b) - dot (P₁ a) (ρ a) - (∫ s in a..τ, leastEnvelope L K₁ C P₁ s) -
        (∫ s in τ..b, leastEnvelope L K₂ C P₂ s) - leastCharge Z (P₂ τ - P₁ τ) ≤
      ∫ s in a..b, L (ρ s) (rate ρ s) := by
  let t : ℕ → ℝ := fun j => if j = 0 then a else if j = 1 then τ else b
  let P : ℕ → ℝ → Coord := fun j => if j = 0 then P₁ else P₂
  let Q : ℕ → ℝ → ℝ := fun j => if j = 0 then leastEnvelope L K₁ C P₁ else
    leastEnvelope L K₂ C P₂
  have st₁ : ∀ᵐ s ∂volume.restrict (Ioc a τ), ρ s ∈ K₁ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => first s (Ioc_subset_Icc_self hs)
  have st₂ : ∀ᵐ s ∂volume.restrict (Ioc τ b), ρ s ∈ K₂ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => second s (Ioc_subset_Icc_self hs)
  have k := DualArc.chain_bound (N := 2) (t := t) (P := P) (Q := Q) (L := L)
    (K := fun j => if j = 0 then K₁ else K₂) (R := fun _ => C) (C := fun _ => Z)
    (c := fun _ => leastCharge Z (P₂ τ - P₁ τ)) two_pos
    (fun j hj => by interval_cases j <;> simp [t, ha, hb])
    (fun j hj => by interval_cases j <;> simp [t, P, h.costate₁, h.costate₂])
    (fun j hj => by interval_cases j <;> simp [t, Q, h.integrable₁, h.integrable₂])
    (fun j hj => by
      interval_cases j
      · simpa [t, P, Q] using h.envelope₁
      · simpa [t, P, Q] using h.envelope₂)
    (fun j hj x hx => by
      simp only [Finset.mem_Ico] at hj
      obtain rfl : j = 1 := by omega
      simpa [t, P] using h.charge x hx)
    (by simpa [t] using hρ)
    (fun j hj => by
      interval_cases j
      · simpa [t] using st₁
      · simpa [t] using st₂)
    (fun j hj => by
      simp only [Finset.mem_Ico] at hj
      obtain rfl : j = 1 := by omega
      simpa [t] using contact)
    (fun j hj => by
      interval_cases j
      · simpa [t] using rates₁
      · simpa [t] using rates₂)
    (by simpa [t] using finite)
  simp [t, P, Q, Finset.sum_range_succ] at k
  linarith

/-- The dual formula of a pointwise feasible pair bounds, through `DualArc.weak_duality`
(`N = 2`, contact cut at `τ`), every path of the class of `FeasibleAE.lower`. -/
theorem FeasiblePointwise.lower {L : Coord → Coord → ℝ} {K₁ K₂ C Z : Set Coord}
    {P₁ P₂ : ℝ → Coord} {a τ b : ℝ} (ha : a ≤ τ) (hb : τ ≤ b)
    (h : FeasiblePointwise L C K₁ K₂ Z a τ b P₁ P₂)
    {ρ : ℝ → Coord} (hρ : AC ρ a b) (first : ∀ s ∈ Icc a τ, ρ s ∈ K₁)
    (second : ∀ s ∈ Icc τ b, ρ s ∈ K₂) (contact : ρ τ ∈ Z)
    (rates₁ : ∀ᵐ s ∂volume.restrict (Ioc a τ), rate ρ s ∈ C)
    (rates₂ : ∀ᵐ s ∂volume.restrict (Ioc τ b), rate ρ s ∈ C)
    (finite : IntegrableOn (fun s => L (ρ s) (rate ρ s)) (Ioc a b)) :
    dot (P₂ b) (ρ b) - dot (P₁ a) (ρ a) - (∫ s in a..τ, leastEnvelope L K₁ C P₁ s) -
        (∫ s in τ..b, leastEnvelope L K₂ C P₂ s) - leastCharge Z (P₂ τ - P₁ τ) ≤
      ∫ s in a..b, L (ρ s) (rate ρ s) := by
  let t : ℕ → ℝ := fun j => if j = 0 then a else if j = 1 then τ else b
  let P : ℕ → ℝ → Coord := fun j => if j = 0 then P₁ else P₂
  let Q : ℕ → ℝ → ℝ := fun j => if j = 0 then leastEnvelope L K₁ C P₁ else
    leastEnvelope L K₂ C P₂
  have k := DualArc.weak_duality (N := 2) (k := 1) (R₁ := C) (R₂ := C) (K₁ := K₁) (K₂ := K₂)
    (Z := Z) (L := L) (t := t) (P := P) (Q := Q) (c := fun _ => leastCharge Z (P₂ τ - P₁ τ))
    one_pos one_lt_two (fun j hj => by interval_cases j <;> simp [t, ha, hb])
    (fun j hj => by interval_cases j <;> simp [t, P, h.costate₁, h.costate₂])
    (fun j hj => by interval_cases j <;> simp [t, Q, h.integrable₁, h.integrable₂])
    (fun j hj s hs x hx w hw => by
      obtain rfl : j = 0 := by omega
      simp only [t, P, Q, if_true, zero_add, one_ne_zero, if_false] at hs ⊢
      exact h.envelope₁ s hs x hx w hw)
    (fun j hj hj' s hs x hx w hw => by
      obtain rfl : j = 1 := by omega
      simp only [t, P, Q, one_ne_zero, if_false, if_true, Nat.reduceAdd,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hs ⊢
      exact h.envelope₂ s hs x hx w hw)
    (fun j hj hj' => by omega) (fun j hj hj' => by omega)
    (by simpa [t, P] using h.charge)
    (by simpa [t] using hρ) (by simpa [t] using first) (by simpa [t] using second)
    (by simpa [t] using contact) (by simpa [t] using rates₁) (by simpa [t] using rates₂)
    (by simpa [t] using finite)
  simp [t, P, Q, Finset.sum_range_succ] at k
  linarith

theorem FeasiblePointwise.ae {L : Coord → Coord → ℝ} {K₁ K₂ C Z : Set Coord} {P₁ P₂ : ℝ → Coord}
    {a τ b : ℝ} (h : FeasiblePointwise L C K₁ K₂ Z a τ b P₁ P₂) :
    FeasibleAE L C K₁ K₂ Z a τ b P₁ P₂ := by
  have ae_open {u v : ℝ} {p : ℝ → Prop} (hp : ∀ s ∈ Ioo u v, p s) :
      ∀ᵐ s ∂volume.restrict (Ioc u v), p s := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne v] with s hv hs
    exact hp s ⟨hs.1, lt_of_le_of_ne hs.2 hv⟩
  exact ⟨h.costate₁, h.costate₂, h.integrable₁, h.integrable₂, ae_open h.envelope₁,
    ae_open h.envelope₂, h.charge, h.first_le, h.le_last⟩

/-- Weak duality between slab paths and feasible pairs: for `r₁` admissible from `A` to `z` on
`[a, τ]` in `K₁`, `r₂` admissible from `z` to `B` on `[τ, b]` in `K₂` and `z ∈ Z`, the dual formula
of every almost-everywhere feasible pair is at most `A(r₁) + A(r₂)`. -/
theorem FeasibleAE.le_cost {L : Coord → Coord → ℝ} {K₁ K₂ C Z : Set Coord} {P₁ P₂ r₁ r₂ : ℝ → Coord}
    {a τ b : ℝ} {A B z : Coord} (h : FeasibleAE L C K₁ K₂ Z a τ b P₁ P₂)
    (hr₁ : Admissible L K₁ C a τ A z r₁) (hr₂ : Admissible L K₂ C τ b z B r₂) (hz : z ∈ Z) :
    dualValue L C K₁ K₂ Z A B a τ b P₁ P₂ ≤ cost L r₁ a τ + cost L r₂ τ b := by
  have p₁ := DualArc.piece_bound hr₁.ordered h.costate₁ h.integrable₁ h.envelope₁ hr₁.ac
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hr₁.states t (Ioc_subset_Icc_self ht))
    hr₁.rates hr₁.finite
  have p₂ := DualArc.piece_bound hr₂.ordered h.costate₂ h.integrable₂ h.envelope₂ hr₂.ac
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hr₂.states t (Ioc_subset_Icc_self ht))
    hr₂.rates hr₂.finite
  have c := h.charge z hz
  rw [hr₁.start, hr₁.finish] at p₁
  rw [hr₂.start, hr₂.finish] at p₂
  unfold dualValue cost
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at p₁ p₂ c ⊢
  linarith

/-- A feasible pair with no jump at `τ` and `Z` nonempty bounds every path of the class of
`FeasibleAE.lower` without the contact condition `ρ(τ) ∈ Z`. -/
theorem FeasibleAE.continuous_lower {L : Coord → Coord → ℝ} {K₁ K₂ C Z : Set Coord}
    {P₁ P₂ : ℝ → Coord} {a τ b : ℝ} (ha : a ≤ τ) (hb : τ ≤ b)
    (h : FeasibleAE L C K₁ K₂ Z a τ b P₁ P₂) (hZ : Z.Nonempty) (cont : P₁ τ = P₂ τ)
    {ρ : ℝ → Coord} (hρ : AC ρ a b) (first : ∀ s ∈ Icc a τ, ρ s ∈ K₁)
    (second : ∀ s ∈ Icc τ b, ρ s ∈ K₂)
    (rates₁ : ∀ᵐ s ∂volume.restrict (Ioc a τ), rate ρ s ∈ C)
    (rates₂ : ∀ᵐ s ∂volume.restrict (Ioc τ b), rate ρ s ∈ C)
    (finite : IntegrableOn (fun s => L (ρ s) (rate ρ s)) (Ioc a b)) :
    dot (P₂ b) (ρ b) - dot (P₁ a) (ρ a) - (∫ s in a..τ, leastEnvelope L K₁ C P₁ s) -
        (∫ s in τ..b, leastEnvelope L K₂ C P₂ s) - leastCharge Z (P₂ τ - P₁ τ) ≤
      ∫ s in a..b, L (ρ s) (rate ρ s) := by
  have zero : P₂ τ - P₁ τ = 0 := by rw [cont, sub_self]
  have dz : (fun x => dot (0 : Coord) x) = fun _ => (0 : ℝ) := by
    funext x
    simp [dot]
  have charge (S : Set Coord) (hS : S.Nonempty) : leastCharge S (P₂ τ - P₁ τ) = 0 := by
    rw [leastCharge, zero, dz, hS.image_const, csSup_singleton]
  have h' : FeasibleAE L C K₁ K₂ univ a τ b P₁ P₂ :=
    ⟨h.costate₁, h.costate₂, h.integrable₁, h.integrable₂, h.envelope₁, h.envelope₂,
      fun x _ => by rw [charge univ univ_nonempty, zero]; simp [dot], h.first_le, h.le_last⟩
  have k := h'.lower ha hb hρ first second (mem_univ _) rates₁ rates₂ finite
  rw [charge univ univ_nonempty] at k
  rw [charge Z hZ]
  exact k

/-- Certified paths with `J = P₂(τ) - P₁(τ)` in the normal cone of `Z` at some `z ∈ Z` make the
pair almost-everywhere feasible. -/
theorem certified_feasible {L : Coord → Coord → ℝ} {K₁ K₂ C Z : Set Coord}
    {r₁ r₂ f₁ M₁ f₂ M₂ P₁ P₂ : ℝ → Coord} {a τ b : ℝ} {A B z : Coord} (ha : a ≤ τ) (hb : τ ≤ b)
    (hr₁ : Admissible L K₁ C a τ A z r₁) (hs₁ : Supports L K₁ C r₁ f₁ M₁ a τ)
    (hP₁ : CostateSystem K₁ C r₁ f₁ M₁ P₁ a τ)
    (hr₂ : Admissible L K₂ C τ b z B r₂) (hs₂ : Supports L K₂ C r₂ f₂ M₂ τ b)
    (hP₂ : CostateSystem K₂ C r₂ f₂ M₂ P₂ τ b)
    (hz : z ∈ Z) (hJ : ∀ x ∈ Z, dot (P₂ τ - P₁ τ) (x - z) ≤ 0) :
    FeasibleAE L C K₁ K₂ Z a τ b P₁ P₂ := by
  refine ⟨hP₁.ac, hP₂.ac, (least_integral ha hr₁ hs₁ hP₁).1, (least_integral hb hr₂ hs₂ hP₂).1,
    ?_, ?_, ?_, ha, hb⟩
  · filter_upwards [least_eq hr₁ hs₁ hP₁, (piece_attained ha hr₁ hs₁ hP₁).2.1] with s e h
    rw [e]
    exact h
  · filter_upwards [least_eq hr₂ hs₂ hP₂, (piece_attained hb hr₂ hs₂ hP₂).2.1] with s e h
    rw [e]
    exact h
  · rw [charge_eq hz hJ]
    intro x hx
    have := hJ x hx
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at this ⊢
    linarith

/-- With the score sets bounded above at every time of the open slabs, certified paths and a jump
in the normal cone make the pair pointwise feasible. -/
theorem certified_feasible_pointwise {L : Coord → Coord → ℝ} {K₁ K₂ C Z : Set Coord}
    {r₁ r₂ f₁ M₁ f₂ M₂ P₁ P₂ : ℝ → Coord} {a τ b : ℝ} {A B z : Coord} (ha : a ≤ τ) (hb : τ ≤ b)
    (hr₁ : Admissible L K₁ C a τ A z r₁) (hs₁ : Supports L K₁ C r₁ f₁ M₁ a τ)
    (hP₁ : CostateSystem K₁ C r₁ f₁ M₁ P₁ a τ)
    (hr₂ : Admissible L K₂ C τ b z B r₂) (hs₂ : Supports L K₂ C r₂ f₂ M₂ τ b)
    (hP₂ : CostateSystem K₂ C r₂ f₂ M₂ P₂ τ b)
    (hz : z ∈ Z) (hJ : ∀ x ∈ Z, dot (P₂ τ - P₁ τ) (x - z) ≤ 0)
    (bdd₁ : ∀ s ∈ Ioo a τ,
      BddAbove {y | ∃ x ∈ K₁, ∃ w ∈ C, y = dot (rate P₁ s) x + dot (P₁ s) w - L x w})
    (bdd₂ : ∀ s ∈ Ioo τ b,
      BddAbove {y | ∃ x ∈ K₂, ∃ w ∈ C, y = dot (rate P₂ s) x + dot (P₂ s) w - L x w}) :
    FeasiblePointwise L C K₁ K₂ Z a τ b P₁ P₂ := by
  have h := certified_feasible ha hb hr₁ hs₁ hP₁ hr₂ hs₂ hP₂ hz hJ
  exact ⟨h.costate₁, h.costate₂, h.integrable₁, h.integrable₂,
    fun s hs x hx w hw => le_csSup (bdd₁ s hs) ⟨x, hx, w, hw, rfl⟩,
    fun s hs x hx w hw => le_csSup (bdd₂ s hs) ⟨x, hx, w, hw, rfl⟩, h.charge, h.first_le,
    h.le_last⟩

/-- Bounded states and a quadratic lower bound `λ|w|² - c ≤ L(x, w)` on `K × C` with `λ > 0`
bound every score set `{p'·x + p·w - L(x, w) | x ∈ K, w ∈ C}` above. -/
theorem score_bddAbove {L : Coord → Coord → ℝ} {K C : Set Coord} {R lam c : ℝ} (hlam : 0 < lam)
    (hK : ∀ x ∈ K, |x.1| ≤ R ∧ |x.2| ≤ R)
    (coercive : ∀ x ∈ K, ∀ w ∈ C, lam * (w.1 ^ 2 + w.2 ^ 2) - c ≤ L x w) (p' p : Coord) :
    BddAbove {y | ∃ x ∈ K, ∃ w ∈ C, y = dot p' x + dot p w - L x w} := by
  refine ⟨(|p'.1| + |p'.2|) * R + (p.1 ^ 2 + p.2 ^ 2) / (4 * lam) + c, ?_⟩
  rintro _ ⟨x, hx, w, hw, rfl⟩
  have q (u v : ℝ) : u * v - lam * v ^ 2 ≤ u ^ 2 / (4 * lam) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * lam * v - u)]
  have q₁ := q p.1 w.1
  have q₂ := q p.2 w.2
  have m₁ : p'.1 * x.1 ≤ |p'.1| * R := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hK x hx).1 (abs_nonneg _))
  have m₂ : p'.2 * x.2 ≤ |p'.2| * R := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hK x hx).2 (abs_nonneg _))
  have hc := coercive x hx w hw
  have e : (p.1 ^ 2 + p.2 ^ 2) / (4 * lam) = p.1 ^ 2 / (4 * lam) + p.2 ^ 2 / (4 * lam) := by
    rw [add_div]
  simp only [dot]
  rw [e]
  nlinarith

/-- G6, the lower bound: under the premises of `dual_eq_cost`, through `FeasibleAE.lower`. -/
theorem dual_lower {L : Coord → Coord → ℝ} {K₁ K₂ C Z : Set Coord}
    {r₁ r₂ f₁ M₁ f₂ M₂ P₁ P₂ : ℝ → Coord} {a τ b : ℝ} {A B z : Coord} (ha : a ≤ τ) (hb : τ ≤ b)
    (hr₁ : Admissible L K₁ C a τ A z r₁) (hs₁ : Supports L K₁ C r₁ f₁ M₁ a τ)
    (hP₁ : CostateSystem K₁ C r₁ f₁ M₁ P₁ a τ)
    (hr₂ : Admissible L K₂ C τ b z B r₂) (hs₂ : Supports L K₂ C r₂ f₂ M₂ τ b)
    (hP₂ : CostateSystem K₂ C r₂ f₂ M₂ P₂ τ b)
    (hz : z ∈ Z) (hJ : ∀ x ∈ Z, dot (P₂ τ - P₁ τ) (x - z) ≤ 0)
    {ρ : ℝ → Coord} (hρ : AC ρ a b) (first : ∀ s ∈ Icc a τ, ρ s ∈ K₁)
    (second : ∀ s ∈ Icc τ b, ρ s ∈ K₂) (contact : ρ τ ∈ Z)
    (rates₁ : ∀ᵐ s ∂volume.restrict (Ioc a τ), rate ρ s ∈ C)
    (rates₂ : ∀ᵐ s ∂volume.restrict (Ioc τ b), rate ρ s ∈ C)
    (finite : IntegrableOn (fun s => L (ρ s) (rate ρ s)) (Ioc a b)) :
    dot (P₂ b) (ρ b) - dot (P₁ a) (ρ a) - (∫ s in a..τ, leastEnvelope L K₁ C P₁ s) -
        (∫ s in τ..b, leastEnvelope L K₂ C P₂ s) - leastCharge Z (P₂ τ - P₁ τ) ≤
      ∫ s in a..b, L (ρ s) (rate ρ s) :=
  (certified_feasible ha hb hr₁ hs₁ hP₁ hr₂ hs₂ hP₂ hz hJ).lower ha hb hρ first second contact
    rates₁ rates₂ finite

private theorem guard_feasible {L : Coord → Coord → ℝ} {K₁ K₂ C : Set Coord} {a τ b s₀ : ℝ}
    {A B z₀ d : Coord} {ρ₁ ρ₂ f₁ M₁ f₂ M₂ P₁ P₂ : ℝ → Coord} (ha : a ≤ τ) (hb : τ ≤ b)
    (hr₁ : Admissible L K₁ C a τ A (z₀ + s₀ • d) ρ₁) (hs₁ : Supports L K₁ C ρ₁ f₁ M₁ a τ)
    (hP₁ : CostateSystem K₁ C ρ₁ f₁ M₁ P₁ a τ)
    (hr₂ : Admissible L K₂ C τ b (z₀ + s₀ • d) B ρ₂) (hs₂ : Supports L K₂ C ρ₂ f₂ M₂ τ b)
    (hP₂ : CostateSystem K₂ C ρ₂ f₂ M₂ P₂ τ b) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hJ : ∀ u ∈ Icc (0 : ℝ) 1, dot (P₂ τ - P₁ τ) ((z₀ + u • d) - (z₀ + s₀ • d)) ≤ 0) :
    z₀ + s₀ • d ∈ (fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1 ∧
      (∀ x ∈ (fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1,
        dot (P₂ τ - P₁ τ) (x - (z₀ + s₀ • d)) ≤ 0) ∧
      dualValue L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) A B a τ b P₁ P₂ =
        value L K₁ C a τ A (z₀ + s₀ • d) + value L K₂ C τ b (z₀ + s₀ • d) B := by
  have hz : z₀ + s₀ • d ∈ (fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1 := ⟨s₀, hs₀, rfl⟩
  have hJ' : ∀ x ∈ (fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1,
      dot (P₂ τ - P₁ τ) (x - (z₀ + s₀ • d)) ≤ 0 := by
    rintro _ ⟨u, hu, rfl⟩
    exact hJ u hu
  refine ⟨hz, hJ', ?_⟩
  rw [dual_eq_cost ha hb hr₁ hs₁ hP₁ hr₂ hs₂ hP₂ hz hJ', value_eq ha hr₁ hs₁ hP₁,
    value_eq hb hr₂ hs₂ hP₂]

/-- G5 with G6, almost-everywhere contract. Under the premises of `guard_transversality`, the
minimizing contact `s₀` carries costate systems `P₁`, `P₂` that are `FeasibleAE` on the guard
segment `Z = {z₀ + u d | u ∈ [0, 1]}` and whose dual formula equals the two-slab value
`W(A, z(s₀)) + W(z(s₀), B)` and is the greatest formula value among `FeasibleAE` pairs; by
`FeasibleAE.lower` it bounds every path of that class. -/
theorem dual_attained {L : Coord → Coord → ℝ} {K₁ K₂ C : Set Coord} {a τ b bound s₀ : ℝ}
    {A B z₀ d : Coord} {ρ₁ ρ₂ f₁ M₁ f₂ M₂ : ℝ → ℝ → Coord} (ha : a ≤ τ) (hb : τ ≤ b)
    (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂) (hC : Convex ℝ C)
    (hL₁ : ConvexOn ℝ (K₁ ×ˢ C) (fun p => L p.1 p.2))
    (hL₂ : ConvexOn ℝ (K₂ ×ˢ C) (fun p => L p.1 p.2))
    (hpos₁ : ∀ x ∈ K₁, ∀ v ∈ C, 0 ≤ L x v) (hpos₂ : ∀ x ∈ K₂, ∀ v ∈ C, 0 ≤ L x v)
    (hm : Measurable (fun p : Coord × Coord => L p.1 p.2))
    (path₁ : ∀ s ∈ Icc (0 : ℝ) 1, Admissible L K₁ C a τ A (z₀ + s • d) (ρ₁ s) ∧
      Supports L K₁ C (ρ₁ s) (f₁ s) (M₁ s) a τ)
    (path₂ : ∀ s ∈ Icc (0 : ℝ) 1, Admissible L K₂ C τ b (z₀ + s • d) B (ρ₂ s) ∧
      Supports L K₂ C (ρ₂ s) (f₂ s) (M₂ s) τ b)
    (costate₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∃ P, CostateSystem K₁ C (ρ₁ s) (f₁ s) (M₁ s) P a τ ∧
      |(P τ).1| + |(P τ).2| ≤ bound)
    (costate₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∃ P, CostateSystem K₂ C (ρ₂ s) (f₂ s) (M₂ s) P τ b ∧
      |(P τ).1| + |(P τ).2| ≤ bound)
    (compact₁ : TraceCompact fun s => endTraces K₁ C (ρ₁ s) (f₁ s) (M₁ s) a τ bound)
    (compact₂ : TraceCompact fun s => startTraces K₂ C (ρ₂ s) (f₂ s) (M₂ s) τ b bound)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (fun s => value L K₁ C a τ A (z₀ + s • d) + value L K₂ C τ b (z₀ + s • d) B)
      (Icc 0 1) s₀) :
    ∃ P₁ P₂ : ℝ → Coord, CostateSystem K₁ C (ρ₁ s₀) (f₁ s₀) (M₁ s₀) P₁ a τ ∧
      CostateSystem K₂ C (ρ₂ s₀) (f₂ s₀) (M₂ s₀) P₂ τ b ∧
      FeasibleAE L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) a τ b P₁ P₂ ∧
      dualValue L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) A B a τ b P₁ P₂ =
        value L K₁ C a τ A (z₀ + s₀ • d) + value L K₂ C τ b (z₀ + s₀ • d) B ∧
      ∀ P₁' P₂' : ℝ → Coord,
        FeasibleAE L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) a τ b P₁' P₂' →
        dualValue L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) A B a τ b P₁' P₂' ≤
          dualValue L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) A B a τ b P₁ P₂ := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hJ⟩ := guard_transversality ha hb hK₁ hK₂ hC hL₁ hL₂ hpos₁ hpos₂ hm
    path₁ path₂ costate₁ costate₂ compact₁ compact₂ hs₀ hmin
  obtain ⟨hz, hJ', eq⟩ := guard_feasible ha hb (path₁ s₀ hs₀).1 (path₁ s₀ hs₀).2 hP₁
    (path₂ s₀ hs₀).1 (path₂ s₀ hs₀).2 hP₂ hs₀ hJ
  refine ⟨P₁, P₂, hP₁, hP₂, certified_feasible ha hb (path₁ s₀ hs₀).1 (path₁ s₀ hs₀).2 hP₁
    (path₂ s₀ hs₀).1 (path₂ s₀ hs₀).2 hP₂ hz hJ', eq, fun P₁' P₂' h' => ?_⟩
  rw [eq, value_eq ha (path₁ s₀ hs₀).1 (path₁ s₀ hs₀).2 hP₁,
    value_eq hb (path₂ s₀ hs₀).1 (path₂ s₀ hs₀).2 hP₂]
  exact h'.le_cost (path₁ s₀ hs₀).1 (path₂ s₀ hs₀).1 hz

/-- G5 with G6, the pointwise contract of `DualArc.weak_duality`. With also states bounded,
`|x₁|, |x₂| ≤ R` on `K₁` and `K₂`, and the quadratic lower bound `λ|w|² - c ≤ L(x, w)` on
`Kᵢ × C` with `λ > 0`, such costate systems are `FeasiblePointwise`, with the same value,
greatest among `FeasibleAE` pairs and so among `FeasiblePointwise` pairs
(`FeasiblePointwise.ae`). -/
theorem dual_attained_pointwise {L : Coord → Coord → ℝ} {K₁ K₂ C : Set Coord}
    {a τ b bound s₀ R lam c : ℝ} {A B z₀ d : Coord} {ρ₁ ρ₂ f₁ M₁ f₂ M₂ : ℝ → ℝ → Coord}
    (ha : a ≤ τ) (hb : τ ≤ b)
    (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂) (hC : Convex ℝ C)
    (hL₁ : ConvexOn ℝ (K₁ ×ˢ C) (fun p => L p.1 p.2))
    (hL₂ : ConvexOn ℝ (K₂ ×ˢ C) (fun p => L p.1 p.2))
    (hpos₁ : ∀ x ∈ K₁, ∀ v ∈ C, 0 ≤ L x v) (hpos₂ : ∀ x ∈ K₂, ∀ v ∈ C, 0 ≤ L x v)
    (hm : Measurable (fun p : Coord × Coord => L p.1 p.2))
    (hR₁ : ∀ x ∈ K₁, |x.1| ≤ R ∧ |x.2| ≤ R) (hR₂ : ∀ x ∈ K₂, |x.1| ≤ R ∧ |x.2| ≤ R)
    (hlam : 0 < lam) (coercive₁ : ∀ x ∈ K₁, ∀ w ∈ C, lam * (w.1 ^ 2 + w.2 ^ 2) - c ≤ L x w)
    (coercive₂ : ∀ x ∈ K₂, ∀ w ∈ C, lam * (w.1 ^ 2 + w.2 ^ 2) - c ≤ L x w)
    (path₁ : ∀ s ∈ Icc (0 : ℝ) 1, Admissible L K₁ C a τ A (z₀ + s • d) (ρ₁ s) ∧
      Supports L K₁ C (ρ₁ s) (f₁ s) (M₁ s) a τ)
    (path₂ : ∀ s ∈ Icc (0 : ℝ) 1, Admissible L K₂ C τ b (z₀ + s • d) B (ρ₂ s) ∧
      Supports L K₂ C (ρ₂ s) (f₂ s) (M₂ s) τ b)
    (costate₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∃ P, CostateSystem K₁ C (ρ₁ s) (f₁ s) (M₁ s) P a τ ∧
      |(P τ).1| + |(P τ).2| ≤ bound)
    (costate₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∃ P, CostateSystem K₂ C (ρ₂ s) (f₂ s) (M₂ s) P τ b ∧
      |(P τ).1| + |(P τ).2| ≤ bound)
    (compact₁ : TraceCompact fun s => endTraces K₁ C (ρ₁ s) (f₁ s) (M₁ s) a τ bound)
    (compact₂ : TraceCompact fun s => startTraces K₂ C (ρ₂ s) (f₂ s) (M₂ s) τ b bound)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (fun s => value L K₁ C a τ A (z₀ + s • d) + value L K₂ C τ b (z₀ + s • d) B)
      (Icc 0 1) s₀) :
    ∃ P₁ P₂ : ℝ → Coord, CostateSystem K₁ C (ρ₁ s₀) (f₁ s₀) (M₁ s₀) P₁ a τ ∧
      CostateSystem K₂ C (ρ₂ s₀) (f₂ s₀) (M₂ s₀) P₂ τ b ∧
      FeasiblePointwise L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) a τ b P₁ P₂ ∧
      dualValue L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) A B a τ b P₁ P₂ =
        value L K₁ C a τ A (z₀ + s₀ • d) + value L K₂ C τ b (z₀ + s₀ • d) B ∧
      ∀ P₁' P₂' : ℝ → Coord,
        FeasibleAE L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) a τ b P₁' P₂' →
        dualValue L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) A B a τ b P₁' P₂' ≤
          dualValue L C K₁ K₂ ((fun u : ℝ => z₀ + u • d) '' Icc (0 : ℝ) 1) A B a τ b P₁ P₂ := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hJ⟩ := guard_transversality ha hb hK₁ hK₂ hC hL₁ hL₂ hpos₁ hpos₂ hm
    path₁ path₂ costate₁ costate₂ compact₁ compact₂ hs₀ hmin
  obtain ⟨hz, hJ', eq⟩ := guard_feasible ha hb (path₁ s₀ hs₀).1 (path₁ s₀ hs₀).2 hP₁
    (path₂ s₀ hs₀).1 (path₂ s₀ hs₀).2 hP₂ hs₀ hJ
  refine ⟨P₁, P₂, hP₁, hP₂, certified_feasible_pointwise ha hb (path₁ s₀ hs₀).1
    (path₁ s₀ hs₀).2 hP₁ (path₂ s₀ hs₀).1 (path₂ s₀ hs₀).2 hP₂ hz hJ'
    (fun s _ => score_bddAbove hlam hR₁ coercive₁ _ _)
    (fun s _ => score_bddAbove hlam hR₂ coercive₂ _ _), eq, fun P₁' P₂' h' => ?_⟩
  rw [eq, value_eq ha (path₁ s₀ hs₀).1 (path₁ s₀ hs₀).2 hP₁,
    value_eq hb (path₂ s₀ hs₀).1 (path₂ s₀ hs₀).2 hP₂]
  exact h'.le_cost (path₁ s₀ hs₀).1 (path₂ s₀ hs₀).1 hz

/-! ## Perspective terms -/

variable {ι : Type*} [Fintype ι]

/-- The velocity gradient `2G(x)v` of the perspective integrand. -/
def termVelocity (terms : ι → Term) (x v : Coord) : Coord := (2 : ℝ) • (metric terms x).apply v

/-- The state gradient `-∑ bᵢ (vᵀSᵢv)/mᵢ(x)²` of the perspective integrand. -/
def termState (terms : ι → Term) (x v : Coord) : Coord := -tangentSlope terms x v

private theorem termVelocity_dot (terms : ι → Term) (x v : Coord) :
    dot (termVelocity terms x v) v = 2 * integrand terms x v := by
  rw [termVelocity, DualArc.smul_dot, DualArc.Form.dot_apply, DualArc.metric_eval]

/-- The perspective integrand with positive semidefinite forms has the subgradient
`(termState, termVelocity)` at every wet state, relative to wet states and all rates. -/
theorem terms_support {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef) {x y : Coord}
    (hx : x ∈ wet terms) (hy : y ∈ wet terms) (v w : Coord) :
    integrand terms x v + dot (termState terms x v) (y - x) +
      dot (termVelocity terms x v) (w - v) ≤ integrand terms y w := by
  have h := DualArc.test_bound hS hy (termVelocity terms x v) (anchorTests terms x v) w
  rw [DualArc.anchor_residual, DualArc.anchor_value fun i => (hx i).ne',
    DualArc.metric_eval] at h
  have e : (metric terms x).residual (termVelocity terms x v) v = 0 := by
    rw [DualArc.Form.residual, termVelocity, sub_self]
  rw [e] at h
  have d := termVelocity_dot terms x v
  simp only [termState, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_zero, Prod.snd_zero] at h d ⊢
  nlinarith

/-- A path in a wet set `K` has the perspective subgradient almost everywhere. -/
theorem terms_supports {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef)
    {K C : Set Coord} (hK : K ⊆ wet terms) {r : ℝ → Coord} {a b : ℝ}
    (hr : ∀ t ∈ Icc a b, r t ∈ K) :
    Supports (integrand terms) K C r (fun t => termState terms (r t) (rate r t))
      (fun t => termVelocity terms (r t) (rate r t)) a b := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy w _
  exact terms_support hS (hK (hr t (Ioc_subset_Icc_self ht))) (hK hy) _ _

/-- G6 in per-term form (landed per-cell form through `DualArc.cellTerm`). Perspective terms,
forward rates, `K` in the positive-mass region, `r` admissible in `K` with a costate system
for the perspective gradients. At almost every time, with evidence `zᵢ = r'/mᵢ(r)`
(`anchorTests`): the residual `P - 2∑ Sᵢzᵢ` is nonpositive; the affine per-term expression
`P'·x + ∑ mᵢ(x) zᵢᵀSᵢzᵢ` is maximal over `K` at `r`; and its value there is the read-off envelope
`P'·r + P·r' - L(r, r')`. For positive semidefinite forms the expression bounds the score
`P'·x + P·w - L(x, w)` for forward `w` by `DualArc.test_bound_forward`. -/
theorem terms_readoff {terms : ι → Term} {K : Set Coord} (hK : K ⊆ wet terms) {r P : ℝ → Coord}
    {a b : ℝ} {A B : Coord}
    (hr : Admissible (integrand terms) K forward a b A B r)
    (hP : CostateSystem K forward r (fun t => termState terms (r t) (rate r t))
      (fun t => termVelocity terms (r t) (rate r t)) P a b) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      (testResidual terms (P t) (anchorTests terms (r t) (rate r t))).1 ≤ 0 ∧
      (testResidual terms (P t) (anchorTests terms (r t) (rate r t))).2 ≤ 0 ∧
      (∀ x ∈ K, dot (rate P t) x + testValue terms (anchorTests terms (r t) (rate r t)) x ≤
        dot (rate P t) (r t) + testValue terms (anchorTests terms (r t) (rate r t)) (r t)) ∧
      dot (rate P t) (r t) + testValue terms (anchorTests terms (r t) (rate r t)) (r t) =
        readEnvelope (integrand terms) r P t := by
  filter_upwards [hP.state, hP.cone, hr.rates, ae_restrict_mem measurableSet_Ioc]
    with t hsa hco hra ht
  have wetr : ∀ i, (terms i).mass (r t) ≠ 0 :=
    fun i => (hK (hr.states t (Ioc_subset_Icc_self ht)) i).ne'
  have res : testResidual terms (P t) (anchorTests terms (r t) (rate r t)) =
      P t - termVelocity terms (r t) (rate r t) := by
    rw [DualArc.anchor_residual, DualArc.Form.residual, termVelocity]
  have val (x : Coord) : testValue terms (anchorTests terms (r t) (rate r t)) x =
      integrand terms (r t) (rate r t) - dot (termState terms (r t) (rate r t)) (x - r t) := by
    rw [DualArc.anchor_value wetr, DualArc.metric_eval, termState]
    simp only [dot, Prod.fst_neg, Prod.snd_neg]
    ring
  have c₁ := hco (rate r t + (1, 0))
    ⟨by simp only [Prod.fst_add]; linarith [hra.1], by simp only [Prod.snd_add]; linarith [hra.2]⟩
  have c₂ := hco (rate r t + (0, 1))
    ⟨by simp only [Prod.fst_add]; linarith [hra.1], by simp only [Prod.snd_add]; linarith [hra.2]⟩
  have c₀ := hco 0 ⟨le_rfl, le_rfl⟩
  have c₃ := hco ((2 : ℝ) • rate r t) ⟨by simpa using hra.1, by simpa using hra.2⟩
  have d := termVelocity_dot terms (r t) (rate r t)
  refine ⟨?_, ?_, fun x hx => ?_, ?_⟩
  · rw [res]
    simpa [dot] using c₁
  · rw [res]
    simpa [dot] using c₂
  · rw [val, val]
    have := hsa x hx
    simp only [dot, Prod.fst_sub, Prod.snd_sub, sub_self, Prod.fst_zero, Prod.snd_zero] at this ⊢
    linarith
  · rw [val, readEnvelope]
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, sub_self] at c₀ c₃ d ⊢
    nlinarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard
