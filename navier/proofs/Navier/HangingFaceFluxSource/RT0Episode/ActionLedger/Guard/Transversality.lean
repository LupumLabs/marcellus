import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Support
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Scalar

/-! # Slopes from costates and transversality at the contact (G4, G5; report 7.4, 7.5)

The guard segment is `z(s) = z₀ + s d`, `0 ≤ s ≤ 1`. The first slab `[a, τ]` runs from `A` to
`z(s)` in `K₁`, the second `[τ, b]` from `z(s)` to `B` in `K₂`. With `φ₁(s) = W(A, z(s))` and
`φ₂(s) = W(z(s), B)`, and every `z(u)` reachable, a costate system `P₁` of a certified first-slab
path ending at `z(s)` gives the supporting slope `P₁(τ)·d` of `φ₁` at `s`, and `P₂` on the second
slab gives `-P₂(τ)·d` of `φ₂`. Costate systems of one path form a convex set. Compactness of
bounded terminal traces along converging contact parameters (L17, L18) is a hypothesis. Then
supporting slopes converge to the one-sided derivatives (G3), these are realized by traces, and at
a minimizer `s₀` of `φ₁ + φ₂` two traces satisfy `J = P₂(τ) - P₁(τ) ∈ N_Z(z(s₀))`, i.e.
`J·(z(u) - z(s₀)) ≤ 0` for `u ∈ [0, 1]`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard

open PotentialLower (Coord dot rate AC)

noncomputable section

/-! ## Convex combinations of costate systems -/

private theorem dot_combo (p q x : Coord) (θ₁ θ₂ : ℝ) :
    dot (θ₁ • p + θ₂ • q) x = θ₁ * dot p x + θ₂ * dot q x := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- G4: costate systems of one path form a convex set. -/
theorem CostateSystem.combo {K C : Set Coord} {r f M P Q : ℝ → Coord} {a b θ₁ θ₂ : ℝ}
    (hab : a ≤ b) (hP : CostateSystem K C r f M P a b) (hQ : CostateSystem K C r f M Q a b)
    (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) (h : θ₁ + θ₂ = 1) :
    CostateSystem K C r f M (fun t => θ₁ • P t + θ₂ • Q t) a b := by
  have hu (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact Ioc_subset_Icc_self ht
  have hrate : ∀ᵐ t ∂volume.restrict (Ioc a b),
      rate (fun t => θ₁ • P t + θ₂ • Q t) t = θ₁ • rate P t + θ₂ • rate Q t := by
    filter_upwards [ae_restrict_of_ae hP.ac.first.ae_differentiableAt,
      ae_restrict_of_ae hP.ac.second.ae_differentiableAt,
      ae_restrict_of_ae hQ.ac.first.ae_differentiableAt,
      ae_restrict_of_ae hQ.ac.second.ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioc] with t d₁ d₂ d₃ d₄ ht
    exact rate_combo (d₁ (hu t ht)) (d₂ (hu t ht)) (d₃ (hu t ht)) (d₄ (hu t ht))
  have split (p q m x : Coord) : dot (θ₁ • p + θ₂ • q - m) x =
      θ₁ * dot (p - m) x + θ₂ * dot (q - m) x := by
    have e : θ₁ • p + θ₂ • q - m = θ₁ • (p - m) + θ₂ • (q - m) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, h, one_smul]
    rw [e, dot_combo]
  refine ⟨⟨(hP.ac.first.const_mul θ₁).add (hQ.ac.first.const_mul θ₂),
    (hP.ac.second.const_mul θ₁).add (hQ.ac.second.const_mul θ₂)⟩, ?_, ?_⟩
  · filter_upwards [hrate, hP.state, hQ.state] with t e sP sQ y hy
    rw [e, split]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₁ (sP y hy))
      (mul_nonpos_of_nonneg_of_nonpos h₂ (sQ y hy))
  · filter_upwards [hP.cone, hQ.cone] with t cP cQ w hw
    rw [split]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₁ (cP w hw))
      (mul_nonpos_of_nonneg_of_nonpos h₂ (cQ w hw))

/-- Terminal values at `τ`, with `|p₁| + |p₂| ≤ bound`, of costate systems of `ρ` on the first
slab `[a, τ]`. -/
def endTraces (K C : Set Coord) (ρ f M : ℝ → Coord) (a τ bound : ℝ) : Set Coord :=
  {p | ∃ P, CostateSystem K C ρ f M P a τ ∧ P τ = p ∧ |p.1| + |p.2| ≤ bound}

/-- Initial values at `τ`, with `|p₁| + |p₂| ≤ bound`, of costate systems of `ρ` on the second
slab `[τ, b]`. -/
def startTraces (K C : Set Coord) (ρ f M : ℝ → Coord) (τ b bound : ℝ) : Set Coord :=
  {p | ∃ P, CostateSystem K C ρ f M P τ b ∧ P τ = p ∧ |p.1| + |p.2| ≤ bound}

private theorem ball_combo {p q : Coord} {bound θ₁ θ₂ : ℝ} (hp : |p.1| + |p.2| ≤ bound)
    (hq : |q.1| + |q.2| ≤ bound) (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) (h : θ₁ + θ₂ = 1) :
    |(θ₁ • p + θ₂ • q).1| + |(θ₁ • p + θ₂ • q).2| ≤ bound := by
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have a₁ := abs_add_le (θ₁ * p.1) (θ₂ * q.1)
  have a₂ := abs_add_le (θ₁ * p.2) (θ₂ * q.2)
  rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂] at a₁ a₂
  have m₁ := mul_le_mul_of_nonneg_left hp h₁
  have m₂ := mul_le_mul_of_nonneg_left hq h₂
  have e : θ₁ * bound + θ₂ * bound = bound := by rw [← add_mul, h, one_mul]
  linarith

theorem endTraces_convex {K C : Set Coord} {ρ f M : ℝ → Coord} {a τ bound : ℝ} (ha : a ≤ τ) :
    Convex ℝ (endTraces K C ρ f M a τ bound) := by
  rintro _ ⟨P, hP, rfl, hb⟩ _ ⟨Q, hQ, rfl, hb'⟩ θ₁ θ₂ h₁ h₂ h
  exact ⟨_, hP.combo ha hQ h₁ h₂ h, rfl, ball_combo hb hb' h₁ h₂ h⟩

theorem startTraces_convex {K C : Set Coord} {ρ f M : ℝ → Coord} {τ b bound : ℝ} (hb : τ ≤ b) :
    Convex ℝ (startTraces K C ρ f M τ b bound) := by
  rintro _ ⟨P, hP, rfl, hb₁⟩ _ ⟨Q, hQ, rfl, hb₂⟩ θ₁ θ₂ h₁ h₂ h
  exact ⟨_, hP.combo hb hQ h₁ h₂ h, rfl, ball_combo hb₁ hb₂ h₁ h₂ h⟩

/-! ## Supporting slopes of the guard values -/

private theorem guard_step (z₀ d : Coord) (s u : ℝ) :
    (z₀ + u • d) - (z₀ + s • d) = (u - s) • d := by
  rw [add_sub_add_left_eq_sub, ← sub_smul]

private theorem dot_smul_right (p d : Coord) (c : ℝ) : dot p (c • d) = c * dot p d := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- G4, first slab: `P₁(τ)·d` supports `s ↦ W(A, z(s))` at `s` when every `z(u)` is reachable. -/
theorem slope_first {L : Coord → Coord → ℝ} {K C : Set Coord} {ρ f M P : ℝ → Coord}
    {a τ s : ℝ} {A z₀ d : Coord} (ha : a ≤ τ) (hρ : Admissible L K C a τ A (z₀ + s • d) ρ)
    (hs : Supports L K C ρ f M a τ) (hP : CostateSystem K C ρ f M P a τ)
    (reach : ∀ u ∈ Icc (0 : ℝ) 1, ∃ r, Admissible L K C a τ A (z₀ + u • d) r) :
    Subgradient (fun u => value L K C a τ A (z₀ + u • d)) s (dot (P τ) d) := by
  intro u hu
  have h := value_support ha hρ hs hP (reach u hu)
  rw [sub_self, guard_step, dot_smul_right] at h
  simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero] at h
  simp only [dot] at h ⊢
  linarith

/-- G4, second slab: `-P₂(τ)·d` supports `s ↦ W(z(s), B)` at `s` when every `z(u)` is a
start of an admissible path. -/
theorem slope_second {L : Coord → Coord → ℝ} {K C : Set Coord} {ρ f M P : ℝ → Coord}
    {τ b s : ℝ} {B z₀ d : Coord} (hb : τ ≤ b) (hρ : Admissible L K C τ b (z₀ + s • d) B ρ)
    (hs : Supports L K C ρ f M τ b) (hP : CostateSystem K C ρ f M P τ b)
    (reach : ∀ u ∈ Icc (0 : ℝ) 1, ∃ r, Admissible L K C τ b (z₀ + u • d) B r) :
    Subgradient (fun u => value L K C τ b (z₀ + u • d) B) s (-dot (P τ) d) := by
  intro u hu
  have h := value_support hb hρ hs hP (reach u hu)
  rw [sub_self, guard_step, dot_smul_right] at h
  simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at h
  simp only [dot] at h ⊢
  linarith

/-! ## Realizing one-sided derivatives -/

/-- Compactness of traces (imported from L17, L18): along contact parameters converging in
`[0, 1]`, every sequence of traces has a subsequence converging to a trace at the limit. -/
def TraceCompact (T : ℝ → Set Coord) : Prop :=
  ∀ (s : ℕ → ℝ) (s₀ : ℝ) (p : ℕ → Coord), s₀ ∈ Icc (0 : ℝ) 1 → (∀ k, s k ∈ Icc (0 : ℝ) 1) →
    Tendsto s atTop (𝓝 s₀) → (∀ k, p k ∈ T (s k)) →
      ∃ q ∈ T s₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 q)

private theorem realize {φ : ℝ → ℝ} {T : ℝ → Set Coord} {c : ℝ} {d : Coord}
    (support : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ T s, Subgradient φ s (c * dot p d))
    (ne : ∀ s ∈ Icc (0 : ℝ) 1, (T s).Nonempty) (compact : TraceCompact T) {s₀ : ℝ}
    (h₀ : s₀ ∈ Icc (0 : ℝ) 1) {s : ℕ → ℝ} (hs : ∀ k, s k ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto s atTop (𝓝 s₀)) {D : ℝ}
    (conv : ∀ ξ : ℕ → ℝ, (∀ k, Subgradient φ (s k) (ξ k)) → Tendsto ξ atTop (𝓝 D)) :
    ∃ q ∈ T s₀, c * dot q d = D := by
  choose p hp using fun k => ne (s k) (hs k)
  obtain ⟨q, hq, ψ, mono, lim⟩ := compact s s₀ p h₀ hs hlim hp
  have toD := (conv (fun k => c * dot (p k) d) fun k => support _ (hs k) _ (hp k)).comp
    mono.tendsto_atTop
  have cont : Continuous fun x : Coord => c * dot x d := by
    unfold dot
    fun_prop
  have toQ := (cont.tendsto q).comp lim
  exact ⟨q, hq, tendsto_nhds_unique toQ toD⟩

private theorem right_sequence {s₀ : ℝ} (h : s₀ ∈ Ico (0 : ℝ) 1) :
    ∃ s : ℕ → ℝ, (∀ k, s k ∈ Ioc s₀ 1) ∧ Tendsto s atTop (𝓝 s₀) := by
  refine ⟨fun k => s₀ + (1 - s₀) * (1 / ((k : ℝ) + 1)), fun k => ⟨?_, ?_⟩, ?_⟩
  · have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    nlinarith [h.2]
  · have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    nlinarith [h.2]
  · simpa using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 - s₀))

private theorem left_sequence {s₀ : ℝ} (h : s₀ ∈ Ioc (0 : ℝ) 1) :
    ∃ s : ℕ → ℝ, (∀ k, s k ∈ Ico 0 s₀) ∧ Tendsto s atTop (𝓝 s₀) := by
  refine ⟨fun k => s₀ - s₀ * (1 / ((k : ℝ) + 1)), fun k => ⟨?_, ?_⟩, ?_⟩
  · have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    nlinarith [h.1]
  · have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    nlinarith [h.1]
  · simpa using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul s₀)

/-- The right derivative at `s₀ < 1` is the slope of a trace at `s₀`. -/
theorem realize_right {φ : ℝ → ℝ} {K : ℝ≥0} {T : ℝ → Set Coord} {c : ℝ} {d : Coord}
    (hφ : ConvexOn ℝ (Icc 0 1) φ) (hL : LipschitzOnWith K φ (Icc 0 1))
    (support : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ T s, Subgradient φ s (c * dot p d))
    (ne : ∀ s ∈ Icc (0 : ℝ) 1, (T s).Nonempty) (compact : TraceCompact T) {s₀ : ℝ}
    (h₀ : s₀ ∈ Ico (0 : ℝ) 1) : ∃ q ∈ T s₀, c * dot q d = derivWithin φ (Ioi s₀) s₀ := by
  obtain ⟨s, hs, hlim⟩ := right_sequence h₀
  exact realize support ne compact ⟨h₀.1, h₀.2.le⟩
    (fun k => ⟨h₀.1.trans (hs k).1.le, (hs k).2⟩) hlim
    fun ξ hξ => tendsto_right_derivative hφ hL h₀.1 hs hlim hξ

/-- The left derivative at `s₀ > 0` is the slope of a trace at `s₀`. -/
theorem realize_left {φ : ℝ → ℝ} {K : ℝ≥0} {T : ℝ → Set Coord} {c : ℝ} {d : Coord}
    (hφ : ConvexOn ℝ (Icc 0 1) φ) (hL : LipschitzOnWith K φ (Icc 0 1))
    (support : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ T s, Subgradient φ s (c * dot p d))
    (ne : ∀ s ∈ Icc (0 : ℝ) 1, (T s).Nonempty) (compact : TraceCompact T) {s₀ : ℝ}
    (h₀ : s₀ ∈ Ioc (0 : ℝ) 1) : ∃ q ∈ T s₀, c * dot q d = derivWithin φ (Iio s₀) s₀ := by
  obtain ⟨s, hs, hlim⟩ := left_sequence h₀
  exact realize support ne compact ⟨h₀.1.le, h₀.2⟩
    (fun k => ⟨(hs k).1, (hs k).2.le.trans h₀.2⟩) hlim
    fun ξ hξ => tendsto_left_derivative hφ hL h₀.2 hs hlim hξ

private theorem exists_between_dot {T : Set Coord} {c ξ : ℝ} {d q q' : Coord}
    (hT : Convex ℝ T) (hq : q ∈ T) (hq' : q' ∈ T) (lo : c * dot q d ≤ ξ)
    (hi : ξ ≤ c * dot q' d) : ∃ p ∈ T, c * dot p d = ξ := by
  rcases (lo.trans hi).eq_or_lt with e | lt
  · exact ⟨q', hq', by linarith⟩
  · set θ := (ξ - c * dot q d) / (c * dot q' d - c * dot q d)
    have hθ₀ : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ₁ : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ⟨(1 - θ) • q + θ • q', hT hq hq' (by linarith) hθ₀ (by ring), ?_⟩
    rw [dot_combo]
    have : θ * (c * dot q' d - c * dot q d) = ξ - c * dot q d :=
      div_mul_cancel₀ _ (by linarith)
    linear_combination this

/-- G5, abstract form. Convex Lipschitz `φ₁`, `φ₂` on `[0, 1]`; trace sets `T₁ s`, `T₂ s`,
nonempty on `[0, 1]`, with `p·d` a supporting slope of `φ₁` for `p ∈ T₁ s` and `-p·d` one of `φ₂`
for `p ∈ T₂ s`; both trace maps compact (`TraceCompact`) and convex at `s₀`. If `s₀` minimizes
`φ₁ + φ₂` on `[0, 1]`, there are `p₁ ∈ T₁ s₀`, `p₂ ∈ T₂ s₀` with
`(p₂ - p₁)·((u - s₀) d) ≤ 0` for every `u ∈ [0, 1]`. -/
theorem transversal {φ₁ φ₂ : ℝ → ℝ} {K₁ K₂ : ℝ≥0} {T₁ T₂ : ℝ → Set Coord} {d : Coord}
    {s₀ : ℝ} (c₁ : ConvexOn ℝ (Icc 0 1) φ₁) (c₂ : ConvexOn ℝ (Icc 0 1) φ₂)
    (l₁ : LipschitzOnWith K₁ φ₁ (Icc 0 1)) (l₂ : LipschitzOnWith K₂ φ₂ (Icc 0 1))
    (support₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ T₁ s, Subgradient φ₁ s (dot p d))
    (support₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ T₂ s, Subgradient φ₂ s (-dot p d))
    (ne₁ : ∀ s ∈ Icc (0 : ℝ) 1, (T₁ s).Nonempty) (ne₂ : ∀ s ∈ Icc (0 : ℝ) 1, (T₂ s).Nonempty)
    (cv₁ : Convex ℝ (T₁ s₀)) (cv₂ : Convex ℝ (T₂ s₀))
    (k₁ : TraceCompact T₁) (k₂ : TraceCompact T₂) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (fun s => φ₁ s + φ₂ s) (Icc 0 1) s₀) :
    ∃ p₁ ∈ T₁ s₀, ∃ p₂ ∈ T₂ s₀, ∀ u ∈ Icc (0 : ℝ) 1, dot (p₂ - p₁) ((u - s₀) • d) ≤ 0 := by
  have sup₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ T₁ s, Subgradient φ₁ s (1 * dot p d) := by
    simpa using support₁
  have sup₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ T₂ s, Subgradient φ₂ s (-1 * dot p d) := by
    simpa using support₂
  have jump (p₁ p₂ : Coord) (u : ℝ) : dot (p₂ - p₁) ((u - s₀) • d) =
      -((u - s₀) * (1 * dot p₁ d + -1 * dot p₂ d)) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rcases hs₀.1.eq_or_lt with h0 | h0
  · -- contact at the start of the segment
    subst h0
    obtain ⟨p₁, m₁, e₁⟩ := realize_right c₁ l₁ sup₁ ne₁ k₁ ⟨le_rfl, zero_lt_one⟩
    obtain ⟨p₂, m₂, e₂⟩ := realize_right c₂ l₂ sup₂ ne₂ k₂ ⟨le_rfl, zero_lt_one⟩
    have hr := IsMinOn.right_nonneg c₁ c₂ l₁ l₂ ⟨le_rfl, zero_lt_one⟩ hmin
    refine ⟨p₁, m₁, p₂, m₂, fun u hu => ?_⟩
    rw [jump, e₁, e₂]
    nlinarith [hu.1]
  rcases hs₀.2.eq_or_lt with h1 | h1
  · -- contact at the end of the segment
    subst h1
    obtain ⟨p₁, m₁, e₁⟩ := realize_left c₁ l₁ sup₁ ne₁ k₁ ⟨zero_lt_one, le_rfl⟩
    obtain ⟨p₂, m₂, e₂⟩ := realize_left c₂ l₂ sup₂ ne₂ k₂ ⟨zero_lt_one, le_rfl⟩
    have hl := IsMinOn.left_nonpos c₁ c₂ l₁ l₂ ⟨zero_lt_one, le_rfl⟩ hmin
    refine ⟨p₁, m₁, p₂, m₂, fun u hu => ?_⟩
    rw [jump, e₁, e₂]
    nlinarith [hu.2]
  · -- relative interior contact
    obtain ⟨q₁, n₁, f₁⟩ := realize_right c₁ l₁ sup₁ ne₁ k₁ ⟨h0.le, h1⟩
    obtain ⟨q₂, n₂, f₂⟩ := realize_right c₂ l₂ sup₂ ne₂ k₂ ⟨h0.le, h1⟩
    obtain ⟨q₁', n₁', f₁'⟩ := realize_left c₁ l₁ sup₁ ne₁ k₁ ⟨h0, h1.le⟩
    obtain ⟨q₂', n₂', f₂'⟩ := realize_left c₂ l₂ sup₂ ne₂ k₂ ⟨h0, h1.le⟩
    obtain ⟨hl, hr, -⟩ := IsMinOn.interior_slopes c₁ c₂ l₁ l₂ ⟨h0, h1⟩ hmin
    have i : s₀ ∈ interior (Icc (0 : ℝ) 1) := by
      rw [interior_Icc]
      exact ⟨h0, h1⟩
    obtain ⟨ξ₁, m₁, ξ₂, m₂, sum⟩ := exists_cancel
      (c₁.leftDeriv_le_rightDeriv_of_mem_interior i)
      (c₂.leftDeriv_le_rightDeriv_of_mem_interior i) hl hr
    obtain ⟨p₁, h₁, e₁⟩ := exists_between_dot cv₁ n₁' n₁ (f₁'.trans_le m₁.1) (m₁.2.trans_eq f₁.symm)
    obtain ⟨p₂, h₂, e₂⟩ := exists_between_dot cv₂ n₂' n₂ (f₂'.trans_le m₂.1) (m₂.2.trans_eq f₂.symm)
    refine ⟨p₁, h₁, p₂, h₂, fun u _ => ?_⟩
    rw [jump, e₁, e₂, sum, mul_zero, neg_zero]

/-! ## The guard problem -/

/-- Supporting slopes bounded by `B` make a function `B`-Lipschitz on `[0, 1]`. -/
theorem lipschitz_of_subgradients {φ : ℝ → ℝ} {B : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ξ, Subgradient φ s ξ ∧ |ξ| ≤ B) :
    LipschitzOnWith (Real.toNNReal B) φ (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu s hs => ?_
  obtain ⟨ξ, hξ, bξ⟩ := h s hs
  obtain ⟨η, hη, bη⟩ := h u hu
  have a := hξ u hu
  have b := hη s hs
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal']
  have m₁ : |ξ * (u - s)| ≤ B * |u - s| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right bξ (abs_nonneg _)
  have m₂ : |η * (s - u)| ≤ B * |u - s| := by
    rw [abs_mul, abs_sub_comm s u]
    exact mul_le_mul_of_nonneg_right bη (abs_nonneg _)
  have k : B * |u - s| ≤ max B 0 * |u - s| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (ξ * (u - s)), neg_abs_le (η * (s - u)),
    le_abs_self (ξ * (u - s)), le_abs_self (η * (s - u))]

/-- A function convex on a set of endpoint pairs is convex along an affine segment of pairs that
stays in the set. -/
theorem convexOn_segment {F : Coord × Coord → ℝ} {D : Set (Coord × Coord)} (hF : ConvexOn ℝ D F)
    {g₀ g₁ : Coord × Coord} (hD : ∀ s ∈ Icc (0 : ℝ) 1, g₀ + s • g₁ ∈ D) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun s : ℝ => F (g₀ + s • g₁)) := by
  refine ⟨convex_Icc 0 1, fun s hs u hu θ₁ θ₂ h₁ h₂ h => ?_⟩
  have e : g₀ + (θ₁ • s + θ₂ • u) • g₁ = θ₁ • (g₀ + s • g₁) + θ₂ • (g₀ + u • g₁) := by
    simp only [smul_eq_mul]
    linear_combination (norm := module) h.symm • g₀
  show F (g₀ + (θ₁ • s + θ₂ • u) • g₁) ≤ θ₁ • F (g₀ + s • g₁) + θ₂ • F (g₀ + u • g₁)
  rw [e]
  exact hF.2 (hD s hs) (hD u hu) h₁ h₂ h

/-- G5 (report 7.5, eq. 7.3). Two slabs `[a, τ]` in `K₁` and `[τ, b]` in `K₂` joined on the guard
segment `z(s) = z₀ + s d`, `s ∈ [0, 1]`. Premises: `L` measurable on `ℝ² × ℝ²`, convex and
nonnegative on `Kᵢ × C`, with `K₁`, `K₂`, `C` convex; for each `s ∈ [0, 1]` admissible paths
`ρ₁ s` from `A` to `z(s)` and `ρ₂ s` from `z(s)` to `B` with supporting planes `(fᵢ s, Mᵢ s)`;
costate systems of them with `|P(τ)₁| + |P(τ)₂| ≤ bound` (a hypothesis); compactness of these
bounded traces (L17, L18). If `s₀` minimizes `W(A, z(s)) + W(z(s), B)` on `[0, 1]`, the paths at
`s₀` have costate systems `P₁`, `P₂` with `(P₂(τ) - P₁(τ))·(z(u) - z(s₀)) ≤ 0` for every
`u ∈ [0, 1]`. -/
theorem guard_transversality {L : Coord → Coord → ℝ} {K₁ K₂ C : Set Coord} {a τ b bound s₀ : ℝ}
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
      ∀ u ∈ Icc (0 : ℝ) 1, dot (P₂ τ - P₁ τ) ((z₀ + u • d) - (z₀ + s₀ • d)) ≤ 0 := by
  have reach₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∃ r, Admissible L K₁ C a τ A (z₀ + u • d) r :=
    fun u hu => ⟨_, (path₁ u hu).1⟩
  have reach₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∃ r, Admissible L K₂ C τ b (z₀ + u • d) B r :=
    fun u hu => ⟨_, (path₂ u hu).1⟩
  have sup₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ endTraces K₁ C (ρ₁ s) (f₁ s) (M₁ s) a τ bound,
      Subgradient (fun u => value L K₁ C a τ A (z₀ + u • d)) s (dot p d) := by
    rintro s hs _ ⟨P, hP, rfl, -⟩
    exact slope_first ha (path₁ s hs).1 (path₁ s hs).2 hP reach₁
  have sup₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ startTraces K₂ C (ρ₂ s) (f₂ s) (M₂ s) τ b bound,
      Subgradient (fun u => value L K₂ C τ b (z₀ + u • d) B) s (-dot p d) := by
    rintro s hs _ ⟨P, hP, rfl, -⟩
    exact slope_second hb (path₂ s hs).1 (path₂ s hs).2 hP reach₂
  have bnd (p : Coord) (hp : |p.1| + |p.2| ≤ bound) : |dot p d| ≤ bound * ‖d‖ :=
    (abs_dot_le p d).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have lip₁ := lipschitz_of_subgradients (φ := fun u => value L K₁ C a τ A (z₀ + u • d))
    (B := bound * ‖d‖) fun s hs => by
      obtain ⟨P, hP, hb'⟩ := costate₁ s hs
      exact ⟨_, sup₁ s hs _ ⟨P, hP, rfl, hb'⟩, bnd _ hb'⟩
  have lip₂ := lipschitz_of_subgradients (φ := fun u => value L K₂ C τ b (z₀ + u • d) B)
    (B := bound * ‖d‖) fun s hs => by
      obtain ⟨P, hP, hb'⟩ := costate₂ s hs
      exact ⟨_, sup₂ s hs _ ⟨P, hP, rfl, hb'⟩, by rw [abs_neg]; exact bnd _ hb'⟩
  have cvx₁ := convexOn_segment (value_convexOn ha hK₁ hC hL₁ hpos₁ hm)
    (g₀ := (A, z₀)) (g₁ := (0, d)) fun s hs => by
      obtain ⟨r, hr⟩ := reach₁ s hs
      exact ⟨r, by simpa using hr⟩
  have cvx₂ := convexOn_segment (value_convexOn hb hK₂ hC hL₂ hpos₂ hm)
    (g₀ := (z₀, B)) (g₁ := (d, 0)) fun s hs => by
      obtain ⟨r, hr⟩ := reach₂ s hs
      exact ⟨r, by simpa using hr⟩
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at cvx₁ cvx₂
  obtain ⟨p₁, ⟨P₁, hP₁, rfl, -⟩, p₂, ⟨P₂, hP₂, rfl, -⟩, h⟩ := transversal cvx₁ cvx₂ lip₁ lip₂ sup₁
    sup₂ (fun s hs => (costate₁ s hs).elim fun P hP => ⟨_, P, hP.1, rfl, hP.2⟩)
    (fun s hs => (costate₂ s hs).elim fun P hP => ⟨_, P, hP.1, rfl, hP.2⟩)
    (endTraces_convex ha) (startTraces_convex hb) compact₁ compact₂ hs₀ hmin
  refine ⟨P₁, P₂, hP₁, hP₂, fun u hu => ?_⟩
  rw [guard_step]
  exact h u hu

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard
