import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Support

/-! # The strict guard (G9)

Two-slab paths on `[a, b]` with contact time `τ ∈ [a, b]` and guard `n·x = θ`: admissible in `K`
from `A` to `B`, at the guard at `τ`, and before `τ` either weakly (`n·r ≤ θ` on `[a, τ]`) or
strictly (`n·r < θ` on `[a, τ)`) below it. Every strict path is weak, so every lower bound of the
weak class bounds every strict path.

Mixing: for a weak path `r` and a strict path `ρ`, `(1 - ε) r + ε ρ` is strict for `0 < ε ≤ 1`
and costs at most `(1 - ε) A(r) + ε A(ρ)`. Hence, when a weak minimizer and a strict path exist,
the strict infimum equals the weak minimum. Whether the strict infimum is attained is not
addressed here.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard

open PotentialLower (Coord dot rate AC)

noncomputable section

/-- Weakly guarded two-slab paths, contact time `τ ∈ [a, b]`. -/
def WeakPath (L : Coord → Coord → ℝ) (K C : Set Coord) (n : Coord) (θ a τ b : ℝ) (A B : Coord)
    (r : ℝ → Coord) : Prop :=
  τ ∈ Icc a b ∧ Admissible L K C a b A B r ∧ (∀ t ∈ Icc a τ, dot n (r t) ≤ θ) ∧ dot n (r τ) = θ

/-- Strictly guarded two-slab paths, contact time `τ ∈ [a, b]`. -/
def StrictPath (L : Coord → Coord → ℝ) (K C : Set Coord) (n : Coord) (θ a τ b : ℝ) (A B : Coord)
    (r : ℝ → Coord) : Prop :=
  τ ∈ Icc a b ∧ Admissible L K C a b A B r ∧ (∀ t ∈ Ico a τ, dot n (r t) < θ) ∧ dot n (r τ) = θ

theorem StrictPath.weak {L : Coord → Coord → ℝ} {K C : Set Coord} {n : Coord} {θ a τ b : ℝ}
    {A B : Coord} {r : ℝ → Coord} (h : StrictPath L K C n θ a τ b A B r) :
    WeakPath L K C n θ a τ b A B r := by
  obtain ⟨hτ, adm, lt, eq⟩ := h
  refine ⟨hτ, adm, fun t ht => ?_, eq⟩
  rcases ht.2.lt_or_eq with h | rfl
  · exact (lt t ⟨ht.1, h⟩).le
  · exact eq.le

/-- A lower bound of the weak class bounds the strict class. -/
theorem strict_lower {L : Coord → Coord → ℝ} {K C : Set Coord} {n : Coord} {θ a τ b ℓ : ℝ}
    {A B : Coord} (h : ∀ r, WeakPath L K C n θ a τ b A B r → ℓ ≤ cost L r a b) {r : ℝ → Coord}
    (hr : StrictPath L K C n θ a τ b A B r) : ℓ ≤ cost L r a b :=
  h r hr.weak

private theorem dot_combo' (n x y : Coord) (θ₁ θ₂ : ℝ) :
    dot n (θ₁ • x + θ₂ • y) = θ₁ * dot n x + θ₂ * dot n y := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- G9, mixing lemma: a small convex combination of a weak path with a strict path is strict,
and its action is at most the combination of the actions. -/
theorem mixing {L : Coord → Coord → ℝ} {K C : Set Coord} {n : Coord} {θ a τ b ε : ℝ}
    {A B : Coord} (hab : a ≤ b) (hK : Convex ℝ K) (hC : Convex ℝ C)
    (hL : ConvexOn ℝ (K ×ˢ C) (fun p => L p.1 p.2)) (hpos : ∀ x ∈ K, ∀ v ∈ C, 0 ≤ L x v)
    (hm : Measurable (fun p : Coord × Coord => L p.1 p.2)) (hε : ε ∈ Ioc (0 : ℝ) 1)
    {r ρ : ℝ → Coord} (hr : WeakPath L K C n θ a τ b A B r)
    (hρ : StrictPath L K C n θ a τ b A B ρ) :
    StrictPath L K C n θ a τ b A B (fun t => (1 - ε) • r t + ε • ρ t) ∧
      cost L (fun t => (1 - ε) • r t + ε • ρ t) a b ≤
        (1 - ε) * cost L r a b + ε * cost L ρ a b := by
  obtain ⟨hτ, admr, weak, eqr⟩ := hr
  obtain ⟨-, admρ, strict, eqρ⟩ := hρ
  obtain ⟨adm, le⟩ := admr.combo hab hK hC hL hpos hm (sub_nonneg.mpr hε.2) hε.1.le
    (by ring) admρ
  have ends (X : Coord) : (1 - ε) • X + ε • X = X := by
    rw [← add_smul, sub_add_cancel, one_smul]
  rw [ends, ends] at adm
  refine ⟨⟨hτ, adm, fun t ht => ?_, ?_⟩, le⟩
  · rw [dot_combo']
    have h₁ := weak t ⟨ht.1, ht.2.le⟩
    have h₂ := strict t ht
    nlinarith [hε.1, hε.2]
  · rw [dot_combo', eqr, eqρ]
    ring

/-- G9, equality of values: if `r` minimizes the action over weak paths and a strict path
exists, the infimum of the action over strict paths is the weak minimum. -/
theorem strict_value_eq {L : Coord → Coord → ℝ} {K C : Set Coord} {n : Coord} {θ a τ b : ℝ}
    {A B : Coord} (hab : a ≤ b) (hK : Convex ℝ K) (hC : Convex ℝ C)
    (hL : ConvexOn ℝ (K ×ˢ C) (fun p => L p.1 p.2)) (hpos : ∀ x ∈ K, ∀ v ∈ C, 0 ≤ L x v)
    (hm : Measurable (fun p : Coord × Coord => L p.1 p.2)) {r ρ : ℝ → Coord}
    (hr : WeakPath L K C n θ a τ b A B r)
    (hmin : ∀ r', WeakPath L K C n θ a τ b A B r' → cost L r a b ≤ cost L r' a b)
    (hρ : StrictPath L K C n θ a τ b A B ρ) :
    sInf ((fun r' => cost L r' a b) '' {r' | StrictPath L K C n θ a τ b A B r'}) =
      cost L r a b := by
  set S := (fun r' => cost L r' a b) '' {r' | StrictPath L K C n θ a τ b A B r'}
  have bdd : BddBelow S := ⟨cost L r a b, by
    rintro _ ⟨r', hr', rfl⟩
    exact hmin r' hr'.weak⟩
  refine le_antisymm ?_ (le_csInf ⟨_, ρ, hρ, rfl⟩ (by
    rintro _ ⟨r', hr', rfl⟩
    exact hmin r' hr'.weak))
  have lim : Tendsto (fun ε : ℝ => (1 - ε) * cost L r a b + ε * cost L ρ a b) (𝓝[>] 0)
      (𝓝 (cost L r a b)) := by
    have c : Continuous (fun ε : ℝ => (1 - ε) * cost L r a b + ε * cost L ρ a b) := by
      fun_prop
    have := c.tendsto 0
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  obtain ⟨hs, le⟩ := mixing hab hK hC hL hpos hm ⟨hε.1, hε.2.le⟩ hr hρ
  exact (csInf_le bdd ⟨_, hs, rfl⟩).trans le

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard
