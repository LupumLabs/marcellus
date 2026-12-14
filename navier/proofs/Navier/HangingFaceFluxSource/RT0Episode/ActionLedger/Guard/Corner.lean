import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Forced

/-! # Jump direction at the contact (G8)

At a relative-interior contact the normal-cone condition `J·((u - s₀) d) ≤ 0` for all
`u ∈ [0, 1]` forces `J·d = 0`, so `J` is a multiple of the guard normal (`interior_jump_parallel`).
At the end `s₀ = 0` only `J·d ≤ 0` is forced, at `s₀ = 1` only `J·d ≥ 0`. Every landed two-slab
certificate whose bound is at least the action of an admitted path `r` has
`(Q(τ) - P(τ))·(x - r(τ)) ≤ 0` on its contact set (`tight_jump`).

Instance at an end: unit square, `G = I`, `T = 1`, `τ = 1/4`, guard `x₁ - x₂ = 3/4`, the segment
from `(3/4, 0)` to `(1, 1/4)`. The two chords through its end `(3/4, 0)` with velocities `(3, 0)`
and `(1/3, 4/3)` cost `11/3`; the landed two-slab rule with covectors `(6, 0)` and `(2/3, 8/3)`
and seam price `20/9` gives the lower bound `11/3` for every absolutely continuous path from
`(0, 0)` to `(1, 1)` meeting the segment at `1/4` with integrable action. The jump
`(-16/3, 8/3)` is not parallel to the guard normal `(1, -1)`: its tangential component along
`d = (1/4, 1/4)` is `-2/3 < 0`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard

open PotentialLower (Coord dot rate AC Cell action Potential Verified twoSlab_lower)

noncomputable section

/-- G8, relative interior: a jump in the normal cone of the segment `z₀ + [0, 1] d` at a
relative-interior parameter is orthogonal to `d`, hence parallel to the normal `(-d₂, d₁)`. -/
theorem interior_jump_parallel {J d : Coord} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (normal : ∀ u ∈ Icc (0 : ℝ) 1, dot J ((u - s₀) • d) ≤ 0) :
    dot J d = 0 ∧ (d ≠ 0 → ∃ c : ℝ, J = c • ((-d.2, d.1) : Coord)) := by
  have h₀ := normal 0 ⟨le_rfl, zero_le_one⟩
  have h₁ := normal 1 ⟨zero_le_one, le_rfl⟩
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
  have e : dot J d = 0 := by
    simp only [dot]
    nlinarith [hs₀.1, hs₀.2]
  refine ⟨e, fun hd => ?_⟩
  have pos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    rcases d with ⟨d₁, d₂⟩
    have : d₁ ≠ 0 ∨ d₂ ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Prod.ext h.1 h.2)
    rcases this with h | h
    · have := sq_pos_of_ne_zero h
      positivity
    · have := sq_pos_of_ne_zero h
      positivity
  simp only [dot] at e
  refine ⟨(J.2 * d.1 - J.1 * d.2) / (d.1 ^ 2 + d.2 ^ 2), Prod.ext ?_ ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    field_simp
    linear_combination d.1 * e
  · simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination d.2 * e

/-- A landed two-slab certificate whose bound is at least the action of an admitted path `r` has
`(Q(τ) - P(τ))·(x - r(τ)) ≤ 0` for every `x` of the contact set: when `r(τ)` lies in the contact
set, the jump lies in its normal cone at `r(τ)`. -/
theorem tight_jump {ι : Type*} [Fintype ι] {cells : ι → Cell} {P Q : Potential}
    {z w : ℝ → ι → Coord} {pre post preRates postRates contact : Set Coord} {r : ℝ → Coord}
    {a τ b jump : ℝ} (V : Verified cells pre preRates P z a τ)
    (W : Verified cells post postRates Q w τ b) (ha : a ≤ τ) (hb : τ ≤ b) (hr : AC r a b)
    (hpre : ∀ᵐ t ∂volume.restrict (Ioc a τ), r t ∈ pre ∧ rate r t ∈ preRates)
    (hpost : ∀ᵐ t ∂volume.restrict (Ioc τ b), r t ∈ post ∧ rate r t ∈ postRates)
    (seam : ∀ x ∈ contact, jump ≤ P.eval τ x - Q.eval τ x)
    (finite : IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc a b))
    (tight : ∫ t in a..b, action cells (r t) (rate r t) ≤ Q.eval b (r b) - P.eval a (r a) + jump) :
    ∀ x ∈ contact, dot (Q.slope τ - P.slope τ) (x - r τ) ≤ 0 := by
  intro x hx
  have leftAC : AC r a τ := hr.mono (by
    rw [uIcc_of_le ha, uIcc_of_le (ha.trans hb)]
    exact Icc_subset_Icc le_rfl hb)
  have rightAC : AC r τ b := hr.mono (by
    rw [uIcc_of_le hb, uIcc_of_le (ha.trans hb)]
    exact Icc_subset_Icc ha le_rfl)
  have l := finite.mono_set (Ioc_subset_Ioc le_rfl hb)
  have u := finite.mono_set (Ioc_subset_Ioc ha le_rfl)
  have split := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 l)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 u)
  have h₁ := V.lower ha leftAC hpre l
  have h₂ := W.lower hb rightAC hpost u
  have h₃ := seam x hx
  simp only [Potential.eval, dot, Prod.fst_sub, Prod.snd_sub] at h₁ h₂ h₃ tight ⊢
  linarith

namespace Corner

/-- States of the first slab: the square with `x₁ - x₂ ≤ 3/4`. -/
def prefixStates : Set Coord := {x | x ∈ square ∧ x.1 - x.2 ≤ 3 / 4}

/-- The guard segment, from `(3/4, 0)` to `(1, 1/4)`. -/
def guard : Set Coord := {x | x ∈ square ∧ x.1 - x.2 = 3 / 4}

/-- The two chords through the end `(3/4, 0)` of the guard segment. -/
def route : ℝ → Coord := twoChord (1 / 4) (3, 0) (1 / 3, 4 / 3)

/-- Covector `(6, 0)` before the contact. -/
def before : Potential := Potential.linear (6, 0) (-9)

/-- Covector `(2/3, 8/3)` after the contact. -/
def after : Potential := Potential.linear (2 / 3, 8 / 3) (-(17 / 9))

def beforeTest : ℝ → Fin 1 → Coord := fun _ _ => (12, 0)

def afterTest : ℝ → Fin 1 → Coord := fun _ _ => (4 / 3, 16 / 3)

theorem guard_param (x : Coord) :
    x ∈ guard ↔ ∃ u ∈ Icc (0 : ℝ) 1, x = ((3 / 4, 0) : Coord) + u • ((1 / 4, 1 / 4) : Coord) := by
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, h⟩
    refine ⟨4 * x.2, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  · rintro ⟨u, hu, rfl⟩
    simp only [guard, square, mem_setOf_eq, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩,
      by ring⟩

theorem before_verified (a b : ℝ) : Verified unitCells univ univ before beforeTest a b := by
  have h := unit_verified (6, 0) a b
  norm_num at h
  exact h

theorem after_verified (a b : ℝ) : Verified unitCells univ univ after afterTest a b := by
  have h := unit_verified (2 / 3, 8 / 3) a b
  norm_num at h
  exact h

/-- Every absolutely continuous path from `(0, 0)` to `(1, 1)` on `[0, 1]` meeting
`x₁ - x₂ = 3/4` at `1/4` with `x₂ ≥ 0` there, and with integrable action, costs at least `11/3`
in the metric `I`. The landed two-slab rule with covectors `(6, 0)`, `(2/3, 8/3)` and seam price
`20/9`. -/
theorem lower {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0)) (finish : r 1 = (1, 1))
    (hit : (r (1 / 4)).1 - (r (1 / 4)).2 = 3 / 4) (above : 0 ≤ (r (1 / 4)).2)
    (finite : IntegrableOn (fun t => action unitCells (r t) (rate r t)) (Ioc 0 1)) :
    11 / 3 ≤ ∫ t in (0 : ℝ)..1, action unitCells (r t) (rate r t) := by
  have all (a b : ℝ) : ∀ᵐ t ∂volume.restrict (Ioc a b),
      r t ∈ (univ : Set Coord) ∧ rate r t ∈ (univ : Set Coord) :=
    Eventually.of_forall fun _ => ⟨mem_univ _, mem_univ _⟩
  have h := twoSlab_lower (before_verified 0 (1 / 4)) (after_verified (1 / 4) 1) (by norm_num)
    (by norm_num) hr (all _ _) (all _ _) (contact := {x | x.1 - x.2 = 3 / 4 ∧ 0 ≤ x.2})
    ⟨hit, above⟩ (jump := 20 / 9)
    (fun x hx => by
      obtain ⟨h₁, h₂⟩ := hx
      simp only [before, after, Potential.eval, Potential.linear, Potential.slope, dot]
      nlinarith) finite
  simp only [before, after, Potential.eval, Potential.linear, Potential.slope, dot, start,
    finish] at h
  linarith

private theorem left {t : ℝ} (h : t ≤ 1 / 4) : route t = (3 * t, 0) := by
  rw [route, twoChord_left h]
  ext <;> simp [mul_comm]

private theorem right {t : ℝ} (h : 1 / 4 ≤ t) :
    route t = (3 / 4 + 1 / 3 * (t - 1 / 4), 4 / 3 * (t - 1 / 4)) := by
  rw [route, twoChord_right h]
  ext <;> simp <;> ring

/-- The chords are admitted, meet the guard segment at its end `(3/4, 0)` at `1/4`, and cost
`11/3`. -/
theorem route_admitted :
    AC route 0 1 ∧ route 0 = (0, 0) ∧ route 1 = (1, 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, route t ∈ square) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4), route t ∈ prefixStates) ∧ route (1 / 4) = (3 / 4, 0) ∧
      route (1 / 4) ∈ guard ∧
      (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), rate route t ∈ quadrant) ∧
      IntegrableOn (fun t => action unitCells (route t) (rate route t)) (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, action unitCells (route t) (rate route t) = 11 / 3 := by
  obtain ⟨fin, val⟩ := twoChord_integral (g := fun v => v.1 ^ 2 + v.2 ^ 2) (τ := 1 / 4)
    (v := ((3 : ℝ), (0 : ℝ))) (w := ((1 : ℝ) / 3, (4 : ℝ) / 3)) (by norm_num) (by norm_num)
  have contact : route (1 / 4) = (3 / 4, 0) := by
    rw [left le_rfl]
    norm_num
  simp only [unitCells_action]
  refine ⟨twoChord_ac zero_le_one, by rw [left (by norm_num)]; norm_num,
    by rw [right (by norm_num)]; norm_num, fun t ht => ?_, fun t ht => ?_, contact, ?_,
    twoChord_rate_ae (by norm_num [quadrant]) (by norm_num [quadrant]) _ _, fin, ?_⟩
  · rcases le_total t (1 / 4) with h | h
    · rw [left h]
      exact ⟨⟨by linarith [ht.1], by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
    · rw [right h]
      exact ⟨⟨by linarith, by linarith [ht.2]⟩, ⟨by linarith, by linarith [ht.2]⟩⟩
  · rw [left ht.2]
    exact ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨le_rfl, zero_le_one⟩⟩, by linarith [ht.2]⟩
  · rw [contact]
    norm_num [guard, square]
  · change ∫ t in (0 : ℝ)..1, (rate (twoChord (1 / 4) ((3 : ℝ), (0 : ℝ))
      ((1 : ℝ) / 3, (4 : ℝ) / 3)) t).1 ^ 2 + (rate (twoChord (1 / 4) ((3 : ℝ), (0 : ℝ))
      ((1 : ℝ) / 3, (4 : ℝ) / 3)) t).2 ^ 2 = 11 / 3
    rw [val]
    norm_num

/-- The certificate reaches `11/3` on the guard segment. -/
theorem certified :
    Verified unitCells prefixStates quadrant before beforeTest 0 (1 / 4) ∧
      Verified unitCells square quadrant after afterTest (1 / 4) 1 ∧
      (∀ x ∈ guard, 20 / 9 ≤ before.eval (1 / 4) x - after.eval (1 / 4) x) ∧
      after.eval 1 (1, 1) - before.eval 0 (0, 0) + 20 / 9 = 11 / 3 := by
  refine ⟨verified_mono (before_verified _ _) (subset_univ _) (subset_univ _),
    verified_mono (after_verified _ _) (subset_univ _) (subset_univ _), fun x hx => ?_, ?_⟩
  · obtain ⟨⟨-, ⟨h₂, -⟩⟩, h⟩ := hx
    simp only [before, after, Potential.eval, Potential.linear, Potential.slope, dot]
    nlinarith
  · simp only [before, after, Potential.eval, Potential.linear, Potential.slope, dot]
    norm_num

/-- G8, the instance: the minimizing chords meet the guard segment at its end `(3/4, 0)`, and the
jump `(-16/3, 8/3)` of the certificate is not parallel to the guard normal `(1, -1)`; its
component along the segment direction `(1/4, 1/4)` is `-2/3`. -/
theorem jump_not_normal :
    after.slope (1 / 4) - before.slope (1 / 4) = (-16 / 3, 8 / 3) ∧
      (after.slope (1 / 4) - before.slope (1 / 4)).1 * (-1) -
        (after.slope (1 / 4) - before.slope (1 / 4)).2 * 1 ≠ 0 ∧
      dot (after.slope (1 / 4) - before.slope (1 / 4)) (1 / 4, 1 / 4) = -2 / 3 := by
  have e : after.slope (1 / 4) - before.slope (1 / 4) = (-16 / 3, 8 / 3) := by
    simp only [after, before, Potential.linear, Potential.slope]
    ext <;> norm_num
  rw [e]
  refine ⟨rfl, by norm_num, by norm_num [dot]⟩

/-- Every landed certificate of the form `Verified` on the two slabs with a seam price on the
guard segment whose bound is `11/3` has its jump in the normal cone of the segment at its end:
`J·d ≤ 0` for `d = (1/4, 1/4)`, a tangential component of one sign. -/
theorem tight_jump_sign {P Q : Potential} {z w : ℝ → Fin 1 → Coord} {jump : ℝ}
    (V : Verified unitCells prefixStates quadrant P z 0 (1 / 4))
    (W : Verified unitCells square quadrant Q w (1 / 4) 1)
    (seam : ∀ x ∈ guard, jump ≤ P.eval (1 / 4) x - Q.eval (1 / 4) x)
    (bound : Q.eval 1 (1, 1) - P.eval 0 (0, 0) + jump = 11 / 3) :
    dot (Q.slope (1 / 4) - P.slope (1 / 4)) (1 / 4, 1 / 4) ≤ 0 := by
  obtain ⟨ac, s, f, sq, pre, c, hg, rates, fin, val⟩ := route_admitted
  have adm (a b : ℝ) (S : Set Coord) (hS : ∀ t ∈ Ioc a b, route t ∈ S) :
      ∀ᵐ t ∂volume.restrict (Ioc a b), route t ∈ S ∧ rate route t ∈ quadrant := by
    filter_upwards [twoChord_rate_ae (τ := 1 / 4) (v := ((3 : ℝ), (0 : ℝ)))
      (w := ((1 : ℝ) / 3, (4 : ℝ) / 3)) (S := quadrant) (by norm_num [quadrant])
      (by norm_num [quadrant]) a b, ae_restrict_mem measurableSet_Ioc] with t hq ht
    exact ⟨hS t ht, hq⟩
  have h := tight_jump V W (by norm_num) (by norm_num) ac
    (adm 0 (1 / 4) _ fun t ht => pre t (Ioc_subset_Icc_self ht))
    (adm (1 / 4) 1 _ fun t ht => sq t ⟨by linarith [ht.1], ht.2⟩) seam fin
    (by rw [val, s, f, bound]) _ ((guard_param _).2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  rw [c] at h
  have e : ((3 / 4, 0) : Coord) + (1 : ℝ) • ((1 / 4, 1 / 4) : Coord) - (3 / 4, 0) =
      (1 / 4, 1 / 4) := by
    ext <;> norm_num
  rwa [e] at h

end Corner

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard
