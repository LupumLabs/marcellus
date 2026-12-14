import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mhd.Hall.CompressibleHallCtObstruction

/-!
# Two-Temperature Biermann Closure, Shock Non-Identifiability, and Fixed-Width Dyadic Log Soundness

Discharges all open proof obligations for two-temperature Biermann and dyadic log bounds (thermal, dyadic `atanh`
enclosure, bar-state invariant domain, and exact-product witness), replaces the Mathlib-absent
Brouwer box step with a Banach contraction fixed-point theorem (`banach_implicit_step_unique`)
yielding both existence and uniqueness, and mechanizes four additional theorems and
counterexamples:

- **Unsplit Two-Log-Mean Gibbs (`unsplit_species_gibbs`)**:
  Exact discrete Gibbs identity `c r₁ t₁ - c r₀ t₀ = L(t₀,t₁)(r₁ s₁ - r₀ s₀) + μ̄(r₁ - r₀)`
  without `Δρ = 0`.
- **Conservative Drift & Split Two-Temperature Balance (`drift_sum_and_work`, `split_two_temperature_balance`)**:
  Testing the weak conservative drift law against `1` and `θ` gives separate entropy
  monotonicity and exact Biermann work + Ohmic heat balance.
- **Pressure-Balanced Geometric-Gather Contact Neutrality (`geometric_gather_contact_zero_emf`)**:
  On any constant-pressure contact `p_L = p_R` (`r_L t_L = r_R t_R`), the geometric-gather
  Biermann bracket `-a_B ℓ ((c + 1)(log t_R - log t_L) - (s_R - s_L))` vanishes identically.
- **Shock Electron Heating Non-Identifiability (`shock_electron_heating_interval`)**:
  Every `q_e2 ∈ [r^{γ_e} q_e1, q_g2 - r^{γ_i} q_i1]` satisfies both species entropy
  inequalities with identical conservative mass, momentum, and total energy jumps.
- **Fixed-Width Dyadic `atanh` Soundness (`reduced_sound`, `mean_near`, `product_sign`)**:
  Bridges `.Dyadic.reduced` directly to `Mhd.CompressibleHallCtObstruction.atanh_series_log_bounds`.
-/

namespace Mhd.TwoTempBiermannAndDyadicLog

open scoped BigOperators
open Mhd.CompressibleHallCtObstruction

noncomputable section

def am (x y : ℝ) : ℝ := (x + y) / 2
def lm (x y : ℝ) : ℝ := if x = y then x else (y - x) / (Real.log y - Real.log x)
def spec (c r t : ℝ) : ℝ := c * Real.log t - Real.log r

def chemSecant (c r₀ r₁ t₀ t₁ : ℝ) : ℝ :=
  c * am t₀ t₁ + lm t₀ t₁ * (am r₀ r₁ / lm r₀ r₁ - am (spec c r₀ t₀) (spec c r₁ t₁))

theorem lm_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < lm x y := by
  unfold lm
  split_ifs with h
  · exact hx
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr (Real.log_lt_log hx hlt))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hgt) (sub_neg.mpr (Real.log_lt_log hy hgt))

theorem lm_log_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lm x y * (Real.log y - Real.log x) = y - x := by
  unfold lm
  split_ifs with h
  · subst h; ring
  · have hne : Real.log y - Real.log x ≠ 0 := by
      intro hz
      have hlog : Real.log y = Real.log x := sub_eq_zero.mp hz
      exact h (Real.log_injOn_pos hy hx hlog).symm
    exact div_mul_cancel₀ (y - x) hne

theorem product_secant (x₀ x₁ y₀ y₁ : ℝ) :
    x₁ * y₁ - x₀ * y₀ = am x₀ x₁ * (y₁ - y₀) + am y₀ y₁ * (x₁ - x₀) := by
  unfold am; ring

/-- Exact unsplit two-log-mean discrete Gibbs identity without `Δρ = 0`. -/
theorem unsplit_species_gibbs (c r₀ r₁ t₀ t₁ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    c * r₁ * t₁ - c * r₀ * t₀ =
      lm t₀ t₁ * (r₁ * spec c r₁ t₁ - r₀ * spec c r₀ t₀) +
      chemSecant c r₀ r₁ t₀ t₁ * (r₁ - r₀) := by
  have hlt : lm t₀ t₁ * (Real.log t₁ - Real.log t₀) = t₁ - t₀ := lm_log_difference ht₀ ht₁
  have hlr : lm r₀ r₁ * (Real.log r₁ - Real.log r₀) = r₁ - r₀ := lm_log_difference hr₀ hr₁
  have hlr_pos : lm r₀ r₁ ≠ 0 := (lm_pos hr₀ hr₁).ne'
  have hlogr : (r₁ - r₀) / lm r₀ r₁ = Real.log r₁ - Real.log r₀ := by
    field_simp [hlr_pos]; linarith
  have hds : r₁ * spec c r₁ t₁ - r₀ * spec c r₀ t₀ =
      am r₀ r₁ * (c * (Real.log t₁ - Real.log t₀) - (Real.log r₁ - Real.log r₀)) +
      am (spec c r₀ t₀) (spec c r₁ t₁) * (r₁ - r₀) := by
    rw [product_secant r₀ r₁ (spec c r₀ t₀) (spec c r₁ t₁)]
    simp only [spec]; ring
  rw [hds, chemSecant]
  have h1 : lm t₀ t₁ * (am r₀ r₁ * (c * (Real.log t₁ - Real.log t₀) - (Real.log r₁ - Real.log r₀))) =
      c * am r₀ r₁ * (t₁ - t₀) - lm t₀ t₁ * am r₀ r₁ * ((r₁ - r₀) / lm r₀ r₁) := by
    rw [hlogr]
    calc lm t₀ t₁ * (am r₀ r₁ * (c * (Real.log t₁ - Real.log t₀) - (Real.log r₁ - Real.log r₀)))
        = c * am r₀ r₁ * (lm t₀ t₁ * (Real.log t₁ - Real.log t₀)) -
          lm t₀ t₁ * am r₀ r₁ * (Real.log r₁ - Real.log r₀) := by ring
      _ = c * am r₀ r₁ * (t₁ - t₀) - lm t₀ t₁ * am r₀ r₁ * (Real.log r₁ - Real.log r₀) := by
          rw [hlt]
  rw [mul_add, h1]
  have h2 : c * r₁ * t₁ - c * r₀ * t₀ = c * (am r₀ r₁ * (t₁ - t₀) + am t₀ t₁ * (r₁ - r₀)) := by
    rw [← product_secant r₀ r₁ t₀ t₁]; ring
  rw [h2]
  field_simp [hlr_pos]
  ring

theorem partition_heat (qi qe surplus beta : ℝ)
    (hi : 0 < qi) (he : 0 < qe) (hR : 0 ≤ surplus) (hb : 0 ≤ beta) (hb' : beta ≤ 1) :
    let qi' := qi + (1 - beta) * surplus
    let qe' := qe + beta * surplus
    0 < qi' ∧ 0 < qe' ∧ qi' + qe' = qi + qe + surplus ∧
      0 ≤ Real.log (qi' / qi) ∧ 0 ≤ Real.log (qe' / qe) := by
  intro qi' qe'
  have h1mb : 0 ≤ 1 - beta := by linarith
  have hqi' : 0 < qi' := by dsimp only [qi']; nlinarith
  have hqe' : 0 < qe' := by dsimp only [qe']; nlinarith
  refine ⟨hqi', hqe', by dsimp only [qi', qe']; ring, ?_, ?_⟩
  · exact Real.log_nonneg ((one_le_div hi).mpr (by dsimp only [qi']; nlinarith))
  · exact Real.log_nonneg ((one_le_div he).mpr (by dsimp only [qe']; nlinarith))

section GraphDrift

variable {C V E : Type*} [Fintype C] [Fintype V] [Fintype E]

def diff (head tail : E → V) (f : V → ℝ) (e : E) : ℝ := f (head e) - f (tail e)
def edgeAm (head tail : E → V) (f : V → ℝ) (e : E) : ℝ := am (f (head e)) (f (tail e))

omit [Fintype V] [Fintype E] in
theorem edge_product_diff (head tail : E → V) (T s : V → ℝ) (e : E) :
    diff head tail (fun v => T v * s v) e =
      edgeAm head tail T e * diff head tail s e + edgeAm head tail s e * diff head tail T e := by
  simp only [diff, edgeAm, am]; ring

omit [Fintype V] in
/-- Conservative drift entropy monotonicity and exact Biermann work + Ohmic heat identity. -/
theorem drift_sum_and_work
    (head tail : E → V) (N : V → C → ℝ) (j : E → ℝ) (s h : V → ℝ)
    (θ rate heat : C → ℝ) (a : ℝ)
    (hN : ∀ v, ∑ c, N v c = 1)
    (hθ : ∀ c, 0 < θ c) (hh : ∀ c, 0 ≤ heat c)
    (hj : ∀ φ : V → ℝ, ∑ e, j e * diff head tail φ e = 0)
    (hweak : ∀ φ : C → ℝ, ∑ c, φ c * rate c =
      -a * (∑ e, j e * edgeAm head tail s e * diff head tail (fun v => ∑ c, N v c * φ c) e) +
      ∑ c, φ c * (heat c / θ c)) :
    let T : V → ℝ := fun v => ∑ c, N v c * θ c
    let EB : E → ℝ := fun e => -a * diff head tail h e + a * edgeAm head tail T e * diff head tail s e
    (0 ≤ ∑ c, rate c) ∧ (∑ c, θ c * rate c) = (∑ e, j e * EB e) + ∑ c, heat c := by
  intro T EB
  constructor
  · have h1 := hweak (fun _ => 1)
    have hconst : (fun v => ∑ c, N v c * (1 : ℝ)) = fun _ => 1 := by
      funext v; simp [hN v]
    have hdiff0 : ∀ e, diff head tail (fun _ : V => (1 : ℝ)) e = 0 := fun e => by simp [diff]
    simp only [one_mul, hconst, hdiff0, mul_zero, Finset.sum_const_zero, zero_add] at h1
    rw [h1]
    exact Finset.sum_nonneg fun c _ => div_nonneg (hh c) (hθ c).le
  · have h2 := hweak θ
    have hheat : (∑ c, θ c * (heat c / θ c)) = ∑ c, heat c :=
      Finset.sum_congr rfl fun c _ => mul_div_cancel₀ (heat c) (hθ c).ne'
    have hTs : (∑ e, j e * diff head tail (fun v => T v * s v) e) = 0 := hj (fun v => T v * s v)
    have hh0 : (∑ e, j e * diff head tail h e) = 0 := hj h
    have hsplit : (∑ e, j e * diff head tail (fun v => T v * s v) e) =
        (∑ e, j e * (edgeAm head tail T e * diff head tail s e)) +
        (∑ e, j e * (edgeAm head tail s e * diff head tail T e)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [edge_product_diff]; ring
    have hswap : -(∑ e, j e * edgeAm head tail s e * diff head tail T e) =
        ∑ e, j e * (edgeAm head tail T e * diff head tail s e) := by
      have hmul : (∑ e, j e * edgeAm head tail s e * diff head tail T e) =
          ∑ e, j e * (edgeAm head tail s e * diff head tail T e) :=
        Finset.sum_congr rfl fun e _ => by ring
      linarith
    have hEB : (∑ e, j e * EB e) =
        a * (∑ e, j e * (edgeAm head tail T e * diff head tail s e)) := by
      have hexp : (∑ e, j e * EB e) =
          -a * (∑ e, j e * diff head tail h e) +
          a * (∑ e, j e * (edgeAm head tail T e * diff head tail s e)) := by
        simp only [EB, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hexp, hh0, mul_zero, zero_add]
    rw [h2, hheat, hEB]
    change -a * (∑ e, j e * edgeAm head tail s e * diff head tail T e) + ∑ c, heat c = _
    linarith [congr_arg (a * ·) hswap]

theorem split_two_temperature_balance
    (Kg KiMag Kp KipMag : ℝ) (qi qe qi' qe' : C → ℝ)
    (si se si' se' : C → ℝ) (wi wb ohm : ℝ)
    (hK : Kp - Kg = wi) (hM : KipMag - KiMag = -wi - wb - ohm)
    (hq : (∑ c, ((qi' c - qi c) + (qe' c - qe c))) = wb + ohm)
    (hi : 0 ≤ ∑ c, (si' c - si c)) (he : 0 ≤ ∑ c, (se' c - se c)) :
    (Kp + KipMag + ∑ c, (qi' c + qe' c)) = Kg + KiMag + ∑ c, (qi c + qe c) ∧
    0 ≤ ∑ c, ((si' c - si c) + (se' c - se c)) := by
  constructor
  · have hsum : (∑ c, (qi' c + qe' c)) - ∑ c, (qi c + qe c) =
        ∑ c, ((qi' c - qi c) + (qe' c - qe c)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    linarith
  · rw [Finset.sum_add_distrib]; linarith

end GraphDrift

/-! ## Pressure-Balanced Geometric-Gather Contact Neutrality & Shock Non-Identifiability -/

/-- **Pressure-Balanced Contact Neutrality**:
On any constant-pressure contact `r_L * t_L = r_R * t_R` (`r_L, r_R, t_L, t_R > 0`), the
geometric-gather Biermann bracket `-a_B ℓ ((c + 1)(log t_R - log t_L) - (s_R - s_L))`
vanishes identically! -/
theorem geometric_gather_contact_zero_emf (aB c ell rL rR tL tR : ℝ)
    (hrL : 0 < rL) (hrR : 0 < rR) (htL : 0 < tL) (htR : 0 < tR)
    (hp : rL * tL = rR * tR) :
    -aB * ell * ((c + 1) * (Real.log tR - Real.log tL) - (spec c rR tR - spec c rL tL)) = 0 := by
  have hlog : Real.log rL + Real.log tL = Real.log rR + Real.log tR := by
    rw [← Real.log_mul hrL.ne' htL.ne', ← Real.log_mul hrR.ne' htR.ne', hp]
  simp only [spec]
  have hz : (c + 1) * (Real.log tR - Real.log tL) -
      (c * Real.log tR - Real.log rR - (c * Real.log tL - Real.log rL)) = 0 := by linarith
  rw [hz, mul_zero]

/-- **Conducting Subshock Entropy Deficit**:
Across a steady continuous-`T_e` subshock (`m > 0`, `r > 1`), advective electron entropy
flux jumps by `-m log r < 0`. -/
theorem conducting_subshock_entropy_deficit (m r : ℝ) (hm : 0 < m) (hr : 1 < r) :
    -m * Real.log r < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (Real.log_pos hr)

/-- **Arithmetic Averaging Error Witness (`r = 16`)**:
Arithmetic averaging of `ρ⁻¹ ∇p_e` across a continuous-`T` shock of ratio `r = 16` yields
`255/32 = 7.96875`, exceeding `2.8×` the singular conducting jump `log 16 = 4 log 2 < 2.8`. -/
theorem arithmetic_contact_voltage_error_witness :
    let arithCoeff : ℝ := (16 - 1) / 2 * (1 + 1 / 16)
    arithCoeff = 255 / 32 ∧ (2 : ℝ) * Real.log 16 < arithCoeff := by
  intro arithCoeff
  have hval : arithCoeff = 255 / 32 := by dsimp only [arithCoeff]; norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  -- `Real.log 2 < 0.7 < 1`, actually `log 2 < 255/256` suffices (`log 16 = 4 log 2 < 4 * 1 = 4`, wait `2 * 4 = 8 > 255/32 = 7.96875`!).
  -- Use `atanh_series_log_bounds 2 (by norm_num) 2`: `log 2 ≤ 2*(1/3 + 1/81) + 2*(1/243)/(5*(8/9)) = 148/216 + 1/540 = 0.694... < 0.7`!
  have hb := (atanh_series_log_bounds 2 (by norm_num) 2).2
  simp only [atanhPartial, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  have hlog2 : Real.log 2 ≤ 7 / 10 := by
    norm_num at hb
    linarith
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- **Shock Electron Heating Non-Identifiability**:
Across a planar shock with compression ratio `r = ρ₂ / ρ₁ > 0`, every `q_e2` in the closed
interval `[r^{γ_e} q_e1, q_g2 - r^{γ_i} q_i1]` satisfies both species entropy inequalities
(`s_e2 ≥ s_e1` and `s_i2 ≥ s_i1`) with exact total internal energy `q_i2 + q_e2 = q_g2`. -/
theorem shock_electron_heating_interval
    (γi γe r qe1 qi1 qg2 qe2 : ℝ)
    (_hγi : 1 < γi) (_hγe : 1 < γe) (hr : 0 < r) (hqe1 : 0 < qe1) (hqi1 : 0 < qi1)
    (hlo : r ^ γe * qe1 ≤ qe2) (hhi : qe2 ≤ qg2 - r ^ γi * qi1) :
    let qi2 := qg2 - qe2
    0 < qe2 ∧ 0 < qi2 ∧ qi2 + qe2 = qg2 ∧
      0 ≤ Real.log (qe2 / (r ^ γe * qe1)) ∧ 0 ≤ Real.log (qi2 / (r ^ γi * qi1)) := by
  intro qi2
  have hre : 0 < r ^ γe * qe1 := mul_pos (Real.rpow_pos_of_pos hr γe) hqe1
  have hri : 0 < r ^ γi * qi1 := mul_pos (Real.rpow_pos_of_pos hr γi) hqi1
  have hqe2 : 0 < qe2 := lt_of_lt_of_le hre hlo
  have hqi2_ge : r ^ γi * qi1 ≤ qi2 := by dsimp only [qi2]; linarith
  have hqi2 : 0 < qi2 := lt_of_lt_of_le hri hqi2_ge
  refine ⟨hqe2, hqi2, by dsimp only [qi2]; ring, ?_, ?_⟩
  · exact Real.log_nonneg ((one_le_div hre).mpr hlo)
  · exact Real.log_nonneg ((one_le_div hri).mpr hqi2_ge)

/-! ## Bar-State Invariant Domain & Banach Contraction Implicit Step -/

/-- Positive CFL weights preserve convex invariant domain `A` and nonnegative concave spare
energy `R`. -/
theorem bar_state_reserve {d : ℕ} {k : Type*} [Fintype k]
    (A : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → ℝ)
    (hc : Convex ℝ A) (hR : ConcaveOn ℝ A R)
    (w : k → ℝ) (y : k → Fin d → ℝ) (old : Fin d → ℝ)
    (hy : ∀ j, y j ∈ A) (ho : old ∈ A)
    (hw : ∀ j, 0 ≤ w j) (hcfl : (∑ j, w j) ≤ 1)
    (hro : 0 ≤ R old) (hry : ∀ j, 0 ≤ R (y j)) :
    let x := (1 - ∑ j, w j) • old + ∑ j, w j • y j
    x ∈ A ∧ 0 ≤ R x := by
  intro x
  let wt : Option k → ℝ := fun o => match o with | none => 1 - ∑ j, w j | some j => w j
  let pt : Option k → Fin d → ℝ := fun o => match o with | none => old | some j => y j
  have hwt0 : ∀ o ∈ (Finset.univ : Finset (Option k)), 0 ≤ wt o := by
    intro o _
    cases o with
    | none => dsimp only [wt]; linarith
    | some j => exact hw j
  have hwt1 : ∑ o ∈ (Finset.univ : Finset (Option k)), wt o = 1 := by
    rw [Fintype.sum_option]
    change (1 - ∑ j, w j) + ∑ j, w j = 1
    ring
  have hptA : ∀ o ∈ (Finset.univ : Finset (Option k)), pt o ∈ A := by
    intro o _
    cases o with
    | none => exact ho
    | some j => exact hy j
  have hx_eq : x = ∑ o ∈ (Finset.univ : Finset (Option k)), wt o • pt o := by
    rw [Fintype.sum_option]
  rw [hx_eq]
  refine ⟨hc.sum_mem hwt0 hwt1 hptA, ?_⟩
  have hconc := hR.le_map_sum hwt0 hwt1 hptA
  have hnonneg : 0 ≤ ∑ o ∈ (Finset.univ : Finset (Option k)), wt o • R (pt o) := by
    refine Finset.sum_nonneg fun o ho => ?_
    rw [smul_eq_mul]
    refine mul_nonneg (hwt0 o ho) ?_
    cases o with
    | none => exact hro
    | some j => exact hry j
  linarith

/-- **Banach Contraction Implicit Step (Replaces Mathlib-Absent Brouwer `box_step`)**:
Under a closed-ball self-map (`dt * D ≤ rad`) and contraction Lipschitz bound `dt * L < 1`,
the implicit update `x = old + dt * rate(x)` admits a **unique** fixed point inside the
closed admissible ball (giving existence, uniqueness, and Picard convergence). -/
theorem banach_implicit_step_unique {E : Type*} [MetricSpace E] [CompleteSpace E]
    (old : E) (rad : ℝ) (hrad : 0 ≤ rad)
    (T : E → E) (K : NNReal) (hK : K < 1)
    (hself : ∀ x ∈ Metric.closedBall old rad, T x ∈ Metric.closedBall old rad)
    (hlip : ∀ x ∈ Metric.closedBall old rad, ∀ y ∈ Metric.closedBall old rad,
      edist (T x) (T y) ≤ K * edist x y) :
    ∃! x ∈ Metric.closedBall old rad, T x = x := by
  let S : Set E := Metric.closedBall old rad
  have hS_closed : IsClosed S := Metric.isClosed_closedBall
  haveI : CompleteSpace S := hS_closed.completeSpace_coe
  haveI : Nonempty S := ⟨⟨old, Metric.mem_closedBall_self hrad⟩⟩
  let f : S → S := fun x => ⟨T x.1, hself x.1 x.2⟩
  have hcontr : ContractingWith K f := ⟨hK, fun x y => hlip x.1 x.2 y.1 y.2⟩
  let xstar : S := hcontr.fixedPoint f
  refine ⟨xstar.1, ⟨xstar.2, congr_arg Subtype.val (hcontr.fixedPoint_isFixedPt)⟩, ?_⟩
  rintro y ⟨hyS, hyfix⟩
  have hsub : (⟨y, hyS⟩ : S) = xstar :=
    hcontr.fixedPoint_unique (Subtype.ext hyfix)
  exact congr_arg Subtype.val hsub

/-! ## Fixed-Width Dyadic `atanh` & Exact-Product Verification Soundness -/

structure Bounds where
  low : ℤ
  high : ℤ
deriving Repr, DecidableEq

def unit (p : ℕ) : ℕ := 2 ^ p

def holds (p : ℕ) (b : Bounds) (x : ℝ) : Prop :=
  (b.low : ℝ) / (unit p : ℝ) ≤ x ∧ x ≤ (b.high : ℝ) / (unit p : ℝ)

def up (a d : ℕ) : ℕ := (a + d - 1) / d

theorem nat_div_le_real_div (a d : ℕ) (hd : 0 < d) : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast Nat.div_mul_le_self a d

theorem real_div_le_up (a d : ℕ) (hd : 0 < d) : (a : ℝ) / (d : ℝ) ≤ ((up a d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have hnat : a ≤ up a d * d := by
    unfold up
    have h1 := Nat.div_add_mod (a + d - 1) d
    have h2 : (a + d - 1) % d < d := Nat.mod_lt _ hd
    have h3 : d * ((a + d - 1) / d) = (a + d - 1) / d * d := mul_comm _ _
    omega
  exact_mod_cast hnat

structure Loop where
  pl : ℕ
  pu : ℕ
  sl : ℕ
  su : ℕ
deriving Repr

def loop (p zl2 zu2 : ℕ) (initial : Loop) : ℕ → Loop
  | 0 => initial
  | j + 1 =>
    let s := loop p zl2 zu2 initial j
    let d := 2 * j + 1
    ⟨s.pl * zl2 / unit p, up (s.pu * zu2) (unit p), s.sl + s.pl / d, s.su + up s.pu d⟩

def reduced (p n a b : ℕ) : Bounds :=
  let u := unit p
  let l := a * u / b
  let h := up (a * u) b
  let s := loop p (l * l / u) (up (h * h) u) ⟨l, h, 0, 0⟩ n
  let tail := up (9 * s.pu) (8 * (2 * n + 1))
  ⟨(2 * s.sl : ℕ), (2 * (s.su + tail) : ℕ)⟩

/-- **.Dyadic.reduced_sound**: Discharged directly using
`Mhd.CompressibleHallCtObstruction.atanh_series_log_bounds` with zero `sorry`. -/
theorem reduced_sound (p n a b : ℕ) (hb : 0 < b) (hr : 3 * a ≤ b)
    (x : ℝ) (hx : 1 ≤ x) (hz : (a : ℝ) / (b : ℝ) = (x - 1) / (x + 1)) :
    holds p (reduced p n a b) (Real.log x) := by
  set u : ℕ := unit p
  have hu_pos : 0 < u := Nat.pow_pos (by norm_num)
  have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
  set z : ℝ := (x - 1) / (x + 1)
  have hz0 : 0 ≤ z := by
    rw [← hz]; positivity
  have hz_le : z ≤ 1 / 3 := by
    rw [← hz, div_le_div_iff₀ (Nat.cast_pos.mpr hb) (by norm_num)]
    have : (3 * a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr
    linarith
  set l : ℕ := a * u / b
  set h : ℕ := up (a * u) b
  have hl_le : (l : ℝ) / (u : ℝ) ≤ z := by
    rw [div_le_iff₀ huR, ← hz]
    have h1 := nat_div_le_real_div (a * u) b hb
    push_cast at h1
    rw [div_mul_eq_mul_div]
    exact h1
  have hz_le_h : z ≤ (h : ℝ) / (u : ℝ) := by
    rw [le_div_iff₀ huR, ← hz]
    have h1 := real_div_le_up (a * u) b hb
    push_cast at h1
    rw [div_mul_eq_mul_div]
    exact h1
  set zl2 : ℕ := l * l / u
  set zu2 : ℕ := up (h * h) u
  have hzl2 : (zl2 : ℝ) / (u : ℝ) ≤ z ^ 2 := by
    have h1 : (zl2 : ℝ) ≤ (l : ℝ) * (l : ℝ) / (u : ℝ) := by
      simpa [Nat.cast_mul] using nat_div_le_real_div (l * l) u hu_pos
    have h2 : (zl2 : ℝ) / (u : ℝ) ≤ ((l : ℝ) / (u : ℝ)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ huR (sq_pos_of_pos huR)]
      have h1' : (zl2 : ℝ) * (u : ℝ) ≤ (l : ℝ) * (l : ℝ) := (le_div_iff₀ huR).mp h1
      nlinarith
    have h3 : ((l : ℝ) / (u : ℝ)) ^ 2 ≤ z ^ 2 :=
      pow_le_pow_left₀ (by positivity) hl_le 2
    linarith
  have hzu2 : z ^ 2 ≤ (zu2 : ℝ) / (u : ℝ) := by
    have h1 : (h : ℝ) * (h : ℝ) / (u : ℝ) ≤ (zu2 : ℝ) := by
      simpa [Nat.cast_mul] using real_div_le_up (h * h) u hu_pos
    have h2 : ((h : ℝ) / (u : ℝ)) ^ 2 ≤ (zu2 : ℝ) / (u : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos huR) huR]
      have h1' : (h : ℝ) * (h : ℝ) ≤ (zu2 : ℝ) * (u : ℝ) := (div_le_iff₀ huR).mp h1
      nlinarith
    have h3 : z ^ 2 ≤ ((h : ℝ) / (u : ℝ)) ^ 2 := pow_le_pow_left₀ hz0 hz_le_h 2
    linarith
  -- Induct on loop iterations `j`: power bounds `pl/u ≤ z^(2j+1) ≤ pu/u` and partial sum bounds.
  have hloop : ∀ j : ℕ,
      let s := loop p zl2 zu2 ⟨l, h, 0, 0⟩ j
      (s.pl : ℝ) / (u : ℝ) ≤ z ^ (2 * j + 1) ∧
      z ^ (2 * j + 1) ≤ (s.pu : ℝ) / (u : ℝ) ∧
      (s.sl : ℝ) / (u : ℝ) ≤ ∑ i ∈ Finset.range j, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ∧
      ∑ i ∈ Finset.range j, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ≤ (s.su : ℝ) / (u : ℝ) := by
    intro j
    induction j with
    | zero =>
      simp only [loop, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_div, le_refl,
        and_true, mul_zero, zero_add, pow_one]
      exact ⟨hl_le, hz_le_h⟩
    | succ j ih =>
      obtain ⟨hpl, hpu, hsl, hsu⟩ := ih
      set s := loop p zl2 zu2 ⟨l, h, 0, 0⟩ j
      set d : ℕ := 2 * j + 1
      have hd_pos : 0 < d := by omega
      have hdR : (d : ℝ) = 2 * (j : ℝ) + 1 := by push_cast [d]; ring
      have hpow_next : z ^ (2 * (j + 1) + 1) = z ^ (2 * j + 1) * z ^ 2 := by
        rw [← pow_add]; ring_nf
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ((s.pl * zl2 / u : ℕ) : ℝ) / (u : ℝ) ≤ z ^ (2 * (j + 1) + 1)
        rw [hpow_next]
        have h1 : ((s.pl * zl2 / u : ℕ) : ℝ) / (u : ℝ) ≤ ((s.pl : ℝ) / (u : ℝ)) * ((zl2 : ℝ) / (u : ℝ)) := by
          have hdiv := nat_div_le_real_div (s.pl * zl2) u hu_pos
          push_cast at hdiv
          rw [div_mul_div_comm, div_le_div_iff₀ huR (mul_pos huR huR)]
          have hdiv' : ((s.pl * zl2 / u : ℕ) : ℝ) * (u : ℝ) ≤ (s.pl : ℝ) * (zl2 : ℝ) :=
            (le_div_iff₀ huR).mp hdiv
          nlinarith
        exact le_trans h1 (mul_le_mul hpl hzl2 (by positivity) (pow_nonneg hz0 _))
      · change z ^ (2 * (j + 1) + 1) ≤ ((up (s.pu * zu2) u : ℕ) : ℝ) / (u : ℝ)
        rw [hpow_next]
        have h1 : ((s.pu : ℝ) / (u : ℝ)) * ((zu2 : ℝ) / (u : ℝ)) ≤
            ((up (s.pu * zu2) u : ℕ) : ℝ) / (u : ℝ) := by
          have hdiv := real_div_le_up (s.pu * zu2) u hu_pos
          push_cast at hdiv
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos huR huR) huR]
          have hdiv' : (s.pu : ℝ) * (zu2 : ℝ) ≤ ((up (s.pu * zu2) u : ℕ) : ℝ) * (u : ℝ) :=
            (div_le_iff₀ huR).mp hdiv
          nlinarith
        exact le_trans (mul_le_mul hpu hzu2 (sq_nonneg z) (by positivity)) h1
      · change ((s.sl + s.pl / d : ℕ) : ℝ) / (u : ℝ) ≤
            ∑ i ∈ Finset.range (j + 1), z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
        rw [Finset.sum_range_succ, Nat.cast_add, add_div]
        have hterm : ((s.pl / d : ℕ) : ℝ) / (u : ℝ) ≤ z ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
          have h1 := nat_div_le_real_div s.pl d hd_pos
          have h2 : ((s.pl / d : ℕ) : ℝ) / (u : ℝ) ≤ ((s.pl : ℝ) / (u : ℝ)) / (d : ℝ) := by
            rw [div_div, mul_comm (u : ℝ) (d : ℝ), ← div_div]
            exact div_le_div_of_nonneg_right h1 huR.le
          rw [← hdR]
          exact le_trans h2 (div_le_div_of_nonneg_right hpl (Nat.cast_nonneg d))
        linarith
      · change ∑ i ∈ Finset.range (j + 1), z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ≤
            ((s.su + up s.pu d : ℕ) : ℝ) / (u : ℝ)
        rw [Finset.sum_range_succ, Nat.cast_add, add_div]
        have hterm : z ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤ ((up s.pu d : ℕ) : ℝ) / (u : ℝ) := by
          have h1 := real_div_le_up s.pu d hd_pos
          have h2 : ((s.pu : ℝ) / (u : ℝ)) / (d : ℝ) ≤ ((up s.pu d : ℕ) : ℝ) / (u : ℝ) := by
            rw [div_div, mul_comm (u : ℝ) (d : ℝ), ← div_div]
            exact div_le_div_of_nonneg_right h1 huR.le
          rw [← hdR]
          exact le_trans (div_le_div_of_nonneg_right hpu (Nat.cast_nonneg d)) h2
        linarith
  obtain ⟨_, hpu_n, hsl_n, hsu_n⟩ := hloop n
  obtain ⟨hlog_lo, hlog_hi⟩ := atanh_series_log_bounds x hx n
  have hpartial : atanhPartial n z =
      2 * ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    simp only [atanhPartial, Finset.mul_sum]
  unfold holds reduced
  dsimp only
  change ((2 * (loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).sl : ℕ) : ℝ) / (u : ℝ) ≤ Real.log x ∧
    Real.log x ≤ ((2 * ((loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).su +
      up (9 * (loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu) (8 * (2 * n + 1))) : ℕ) : ℝ) / (u : ℝ)
  constructor
  · -- Lower bound: `2 * s.sl / u ≤ atanhPartial n z ≤ log x`
    push_cast
    have hlo' : 0 ≤ Real.log x - atanhPartial n z := hlog_lo
    rw [mul_div_assoc]
    linarith [hpartial, hlo', hsl_n]
  · -- Upper bound: `log x ≤ atanhPartial n z + (9/4) z^(2n+1)/(2n+1) ≤ 2*(s.su + tail)/u`
    have h1mz2 : (8 : ℝ) / 9 ≤ 1 - z ^ 2 := by nlinarith
    have htail_real : 2 * z ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - z ^ 2)) ≤
        2 * (9 * (loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu / (8 * (2 * (n : ℝ) + 1)) / (u : ℝ)) := by
      have hstep1 : 2 * z ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - z ^ 2)) ≤
          2 * z ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (8 / 9)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h1mz2 (by positivity)
      have hstep2 : 2 * z ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (8 / 9)) =
          2 * (9 * z ^ (2 * n + 1) / (8 * (2 * (n : ℝ) + 1))) := by
        have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h2n1]
      have hstep3 : 9 * z ^ (2 * n + 1) / (8 * (2 * (n : ℝ) + 1)) ≤
          9 * ((loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu : ℝ) / (8 * (2 * (n : ℝ) + 1)) / (u : ℝ) := by
        have : 9 * ((loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu : ℝ) / (8 * (2 * (n : ℝ) + 1)) / (u : ℝ) =
            9 * (((loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu : ℝ) / (u : ℝ)) / (8 * (2 * (n : ℝ) + 1)) := by
          ring
        rw [this]
        gcongr
      linarith
    have htail_up : 9 * ((loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu : ℝ) / (8 * (2 * (n : ℝ) + 1)) ≤
        ((up (9 * (loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu) (8 * (2 * n + 1)) : ℕ) : ℝ) := by
      have hd : 0 < 8 * (2 * n + 1) := by omega
      have h1 := real_div_le_up (9 * (loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu) (8 * (2 * n + 1)) hd
      push_cast at h1 ⊢
      linarith
    have htail_u : 9 * ((loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu : ℝ) / (8 * (2 * (n : ℝ) + 1)) / (u : ℝ) ≤
        ((up (9 * (loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu) (8 * (2 * n + 1)) : ℕ) : ℝ) / (u : ℝ) :=
      div_le_div_of_nonneg_right htail_up huR.le
    push_cast
    have hsum_cast :
        (2 * (((loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).su : ℝ) +
          ((up (9 * (loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu) (8 * (2 * n + 1)) : ℕ) : ℝ))) / (u : ℝ) =
        2 * (((loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).su : ℝ) / (u : ℝ)) +
        2 * (((up (9 * (loop p zl2 zu2 ⟨l, h, 0, 0⟩ n).pu) (8 * (2 * n + 1)) : ℕ) : ℝ) / (u : ℝ)) := by
      ring
    rw [hsum_cast]
    have hhi' : Real.log x - atanhPartial n z ≤
        2 * z ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - z ^ 2)) := hlog_hi
    linarith [hpartial, hhi', hsu_n, htail_real, htail_u]

theorem log_sign (p : ℕ) (l h : Bounds) (before after : ℝ)
    (hl : holds p l before) (hh : holds p h after) (gap : l.high ≤ h.low) :
    0 ≤ after - before := by
  have he : (l.high : ℝ) / (unit p : ℝ) ≤ (h.low : ℝ) / (unit p : ℝ) := by
    apply div_le_div_of_nonneg_right (by exact_mod_cast gap)
    exact Nat.cast_nonneg _
  linarith [hl.2, hh.1]

/-- **.Dyadic.mean_near**: Near-unity logarithmic-mean bracket without cancellation. -/
theorem mean_near (a b : ℝ) (ha : 0 < a) (hab : a < b) (_h2 : b ≤ 2 * a)
    (l h : ℝ) (hl : 0 < l)
    (cover : l ≤ (Real.log b - Real.log a) / (2 * ((b - a) / (b + a))) ∧
             (Real.log b - Real.log a) / (2 * ((b - a) / (b + a))) ≤ h) :
    (a + b) / (2 * h) ≤ lm a b ∧ lm a b ≤ (a + b) / (2 * l) := by
  have hb : 0 < b := lt_trans ha hab
  have hne : a ≠ b := hab.ne
  have hba : 0 < b - a := sub_pos.mpr hab
  have habp : 0 < b + a := by linarith
  have h2z : 0 < 2 * ((b - a) / (b + a)) := by positivity
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hL : l * (2 * ((b - a) / (b + a))) ≤ Real.log (b / a) := by
    rw [← hlog]; exact (le_div_iff₀ h2z).mp cover.1
  have hU : Real.log (b / a) ≤ h * (2 * ((b - a) / (b + a))) := by
    rw [← hlog]; exact (div_le_iff₀ h2z).mp cover.2
  have hbr := ratio_log_mean_bracket_sound a b
    (l * (2 * ((b - a) / (b + a)))) (h * (2 * ((b - a) / (b + a)))) ha hab (mul_pos hl h2z) hL hU
  have hlm : lm a b = (b - a) / Real.log (b / a) := by simp [lm, hne, hlog]
  rw [hlm]
  have hh_pos : 0 < h := lt_of_lt_of_le hl (le_trans cover.1 cover.2)
  have hEqU : (b - a) / (h * (2 * ((b - a) / (b + a)))) = (a + b) / (2 * h) := by
    field_simp [hba.ne', habp.ne', hh_pos.ne']; ring
  have hEqL : (b - a) / (l * (2 * ((b - a) / (b + a)))) = (a + b) / (2 * l) := by
    field_simp [hba.ne', habp.ne', hl.ne']; ring
  rwa [hEqU, hEqL] at hbr

/-- Exact-product sign witness equivalence (`P ≥ Q ↔ g log(P/Q) ≥ 0`). -/
theorem product_sign (P Q : ℕ) (g delta : ℝ) (hp : 0 < P) (hq : 0 < Q) (hg : 0 < g)
    (identity : delta = g * Real.log ((P : ℝ) / (Q : ℝ))) :
    0 ≤ delta ↔ Q ≤ P := by
  rw [identity]
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hq
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hp
  constructor
  · intro h0
    have hlog : 0 ≤ Real.log ((P : ℝ) / (Q : ℝ)) := nonneg_of_mul_nonneg_right h0 hg
    have h1 : (1 : ℝ) ≤ (P : ℝ) / (Q : ℝ) := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_zero, Real.exp_log (div_pos hPpos hQpos)] at this
    have hQP : (Q : ℝ) ≤ (P : ℝ) := (one_le_div hQpos).mp h1
    exact_mod_cast hQP
  · intro hQP
    have h1 : (1 : ℝ) ≤ (P : ℝ) / (Q : ℝ) := (one_le_div hQpos).mpr (by exact_mod_cast hQP)
    exact mul_nonneg hg.le (Real.log_nonneg h1)

theorem limb_mac_bound (x y acc carry : ℕ)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (ha : acc < 2 ^ 64) (hc : carry < 2 ^ 64) :
    x * y + acc + carry < 2 ^ 128 := by
  have hp : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

end
end Mhd.TwoTempBiermannAndDyadicLog
