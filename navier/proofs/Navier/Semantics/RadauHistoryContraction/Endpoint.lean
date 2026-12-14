import Navier.Semantics.MultirateWork
import Navier.Semantics.RadauHistoryContraction.Shift

/-! Elimination of the forced two-stage Radau IIA tableau and composition of the
two fine half steps. The evaluation fractions come from the existing ratio-two clocks. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

def denominator (s : ℝ) : ℝ := 3 + 4*s + 2*s^2
def rho (s : ℝ) : ℝ := (3-2*s) / denominator s
def q₁ (s : ℝ) : ℝ := 9*s / (4 * denominator s)
def q₂ (s : ℝ) : ℝ := s*(4*s+3) / (4 * denominator s)
def mass (s : ℝ) : ℝ := s*(3+s) / denominator s

theorem denominator_pos {s : ℝ} (hs : 0 ≤ s) : 0 < denominator s := by
  unfold denominator
  positivity

theorem mass_eq_sum {s : ℝ} (hs : 0 ≤ s) : mass s = q₁ s + q₂ s := by
  unfold mass q₁ q₂
  field_simp [(denominator_pos hs).ne']
  ring

theorem rho_eq {s : ℝ} (hs : 0 ≤ s) : rho s = 1 - 2*mass s := by
  unfold rho mass
  field_simp [(denominator_pos hs).ne']
  unfold denominator
  ring

theorem local_weights {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1/64) :
    0 ≤ rho s ∧ rho s ≤ 1 ∧ 1-2*s ≤ rho s ∧
    0 ≤ q₁ s ∧ 0 ≤ q₂ s ∧ s*(1-2*s) ≤ mass s ∧ mass s ≤ s := by
  have hd := denominator_pos hs
  have h₁ : 0 ≤ q₁ s := by unfold q₁; positivity
  have h₂ : 0 ≤ q₂ s := by unfold q₂; positivity
  have hQ : 0 ≤ mass s := (mass_eq_sum hs).symm ▸ add_nonneg h₁ h₂
  have hlo : s*(1-2*s) ≤ mass s := by
    rw [mass, le_div_iff₀ hd]
    unfold denominator
    nlinarith [sq_nonneg s, pow_nonneg hs 3, sq_nonneg (s^2)]
  have hhi : mass s ≤ s := by
    rw [mass, div_le_iff₀ hd]
    unfold denominator
    nlinarith [sq_nonneg s, pow_nonneg hs 3]
  rw [rho_eq hs]
  exact ⟨by linarith, by linarith, by linarith, h₁, h₂, hlo, hhi⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The actual stage equations for the local vector field `-2y + v`.
The second row is the accepted endpoint by stiff accuracy. -/
def ForcedStages (s : ℝ) (x v₁ v₂ y₁ y₂ : E) : Prop :=
  y₁ = x + s • ((5/12 : ℝ) • ((-2 : ℝ) • y₁ + v₁) -
    (1/12 : ℝ) • ((-2 : ℝ) • y₂ + v₂)) ∧
  y₂ = x + s • ((3/4 : ℝ) • ((-2 : ℝ) • y₁ + v₁) +
    (1/4 : ℝ) • ((-2 : ℝ) • y₂ + v₂))

def firstStage (s : ℝ) (x v₁ v₂ : E) : E :=
  ((3+2*s)/denominator s) • x + (s*(5+4*s)/(4*denominator s)) • v₁ -
    (s/(4*denominator s)) • v₂

def localEndpoint (s : ℝ) (x v₁ v₂ : E) : E :=
  rho s • x + q₁ s • v₁ + q₂ s • v₂

/-- Both stages are uniquely determined for every nonnegative length, with the
forcing allowed to differ between the two collocation nodes. -/
theorem forcedStages_iff {s : ℝ} (hs : 0 ≤ s) (x v₁ v₂ y₁ y₂ : E) :
    ForcedStages s x v₁ v₂ y₁ y₂ ↔
      y₁ = firstStage s x v₁ v₂ ∧ y₂ = localEndpoint s x v₁ v₂ := by
  have hd := (denominator_pos hs).ne'
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · unfold firstStage
      linear_combination (norm := (match_scalars <;> field_simp [hd] <;> unfold denominator <;> ring))
        ((3+3*s/2)/denominator s) • h₁ + (s/(2*denominator s)) • h₂
    · unfold localEndpoint rho q₁ q₂
      linear_combination (norm := (match_scalars <;> field_simp [hd] <;> unfold denominator <;> ring))
        (-(9*s)/(2*denominator s)) • h₁ + ((3+5*s/2)/denominator s) • h₂
  · rintro ⟨rfl, rfl⟩
    constructor <;> unfold firstStage localEndpoint rho q₁ q₂ <;>
      match_scalars <;> field_simp [hd] <;> unfold denominator <;> ring

theorem forcedStages_unique {s : ℝ} (hs : 0 ≤ s) (x v₁ v₂ : E) :
    ∃! y : E × E, ForcedStages s x v₁ v₂ y.1 y.2 := by
  refine ⟨(firstStage s x v₁ v₂, localEndpoint s x v₁ v₂), ?_, ?_⟩
  · exact (forcedStages_iff hs _ _ _ _ _).2 ⟨rfl, rfl⟩
  · intro y hy
    obtain ⟨a, b⟩ := (forcedStages_iff hs _ _ _ _ _).1 hy
    exact Prod.ext a b

def alpha (θ : ℝ) : ℝ := θ*(θ+3)/2
def beta (θ : ℝ) : ℝ := θ*(θ+1)/2

def frozen (θ : ℝ) (current recent older : E) : E :=
  current + alpha θ • recent - beta θ • older

/-- Rewriting the Lagrange polynomial on the three frozen macro samples in
first-difference coordinates. -/
theorem frozen_from_samples (θ : ℝ) (a b c : E) :
    frozen θ a (a-b) (b-c) =
      ((θ+1)*(θ+2)/2) • a - (θ*(θ+2)) • b + (θ*(θ+1)/2) • c := by
  unfold frozen alpha beta
  module

theorem predictor_bounds {θ : ℝ} (hl : 0 ≤ θ) (hr : θ ≤ 1) :
    0 ≤ alpha θ ∧ alpha θ ≤ 2 ∧ 0 ≤ beta θ ∧ beta θ ≤ 1 := by
  unfold alpha beta
  have hθ := mul_nonneg hl (sub_nonneg.mpr hr)
  exact ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

/-- Effective endpoint weights after applying the frozen predictor.
`mass` is the response to a constant input. The older difference enters with a minus sign. -/
structure Row where
  decay : ℝ
  mass : ℝ
  recent : ℝ
  older : ℝ

def localRow (s θ₁ θ₂ : ℝ) : Row :=
  ⟨rho s, mass s, q₁ s * alpha θ₁ + q₂ s * alpha θ₂,
    q₁ s * beta θ₁ + q₂ s * beta θ₂⟩

def Row.thenStep (a b : Row) : Row :=
  ⟨b.decay*a.decay, b.decay*a.mass + b.mass,
    b.decay*a.recent + b.recent, b.decay*a.older + b.older⟩

def Row.eval (r : Row) (x current recent older : E) : E :=
  r.decay • x + r.mass • current + r.recent • recent - r.older • older

theorem localRow_eval {s : ℝ} (hs : 0 ≤ s) (θ₁ θ₂ : ℝ) (x u d e : E) :
    (localRow s θ₁ θ₂).eval x u d e =
      localEndpoint s x (frozen θ₁ u d e) (frozen θ₂ u d e) := by
  unfold Row.eval localRow localEndpoint frozen
  rw [mass_eq_sum hs]
  module

theorem Row.thenStep_eval (a b : Row) (x u d e : E) :
    (a.thenStep b).eval x u d e = b.eval (a.eval x u d e) u d e := by
  unfold Row.thenStep Row.eval
  module

def coarseNode (i : Fin 2) : ℝ := (MultirateWork.radauFullAtNodes.time i : ℚ)
def fineNode (i : Fin 4) : ℝ := (MultirateWork.radauHalvesAtNodes.time i : ℚ)

theorem coarseNode_interval (i : Fin 2) : 0 ≤ coarseNode i ∧ coarseNode i ≤ 1 := by
  have h : 0 ≤ MultirateWork.radauFullAtNodes.time i ∧
      MultirateWork.radauFullAtNodes.time i ≤ 1 := by fin_cases i <;> decide +kernel
  unfold coarseNode
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem fineNode_interval (i : Fin 4) : 0 ≤ fineNode i ∧ fineNode i ≤ 1 := by
  have h : 0 ≤ MultirateWork.radauHalvesAtNodes.time i ∧
      MultirateWork.radauHalvesAtNodes.time i ≤ 1 := by fin_cases i <;> decide +kernel
  unfold fineNode
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

def coarseRow (h : ℝ) : Row := localRow h (coarseNode 0) (coarseNode 1)

def fineRow (h : ℝ) : Row :=
  (localRow (h/2) (fineNode 0) (fineNode 1)).thenStep
    (localRow (h/2) (fineNode 2) (fineNode 3))

structure RowBounds (h : ℝ) (r : Row) : Prop where
  decay_nonneg : 0 ≤ r.decay
  decay_eq : r.decay = 1-2*r.mass
  mass_nonneg : 0 ≤ r.mass
  mass_lower : h*(1-2*h) ≤ r.mass
  mass_upper : r.mass ≤ h
  recent_nonneg : 0 ≤ r.recent
  recent_upper : r.recent ≤ 2*r.mass
  older_nonneg : 0 ≤ r.older
  older_upper : r.older ≤ r.mass

theorem localRow_bounds {s θ₁ θ₂ : ℝ} (hs : 0 ≤ s) (small : s ≤ 1/64)
    (h₁ : 0 ≤ θ₁ ∧ θ₁ ≤ 1) (h₂ : 0 ≤ θ₂ ∧ θ₂ ≤ 1) :
    RowBounds s (localRow s θ₁ θ₂) := by
  obtain ⟨hr, _, _, hq₁, hq₂, hlo, hhi⟩ := local_weights hs small
  obtain ⟨ha, ha', hb, hb'⟩ := predictor_bounds h₁.1 h₁.2
  obtain ⟨hc, hc', hd, hd'⟩ := predictor_bounds h₂.1 h₂.2
  have hQ : 0 ≤ mass s := (mass_eq_sum hs).symm ▸ add_nonneg hq₁ hq₂
  refine ⟨hr, rho_eq hs, hQ, hlo, hhi,
    add_nonneg (mul_nonneg hq₁ ha) (mul_nonneg hq₂ hc), ?_,
    add_nonneg (mul_nonneg hq₁ hb) (mul_nonneg hq₂ hd), ?_⟩
  · change q₁ s * alpha θ₁ + q₂ s * alpha θ₂ ≤ 2 * mass s
    rw [mass_eq_sum hs]
    linarith only [mul_le_mul_of_nonneg_left ha' hq₁, mul_le_mul_of_nonneg_left hc' hq₂]
  · change q₁ s * beta θ₁ + q₂ s * beta θ₂ ≤ mass s
    rw [mass_eq_sum hs]
    linarith only [mul_le_mul_of_nonneg_left hb' hq₁, mul_le_mul_of_nonneg_left hd' hq₂]

theorem coarseRow_bounds {h : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1/64) :
    RowBounds h (coarseRow h) :=
  localRow_bounds hh hs (coarseNode_interval _) (coarseNode_interval _)

theorem fineRow_bounds {h : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1/64) :
    RowBounds h (fineRow h) := by
  have he : 0 ≤ h/2 := by linarith
  have hsmall : h/2 ≤ 1/64 := by linarith
  have a := localRow_bounds he hsmall (fineNode_interval 0) (fineNode_interval 1)
  have b := localRow_bounds he hsmall (fineNode_interval 2) (fineNode_interval 3)
  obtain ⟨hr, hr', hrl, _, _, hlo, hhi⟩ := local_weights he hsmall
  have hQ : 0 ≤ mass (h/2) := a.mass_nonneg
  refine ⟨mul_nonneg hr hr, ?_, add_nonneg (mul_nonneg hr hQ) hQ, ?_, ?_,
    add_nonneg (mul_nonneg hr a.recent_nonneg) b.recent_nonneg, ?_,
    add_nonneg (mul_nonneg hr a.older_nonneg) b.older_nonneg, ?_⟩
  · change rho _ * rho _ = 1-2*(rho _ * mass _ + mass _)
    rw [rho_eq he]
    ring
  · change h*(1-2*h) ≤ rho (h/2)*mass (h/2) + mass (h/2)
    have hprod := mul_le_mul (show 2-h ≤ 1+rho (h/2) by linarith)
      hlo (mul_nonneg he (by linarith)) (by linarith : 0 ≤ 1+rho (h/2))
    nlinarith [sq_nonneg h, pow_nonneg hh 3]
  · change rho (h/2)*mass (h/2) + mass (h/2) ≤ h
    linarith only [mul_le_mul_of_nonneg_right hr' hQ, hhi]
  · exact (add_le_add (mul_le_mul_of_nonneg_left a.recent_upper hr) b.recent_upper).trans_eq
      (by change _ = 2*(rho (h/2)*mass (h/2)+mass (h/2)); dsimp [localRow]; ring)
  · exact add_le_add (mul_le_mul_of_nonneg_left a.older_upper hr) b.older_upper

end
end Navier.Semantics.RadauHistoryContraction
