import Mhd.Kyp.Hall.Locality.RateClassification

/-!
# Harmonic cost and the frequency quartic

The squared temporal frequency in units of the spatial frequency is
`1 - s*t`. The control cost depends affinely on the normalized squared
rate. Minimizing over the last coordinate gives a quartic in t.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open Real

def scale (s l : ℝ) := 32/147*(l*s^2)^2

def cost (s t g y : ℝ) :=
  s^2*(-(1-s*t)-1+7/5*(t^2+(1-s*t)*y^2)) +
    49/10*g*((1-s*t)*(s+t+y)^2+((1-s*t)*y+t)^2)

def quartic (s t g : ℝ) :=
  343*g^2*(s*t+t^2-1)^2 -
    14*g*(7*s^3*t+19*s^2*t^2-7*s^2+14*s*t^3-34*s*t-28*t^2+20) +
    4*s^2*(5*s*t+7*t^2-10)

def slope (s t g : ℝ) :=
  686*g^2*(s*t+t^2-1)*(s+2*t) -
    14*g*(7*s^3+38*s^2*t+42*s*t^2-34*s-56*t) + 4*s^2*(5*s+14*t)

def weight (s t g : ℝ) := 7/5*s^2+49/10*g*(2-s*t)
def linear (s t g : ℝ) := 49/10*g*(s+2*t)

variable {s l t g G : ℝ}

theorem scale_pos (hs : 0 < s) (hl : 0 < l) : 0 < scale s l := by
  unfold scale
  positivity

theorem weight_pos (hs : 0 < s) (ht : s*t < 1) (hg : 0 ≤ g) : 0 < weight s t g := by
  have : 0 < 2-s*t := by linarith
  unfold weight
  positivity

theorem complete (s t g y : ℝ) :
    weight s t g * cost s t g y =
      (1-s*t)*(weight s t g*y + linear s t g)^2 + 7*s^2/100*quartic s t g := by
  unfold weight cost linear quartic
  ring

private theorem vertex {a b q k p : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hq : 0 ≤ q) (hk : 0 < k)
    (h : ∀ y, a*f y = q*(a*y+b)^2+k*p) :
    (0 ≤ p ↔ ∀ y, 0 ≤ f y) ∧ (0 < p ↔ ∀ y, 0 < f y) := by
  have he : a*f (-b/a) = k*p := by
    rw [h,mul_div_cancel₀ _ ha.ne']
    ring
  constructor
  · constructor
    · intro hp y
      apply nonneg_of_mul_nonneg_right _ ha
      rw [h]
      positivity
    · intro hf
      exact nonneg_of_mul_nonneg_right (he ▸ mul_nonneg ha.le (hf _) : 0 ≤ k*p) hk
  constructor
  · intro hp y
    apply pos_of_mul_pos_right _ ha.le
    rw [h]
    positivity
  · intro hf
    exact pos_of_mul_pos_right (he ▸ mul_pos ha (hf _) : 0 < k*p) hk.le

theorem quartic_iff (hs : 0 < s) (ht : s*t < 1) (hg : 0 ≤ g) :
    (0 ≤ quartic s t g ↔ ∀ y, 0 ≤ cost s t g y) ∧
    (0 < quartic s t g ↔ ∀ y, 0 < cost s t g y) :=
  vertex (weight_pos hs ht hg) (sub_nonneg.mpr ht.le) (by positivity) (complete s t g)

theorem cost_mono (ht : s*t < 1) (h : g ≤ G) (y : ℝ) :
    cost s t g y ≤ cost s t G y := by
  have := sub_pos.mpr ht
  unfold cost
  gcongr

/-- A zero-input harmonic has positive supply, so any zero-cost
harmonic at a feasible budget becomes strictly positive above it. -/
theorem cost_strict (hs : 0 < s) (ht : s*t < 1) (h : g < G)
    {y : ℝ} (hc : 0 ≤ cost s t g y) : 0 < cost s t G y := by
  let q := 1-s*t
  have hq : 0 < q := sub_pos.mpr ht
  by_cases hz : q*(s+t+y)^2+(q*y+t)^2 = 0
  · have e₁ : s+t+y = 0 := by
      by_contra hn
      exact (add_pos_of_pos_of_nonneg (mul_pos hq (sq_pos_of_ne_zero hn))
        (sq_nonneg (q*y+t))).ne' hz
    have e₂ : q*y+t = 0 := by simpa [e₁] using hz
    have hy : t*y = -1 := by
      apply mul_left_cancel₀ hs.ne'
      unfold q at e₂
      linarith only [e₁,e₂]
    have e : t^2+q*y^2 = 1+q := by
      have h₁ : t^2 = q := by unfold q; linarith only [hy,congrArg (· * t) e₁]
      linarith only [h₁,hy,congrArg (· * y) e₂]
    unfold cost
    rw [hz,e]
    change 0 < s^2*(-q-1+7/5*(1+q)) + _ * 0
    rw [mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos hs) (by linarith)
  have hp : 0 < q*(s+t+y)^2+(q*y+t)^2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  apply lt_of_le_of_lt hc
  unfold cost
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left h (by norm_num)) hp) _

theorem harmonic {m : ℕ} (hm : 3 ≤ m) (hl : l ∈ weakRates m)
    (ht : sin (π/m)*t < 1) (y : ℝ) :
    0 ≤ cost (sin (π/m)) t (scale (sin (π/m)) l) y := by
  obtain ⟨_,inst,c,B,hs,hw⟩ := hl
  obtain ⟨f,hf,he,hd⟩ := dark_wave hm
  have hp := sq_pos_of_pos (gap_pos hm)
  have hb := hw.harmonic_bound hs hf hp he (hd c) _ (-sin (π/m)*y) ht.le
  apply nonneg_of_mul_nonneg_right _ hp
  unfold cost scale
  dsimp only at hb
  linarith only [hb]

theorem necessary {m : ℕ} (hm : 3 ≤ m) (hl : l ∈ weakRates m)
    (ht : sin (π/m)*t < 1) :
    0 ≤ quartic (sin (π/m)) t (scale (sin (π/m)) l) :=
  (quartic_iff (gap_pos hm) ht (scale_pos (gap_pos hm) hl.1).le).1.mpr (harmonic hm hl ht)

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
