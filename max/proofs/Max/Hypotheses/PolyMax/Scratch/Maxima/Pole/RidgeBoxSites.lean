import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExampleSites
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxValid

/-! # Exact interpretation of the numerical bounds for the six sites -/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxSites

open Set RidgeBoxPlane RidgeExampleData RidgeBoxRange RidgeBoxTest RidgeBoxValid

set_option autoImplicit false
noncomputable section

/-- The exact configuration tested by the interval algorithm. -/
def source (i : Fin 6) : Site ℝ := ⟨a i, c i, q i⟩

private theorem scale_q (i : Fin 6) :
    (q i * scale) ^ 2 = (wl i * scale) ^ 2 * sep (-δ) 0 (a i) (c i) ^ 3 := by
  rw [q, left, p, sites, ← dist_sq]
  ring

private theorem q_neg {i : Fin 6} {P : Band} (hq : q i < 0) (h : P.hi ≤ 0)
    (hl : (wl i * scale) ^ 2 * sep (-δ) 0 (a i) (c i) ^ 3 ≤ (P.lo : ℝ) ^ 2)
    (hu : (P.hi : ℝ) ^ 2 ≤ (wl i * scale) ^ 2 * sep (-δ) 0 (a i) (c i) ^ 3)
    (hle : P.lo ≤ P.hi) : Covers P (q i) := by
  have hs := (mul_neg_of_neg_of_pos hq scale_real).le
  have hhi : (P.hi : ℝ) ≤ 0 := by exact_mod_cast h
  have hlo : (P.lo : ℝ) ≤ 0 := by exact_mod_cast hle.trans h
  rw [← scale_q] at hl hu
  constructor
  · apply neg_le_neg_iff.mp
    apply (sq_le_sq₀ (neg_nonneg.mpr hs) (neg_nonneg.mpr hlo)).mp
    simpa only [neg_sq] using hl
  · apply neg_le_neg_iff.mp
    apply (sq_le_sq₀ (neg_nonneg.mpr hhi) (neg_nonneg.mpr hs)).mp
    simpa only [neg_sq] using hu

private theorem q_pos {i : Fin 6} {P : Band} (hq : 0 < q i) (h : 0 ≤ P.lo)
    (hl : (P.lo : ℝ) ^ 2 ≤ (wl i * scale) ^ 2 * sep (-δ) 0 (a i) (c i) ^ 3)
    (hu : (wl i * scale) ^ 2 * sep (-δ) 0 (a i) (c i) ^ 3 ≤ (P.hi : ℝ) ^ 2)
    (hle : P.lo ≤ P.hi) : Covers P (q i) := by
  have hs := (mul_pos hq scale_real).le
  have hlo : (0 : ℝ) ≤ P.lo := by exact_mod_cast h
  have hhi : (0 : ℝ) ≤ P.hi := by exact_mod_cast h.trans hle
  rw [← scale_q] at hl hu
  exact ⟨(sq_le_sq₀ hlo hs).mp hl, (sq_le_sq₀ hs hhi).mp hu⟩

set_option maxHeartbeats 2000000 in
theorem fit (i : Fin 6) : Fits (data i) (source i) := by
  constructor
  · fin_cases i <;> norm_num [data, source, a, Covers, bracket, scale]
  · fin_cases i <;> norm_num [data, source, c, Covers, bracket, scale]
  change Covers _ (q i)
  fin_cases i
  · apply q_neg RidgeExampleSites.q_left <;>
      norm_num [data, bracket, scale, wl, numerator, denom, pack, sep, a, c, δ]
  · apply q_neg RidgeExampleSites.q_right <;>
      norm_num [data, bracket, scale, wl, numerator, denom, pack, sep, a, c, δ]
  all_goals
    apply q_pos (RidgeExampleSites.positive _ (by decide) (by decide)) <;>
      norm_num [data, bracket, scale, wl, numerator, denom, pack, sep, a, c, δ]

def X : Set ℝ := Icc (-δ) (3 / 8)
def Y : Set ℝ := Icc (-(3 / 32)) (3 / 32)

variable {x y : ℝ}

theorem estimates (hx : x ∈ X) (hy : y ∈ Y) : Bounds source x y :=
  bounds fit hx hy

theorem first_pos (hx : x ∈ X) : 0 < x - a 2 := by
  rw [show a 2 = -31163078117 / 28270034944 from rfl]
  have hl := hx.1
  norm_num [δ] at hl
  linarith

theorem away (hx : x ∈ X) (y : ℝ) (i : Fin 6) : pt x y ≠ p i := by
  intro eq
  have h : x = a i := (pt_eq.mp eq).1
  have h' : a i ∈ X := h ▸ hx
  fin_cases i <;> norm_num [X, δ, a] at h'

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxSites
