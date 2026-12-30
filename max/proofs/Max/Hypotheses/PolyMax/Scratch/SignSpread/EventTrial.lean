import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventDegree

/-! # One polynomial for all candidate singularities in a chart

A relative inverse cube approximant gives an inverse fifth power
approximant after cubing and multiplying by the fourth power of
distance. All sites share one positive denominator on the chart.
The approximation concerns the two physical expressions separately,
without differentiating a polynomial surrogate for the force.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTrial

open Conditioned Parabolic Packing.Charts EventModel

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {c : Chart Space} {P : Polynomial ℝ} {x : Space}
  {p : Fin n → Space} {ε : ℝ}

def trial (c : Chart Space) (P : Polynomial ℝ) (p : Fin n → Space) (x : Space) :=
  fun j => r2 x (p j)^2 * kernel c P (p j) x ^ 3

def Near (p : Fin n → Space) (x : Space) (w : Fin n → ℝ) (η : ℝ) :=
  ∀ j, |dist x (p j)^5 * w j - 1| ≤ η

private theorem cube {a : ℝ} (e : |a - 1| ≤ ε) (small : ε ≤ 1) :
    |a^3 - 1| ≤ 7*ε := by
  have b := abs_le.mp e
  have pos : 0 ≤ a := by linarith
  have le : a ≤ 2 := by linarith
  rw [show a^3 - 1 = (a^2+a+1)*(a-1) by ring,abs_mul]
  refine mul_le_mul ?_ e (abs_nonneg _) (by norm_num)
  rw [abs_of_nonneg (by positivity)]
  nlinarith

theorem accurate (h : ∀ z : ℝ, 1/8 ≤ z → z ≤ 12 → |(Real.sqrt z)^3 * P.eval z - 1| ≤ ε)
    (small : ε ≤ 1) (g : Domain p c x) : Near p x (trial c P p x) (7*ε) := by
  intro j
  let d := dist x (p j)
  let R := c.scaleAt (p j) x
  obtain ⟨pos,lo,hi⟩ := g.bounds j
  change 0 < R at pos
  change 3/8 ≤ d/R at lo
  change d/R ≤ 10/3 at hi
  have hd : 0 < d := dist_pos.mpr (g.away j)
  have lower : 1/8 ≤ (d/R)^2 := le_trans (by norm_num : (1:ℝ)/8 ≤ (3/8)^2)
    (pow_le_pow_left₀ (by norm_num) lo 2)
  have upper : (d/R)^2 ≤ 12 := le_trans
    (pow_le_pow_left₀ (by positivity : 0 ≤ d/R) hi 2) (by norm_num)
  have err := h _ lower upper
  rw [Real.sqrt_sq (by positivity : 0 ≤ d/R),div_pow] at err
  have eq : d^5 * trial c P p x j = (d^3 / R^3 * P.eval ((d/R)^2))^3 := by
    change d^5 * ((d^2)^2 * (P.eval ((d/R)^2) / R^3)^3) = _
    ring
  rw [eq]
  exact cube err small

theorem cleared (c : Chart Space) (p : Fin n → Space) (deg : P.natDegree ≤ m) (j : Fin n) :
    Degree (24*m+32) (fun z =>
      multiplier c m (point c.center z)^3 * trial c P p (point c.center z) j) := by
  have a := ((Degree.dist_sq c.center (p j)).pow 2).mul ((degree_kernel c P deg (p j)).pow 3)
  refine (a.mono (by omega)).congr fun z => ?_
  unfold trial r2
  ring

theorem test (c : Chart Space) (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (δ : ℝ) (L : ℕ) :
    ∃ Q : MvPolynomial Axis ℝ, Q.totalDegree ≤ 25920*(L+1)+264 ∧
      ∀ z : Parameter, let y := point c.center z
        Domain p c y → ∃ w, Near p y w (7*((2:ℝ)^L)⁻¹) ∧
          (0 < MvPolynomial.eval z Q ↔ 0 < score p q i y w δ) := by
  obtain ⟨P,deg,err⟩ := approximate_degree L
  let m := 180*(L+1)
  let w (z : Parameter) (j) :=
    multiplier c m (point c.center z)^3 * trial c P p (point c.center z) j
  obtain ⟨Q,b,ev⟩ := EventDegree.polynomial c.center p q i w δ (cleared c p deg)
  refine ⟨Q,b.trans (by omega),?_⟩
  intro z y g
  have e : ((2:ℝ)^L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine ⟨_,accurate err e g,?_⟩
  have pos : 0 < (multiplier c m y^3)^6 := by
    unfold multiplier
    have := g.radial
    positivity
  rw [ev]
  change 0 < score p q i y (fun j => multiplier c m y^3 * trial c P p y j) δ ↔ _
  rw [EventModel.scale p q i y (trial c P p y) (multiplier c m y^3),mul_pos_iff_of_pos_left pos]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTrial
