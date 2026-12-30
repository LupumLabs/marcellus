import Mhd.Bridges.CoupledArithmetic

/-! Equal viscosity and magnetic diffusivity preserve circular eigenmodes. -/

namespace Mhd.Waves

open Aeneas.Std Result
open Mhd.Generated.CoupledArithmetic
open Mhd.CoupledArithmetic

set_option autoImplicit false
noncomputable section

/-- The phase convention is Bx + i By with positive spatial wavenumber. -/
def Mode (a h ω r : ℝ) : Prop := ω * r = a ∧ ω = a * r + h

theorem signed_modes (a h : ℝ) (ha : a ≠ 0) :
    let p := frequency a h
    let m := -frequency a (-h)
    0 < p ∧ m < 0 ∧ Mode a h p (a / p) ∧ Mode a h m (a / m) := by
  obtain ⟨hp, hpa, hpb⟩ := circular_mode a h ha
  obtain ⟨hm, hma, hmb⟩ := circular_mode a (-h) ha
  dsimp only at *
  rw [neg_div] at hpa hpb hma hmb
  rw [div_neg]
  unfold Mode
  exact ⟨hp, neg_neg_of_pos hm, ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

def denom (d t : ℝ) := (1 + d) ^ 2 + t ^ 2
def re (d t : ℝ) := (1 - d ^ 2 - t ^ 2) / denom d t
def im (d t : ℝ) := 2 * t / denom d t

private theorem positive (d t : ℝ) (hd : 0 ≤ d) : 0 < denom d t := by
  unfold denom
  positivity

/-- The two real components of an unnormalized complex midpoint. -/
def Midpoint (D d t x u v : ℝ) : Prop :=
    denom d t * u = D * (1 + d) * x ∧ denom d t * v = D * t * x

/-- The extracted block inverse with equal diagonal damping, on either
    circular mode. The transverse quarter turn acts as multiplication by i. -/
theorem damped_inverse (a h ω r dt d : ℝ) (mode : Mode a h ω r) (hd : 0 ≤ d) :
    ∃ n, inverse realOps (1 + d) (1 + d) (dt * a) (dt * h) = ok n ∧
      0 < n.denominator ∧
      Midpoint n.denominator d (dt * ω) r (n.u_diag * r - n.ub_spin) (n.ub_diag - n.u_spin * r) ∧
      Midpoint n.denominator d (dt * ω) 1 (n.b_diag - n.ub_spin * r) (n.ub_diag * r + n.b_spin) := by
  have hp : 0 < 1 + d := by positivity
  obtain ⟨n, hn, hn'⟩ := inverse_spec (1 + d) (1 + d) (dt * a) (dt * h) hp hp
  refine ⟨n, hn, hn'.1, ?_⟩
  simp only [inverse, realOps, bind_tc_ok, Result.ok.injEq] at hn
  subst n
  obtain ⟨ha, hh⟩ := mode
  rw [show h = ω - a * r by linarith, ← ha]
  unfold Midpoint denom
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem midpoint_equations (D d t x u v : ℝ) (hD : 0 < D) (hd : 0 ≤ d)
    (hm : Midpoint D d t x u v) :
    2 * u / D - x = x * re d t ∧ 2 * v / D = x * im d t := by
  have hp := positive d t hd
  have hu := (eq_div_iff hp.ne').2 ((mul_comm _ _).trans hm.1)
  have hv := (eq_div_iff hp.ne').2 ((mul_comm _ _).trans hm.2)
  rw [hu, hv]
  unfold re im
  constructor <;> field_simp
  unfold denom
  ring

/-- The same factor multiplies energy and the signed axial helicity. -/
theorem gain (d t : ℝ) (hd : 0 ≤ d) :
    re d t ^ 2 + im d t ^ 2 = ((1 - d) ^ 2 + t ^ 2) / denom d t ∧
    re d t ^ 2 + im d t ^ 2 ≤ 1 := by
  have hp := positive d t hd
  have he : re d t ^ 2 + im d t ^ 2 = ((1 - d) ^ 2 + t ^ 2) / denom d t := by
    unfold re im
    field_simp
    unfold denom
    ring
  refine ⟨he, ?_⟩
  rw [he, div_le_iff₀ hp]
  unfold denom
  linarith

/-- Loss of squared amplitude equals four times the half-step damping
    times the squared norm of the midpoint. -/
theorem midpoint_loss (d t : ℝ) (hd : 0 ≤ d) :
    1 - (re d t ^ 2 + im d t ^ 2) =
      4 * d * (((1 + re d t) / 2) ^ 2 + (im d t / 2) ^ 2) := by
  have hp := positive d t hd
  unfold re im
  field_simp
  unfold denom
  ring

theorem signed_phase (d t : ℝ) (hd : 0 ≤ d) :
    (0 < im d t ↔ 0 < t) ∧ (im d t < 0 ↔ t < 0) := by
  unfold im
  have hp := positive d t hd
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> constructor <;> intro h <;> linarith

/-- On each layer suppose (x,y) advances by (c,s) on the unit circle.
    Half the cotangent of the half-angle is s / (2(1-c)). -/
def potential (q x y : ℝ) : ℝ × ℝ := (-q * x - y / 2, -q * y + x / 2)

theorem helicity_layer (c s x y : ℝ) (hc : c ≠ 1) (h : c ^ 2 + s ^ 2 = 1) :
    let q := s / (2 * (1 - c))
    let a := potential q x y
    let b := potential q (c * x - s * y) (s * x + c * y)
    b = (a.1 + y, a.2 - x) ∧ a.1 * x + a.2 * y = -q * (x ^ 2 + y ^ 2) := by
  have hn : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  simp only [potential, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · field_simp
    linarith [congrArg (· * y) h]
  · field_simp
    linarith [congrArg (· * x) h]
  · ring

end
end Mhd.Waves
