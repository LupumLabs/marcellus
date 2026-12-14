import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Both signs of the second variation on the balanced simplex -/

namespace Max.Hypotheses.Electrostatics.Balanced

open Filter Topology

set_option autoImplicit false

noncomputable section

abbrev Quad := Fin 4 → ℝ

def mass (z : Quad) : ℝ := z 0 + z 1 + z 2 + z 3

def J (z : Quad) : ℝ :=
  z 0 ^ (-3 / 2 : ℝ) + z 1 ^ (-3 / 2 : ℝ) -
  z 2 ^ (-3 / 2 : ℝ) - z 3 ^ (-3 / 2 : ℝ)

structure OnSurface (z : Quad) : Prop where
  pos : ∀ i, 0 < z i
  normalized : mass z = 1
  balance : J z = 0

def u (x : ℝ) : ℝ := x ^ (-5 / 2 : ℝ)

def w (x : ℝ) : ℝ := x ^ (-7 / 2 : ℝ)

def first (z v : Quad) : ℝ :=
  -3 / 2 * (u (z 0) * v 0 + u (z 1) * v 1 - u (z 2) * v 2 - u (z 3) * v 3)

def second (z v : Quad) : ℝ :=
  15 / 4 * (w (z 0) * v 0 ^ 2 + w (z 1) * v 1 ^ 2 -
    w (z 2) * v 2 ^ 2 - w (z 3) * v 3 ^ 2)

def Tangent (z v : Quad) : Prop := mass v = 0 ∧ first z v = 0

variable {z v : Quad} {x : ℝ}

theorem u_pos (h : 0 < x) : 0 < u x := Real.rpow_pos_of_pos h _

theorem w_pos (h : 0 < x) : 0 < w x := Real.rpow_pos_of_pos h _

theorem u_mul (h : 0 < x) : u x * x = x ^ (-3 / 2 : ℝ) := by
  unfold u
  rw [← Real.rpow_add_one h.ne']
  norm_num

theorem w_mul (h : 0 < x) : w x * x = u x := by
  unfold w u
  rw [← Real.rpow_add_one h.ne']
  norm_num

theorem OnSurface.radial (h : OnSurface z) : first z z = 0 := by
  unfold first
  rw [u_mul (h.pos 0), u_mul (h.pos 1), u_mul (h.pos 2), u_mul (h.pos 3)]
  exact mul_eq_zero_of_right _ h.balance

/-- Subtracting the radial part preserves both variations on the tangent hyperplane. -/
theorem OnSurface.project (h : OnSurface z) (hv : first z v = 0) :
    Tangent z (v - mass v • z) ∧ second z (v - mass v • z) = second z v := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hz := h.normalized
    simp only [mass, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hz ⊢
    linear_combination -(v 0 + v 1 + v 2 + v 3) * hz
  · have hz := h.radial
    simp only [first, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hz hv ⊢
    linear_combination hv - mass v * hz
  · have hz := h.radial
    simp only [first, ← w_mul (h.pos 0), ← w_mul (h.pos 1),
      ← w_mul (h.pos 2), ← w_mul (h.pos 3)] at hz hv
    simp only [second, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination 5 * mass v * hv - 5 / 2 * mass v ^ 2 * hz

theorem OnSurface.saddle (h : OnSurface z) :
    (∃ v, Tangent z v ∧ 0 < second z v) ∧ (∃ v, Tangent z v ∧ second z v < 0) := by
  constructor
  · let v : Quad := ![u (z 1), -u (z 0), 0, 0]
    have hv : first z v = 0 := by simp [first, v]; ring
    obtain ⟨ht, he⟩ := h.project hv
    refine ⟨_, ht, ?_⟩
    rw [he]
    simp [second, v]
    have := u_pos (h.pos 1)
    have := w_pos (h.pos 0)
    have := w_pos (h.pos 1)
    positivity
  · let v : Quad := ![0, 0, u (z 3), -u (z 2)]
    have hv : first z v = 0 := by simp [first, v]; ring
    obtain ⟨ht, he⟩ := h.project hv
    refine ⟨_, ht, ?_⟩
    rw [he]
    simp [second, v]
    have := u_pos (h.pos 3)
    have := w_pos (h.pos 2)
    have := w_pos (h.pos 3)
    exact mul_neg_of_pos_of_neg (by norm_num) (by
      have hp : 0 < w (z 2) * u (z 3) ^ 2 := by positivity
      have hn : 0 ≤ w (z 3) * u (z 2) ^ 2 := by positivity
      linarith)

/-- A twice differentiable real curve at zero, with its two derivatives recorded. -/
def Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  f 0 = a ∧ ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t) ∧ d 0 = b ∧ HasDerivAt d c 0

namespace Jet

variable {f g : ℝ → ℝ} {a b c e k l : ℝ}

theorem derivatives (hf : Jet f a b c) :
    HasDerivAt f b 0 ∧ HasDerivAt (deriv f) c 0 := by
  obtain ⟨_, d, hd, rfl, hc⟩ := hf
  exact ⟨hd.self_of_nhds, hc.congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)⟩

theorem affine (a b : ℝ) : Jet (fun t => a + t * b) a b 0 := by
  refine ⟨by simp, fun _ => b, Eventually.of_forall fun t => ?_, rfl, hasDerivAt_const _ _⟩
  simpa using ((hasDerivAt_id' t).mul_const b).const_add a

theorem add (hf : Jet f a b c) (hg : Jet g e k l) :
    Jet (fun t => f t + g t) (a + e) (b + k) (c + l) := by
  obtain ⟨rfl, d, hd, rfl, hc⟩ := hf
  obtain ⟨rfl, p, hp, rfl, hl⟩ := hg
  exact ⟨rfl, _, (hd.and hp).mono fun _ h => h.1.add h.2, rfl, hc.add hl⟩

theorem sub (hf : Jet f a b c) (hg : Jet g e k l) :
    Jet (fun t => f t - g t) (a - e) (b - k) (c - l) := by
  obtain ⟨rfl, d, hd, rfl, hc⟩ := hf
  obtain ⟨rfl, p, hp, rfl, hl⟩ := hg
  exact ⟨rfl, _, (hd.and hp).mono fun _ h => h.1.sub h.2, rfl, hc.sub hl⟩

theorem half (hf : Jet f a b c) : Jet (fun t => f t / 2) (a / 2) (b / 2) (c / 2) := by
  obtain ⟨rfl, d, hd, rfl, hc⟩ := hf
  exact ⟨rfl, _, hd.mono fun _ h => h.div_const 2, rfl, hc.div_const 2⟩

theorem power (hf : Jet f a b c) (ha : 0 < a) :
    Jet (fun t => f t ^ (-3 / 2 : ℝ)) (a ^ (-3 / 2 : ℝ))
      (-3 / 2 * u a * b) (15 / 4 * w a * b ^ 2 - 3 / 2 * u a * c) := by
  obtain ⟨rfl, d, hd, rfl, hc⟩ := hf
  have h := hd.self_of_nhds
  refine ⟨rfl, fun t => d t * (-3 / 2) * u (f t), ?_, by ring, ?_⟩
  · filter_upwards [hd, h.continuousAt.eventually_ne ha.ne'] with t ht hne
    simpa only [u, show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num] using
      ht.rpow_const (p := -3 / 2) (Or.inl hne)
  · have hu := h.rpow_const (p := -5 / 2) (Or.inl ha.ne')
    rw [show (-5 / 2 : ℝ) - 1 = -7 / 2 by norm_num] at hu
    convert! (hc.mul_const (-3 / 2)).mul hu using 1
    unfold u w
    ring

end Jet

theorem curve_jet {γ : ℝ → Quad} {r : Quad} (hz : ∀ i, 0 < z i)
    (h : ∀ i, Jet (fun t => γ t i) (z i) (v i) (r i)) :
    Jet (fun t => J (γ t)) (J z) (first z v) (second z v + first z r) := by
  have p (i) := (h i).power (hz i)
  convert! (((p 0).add (p 1)).sub (p 2)).sub (p 3) using 1
  · unfold first
    ring
  · unfold second first
    ring

theorem line_derivatives (hz : ∀ i, 0 < z i) (v : Quad) :
    HasDerivAt (fun t : ℝ => J (z + t • v)) (first z v) 0 ∧
    HasDerivAt (deriv (fun t : ℝ => J (z + t • v))) (second z v) 0 := by
  have h := (curve_jet (γ := fun t => z + t • v) (v := v) (r := 0)
    hz (fun i => Jet.affine (z i) (v i))).derivatives
  simpa [show first z 0 = 0 by simp [first]] using h

end
end Max.Hypotheses.Electrostatics.Balanced
