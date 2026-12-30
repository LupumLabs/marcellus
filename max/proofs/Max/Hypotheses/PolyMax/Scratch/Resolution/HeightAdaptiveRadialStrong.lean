import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialOuter

/-! # The same secant estimate in either mass regime

In the heavy interior case normalize by the cube of the anchor radius.
The two families add before taking the determinant. The axial corrections
cancel by the actual field equation and the row factor is one at its
anchor. In the light interior case no row factor is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialStrong

open Electrostatics Conditioned HeightLaurentCost HeightLaurentPoint HeightLaurentMatrix
open HeightLaurentWeight HeightAdaptiveRadialInner Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z : ι → ℝ} {U T : ℝ} {c : Space}
  {n : ℕ} {p : Fin n → Space} {q r : Fin n → ℝ}

def Ready (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U T : ℝ) (v : ι → Space) :=
  (Clear p c U T ∧ interior p q c U ≤ 64 * exterior p q c U) ∨
    ∃ u w : Fin n → ℝ, q = u+w ∧ Near p u c U ∧ Far p w c T ∧
      (∀ l, |u l| ≤ |q l|) ∧ T^3*slope p w c ≤ 64*mass u ∧ ∃ i, T ≤ 4*time T v i

theorem heavy (h : Cone v z U T) (near : Near p q c U) (out : Far p r c T)
    (upper : T^3*slope p r c ≤ 64*mass q) (i : ι) (last : T ≤ 4*time T v i)
    (roots : ∀ a, Equilibrium p (q+r) (point c T v a)) (b : ι) (j k : Fin 3) :
    Multiplier v z (fun a => time T v a ^ 3 * mat p (q+r) c U T v z b a j k)
      (2^20*mass q) := by
  have all := (entries h near b j k).add
    (HeightAdaptiveRadialOuter.entries h near out i last (roots i) b j k)
  refine (all.mono (by linarith only [upper,nonnegative q])).congr fun a => ?_
  rw [← join,adjusted,(roots b).2,PiLp.zero_apply,mul_zero,add_zero]

omit [Fintype ι] in
theorem dominated (p : Fin n → Space) (le : ∀ l, |q l| ≤ |r l|) (x : Space) :
    slope p q x ≤ slope p r x := by
  unfold Conditioned.slope
  exact sum_le_sum fun i _ => div_le_div_of_nonneg_right (le i) (by positivity)

theorem entries (h : Cone v z U T) (ready : Ready p q c U T v)
    (roots : ∀ i, Equilibrium p q (point c T v i)) (b : ι) :
    ∃ weight : ι → ℝ, weight b = 1 ∧ ∀ j k,
      Multiplier v z (fun a => weight a * mat p q c U T v z b a j k)
        (2^23 * slope p q (point c T v b)) := by
  rcases ready with ⟨split,weak⟩|⟨u,w,rfl,near,out,le,upper,i,last⟩
  · refine ⟨fun _ => 1,rfl,fun j k => ?_⟩
    simp only [one_mul]
    exact (HeightAdaptiveMask.light h split weak b j k).mono (mul_le_mul_of_nonneg_right
      (by norm_num) (by unfold Conditioned.slope; positivity))
  let s := time T v b
  have sp : 0 < s := h.at_time b
  refine ⟨fun a => (s^3)⁻¹ * time T v a ^ 3,inv_mul_cancel₀ (pow_ne_zero _ sp.ne'),?_⟩
  intro j k
  have bound : mass u ≤ 8*s^3*slope p (u+w) (point c T v b) :=
    (HeightAdaptiveRadialInner.compare h near b).trans
      (mul_le_mul_of_nonneg_left (dominated p le _) (by positivity))
  have fee : |(s^3)⁻¹| * (2^20*mass u) ≤ 2^23*slope p (u+w) (point c T v b) := by
    rw [abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
    linarith only [bound]
  exact (((heavy h near out upper i last roots b j k).scale (s^3)⁻¹).mono fee).congr
    fun _ => (mul_assoc ..).symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialStrong
