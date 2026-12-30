import Mhd.Generated.CaseScaling
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact SI groups before rounding the derived coefficients. -/

namespace Mhd.Case

open Aeneas.Std Result Mhd.Generated.CaseScaling

set_option autoImplicit false

def rational : Mhd.Generated.CaseScaling.Scalar ℚ where
  times x y := ok (x * y)
  over x y := ok (x / y)

theorem shear_eval (l u ρ ha n σ : ℚ) :
    hartmann rational l u ρ ha n σ = ok (n*u*l/ha^2, n*u*ρ/(σ*l)) := by
  simp only [hartmann, rational, bind_tc_ok, pow_two]

theorem wave_eval (l u ρ rm s d μ : ℚ) :
    diffusivity rational l u rm = ok (l*u/rm) ∧
    wave rational u ρ rm s d μ = ok ((s*u/rm)^2 * (μ*ρ), d^2/(μ*ρ)) ∧
    conductivity rational rm μ u l = ok (rm/(μ*u*l)) := by
  simp only [diffusivity, wave, conductivity, rational, bind_tc_ok, pow_two, and_self]

/-- The same two coefficients recover both prescribed groups and fix Reynolds. -/
theorem shear_groups {l u ρ ha n σ ν b₂ : ℚ}
    (hl : 0 < l) (hu : 0 < u) (hr : 0 < ρ) (hh : 0 < ha) (hn : 0 < n) (hc : 0 < σ)
    (run : hartmann rational l u ρ ha n σ = ok (ν, b₂)) :
    0 < ν ∧ 0 < b₂ ∧ σ*b₂*l^2/(ρ*ν) = ha^2 ∧ σ*b₂*l/(ρ*u) = n ∧ u*l/ν = ha^2/n := by
  rw [shear_eval] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj run)
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩ <;> field_simp

/-- The Hall coefficient times guide field has magnitude d times Alfven speed. -/
theorem wave_groups {l u ρ rm s d μ η b₂ h₂ : ℚ}
    (hl : 0 < l) (hu : 0 < u) (hr : 0 < ρ) (hm : 0 < rm) (hs : 0 < s) (hp : 0 < μ)
    (diff : diffusivity rational l u rm = ok η)
    (run : wave rational u ρ rm s d μ = ok (b₂, h₂)) :
    0 < η ∧ 0 < b₂ ∧ 0 ≤ h₂ ∧ u*l/η = rm ∧ b₂*l^2/(μ*ρ*η^2) = s^2 ∧
      h₂ * b₂ = d^2 * (s*η/l)^2 ∧ (h₂ = 0 ↔ d = 0) := by
  obtain ⟨a,b,_⟩ := wave_eval l u ρ rm s d μ
  rw [a] at diff
  rw [b] at run
  cases Result.ok.inj diff
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj run)
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
  · simp [div_eq_zero_iff, hp.ne', hr.ne']

/-- Magnetic diffusion and the conducting ring use reciprocal SI material data. -/
theorem ring_groups {l u rm μ η σ : ℚ}
    (hl : 0 < l) (hu : 0 < u) (hm : 0 < rm) (hp : 0 < μ)
    (diff : diffusivity rational l u rm = ok η)
    (run : conductivity rational rm μ u l = ok σ) :
    0 < σ ∧ μ*σ*u*l = rm ∧ μ*σ*η = 1 := by
  obtain ⟨a,_,b⟩ := wave_eval l u 0 rm 0 0 μ
  rw [a] at diff
  rw [b] at run
  cases Result.ok.inj diff
  cases Result.ok.inj run
  refine ⟨by positivity, ?_, ?_⟩ <;> field_simp

end Mhd.Case
