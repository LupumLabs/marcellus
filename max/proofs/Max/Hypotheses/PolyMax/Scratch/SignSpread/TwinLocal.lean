import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinTriple

/-! # Recovering the normalized local source exactly at positive scale

All inactive clusters contribute a nonnegative transverse gap. Thus
the estimate in the uniform derivative box never relies on an upper
bound on their contribution.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinLocal

open Electrostatics TwinSites TwinLayout TwinRows TwinAway TwinModel TwinBlock ReplaySites
open TwinTriple TwinBox Finset

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {δ u : ℝ} {g : Fin m}

theorem rescale (a : Room g δ u) :
    sideDist g (location g δ u) δ = δ*radius u := by
  apply (sq_eq_sq₀ (TwinTriple.dist_pos g _ a.scale).le (mul_pos a.scale (radius_pos u)).le).mp
  rw [square,mul_pow,radius_sq,location]
  ring

theorem own (a : Room g δ u) (k : ℕ) :
    remote k g (location g δ u) δ = mass k g * (TwinShape.profile u+1) := by
  have d := a.scale
  have e := a.left
  have r := radius_pos u
  rw [remote,shift,abs_of_pos (mul_pos d e),rescale a,TwinShape.profile,location]
  field_simp
  ring

theorem eigen (a : Room g δ u) (k : ℕ) :
    δ*portion k g (location g δ u) δ = gap k g u := by
  have d := a.scale
  have r := radius_pos u
  rw [portion,rescale a,gap]
  field_simp

def total (m k : ℕ) (s δ : ℝ) := ∑ h : Fin m, portion k h s δ

theorem lower (a : Room g δ u) (k : ℕ) :
    gap k g u ≤ δ*total m k (location g δ u) δ := by
  rw [← eigen a,total]
  refine mul_le_mul_of_nonneg_left ?_ a.scale.le
  refine single_le_sum (f := fun h => portion k h (location g δ u) δ) ?_ (mem_univ g)
  intro h _
  have t := pos k h
  unfold portion sideDist
  positivity

theorem sum_force (a : Room g δ u) (k : ℕ) (ε : ℝ) :
    -poles k (location g δ u) ε + (∑ h : Fin m, remote k h (location g δ u) δ) =
      TwinModel.start k g (δ,ε,u) := by
  rw [← add_sum_erase _ _ (mem_univ g),own a,TwinModel.start,atRow]
  ring

theorem group (a : Room g δ u) (k : ℕ) :
    Form (∑ h : Fin m, cluster k h (location g δ u) δ)
      (∑ h : Fin m, remote k h (location g δ u) δ) (total m k (location g δ u) δ) :=
  Form.sum fun h _ => form k a.scale (a.clear h)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinLocal
