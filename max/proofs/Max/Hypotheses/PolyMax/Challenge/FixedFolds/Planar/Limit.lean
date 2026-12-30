import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Split

/-! # The dipole equality at a limit -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X Y v w : Space}

private theorem bound (hx : X ≠ 0) (v : Space) :
    ‖v‖^2 ≤ ‖X‖^6 * ‖tidal v X‖^2 ∧
      ‖X‖^6 * ‖tidal v X‖^2 ≤ 4 * ‖v‖^2 := by
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm X v) 2
  rw [sq_abs,mul_pow] at cs
  have upper : ‖X‖^4 * dipole X v ^ 2 ≤ ‖v‖^2 := by
    rw [dipole]
    field_simp
    exact cs
  have eq := action_norm hx v
  rw [tidal]
  constructor
  · linarith only [eq,show 0 ≤ ‖X‖^4 * dipole X v^2 by positivity]
  linarith only [eq,upper]

theorem tidal_scale {r : ℝ} (h : 0 < r) (v X : Space) :
    tidal v (r • X) = (r^3)⁻¹ • tidal v X := by
  rw [tidal_eq,tidal_eq,norm_smul,Real.norm_of_nonneg h.le,real_inner_smul_left]
  match_scalars <;> field_simp

variable {A : Type} [TopologicalSpace A] {a : A} {f g u t : A → Space}

private theorem persistent (cu : ContinuousAt u a) (ct : ContinuousAt t a)
    (cf : ContinuousAt f a) (cg : ContinuousAt g a)
    (nu : u a ≠ 0)
    (fr : ∃ᶠ b in 𝓝 a, f b ≠ 0 ∧ g b ≠ 0 ∧ tidal (u b) (f b) = tidal (t b) (g b))
    (zero : f a = 0) : g a = 0 := by
  have le : ‖g a‖^6 * ‖u a‖^2 ≤ ‖f a‖^6 * (4 * ‖t a‖^2) := by
    by_contra! h
    have ev := (cf.norm.pow 6 |>.mul (continuousAt_const.mul (ct.norm.pow 2))).eventually_lt
      ((cg.norm.pow 6).mul (cu.norm.pow 2)) h
    obtain ⟨b,⟨nx,ny,eq⟩,lt⟩ := (fr.and_eventually ev).exists
    apply lt.not_ge
    calc
      _ ≤ ‖g b‖^6 * (‖f b‖^6 * ‖tidal (u b) (f b)‖^2) :=
        mul_le_mul_of_nonneg_left (bound nx _).1 (by positivity)
      _ = ‖f b‖^6 * (‖g b‖^6 * ‖tidal (t b) (g b)‖^2) := by rw [eq,mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound ny _).2 (by positivity)
  rw [zero,norm_zero,zero_pow (by decide : 6 ≠ 0),zero_mul] at le
  by_contra nz
  exact le.not_gt (by positivity)

theorem tidal_cont (cf : ContinuousAt f a) (cu : ContinuousAt u a) (nx : f a ≠ 0) :
    ContinuousAt (fun b => tidal (u b) (f b)) a := by
  simp_rw [tidal_eq]
  exact ((continuousAt_const.div (cf.norm.pow 3) (by positivity)).smul cu).sub
    (((continuousAt_const.mul (cf.inner cu)).div (cf.norm.pow 5) (by positivity)).smul cf)

theorem limit (cu : ContinuousAt u a) (ct : ContinuousAt t a)
    (cf : ContinuousAt f a) (cg : ContinuousAt g a)
    (nu : u a ≠ 0) (nt : t a ≠ 0) (ne : f a = 0 → g a = 0 → False)
    (fr : ∃ᶠ b in 𝓝 a, f b ≠ 0 ∧ g b ≠ 0 ∧ tidal (u b) (f b) = tidal (t b) (g b)) :
    f a ≠ 0 ∧ g a ≠ 0 ∧ tidal (u a) (f a) = tidal (t a) (g a) := by
  have x : f a ≠ 0 := fun h => ne h (persistent cu ct cf cg nu fr h)
  have y : g a ≠ 0 := fun h => x (persistent ct cu cg cf nt
    (fr.mono fun _ e => ⟨e.2.1,e.1,e.2.2.symm⟩) h)
  refine ⟨x,y,?_⟩
  by_contra neq
  exact (fr.mono fun _ h => h.2.2)
    (((tidal_cont cf cu x).ne_iff_eventually_ne (tidal_cont cg ct y)).mp neq)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
