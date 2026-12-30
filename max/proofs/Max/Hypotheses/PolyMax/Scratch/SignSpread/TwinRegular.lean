import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSpectrum

/-! # Regularity throughout each incoming interval

The derivative has opposite nonzero transverse eigenvalues throughout.
It is invertible wherever the time graph has nonzero speed. At a
stationary point its positive rescaling is exactly diag(0,-1,1).
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRegular

open Electrostatics TwinSites TwinLayout TwinRows TwinAway TwinField TwinFixed
open TwinSeparate TwinWindow ReplaySites TwinBox TwinChoice TwinHill TwinSpectrum TwinBlock

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

variable {m k : ℕ} {g : Fin m} {j : Fin k} {δ ε u : ℝ} {t : unitInterval}

theorem matrix (a : Room g δ u) (j : Fin k) (ε : ℝ) (t : unitInterval) (v : Space) :
    jacobian (sites m k δ) (path m j δ ε t) (along g δ u) v =
      diag (eigen g δ (path m j δ ε t) u) (TwinLocal.total m k (location g δ u) δ) v := by
  obtain ⟨b,h⟩ := (actual a j ε t).slope
  have val : eigen g δ (path m j δ ε t) u = b := by
    change jacobian _ _ _ axis 0 = b
    exact (congrArg (fun w : Space => w 0) (h axis)).trans (mul_one b)
  rw [val]
  exact h v

theorem regular (a : Room g δ u) (h : Safe g j (δ,ε,u)) (e : (t:ℝ) = graph g j δ ε u)
    (d : deriv (graph g j δ ε) u ≠ 0) :
    Nondegenerate (sites m k δ) (path m j δ ε t) (along g δ u) := by
  have n := (far a.near j).ne'
  have f : factor g j δ u ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ n)
  let l₀ := eigen g δ (path m j δ ε t) u
  let b := TwinLocal.total m k (location g δ u) δ
  have c : |l₀| < 2*b := TwinSpectrum.compare a h e
  have l : l₀ ≠ 0 := right_ne_zero_of_mul
    ((TwinSpectrum.axial a h e).trans_ne (neg_ne_zero.mpr (mul_ne_zero f d)))
  have y : -l₀/2-b ≠ 0 := by linarith [(abs_lt.mp c).1]
  have z : -l₀/2+b ≠ 0 := by linarith [(abs_lt.mp c).2]
  have inj : Function.Injective (jacobian (sites m k δ) (path m j δ ε t) (along g δ u)) := by
    intro v w eq
    rw [matrix a,matrix a] at eq
    ext i
    have t := congrArg (fun x : Space => x i) eq
    fin_cases i
    · exact mul_left_cancel₀ l t
    · exact mul_left_cancel₀ y t
    exact mul_left_cancel₀ z t
  refine ⟨root a e,?_⟩
  rw [fderiv_field (x := along g δ u) (a.off k)]
  exact ⟨inj,(LinearMap.injective_iff_surjective
    (f := (jacobian (sites m k δ) (path m j δ ε t) (along g δ u)).toLinearMap)).mp inj⟩

theorem normalized (a : Room g δ u) (h : Safe g j (δ,ε,u))
    (e : (t:ℝ) = graph g j δ ε u) (d : deriv (graph g j δ ε) u = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ v, jacobian (sites m k δ) (path m j δ ε t) (along g δ u) v =
      b • diag 0 1 v := by
  have z := (at_peak a h e d).1
  have C := TwinSpectrum.compare a h e
  rw [z,abs_zero] at C
  refine ⟨TwinLocal.total m k (location g δ u) δ,by linarith,fun v => ?_⟩
  rw [matrix a,z]
  ext i
  fin_cases i <;> simp [diag]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRegular
