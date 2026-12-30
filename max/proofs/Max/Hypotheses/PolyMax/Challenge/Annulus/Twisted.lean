import Max.Hypotheses.PolyMax.Challenge.Annulus.Carriers

/-! # A uniform polynomial count on the twisted cubic -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

open Annulus.Carriers Polynomial

namespace Grid.Twisted

variable {n : ℕ}

/-- Integer samples on t ↦ (t,t²,t³). -/
def points (t : Fin n → ℤ) (i : Fin n) (j : Fin 3) : ℤ := t i ^ (j.val+1)

theorem injective {t : Fin n → ℤ} (h : Function.Injective t) :
    Function.Injective (points t) := by
  intro i j e
  exact h (by simpa [points] using congrFun e 0)

theorem covered (t : Fin n → ℤ) :
    Covered (latticeSite ∘ points t) 1 3 := by
  refine ⟨fun _ j => X ^ (j.val+1),fun _ => 1,?_,by simp,?_⟩
  · intro _ j
    rw [natDegree_X_pow]
    omega
  intro i
  refine ⟨0,t i,by simp,?_⟩
  ext j
  simp [points,latticeSite]

private theorem det (t : Fin n → ℤ) (e : Fin 4 ↪ Fin n) :
    let v (i : Fin 4) := (t (e i) : ℝ)
    (edges (latticeSite ∘ points t) e).det =
      (v 1 - v 0) * (v 2 - v 0) * (v 3 - v 0) * (v 2 - v 1) * (v 3 - v 1) * (v 3 - v 2) := by
  simp [Matrix.det_fin_three,edges,latticeSite,points]
  ring

theorem position {t : Fin n → ℤ} (h : Function.Injective t) :
    GeneralPosition (latticeSite ∘ points t) := by
  intro e
  have ne (i j : Fin 4) (d : i ≠ j) : (t (e i) : ℝ) - t (e j) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast h.ne (e.injective.ne d))
  rw [det]
  simp only [mul_ne_zero_iff]
  repeat' first | constructor | exact ne _ _ (by decide)

/-- For example, take t i = i. No restriction on the location of any root. -/
theorem bound {t : Fin n → ℤ} {A : ℕ} {q : Fin n → ℝ} (hn : 0 < n)
    (h : Function.Injective t) (ht : ∀ i, |(t i : ℝ)| ≤ n)
    (active : ∀ i, q i ≠ 0) (spread : ∀ i j, |q i| ≤ (n:ℝ)^A * |q j|) :
    (isolatedLocus (latticeSite ∘ points t) q).encard ≤
      (8^6 * n^curveExponent 1 3 (max 3 A) : ℕ) := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine on_curves hn (injective h) (position h) (covered t) ?_ active ?_
  · intro i j
    rw [points,Int.cast_pow,abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (ht i) _).trans
      (pow_le_pow_right₀ one (by omega))
  intro i j
  exact (spread i j).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one (le_max_right ..)) (abs_nonneg _))

end Grid.Twisted

end
end Max.Hypotheses.PolyMax.Challenge
