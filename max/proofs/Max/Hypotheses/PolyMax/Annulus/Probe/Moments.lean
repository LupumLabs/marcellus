import Max.Hypotheses.PolyMax.Annulus.Probe.Perturb
import Max.Hypotheses.PolyMax.Annulus.Probe.Curve
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Features

/-! # Force cancellation with a prescribed trace-free derivative increment -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset WeakCore ComplexDegree ComplexDegree.Linearization

set_option autoImplicit false
noncomputable section

variable {t : Fin 10 → ℕ} {c : Fin 10 → ℂ} {x f : V} {h : ℂ}

/-- The force occupies degrees seven through nine. Degree six also affects the derivative. -/
def target (x f : V) (h : ℂ) (d : ℕ) : ℂ :=
  if d = 6 then h
  else if d = 7 then f 0 + x 0 * h
  else if d = 8 then f 1 + (x 1 - 1) * h
  else if d = 9 then f 2 + 3*x 2*h - (f 0 + x 0*h)
  else 0

def moment (t : Fin 10 → ℕ) (c : Fin 10 → ℂ) (d : ℕ) : ℂ := ∑ i, c i * (t i:ℂ)^d

private def energy (x : V) (t : Fin 10 → ℕ) (c : Fin 10 → ℂ) (d : ℕ) : ℂ :=
  ∑ i, c i * square (x - embed (curve (t i))) * (t i:ℂ)^d

private theorem coord (t : ℕ) (j : Fin 3) :
    embed (curve t) j = (t:ℂ)^(j.val+1) := by
  fin_cases j <;> simp [curve]

private theorem expand (x : V) (t : Fin 10 → ℕ) (c : Fin 10 → ℂ) (d : ℕ) :
    energy x t c d = square x * moment t c d - 2*x 0*moment t c (d+1) +
      (1-2*x 1)*moment t c (d+2) - 2*x 2*moment t c (d+3) +
      moment t c (d+4) + moment t c (d+6) := by
  simp only [energy,moment,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [square_eq,Fin.sum_univ_succ,curve,pow_add]
  ring

private theorem force (x : V) (t : Fin 10 → ℕ) (c : Fin 10 → ℂ) (j : Fin 3) :
    (∑ i, c i * cleared (x - embed (curve (t i))) (.inl j)) =
      x j * energy x t c 0 - energy x t c (j.val+1) := by
  simp only [energy,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [cleared,Sum.elim_inl,Pi.sub_apply,coord]
  ring

private theorem matrix (x : V) (t : Fin 10 → ℕ) (c : Fin 10 → ℂ) (j k : Fin 3) :
    (∑ i, c i * cleared (x - embed (curve (t i))) (.inr (j,k))) =
      (if k = j then energy x t c 0 else 0) -
        3 * (x j*x k*moment t c 0 - x j*moment t c (k.val+1) -
          x k*moment t c (j.val+1) + moment t c ((j.val+1)+(k.val+1))) := by
  rw [energy,ite_sum_zero]
  simp only [moment,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [cleared,Sum.elim_inr,Pi.sub_apply,coord,pow_add]
  split <;> ring

theorem realize (law : ∀ d, d < 10 → moment t c d = target x f h d) (l : Entry) :
    (∑ i, c i * cleared (x - embed (curve (t i))) l) = change f h l := by
  rcases l with j|⟨j,k⟩
  · rw [force,expand,expand]
    fin_cases j <;> norm_num [change,law,target] <;> ring!
  rw [matrix,expand]
  fin_cases j <;> fin_cases k <;> norm_num [change,law,target,diagonal,Fin.ext_iff]
  ring

end
end Max.Hypotheses.PolyMax.Annulus.Probe
