import Max.Hypotheses.PolyMax.Projective.Isolation.Order

/-! # Factoring a frozen row through its exact order -/

namespace Max.Hypotheses.PolyMax.Projective.Split

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Metric
open scoped Classical

variable {n b : ℕ} {d w c : Fin n → ℝ} {r : Fin b → ℝ}
  {y z a : Fin b → ℂ} {l : Fin b → ℕ} {ε δ : ℝ}

variable {u v : ℂ} {k : ℕ}

def residual (d w : Fin n → ℝ) (u : ℂ) (k : ℕ) (v : ℂ) :=
  ∑ j, (w j : ℂ) / form (d j) v * ((d j : ℂ) / form (d j) u)^k

private theorem step (hu : ∀ j, form (d j) u ≠ 0) (hv : ∀ j, form (d j) v ≠ 0)
    (w : Fin n → ℝ) (k : ℕ) :
    residual d w u k v = moment d w u k + (u-v) * residual d w u (k+1) v := by
  rw [residual,moment,residual,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  field_simp [hu j,hv j]
  simp only [form]
  ring

theorem expansion (hu : ∀ j, form (d j) u ≠ 0) (hv : ∀ j, form (d j) v ≠ 0)
    (low : ∀ h < k, moment d w u h = 0) :
    row d w v = (u-v)^k * residual d w u k v := by
  induction k with
  | zero => simp [row,residual]
  | succ k ih =>
    rw [ih (fun h lt => low h (lt.trans (Nat.lt_succ_self k))), step hu hv,
      low k (Nat.lt_succ_self k),zero_add,pow_succ,mul_assoc]

theorem residual_nonzero (hn : NoPole d z) (ord : ∀ i, Order d w (z i) (l i)) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      ((1-t : ℝ) : ℂ) * residual d w (z i) (l i) (y i) +
        (t : ℂ) * moment d w (z i) (l i) ≠ 0 := by
  apply IsCompact.eventually_forall_of_forall_eventually isCompact_Icc
  intro t _
  apply eventually_all.mpr
  intro i
  let f := fun p : (Fin b → ℂ) × ℝ =>
    ((1-p.2 : ℝ) : ℂ) * residual d w (z i) (l i) (p.1 i) +
      (p.2 : ℂ) * moment d w (z i) (l i)
  have nz : f (z,t) ≠ 0 := by
    have eq : f (z,t) = moment d w (z i) (l i) := by
      change ((1-t : ℝ) : ℂ) * moment d w (z i) (l i) + (t : ℂ) * _ = _
      push_cast
      ring
    rw [eq]
    exact (ord i).2
  have c : ContinuousAt f (z,t) := by
    have cr : ContinuousAt (fun p : (Fin b → ℂ) × ℝ =>
        residual d w (z i) (l i) (p.1 i)) (z,t) := by
      unfold residual
      unfold ContinuousAt
      refine tendsto_finsetSum _ fun j _ => ?_
      have h : ContinuousAt (fun p : (Fin b → ℂ) × ℝ => form (d j) (p.1 i)) (z,t) := by
        unfold form
        fun_prop
      exact (tendsto_const_nhds.div h (hn i j)).mul tendsto_const_nhds
    exact ((by fun_prop : ContinuousAt (fun p : (Fin b → ℂ) × ℝ => ((1-p.2 : ℝ) : ℂ))
      (z,t)).mul cr).add (by fun_prop)
  exact c.eventually_ne nz

end
end Max.Hypotheses.PolyMax.Projective.Split
