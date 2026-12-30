import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Trace

/-! # Transferring pole bounds on sign orbits -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift

variable {n D : ℕ} {p : Fin n → Space} {F : Point n → ℂ}

/-- A finite family can control one analytic test. Both the representative
and multiplier may vary across roots, but must work on the sign orbit
to preserve the reflected estimate. -/
theorem Test.of_comparison {ι : Type*} [Fintype ι] {G : ι → Point n → ℂ}
    (w : ∀ k, Test p (G k))
    (analytic : ∀ a z, system p a z = 0 → AnalyticAt ℂ F z)
    {C : ℝ} (hc : 0 ≤ C)
    (cover : ∀ a z, system p a z = 0 → ∃ k c, ‖c‖ ≤ C ∧ F z = c * G k z ∧
      ∀ s, F (sign s z) = c * G k (sign s z)) :
    Test p F where
  analytic := analytic
  comparable := by
    choose K pos bound using fun k => (w k).comparable
    refine ⟨C * ∑ k, K k, mul_nonneg hc (sum_nonneg fun k _ => pos k),?_⟩
    intro R hr a ha z hz
    obtain ⟨k,c,le,eq,_⟩ := cover a z hz
    rw [eq,norm_mul]
    exact mul_le_mul le ((bound k R hr a ha z hz).trans
      (single_le_sum (fun j _ => pos j) (mem_univ k))) (norm_nonneg _) hc
  estimate a ha i := by
    choose A B ca cb bound using fun k => (w k).estimate a ha i
    refine ⟨fun t => C * ∑ k, A k t,fun t => C^2 * ∑ k, B k t,by fun_prop,by fun_prop,?_⟩
    intro t ht
    have pa (k) (_ : k ∈ univ) := (bound k t ht).1
    have pb (k) (_ : k ∈ univ) := (bound k t ht).2.1
    refine ⟨mul_nonneg hc (sum_nonneg pa),mul_nonneg (sq_nonneg _) (sum_nonneg pb),?_⟩
    intro z hz
    obtain ⟨k,c,le,eq,flip⟩ := cover _ _ hz
    obtain ⟨even,odd⟩ := (bound k t ht).2.2 z hz
    dsimp only
    rw [eq,flip,← mul_sub,mul_assoc,mul_assoc,norm_mul c,norm_mul c,mul_pow,
      mul_assoc (C^2)]
    exact ⟨mul_le_mul le (even.trans (single_le_sum pa (mem_univ k))) (norm_nonneg _) hc,
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) le 2)
        (odd.trans (mul_le_mul_of_nonneg_right (single_le_sum pb (mem_univ k)) (norm_nonneg _)))
        (sq_nonneg _) (sq_nonneg _)⟩

theorem Test.vanish {h : Bounded (system p) D} {a : Fin n → ℂ}
    (w : Test p F) (ha : a ∈ locus h) (s : Fin n → Bool)
    (odd : ∀ z, system p a z = 0 → F (sign s z) = -F z) : trace h F a = 0 := by
  have neg : trace h F a = -trace h F a := by
    refine (w.reflect ha s).trans ?_
    rw [trace,← sum_neg_distrib]
    exact sum_congr rfl fun z hz => odd _ ((h.mem).mp hz).root
  exact (mul_eq_zero.mp ((two_mul (trace h F a)).trans
    (add_eq_zero_iff_eq_neg.mpr neg))).resolve_left two_ne_zero

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
