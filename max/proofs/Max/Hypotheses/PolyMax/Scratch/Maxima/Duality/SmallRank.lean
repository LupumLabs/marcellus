import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankKernel

/-! # The paired force matrix has rank three at a possible split

At nonzero first trace with both remaining charges nonzero, all solutions
of the four stationarity equations are proportional. Thus there are no
exceptional lower ranks to search in the two-positive case. The hypothesis
can be weakened from a strict maximum to dominance at just the first root.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRank

open Jet Exclusion SmallRankKernel Module
set_option autoImplicit false
noncomputable section

variable {p : Fin 4 → V} {x y : V} {q r : Fin 4 → ℝ}

/-- The last two columns cannot compensate if one of them is absent. -/
theorem vanish (h : Layout p x y) (d : residual p x y 3 ≠ 0)
    (hr : r ∈ LinearMap.ker (forces p x y)) (zero : r 2 = 0) : r = 0 := by
  obtain ⟨a,b⟩ := (pair_iff h).mp hr
  rw [zero,zero_smul,zero_add] at b
  have w := (smul_eq_zero.mp b).resolve_right d
  rw [zero,w,zero_smul,zero_smul,add_zero,add_zero] at a
  funext i
  fin_cases i
  · exact congrArg Prod.fst a
  · exact congrArg Prod.snd a
  · exact zero
  · exact w

theorem proportional (h : Layout p x y) (d : residual p x y 3 ≠ 0)
    (hq : q ∈ LinearMap.ker (forces p x y)) (h₂ : q 2 ≠ 0)
    (hr : r ∈ LinearMap.ker (forces p x y)) : (r 2 / q 2) • q = r := by
  apply sub_eq_zero.mp
  apply vanish h d
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hq) hr
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h₂,sub_self]

theorem kernel_eq (h : Layout p x y) (hq : q ∈ LinearMap.ker (forces p x y))
    (ht : tr (load p x q).2 ≠ 0) (h₂ : q 2 ≠ 0) (h₃ : q 3 ≠ 0) :
    LinearMap.ker (forces p x y) = Submodule.span ℝ {q} := by
  have d := (nonzero h hq ht h₂ h₃).2
  ext r
  rw [Submodule.mem_span_singleton]
  constructor
  · exact fun hr => ⟨_,proportional h d hq h₂ hr⟩
  rintro ⟨c,rfl⟩
  exact Submodule.smul_mem _ c hq

theorem rank (h : Layout p x y) (hq : q ∈ LinearMap.ker (forces p x y))
    (ht : tr (load p x q).2 ≠ 0) (h₂ : q 2 ≠ 0) (h₃ : q 3 ≠ 0) :
    finrank ℝ (LinearMap.range (forces p x y)) = 3 := by
  have nq : q ≠ 0 := fun e => h₂ (congrFun e 2)
  have eq := LinearMap.finrank_range_add_finrank_ker (forces p x y)
  rw [kernel_eq h hq ht h₂ h₃,finrank_span_singleton nq,finrank_pi,Fintype.card_fin] at eq
  omega

theorem trace_neg {J : One} (d : Dominant J) : tr J.2 < 0 := by
  have h₁ := d.2 (1,0) (by simp)
  have h₂ := d.2 (0,1) (by simp)
  simpa [tr_apply,quad_apply] using add_neg h₁ h₂

theorem rank_of_dominant (h : Layout p x y) (dom : Dominant (load p x q))
    (gy : (load p y q).1 = 0) (h₂ : q 2 ≠ 0) (h₃ : q 3 ≠ 0) :
    finrank ℝ (LinearMap.range (forces p x y)) = 3 :=
  rank h (ker_iff.mpr ⟨dom.1,gy⟩) (trace_neg dom).ne h₂ h₃

theorem rank_of_pair (h : Layout p x y) (mx : MaxJet (load p x q))
    (my : MaxJet (load p y q)) (h₂ : 0 < q 2) (h₃ : 0 < q 3) :
    finrank ℝ (LinearMap.range (forces p x y)) = 3 :=
  rank_of_dominant h (dominant_of_max mx) my.1 h₂.ne' h₃.ne'

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRank
