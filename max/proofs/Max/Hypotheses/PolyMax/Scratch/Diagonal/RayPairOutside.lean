import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairQuiet

/-! # Failure at all nearby comparison centres

An eligible centre whose quarter ball reaches the inner eighth must
belong to the closed half-ball. The strict failed derivative test
there removes both kinds of paid neighborhoods, at every prescribed
level simultaneously and for every admissible choice of constants.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairOutside

open Resolution.SplitScale RayPairSplit RayPairQuiet RayFoldLoss
open Set Metric

set_option autoImplicit false
noncomputable section

variable {x y : Space} {K k : ℕ} {u : ℝ} {q : Fin 6 → ℝ}

theorem anchor (u : ℝ) : dist 0 (P u (Fin.succ (0:Fin 5))) = 1 := by
  rw [P,Fin.cons_succ,RayBiasSites.radius]
  rfl

theorem near (small : ‖x‖ < 1/8) (off : ∀ i, y ≠ P u i)
    (short : x ∈ ball y (reach (P u) y k / 4)) : y ∈ core := by
  have a := dist_triangle y 0 (P u (Fin.succ (0:Fin 5)))
  rw [anchor] at a
  have c := dist_triangle y x 0
  rw [dist_zero_right x,dist_comm y x] at c
  rw [mem_ball] at short
  rw [core,mem_closedBall]
  linarith only [small,c,a,short,tight off k,nearest (P u) y (Fin.succ (0:Fin 5))]

theorem none (h : Quiet K (P u) q) (small : ‖x‖ < 1/8) (le : k ≤ K)
    (b : ℕ) (D : ℝ) : x ∉ paid (P u) q k b D := by
  rintro (fold|support)
  · obtain ⟨z,ok,hz⟩ := mem_iUnion₂.mp fold
    obtain ⟨crit,e,v⟩ := ok
    exact (fail h (near small crit.1 hz) crit.1 le).not_ge
      (RayFoldSignal.visible crit.1 v).linear
  obtain ⟨z,ok,hz⟩ := mem_iUnion₂.mp support
  obtain ⟨crit,M,v⟩ := ok
  exact (fail h (near small crit.1 hz) crit.1 le).not_ge
    (RayClusterModel.visible crit.1 v).linear

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairOutside
