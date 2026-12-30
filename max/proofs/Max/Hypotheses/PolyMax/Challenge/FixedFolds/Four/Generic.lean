import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Obstruction
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Moments

/-! # Excluding the full-rank alternative -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x y v w : Space}
  {s : Set (Fin 4 × Fin 3)}

theorem generic (hs : 11 ≤ s.ncard)
    (ind : AlgebraicIndependent ℚ (fun i : s => p i.val.1 i.val.2))
    (aff : AffineIndependent ℝ p) (hq : ∀ i, q i ≠ 0) (left : Equilibrium p q x)
    (right : Equilibrium p q y) (unit : ‖v‖^2 = 1)
    (loc : ∀ i, Site (x-y) v w (x-p i) (y-p i))
    (nh : ∀ i, h (x-y) v w (x-p i) (y-p i) ≠ 0) : False := by
  let e := x-y
  have nv : v ≠ 0 := by rintro rfl; norm_num at unit
  have ne : e ≠ 0 := (loc 0).ne
  have line := independent aff loc nh
  have alg : AlgebraicIndependent ℚ ![pin e v,pin e w,both e v w,⟪e,v⟫,⟪e,w⟫] := by
    refine Gram.independent hs ind x e v w unit ne ?_
    intro K hx he hv hw i j
    have hj := (loc i).recover (nh i) nv (line.diff ne) he hv hw j
    rw [PiLp.sub_apply] at hj
    have h : IsAlgebraic K (x j) := mem_algebraicClosure_iff.mp
      ((algebraicClosure K ℝ).algebraMap_mem ⟨x j,hx j⟩)
    simpa only [sub_sub_cancel] using h.sub hj
  obtain ⟨d,nz,h0,h1,h2,hk⟩ := moments hq left right line loc nh
  apply obstruction alg (t := fun i => ratio (x-p i) (y-p i))
    (k := fun i => k e w (x-p i) (y-p i)) (fun i => (loc i).pair (nh i))
  · intro i j t l nk
    exact aff.injective (sub_right_inj.mp ((loc i).same (loc j) (nh i) (nh j) t l nk))
  exact vanish nz h0 h1 h2 hk

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
