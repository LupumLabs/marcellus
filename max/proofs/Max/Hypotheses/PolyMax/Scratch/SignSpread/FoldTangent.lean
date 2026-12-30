import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldHeight

/-! # Derivative of the augmented equations with strength held fixed

A spatial variation and a kernel variation give the three rows of
the bordered linearization. We compute the last row using the actual
second derivative of the physical field on an open off-site neighborhood.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldTangent

open Electrostatics Challenge Folds Prepared Filter Topology

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {u : ℝ}

def second (p : Fin n → Space) (q : Fin n → ℝ) (x a b : Space) :=
  fderiv ℝ (fderiv ℝ (field p q)) x a b

theorem along (off : ∀ j, x ≠ p j) (q : Fin n → ℝ)
    {g h : ℝ → Space} {s : ℝ} {a b : Space} (center : g s = x)
    (da : HasDerivAt g a s) (db : HasDerivAt h b s) :
    HasDerivAt (fun t => jacobian p q (g t) (h t))
      (second p q x a (h s) + jacobian p q x b) s := by
  have eq : jacobian p q =ᶠ[𝓝 x] fderiv ℝ (field p q) := by
    have away : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ p j :=
      eventually_all.mpr fun j => continuousAt_id.eventually_ne (off j)
    exact away.mono fun y hy => (fderiv_field (q := q) hy).symm
  have d := ((FoldDetRate.smooth off q).hasFDerivAt.congr_of_eventuallyEq eq)
  subst x
  exact (d.comp_hasDerivAt _ da).clm_apply db

def D (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : ℝ) (x v : Space) :=
  fderiv ℝ (system (line p q i)) (u,x,v)

theorem smooth (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)

theorem fixed (crit : Critical (line p q i u) x v) (a b : Space) :
    D p q i u x v (0,a,b) =
      (2*⟪v,b⟫,jacobian (line p q i u).1 (line p q i u).2 x a,
        second (line p q i u).1 (line p q i u).2 x a v +
        jacobian (line p q i u).1 (line p q i u).2 x b) := by
  let g (s : ℝ) := x+s • a
  let h (s : ℝ) := v+s • b
  have x0 : g 0 = x := by simp [g]
  have v0 : h 0 = v := by simp [h]
  have da : HasDerivAt g a 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x)
  have db : HasDerivAt h b 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add v)
  have one : HasDerivAt (fun s => ‖h s‖^2-1) (2*⟪v,b⟫) 0 := by
    simpa only [v0] using db.norm_sq.sub_const 1
  have two := (hasStrictFDerivAt_field (q := (line p q i u).2) crit.root.1).hasFDerivAt
  have f := (show HasFDerivAt _ _ (g 0) by rw [x0]; exact two).comp_hasDerivAt 0 da
  have three := along crit.root.1 (line p q i u).2 x0 da db
  rw [v0] at three
  have c := (hasDerivAt_const (0:ℝ) u).prodMk (da.prodMk db)
  have d := ((smooth_system (s := (u,x,v)) (smooth p q i) crit.root.1).differentiableAt
    one_ne_zero).hasFDerivAt
  have e := (show HasFDerivAt (system (line p q i)) (D p q i u x v) (u,g 0,h 0) by
    rw [x0,v0]; exact d).comp_hasDerivAt 0 c
  exact e.unique (one.prodMk (f.prodMk three))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldTangent
