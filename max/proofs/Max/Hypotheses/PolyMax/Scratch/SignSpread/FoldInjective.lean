import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldNull

/-! # The four physical rows have zero common kernel at every simple event

Cramer's numerator gives a differentiable lift into the library
system. Invertibility upstairs kills the derivative of the lift.
Its spatial coordinate is the original direction times the gap.
No uniqueness of the singular position at its strength is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldInjective

open Challenge Folds Prepared Polar FoldSection FoldScale FoldNull EventZeros

set_option autoImplicit false
noncomputable section

open Resolution.SplitScale

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x b u : Space}

def Regular (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  ∀ v, Critical (height p q i x) x v → Fold (line p q i) (increment p q i x) x v

theorem kill (live : q i ≠ 0) (z : Vanishing p q i x)
    (ne : col p q i b x ≠ 0) (kernel : Null p q i x u)
    (fold : Fold (line p q i) (increment p q i x) x (FoldLift.axis p q i b x)) : u = 0 := by
  let T := FoldLift.lift p q i b ∘ point p x
  have h : HasFDerivAt T (fderiv ℝ T 0) 0 :=
    (DifferentiableAt.comp 0 (by rw [base]; exact FoldLift.diff z.1 ne)
      (diff p x).differentiableAt).hasFDerivAt
  have at0 : T 0 = (increment p q i x,x,FoldLift.axis p q i b x) := by
    rw [show T 0 = FoldLift.lift p q i b (point p x 0) from rfl,base]
    rfl
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  have away : ∀ j, (T 0).2.1 ≠ (line p q i (T 0).1).1 j := by
    rw [at0]
    exact (FoldLink.critical z ne).root.1
  have ds := (smooth_system sm away).differentiableAt one_ne_zero
  have eq := FoldNull.lift live z ne kernel (ds.hasFDerivAt.comp 0 h)
  change fderiv ℝ (system (line p q i)) (T 0) (fderiv ℝ T 0 u) = 0 at eq
  rw [at0] at eq
  have zero : fderiv ℝ T 0 u = 0 := fold.1 (eq.trans (map_zero _).symm)
  have part : (fderiv ℝ T 0 u).2.1 = gap p x • u :=
    DFunLike.congr_fun (h.snd.fst.unique (diff p x)) u
  rw [zero] at part
  exact (smul_eq_zero.mp part.symm).resolve_left (gap_pos z.1).ne'

theorem injective (live : q i ≠ 0) (z : Vanishing p q i x) (good : Regular p q i x)
    (kernel : Null p q i x u) : u = 0 := by
  obtain ⟨root,bad⟩ := characterize.mp z
  obtain ⟨v,hv⟩ := Folds.not_regular (data := height p q i x) root bad
  have ne := FoldSection.nonzero hv (good _ hv)
  exact kill live z ne kernel (good _ (FoldLink.critical z ne))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldInjective
