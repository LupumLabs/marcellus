import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldAcceleration

/-! # Scalar second derivative of the required charge in a physical chart

Write σ for the strength increment and v for the unit spatial tangent.
The curvature equation is σ'' times the projected unit-source response
plus the fixed-charge axial cubic equals zero. The parameter is measured
in spatial units and need not agree with the reversal time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldHeight

open Electrostatics Challenge Folds Prepared Polar FoldParameter FoldAcceleration

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {u : ℝ} {A : X →L[ℝ] ℝ} {γ : ℝ → X}

def radial (p : Fin n → Space) (i : Fin n) (x v : Space) := ⟪v,ray p i x⟫

theorem transverse (crit : Critical (line p q i u) x v)
    (fold : Fold (line p q i) u x v) : radial p i x v ≠ 0 := by
  have off : x ≠ p i := by simpa only [line,Generic.sites] using crit.root.1 i
  rw [radial,real_inner_comm,ray,real_inner_smul_left]
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (dist_ne_zero.mpr off)))
    (PolarRegular.radial crit fold)

theorem smooth (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    ContDiffAt ℝ 2 (force (line p q i)) (u,x) := by
  have f : ContDiffAt ℝ 2 (field p q) x := by
    apply ContDiffAt.sum
    intro j _
    exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (off j)).pow 3)
      (pow_ne_zero 3 (dist_ne_zero.mpr (off j)))).smul (contDiffAt_id.sub contDiffAt_const)
  have r : ContDiffAt ℝ 2 (ray p i) x := by
    exact (((contDiffAt_id.dist ℝ contDiffAt_const (off i)).pow 3).inv
      (pow_ne_zero _ (dist_ne_zero.mpr (off i)))).smul (contDiffAt_id.sub contDiffAt_const)
  have eq : force (line p q i) = fun w : X => field p q w.2 + w.1 • ray p i w.2 :=
    funext fun _ => Polar.add ..
  rw [eq]
  exact (f.comp (u,x) contDiffAt_snd).add (contDiffAt_fst.smul (r.comp (u,x) contDiffAt_snd))

theorem chart (crit : Critical (line p q i u) x v)
    (fold : Fold (line p q i) u x v) :
    ∃ A γ, Chart (force (line p q i)) (u,x) v A γ := by
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  have off : ∀ j, x ≠ p j := by simpa only [line,Generic.sites] using crit.root.1
  exact curve (smooth off q i u) crit.root.2 (fold.onto_force sm crit.root.1) crit.unit
    ((force_fixed sm crit.root.1 v).trans crit.ker)

theorem acceleration (crit : Critical (line p q i u) x v)
    (c : Chart (force (line p q i)) (u,x) v A γ) :
    (acc γ (A (u,x))).1 * radial p i x v + FoldDetRate.cubic p (line p q i u).2 x v = 0 := by
  have off : ∀ j, x ≠ p j := by simpa only [line,Generic.sites] using crit.root.1
  have sm := smooth off q i u
  have h := chain c sm
  rw [spatial sm] at h
  have eq : (fun y => force (line p q i) (u,y)) = field p (line p q i u).2 := by
    simp only [force,line,Generic.sites]
  rw [eq] at h
  have test := congrArg (fun w => ⟪w,v⟫) h
  simp only [inner_add_left,inner_zero_left] at test
  have pay := PolarRegular.projection crit (acc γ (A (u,x))).1 (acc γ (A (u,x))).2
  rw [Prod.mk.eta] at pay
  rw [pay,real_inner_comm v _,real_inner_comm v (ray p i x),add_comm] at test
  exact test

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldHeight
