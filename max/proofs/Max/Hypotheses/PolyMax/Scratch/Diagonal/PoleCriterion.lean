import Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleFormula

/-! # A test for arbitrary multipliers represented by fractions

Assume W has the indicated numerator and denominator in its column
variable, each admitting the real signed continuation. The denominator
must not vanish on physical pairs. It is allowed to vanish at a mixed
pair. Continuity is requested only of the numerator along one-flip
diagonals. No symmetry of W is needed.

A finite separation rank for W times the determinant forces the
continued numerator to vanish wherever the computed residue does
not. This condition is local to the mixed pairs in the statement.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleCriterion

open Finset Coordinates Signs PoleMotion PoleResidue Filter Topology
set_option autoImplicit false
noncomputable section

theorem atom_cont {a : Space} (ha : a ≠ 0) : ContinuousAt atom a := by
  have h := norm_ne_zero_iff.mpr ha
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [atom,Matrix.of_apply]
  fun_prop (disch := positivity)

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Space} {q : I → ℝ}
  {W : Roots.Domain p → Roots.Domain p → ℝ} {k : ℕ}

theorem background_cont (q : I → ℝ) (j : I) {x : Space} (off : ∀ i, x ≠ p i) :
    ContinuousAt (background p q j) x := by
  apply tendsto_finsetSum
  intro i _
  exact ((atom_cont (sub_ne_zero.mpr (off i))).comp
    (f := fun y => y-p i) (continuousAt_id.sub continuousAt_const)).tendsto.const_smul _

theorem residue_cont (q : I → ℝ) (j : I) {x : Space} (off : ∀ i, x ≠ p i) :
    ContinuousAt (residue p q j) x := by
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off j))
  have v : ContinuousAt (fun z => (2:ℝ) • (z-p j)) x := by fun_prop
  have s : ContinuousAt (fun z => q j / (2*‖z-p j‖^4)) x := by fun_prop (disch := positivity)
  let f (z : Space) := (background p q j z,(2:ℝ) • (z-p j))
  have h : ContinuousAt f x := (background_cont q j off).prodMk v
  have g := (PoleUpdate.continuous.continuousAt (x := f x)).comp (f := f) h
  exact s.mul g

structure Representation (p : I → Space) (W : Roots.Domain p → Roots.Domain p → ℝ)
    (N D : Space → Point I → ℝ) : Prop where
  top : ∀ x : Roots.Domain p, Admits p (N x.val)
  bottom : ∀ x : Roots.Domain p, Admits p (D x.val)
  live : ∀ x y : Roots.Domain p, D x.val (physical y) ≠ 0
  represents : ∀ x y : Roots.Domain p, N x.val (physical y) = D x.val (physical y) * W x y
  mixed : ∀ j (x : Roots.Domain p), ContinuousAt (fun z => N z (flip j z)) x.val

variable {N D : Space → Point I → ℝ}

theorem necessary (inj : Function.Injective p) (w : Representation p W N D)
    (fit : Separation.Fits k (fun x y => W x y * Roots.kernel p q x y))
    (j : I) (x : Roots.Domain p) :
    N x.val (flip j x.val) * residue p q j x.val = 0 := by
  rw [← at_flip q j x.property]
  let d (u : Roots.Domain p) (y : Point I) := D u.val y * divisor p j u.val y
  let r (a b : Space) := N a (flip j b) * numerator p q j a (flip j b)
  refine cancel inj j fit (D := d) (R := r) ?_ ?_ ?_ ?_ ?_ x
  · intro u
    exact Signs.mul (w.bottom u) (Signs.add (Signs.const _) (Signs.radial inj j))
  · intro u v
    exact mul_ne_zero (w.live u v) (PoleResidue.sum_pos j u v).ne'
  · intro u
    simp [d,divisor,PoleMotion.flip,radius,sign]
  · intro u
    have hc := (w.mixed j u).mul (residue_cont q j u.property)
    refine hc.congr ?_
    have ev : ∀ᶠ z in 𝓝 u.val, ∀ i, z ≠ p i :=
      eventually_all.mpr fun i => continuousAt_id.eventually_ne (u.property i)
    filter_upwards [ev] with z off
    simp only [r,at_flip q j off,Pi.mul_apply]
  intro a b
  have h := PoleRows.mul (PoleRows.direct (w.top a)) (PoleFormula.value inj q j a b)
  have eq : (fun z => N a.val (physical z) * (divisor p j a.val (physical z) *
      Roots.kernel p q a z)) =
      fun z => d a (physical z) * (W a z * Roots.kernel p q a z) := by
    funext z
    rw [w.represents a z]
    unfold d
    ring
  rw [eq] at h
  exact h

theorem vanish (inj : Function.Injective p) (w : Representation p W N D)
    (fit : Separation.Fits k (fun x y => W x y * Roots.kernel p q x y))
    (j : I) (x : Roots.Domain p) (pole : residue p q j x.val ≠ 0) :
    N x.val (flip j x.val) = 0 :=
  (mul_eq_zero.mp (necessary inj w fit j x)).resolve_right pole

theorem bare (inj : Function.Injective p) (fit : Separation.Fits k (Roots.kernel p q))
    (j : I) (x : Roots.Domain p) : residue p q j x.val = 0 := by
  have w : Representation p (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) :=
    ⟨fun _ => Signs.const 1,fun _ => Signs.const 1,fun _ _ => one_ne_zero,
      fun _ _ => (one_mul _).symm,fun _ _ => continuousAt_const⟩
  simpa only [one_mul] using necessary inj w
    (Separation.change fit (fun _ _ => (one_mul _).symm)) j x

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleCriterion
