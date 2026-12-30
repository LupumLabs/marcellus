import Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleResidue

/-! # Continuation up to one removed denominator

In each anchored physical row all radii are positive. In the column
all the nonpivot radii remain positive at the one-flip test point.
The formulas for the numerator therefore have no pole there, including
at coincident physical locations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleFormula

open Finset Coordinates Signs PoleResidue Fractions
set_option autoImplicit false
noncomputable section

variable {I : Type*} [DecidableEq I] {p : I → Space}

def safe (p : I → Space) (j : I) (x : Space) (y : Point I) :=
  ∀ i, radius p i y ≠ 0 ∧ (i ≠ j → divisor p i x y ≠ 0)

theorem ordinary (j : I) (x y : Roots.Domain p) : safe p j x.val (physical y) := by
  intro i
  refine ⟨?_,fun _ => (PoleResidue.sum_pos i x y).ne'⟩
  simp [radius,physical,sign,sub_ne_zero.mpr (y.property i)]

theorem mixed (j : I) (x y : Roots.Domain p) : safe p j x.val (PoleMotion.flip j y.val) := by
  intro i
  by_cases ne : i = j
  · subst i
    simp [radius,PoleMotion.flip,sign,sub_ne_zero.mpr (y.property j)]
  simpa [radius,divisor,PoleMotion.flip,sign,physical,ne] using ordinary j x y i

theorem vector {P : Point I → Prop} (i : I) (x : Space) (k : Index) :
    On p P (fun y => disp p i x y k) :=
  of_admits (Signs.add (Signs.const ((x-p i) k))
    (Signs.sub (Signs.coord k) (Signs.const (p i k))))

theorem radial (inj : Function.Injective p) (j i : I) (x : Roots.Domain p) (k l : Index) :
    On p (safe p j x.val) (fun y => part p j i x.val y k l) := by
  let r := ‖x.val-p i‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (x.property i))
  have a : On p (safe p j x.val) (radius p i) := of_admits (Signs.radial inj i)
  have m : On p (safe p j x.val) (fun y => Secant.mean r (radius p i y)) :=
    Fractions.div (Fractions.add (Fractions.const (1/r^3))
      (Fractions.div (Fractions.const 1) (Fractions.pow a 3)
        (fun y h => pow_ne_zero _ (h i).1))) (Fractions.const 2) (by norm_num)
  refine Fractions.sub (Fractions.mul (Fractions.const _) m) ?_
  by_cases ne : i = j
  · subst i
    simp only [if_true]
    exact Fractions.const 0
  simp only [if_neg ne]
  have s : On p (safe p j x.val) (fun y => Secant.slope r (radius p i y)) :=
    Fractions.div (Fractions.add (Fractions.add (Fractions.const (r^2))
      (Fractions.mul (Fractions.const r) a)) (Fractions.pow a 2))
      (Fractions.mul (Fractions.mul (Fractions.mul (Fractions.const 2)
        (Fractions.add (Fractions.const r) a)) (Fractions.const (r^3))) (Fractions.pow a 3))
      (fun y h => mul_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) ((h i).2 ne)) (pow_ne_zero _ hr)) (pow_ne_zero _ (h i).1))
  exact Fractions.mul s (Fractions.mul (vector i x.val k) (vector i x.val l))

variable [Fintype I]

theorem formula (inj : Function.Injective p) (q : I → ℝ) (j : I) (x : Roots.Domain p) :
    On p (safe p j x.val) (fun y => numerator p q j x.val y) := by
  let P := safe p j x.val
  let r := ‖x.val-p j‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (x.property j))
  have a : On p P (radius p j) := of_admits (Signs.radial inj j)
  have c : On p P (fun y => scalar (q j) r (radius p j y)) :=
    Fractions.mul (Fractions.const (-q j))
      (Fractions.div (Fractions.add (Fractions.add (Fractions.const (r^2))
        (Fractions.mul (Fractions.const r) a)) (Fractions.pow a 2))
        (Fractions.mul (Fractions.const (2*r^3)) (Fractions.pow a 3))
        (fun y h => mul_ne_zero (by positivity) (pow_ne_zero _ (h j).1)))
  have b (k l : Index) : On p P (fun y => base p q j x.val y k l) :=
    Fractions.sum univ (fun i _ => Fractions.mul (Fractions.const (q i))
      (radial inj j i x k l))
  have d := Fractions.det (M := base p q j x.val) b
  have g := Fractions.det (M := fun y =>
    base p q j x.val y + PoleUpdate.outer (disp p j x.val y)) (fun k l =>
      Fractions.add (b k l) (Fractions.mul (vector j x.val k) (vector j x.val l)))
  exact Fractions.add (Fractions.mul (Fractions.add (Fractions.const r) a) d)
    (Fractions.mul c (Fractions.sub g d))

theorem value (inj : Function.Injective p) (q : I → ℝ) (j : I) (x y : Roots.Domain p) :
    PoleRows.Value p (PoleMotion.flip j y.val)
      (fun z => divisor p j x.val (physical z) * Roots.kernel p q x z)
      (numerator p q j x.val (PoleMotion.flip j y.val)) := by
  simp_rw [← clear]
  exact PoleRows.of_on (formula inj q j x) (mixed j x y) (ordinary j x)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleFormula
