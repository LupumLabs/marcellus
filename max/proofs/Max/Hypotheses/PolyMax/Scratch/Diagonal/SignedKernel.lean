import Max.Hypotheses.PolyMax.Scratch.Diagonal.Weight

/-! # The signed extension of the weighted secant determinant

Each occurrence of a radius, including the one in the denominator
of the outer-product coefficient, uses the same sign at a given site
and observation. The guard excludes opposite equal radii as well as
zero radii. These exceptional pairs are avoided in all rank transfers.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.SignedKernel

open Finset Signs Coordinates
set_option autoImplicit false
noncomputable section

variable {I : Type*} [DecidableEq I] {p : I → Space}

def regular (p : I → Space) (x y : Point I) :=
  ∀ i, radius p i x ≠ 0 ∧ radius p i y ≠ 0 ∧ radius p i x + radius p i y ≠ 0

def summand (p : I → Space) (i : I) (x y : Point I) (j k : Index) :=
  (if j = k then 1 else 0) * Secant.mean (radius p i x) (radius p i y) -
    Secant.slope (radius p i x) (radius p i y) *
      (((x.site-p i)+(y.site-p i)) j * ((x.site-p i)+(y.site-p i)) k)

theorem swap (p : I → Space) (x y : Point I) (h : regular p x y) : regular p y x :=
  fun i => ⟨(h i).2.1,(h i).1,by rw [add_comm]; exact (h i).2.2⟩

theorem reverse (p : I → Space) (i : I) (x y : Point I) (j k : Index) :
    summand p i x y j k = summand p i y x j k := by
  unfold summand Secant.mean Secant.slope
  rw [add_comm (y.site-p i)]
  ring

theorem rational (inj : Function.Injective p) (i : I) (y : Point I) (j k : Index) :
    Fractions.On p (fun x => regular p x y) (fun x => summand p i x y j k) := by
  let P := fun x => regular p x y
  have a : Fractions.On p P (radius p i) := Fractions.of_admits (Signs.radial inj i)
  have b : Fractions.On p P (fun _ => radius p i y) := Fractions.const _
  have m : Fractions.On p P (fun x => Secant.mean (radius p i x) (radius p i y)) :=
    Fractions.div (Fractions.add
      (Fractions.div (Fractions.const 1) (Fractions.pow a 3)
        (fun x h => pow_ne_zero _ (h i).1))
      (Fractions.div (Fractions.const 1) (Fractions.pow b 3)
        (fun x h => pow_ne_zero _ (h i).2.1))) (Fractions.const 2) (by norm_num)
  have c : Fractions.On p P (fun x => Secant.slope (radius p i x) (radius p i y)) :=
    Fractions.div (Fractions.add
      (Fractions.add (Fractions.pow a 2) (Fractions.mul a b)) (Fractions.pow b 2))
      (Fractions.mul (Fractions.mul (Fractions.mul (Fractions.const 2)
        (Fractions.add a b)) (Fractions.pow a 3)) (Fractions.pow b 3))
      (fun x h => mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (h i).2.2)
        (pow_ne_zero _ (h i).1)) (pow_ne_zero _ (h i).2.1))
  have u (l : Index) :
      Fractions.On p P (fun x => ((x.site-p i)+(y.site-p i)) l) :=
    Fractions.of_admits (Signs.add (Signs.sub (Signs.coord l) (Signs.const (p i l)))
      (Signs.const ((y.site-p i) l)))
  exact Fractions.sub (Fractions.mul (Fractions.const _) m)
    (Fractions.mul c (Fractions.mul (u j) (u k)))

variable [Fintype I]

def block (p : I → Space) (q : I → ℝ) (x y : Point I) : Mat :=
  Matrix.of fun j k => ∑ i, q i * summand p i x y j k

def value (p : I → Space) (q : I → ℝ) (x y : Point I) :=
  Weight.joint p x y * (block p q x y).det

theorem exchange (p : I → Space) (q : I → ℝ) (x y : Point I) :
    value p q x y = value p q y x := by
  have eq : block p q x y = block p q y x := by
    ext i j
    exact sum_congr rfl fun t _ => congrArg (q t * ·) (reverse p t x y i j)
  rw [value,value,eq,Weight.exchange]

theorem physical_eq (p : I → Space) (q : I → ℝ) (x y : Roots.Domain p) :
    value p q (physical x) (physical y) =
      Partial.weight p univ x.val y.val * Roots.kernel p q x y := by
  have eq : block p q (physical x) (physical y) =
      assemble p q (fun _ => Secant.slope) x.val y.val := by
    ext i j
    simp [block,physical,summand,radius,sign,assemble,entry]
  rw [value,Weight.physical_eq,eq,true_det]
  rfl

theorem guard (inj : Function.Injective p) (y : Point I) :
    Fractions.Guard p (fun x => regular p x y) := by
  refine Fractions.all (L := fun i x =>
    radius p i x ≠ 0 ∧ radius p i y ≠ 0 ∧ radius p i x + radius p i y ≠ 0) ?_
  intro i
  have a := Signs.radial inj i
  have b := Signs.const (p := p) (radius p i y)
  exact ⟨_,Signs.mul a (Signs.mul b (Signs.add a b)),fun x => by simp⟩

theorem formula (inj : Function.Injective p) (q : I → ℝ) (y : Point I) :
    Fractions.On p (fun x => regular p x y) (fun x => value p q x y) := by
  refine Fractions.mul (Fractions.of_admits (Weight.formula inj y))
    (Fractions.det (M := fun x => block p q x y) fun j k => ?_)
  exact Fractions.sum univ (fun i _ =>
    Fractions.mul (Fractions.const (q i)) (rational inj i y j k))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.SignedKernel
