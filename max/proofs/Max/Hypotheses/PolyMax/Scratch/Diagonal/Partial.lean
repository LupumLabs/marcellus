import Max.Hypotheses.PolyMax.Scratch.Diagonal.Columns

/-! # Partial clearing of the physical determinant

Use a single scalar matrix for the total mean, plus one rank-one
summand per site. Every exceptional site contributes the sum of its
two radii to the joint multiplier. The remaining scalar coefficients
can be arbitrary separated approximations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Partial

open Finset Coordinates Separation Secant Columns
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I]

def blocks (p : I → Space) (q : I → ℝ) (c : I → ℝ → ℝ → ℝ) :
    Option I → Space → Space → Mat
  | none,x,y => Matrix.of fun i j => (if i = j then 1 else 0) *
      ∑ t, q t * mean ‖x-p t‖ ‖y-p t‖
  | some t,x,y => Matrix.of fun i j =>
      (-q t) * c t ‖x-p t‖ ‖y-p t‖ * (((x-p t)+(y-p t)) i * ((x-p t)+(y-p t)) j)

theorem sum (p : I → Space) (q : I → ℝ) (c : I → ℝ → ℝ → ℝ) (x y : Space) :
    (∑ t, blocks p q c t x y) = assemble p q c x y := by
  ext i j
  rw [Fintype.sum_option,Matrix.add_apply,Matrix.sum_apply,blocks,Matrix.of_apply,
    assemble,Matrix.of_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [blocks,Matrix.of_apply,entry]
  ring

def denominator (p : I → Space) : Option I → Space → Space → ℝ
  | none,_,_ => 1
  | some t,x,y => ‖x-p t‖+‖y-p t‖

theorem mean_size (p : I → Space) (q : I → ℝ) (c : I → ℝ → ℝ → ℝ) (i j : Index) :
    Fits 2 (fun x y => blocks p q c none x y i j) := by
  let a := fun x : Space => ∑ t, q t * ((1/‖x-p t‖^3)/2)
  refine Separation.change (Separation.scale (if i = j then 1 else 0)
    (add (left a) (right a))) fun x y => ?_
  rw [blocks,Matrix.of_apply]
  congr 1
  unfold a
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold mean
  ring

variable [DecidableEq I]

def weight (p : I → Space) (E : Finset I) (x y : Space) :=
  ∏ t ∈ E, (‖x-p t‖ + ‖y-p t‖)

def radial (E : Finset I) (c : I → ℝ → ℝ → ℝ) (t : I) (r s : ℝ) :=
  (if t ∈ E then |r|+|s| else 1) * c t |r| |s|

variable {d : ℕ} {E : Finset I} {c : I → ℝ → ℝ → ℝ}

theorem single (p : I → Space) (q : I → ℝ)
    (fit : ∀ t, Fits d (radial E c t)) (hd : 0 < d)
    (t : Option I) (i j : Index) :
    Fits (4*d) (fun x y => factor (E.image some) (fun s => denominator p s x y) t *
      blocks p q c t x y i j) := by
  cases t with
  | none =>
    refine Separation.change (enlarge (mean_size p q c i j) (by omega)) fun x y => ?_
    simp [factor]
  | some t =>
    let v (i : Index) (x : Space) := (x-p t) i
    have disp (u : Index) := add (left (v u)) (right (v u))
    have coord := mul (disp i) (disp j)
    have w := precomp (fit t) (fun x => ‖x-p t‖) (fun y => ‖y-p t‖)
    refine Separation.change (Separation.scale (-q t) (mul coord w)) fun x y => ?_
    simp only [factor,mem_image,Option.some.injEq,exists_eq_right,denominator,blocks,
      Matrix.of_apply,radial,abs_norm,PiLp.add_apply,v]
    ring

def budget (n m d : ℕ) := (n+1)^3 * (2^m * (6*(4*d)^3))

/-- d counts terms for a single scalar coefficient after any clearing. -/
theorem fit (p : I → Space) (q : I → ℝ)
    (small : ∀ t, Fits d (radial E c t)) (hd : 0 < d) :
    Fits (budget (Fintype.card I) E.card d)
      (fun x y => weight p E x y * (assemble p q c x y).det) := by
  have bound := weighted (E := E.image some) (D := denominator p) (A := blocks p q c)
    (fun t ht => ?_) (single p q small hd) (fun t ht x y => ?_)
  · rw [Fintype.card_option,card_image_of_injective _ (Option.some_injective I)] at bound
    refine Separation.change bound fun x y => ?_
    rw [sum,prod_image (Option.some_injective I).injOn]
    rfl
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact add (left (fun x => ‖x-p i‖)) (right (fun y => ‖y-p i‖))
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  let u := (x-p i)+(y-p i)
  refine ⟨fun k => (-q i) * c i ‖x-p i‖ ‖y-p i‖ * u k,fun k => u k,?_⟩
  intro a b
  rw [blocks,Matrix.of_apply,mul_assoc ((-q i) * _)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Partial
