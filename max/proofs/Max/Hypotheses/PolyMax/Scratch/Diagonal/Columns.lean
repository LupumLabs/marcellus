import Max.Hypotheses.PolyMax.Scratch.Diagonal.Coordinates

/-! # Joint clearing only once for a family of rank-one matrices

Expand the determinant of a sum by choosing a summand for each column.
Whenever a chosen exceptional summand repeats, its two proportional
columns kill the determinant. Thus the product of the exceptional
denominators clears every nonzero term once. This saves two copies of
the product compared with clearing all entries before taking the
three-dimensional determinant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Columns

open Finset Coordinates Separation
set_option autoImplicit false
noncomputable section

variable {T X Y : Type*}

def piece (A : T → Mat) (f : Index → T) : Mat :=
  Matrix.of fun i j => A (f j) i j

theorem expand [Fintype T] (A : T → Mat) :
    (∑ t, A t).det = ∑ f, (piece A f).det := by
  simp only [Matrix.det_apply,Matrix.sum_apply,piece,Matrix.of_apply]
  rw [sum_comm (s := univ) (t := univ) (f := fun (f : Index → T) σ =>
    Equiv.Perm.sign σ • ∏ j, A (f j) (σ j) j)]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum (fun j t => A t (σ j) j),Finset.smul_sum]

/-- If the summand at t has rank at most one, using it in two different
columns always contributes zero, even if one of those columns vanishes. -/
theorem repeat_zero {A : T → Mat} {t : T} {f : Index → T} {j k : Index}
    (ne : j ≠ k) (hj : f j = t) (hk : f k = t)
    (factor : ∃ u v : Index → ℝ, ∀ i l, A t i l = u i * v l) :
    (piece A f).det = 0 := by
  classical
  obtain ⟨u,v,hu⟩ := factor
  let M : Mat := Matrix.of fun i l => if f l = t then u i else A (f l) i l
  let w := fun l => if f l = t then v l else 1
  have eq : piece A f = Matrix.of fun i l => w l * M i l := by
    ext i l
    by_cases e : f l = t
    · simp [piece,w,M,e,hu,mul_comm]
    simp [piece,w,M,e]
  have det : M.det = 0 :=
    Matrix.det_zero_of_column_eq ne fun i => by simp [M,hj,hk]
  rw [eq,Matrix.det_mul_row,det,mul_zero]

variable [DecidableEq T] {E : Finset T} {f : Index → T}

def used (E : Finset T) (f : Index → T) := univ.filter fun j => f j ∈ E

def factor (E : Finset T) (D : T → ℝ) (t : T) := if t ∈ E then D t else 1

theorem distribute (inj : Set.InjOn f (used E f)) (D : T → ℝ) :
    ∏ t ∈ E, D t =
      (∏ t ∈ E \ (used E f).image f, D t) * ∏ j, factor E D (f j) := by
  have sub : (used E f).image f ⊆ E := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hj).2
  rw [← prod_sdiff (f := D) sub,prod_image inj]
  simp only [used,prod_filter,factor]

def cleared (E : Finset T) (D : T → ℝ) (A : T → Mat) (f : Index → T) : Mat :=
  Matrix.of fun i j => factor E D (f j) * A (f j) i j

theorem identity (inj : Set.InjOn f (used E f)) (D : T → ℝ) (A : T → Mat) :
    (∏ t ∈ E, D t) * (piece A f).det =
      (∏ t ∈ E \ (used E f).image f, D t) * (cleared E D A f).det := by
  have eq : cleared E D A f = Matrix.of fun i j => factor E D (f j) * piece A f i j := rfl
  rw [distribute inj,eq,Matrix.det_mul_row,mul_assoc]

variable {D : T → X → Y → ℝ} {A : T → X → Y → Mat} {k : ℕ}

/-- A separation bound for one assignment of labels to columns. -/
theorem piece_size (f : Index → T)
    (denom : ∀ t ∈ E, Fits 2 (D t))
    (ready : ∀ t i j, Fits k (fun x y =>
      factor E (fun s => D s x y) t * A t x y i j))
    (outer : ∀ t ∈ E, ∀ x y, ∃ u v : Index → ℝ, ∀ i j, A t x y i j = u i * v j) :
    Fits (2^E.card * (6*k^3)) (fun x y =>
      (∏ t ∈ E, D t x y) * (piece (fun t => A t x y) f).det) := by
  by_cases inj : Set.InjOn f (used E f)
  · let V := E \ (used E f).image f
    have small : V.card ≤ E.card := card_le_card sdiff_subset
    have h₁ := enlarge (product V D (fun t ht => denom _ (mem_sdiff.mp ht).1))
      (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    have h₂ := det_size (F := fun x y => cleared E (fun t => D t x y) (fun t => A t x y) f)
      (fun i j => ready (f j) i j)
    exact Separation.change (mul h₁ h₂) fun x y => (identity inj _ _).symm
  unfold Set.InjOn at inj
  push Not at inj
  obtain ⟨j,hj,l,_,eq,ne⟩ := inj
  refine Separation.change (enlarge Separation.zero (Nat.zero_le _)) fun x y => ?_
  rw [repeat_zero ne rfl eq.symm (outer (f j) (mem_filter.mp hj).2 x y),mul_zero]

theorem weighted [Fintype T] (denom : ∀ t ∈ E, Fits 2 (D t))
    (ready : ∀ t i j, Fits k (fun x y =>
      factor E (fun s => D s x y) t * A t x y i j))
    (outer : ∀ t ∈ E, ∀ x y, ∃ u v : Index → ℝ, ∀ i j, A t x y i j = u i * v j) :
    Fits (Fintype.card T ^ 3 * (2^E.card * (6*k^3))) (fun x y =>
      (∏ t ∈ E, D t x y) * (∑ t, A t x y).det) := by
  have h := total univ (fun f x y =>
    (∏ t ∈ E, D t x y) * (piece (fun t => A t x y) f).det)
      (fun f _ => piece_size f denom ready outer)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at h
  refine Separation.change h fun x y => ?_
  rw [expand,mul_sum]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Columns
