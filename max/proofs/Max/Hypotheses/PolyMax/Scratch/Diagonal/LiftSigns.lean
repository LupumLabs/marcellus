import Max.Hypotheses.PolyMax.Scratch.Diagonal.Fractions

/-! # A rank witness with signed radii gives a physical rank witness

Fix the other samples and treat a nonzero determinant as a function of
one observation. Replace that observation by a physical one preserving
the determinant's nonvanishing and avoiding the forbidden pairs. Repeat
for each row and column. The output only concerns the kernel on the
whole off-site domain. The replacement points need not be equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LiftSigns

open Finset Signs Fractions
open scoped Matrix
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {p : I → Space} {R : Point I → Point I → Prop} {K : Point I → Point I → ℝ}
  {X Y : J → Point I}

/-- Replace an arbitrary set of rows. The new rows may be chosen afresh
for each determinant. -/
theorem replace (guard : ∀ y, Guard p (fun x => R x y))
    (rat : ∀ y, On p (fun x => R x y) (fun x => K x y))
    (valid : ∀ i j, R (X i) (Y j))
    (live : (Matrix.of fun i j => K (X i) (Y j)).det ≠ 0) (S : Finset J) :
    ∃ Z : J → Point I, (∀ i j, R (Z i) (Y j)) ∧
      (Matrix.of fun i j => K (Z i) (Y j)).det ≠ 0 ∧
      ∀ i ∈ S, ∃ x : Roots.Domain p, Z i = physical x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨X,valid,live,by simp⟩
  | insert i S hi ih =>
    obtain ⟨Z,safe,nz,done⟩ := ih
    let M (x : Point I) := Matrix.of fun a b => K (Function.update Z i x a) (Y b)
    let P (x : Point I) := ∀ j, R x (Y j)
    have ok : Guard p P := Fractions.all (L := fun j x => R x (Y j)) fun j => guard _
    have f : On p P (fun x => (M x).det) := by
      refine Fractions.det fun a b => ?_
      by_cases e : a = i
      · subst a
        simp only [M,Matrix.of_apply,Function.update_self]
        exact Fractions.restrict (rat _) fun _ h => h b
      simp only [M,Matrix.of_apply,Function.update_of_ne e]
      exact Fractions.const _
    have h : (M (Z i)).det ≠ 0 := by simpa [M] using nz
    obtain ⟨x,hx,good⟩ := descend ok f (safe i) h
    refine ⟨Function.update Z i (physical x),?_,good,?_⟩
    · intro a b
      by_cases e : a = i
      · subst a
        rw [Function.update_self]
        exact hx b
      rw [Function.update_of_ne e]
      exact safe a b
    intro a ha
    rcases mem_insert.mp ha with e|hs
    · subst a
      exact ⟨x,Function.update_self ..⟩
    rw [Function.update_of_ne (show a ≠ i from fun e => hi (e ▸ hs))]
    exact done a hs

theorem rows (guard : ∀ y, Guard p (fun x => R x y))
    (rat : ∀ y, On p (fun x => R x y) (fun x => K x y))
    (valid : ∀ i j, R (X i) (Y j))
    (live : (Matrix.of fun i j => K (X i) (Y j)).det ≠ 0) :
    ∃ z : J → Roots.Domain p, (∀ i j, R (physical (z i)) (Y j)) ∧
      (Matrix.of fun i j => K (physical (z i)) (Y j)).det ≠ 0 := by
  obtain ⟨Z,safe,nz,e⟩ := replace guard rat valid live univ
  choose z hz using fun i => e i (mem_univ i)
  simp_rw [hz] at safe nz
  exact ⟨z,safe,nz⟩

/-- Symmetric kernels need just one formula for the two replacements. -/
theorem recover (sym : ∀ x y, K x y = K y x) (swap : ∀ x y, R x y → R y x)
    (guard : ∀ y, Guard p (fun x => R x y))
    (rat : ∀ y, On p (fun x => R x y) (fun x => K x y))
    (valid : ∀ i j, R (X i) (Y j))
    (live : (Matrix.of fun i j => K (X i) (Y j)).det ≠ 0) :
    ∃ z w : J → Roots.Domain p,
      (Matrix.of fun i j => K (physical (z i)) (physical (w j))).det ≠ 0 := by
  obtain ⟨z,safe,nz⟩ := rows guard rat valid live
  have n : (Matrix.of fun i j => K (Y i) (physical (z j))).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    have eq : (Matrix.of fun i j => K (Y i) (physical (z j)))ᵀ =
        Matrix.of fun i j => K (physical (z i)) (Y j) := by
      ext i j
      exact sym _ _
    rwa [eq]
  obtain ⟨w,_,h⟩ := rows (X := Y) (Y := physical ∘ z) guard rat
    (fun i j => swap _ _ (safe j i)) n
  exact ⟨w,z,h⟩

theorem lower {k : ℕ} (sym : ∀ x y, K x y = K y x)
    (swap : ∀ x y, R x y → R y x) (guard : ∀ y, Guard p (fun x => R x y))
    (rat : ∀ y, On p (fun x => R x y) (fun x => K x y))
    (valid : ∀ i j, R (X i) (Y j))
    (live : (Matrix.of fun i j => K (X i) (Y j)).det ≠ 0)
    (fit : Separation.Fits k (fun x y : Roots.Domain p => K (physical x) (physical y))) :
    Fintype.card J ≤ k := by
  obtain ⟨z,w,nz⟩ := recover sym swap guard rat valid live
  have le := Separation.matrix fit z w
  rwa [Matrix.rank_of_isUnit _ (by rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero])]
    at le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LiftSigns
