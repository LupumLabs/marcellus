import Max.Hypotheses.PolyMax.Balance.Lattice.Basic
import Max.Hypotheses.PolyMax.Balance
import Mathlib.Tactic.FinCases

/-! # The two pairs and the row as actual coplanar point charges

The negative pair has coordinates `(±√2,-1,0)`. The positive pair
is twice as far from the origin. Scaling the row by `s` and its
charges by `s³` keeps each row weight fixed in the scaled coordinates.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics Set

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def point (s : ℝ) (z : ℝ × ℝ) : Space := !₂[0,s*z.1,s*z.2]

def background : Fin 4 → Space :=
  ![!₂[√2,-1,0], !₂[-√2,-1,0], !₂[2*√2,-2,0], !₂[-2*√2,-2,0]]

def sites (m : ℕ) (s : ℝ) : Fin 4 ⊕ Fin m → Space :=
  Sum.elim background (fun j => point s (j,0))

def charges (m : ℕ) (s : ℝ) (u : ℝ × ℝ) : Fin 4 ⊕ Fin m → ℝ :=
  let a := 3 * √3 * u.1
  let b := 12 * √3 * amplitude s u
  Sum.elim ![-a,-a,b,b] (fun _ => (2/31)*s^3)

variable {s : ℝ} {m : ℕ} {z : ℝ × ℝ}

theorem point_injective (hs : 0 < s) : Function.Injective (point s) := by
  intro x y h
  have e (i : Fin 3) := congrArg (fun p : Space => p i) h
  exact Prod.ext (mul_left_cancel₀ hs.ne' (e 1)) (mul_left_cancel₀ hs.ne' (e 2))

private theorem background_injective : Function.Injective background := by
  intro i j h
  have a := congrArg (fun p : Space => p 0) h
  have b := congrArg (fun p : Space => p 1) h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | solve | norm_num [background] at a | norm_num [background] at b
    | norm_num [background] at a; linarith [show 0 < √2 by positivity]

private theorem different (s : ℝ) (i : Fin 4) (z : ℝ × ℝ) :
    background i ≠ point s z := by
  intro h
  have a := congrArg (fun p : Space => p 0) h
  fin_cases i <;> norm_num [background,point] at a

theorem sites_injective (m : ℕ) (hs : 0 < s) : Function.Injective (sites m s) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (background_injective h)
  · exact (different s i _ h).elim
  · exact (different s j _ h.symm).elim
  · have e : ((i : ℝ), (0:ℝ)) = ((j : ℝ),0) := point_injective hs h
    have eq : (i : ℝ) = (j : ℝ) := congrArg Prod.fst e
    exact congrArg Sum.inr (Fin.ext (by exact_mod_cast eq))

theorem positive (m : ℕ) {u : ℝ × ℝ} (hs : 0 < s) (hu : 0 < amplitude s u)
    (i : Fin 4 ⊕ Fin m) (hi : i ≠ .inl 0) (hj : i ≠ .inl 1) :
    0 < charges m s u i := by
  rcases i with i|i
  · fin_cases i <;> norm_num [charges] at * <;> positivity
  · change 0 < 2/31 * s^3
    positivity

theorem negative (m : ℕ) (s : ℝ) {u : ℝ × ℝ} (hu : 0 < u.1) :
    charges m s u (.inl 0) = charges m s u (.inl 1) ∧ charges m s u (.inl 0) < 0 := by
  refine ⟨rfl,?_⟩
  change -(3 * √3 * u.1) < 0
  exact neg_neg_of_pos (by positivity)

theorem flat (m : ℕ) (s : ℝ) (i : Fin 4 ⊕ Fin m) : sites m s i 2 = 0 := by
  rcases i with i|i
  · fin_cases i <;> rfl
  · change s * 0 = 0
    exact mul_zero s

theorem plane (m : ℕ) (s : ℝ) (x : Space) (hx : x ∈ affineSpan ℝ (range (sites m s))) :
    x 2 = 0 := by
  let L : Space →ₗ[ℝ] ℝ := (EuclideanSpace.proj 2).toLinearMap
  have h : affineSpan ℝ (range (sites m s)) ≤ (LinearMap.ker L).toAffineSubspace := by
    apply affineSpan_le.mpr
    rintro _ ⟨i,rfl⟩
    exact flat m s i
  exact h hx

theorem off (m : ℕ) (hs : 0 < s) (hz : z.2 ≠ 0) :
    point s z ∉ affineSpan ℝ (range (sites m s)) :=
  fun h => mul_ne_zero hs.ne' hz (plane m s _ h)

theorem away (m : ℕ) (hs : 0 < s) (hz : z.2 ≠ 0) (i : Fin 4 ⊕ Fin m) :
    point s z ≠ sites m s i :=
  fun h => off m hs hz (h.symm ▸ subset_affineSpan ℝ _ (mem_range_self i))

private theorem nc (m : ℕ) (s : ℝ) : ¬ Collinear ℝ (range (sites m s)) := by
  intro h
  have mem (i : Fin 4) : background i ∈ range (sites m s) := ⟨.inl i,rfl⟩
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (mem 0)).mp h
  obtain ⟨r,hr⟩ := hv _ (mem 1)
  obtain ⟨t,ht⟩ := hv _ (mem 2)
  have a := congrArg (fun x : Space => x 0) hr
  have b := congrArg (fun x : Space => x 1) hr
  have c := congrArg (fun x : Space => x 1) ht
  norm_num [background] at a b c
  rcases b with eq | eq
  · rw [eq] at a
    linarith [show 0 < √2 by positivity]
  · norm_num [eq] at c

theorem dimension (m : ℕ) (s : ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (range (sites m s))) = 2 := by
  have proper : affineSpan ℝ (range (sites m s)) ≠ ⊤ := by
    intro eq
    exact one_ne_zero (plane m s !₂[0,0,1] (by rw [eq]; exact AffineSubspace.mem_top ℝ _ _))
  rw [ne_eq,AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Space Space]
    at proper
  have lower := mt collinear_iff_finrank_le_one.mpr (nc m s)
  have upper := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top,show Module.finrank ℝ Space = 3 by simp [Space]] at upper
  omega

end
end Max.Hypotheses.PolyMax.Balance.Lattice
