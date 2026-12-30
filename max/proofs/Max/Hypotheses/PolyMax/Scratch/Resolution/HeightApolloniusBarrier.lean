import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusExtremum

/-! # A cubic bound on the number of occupied sheets

For an arbitrary finite selection take one sphere strictly around it.
Multiply the sphere inequality by the square of the product of the
projection minor and the guard. Peaks on different sheets are distinct
isolated solutions of the same three equations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBarrier

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet
open HeightApolloniusZeros HeightApolloniusExtremum MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {P Q W : Poly} {k : Fin 3} {x : Point} {d w : ℕ}

def shell (R : ℝ) : Poly := C R - ∑ i : Fin 3, X i ^ 2

def wall (P Q W : Poly) (k : Fin 3) (R : ℝ) :=
  shell R * (normal P Q k * W)^2

def charge (d w : ℕ) := (2*(6*d+2*w+2))^3

theorem wall_degree (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (hw : W.totalDegree ≤ w) (k : Fin 3) (R : ℝ) :
    (tangent (normal P Q) (wall P Q W k R)).totalDegree ≤ 6*d+2*w+2 := by
  have h : (shell R).totalDegree ≤ 2 := by
    apply (totalDegree_sub ..).trans
    apply max_le (by simp)
    exact totalDegree_finsetSum_le fun i _ => (totalDegree_pow ..).trans (by simp)
  have g := (totalDegree_mul ..).trans (Nat.add_le_add (vector_degree hp hq k) hw)
  have b := (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 g)
  have a := (totalDegree_mul ..).trans (Nat.add_le_add h b)
  exact (HeightApolloniusJet.degree (vector_degree hp hq) a).trans (by omega)

theorem live (P Q W : Poly) (k : Fin 3) (R : ℝ) (y : Point)
    (h : 0 < eval y (wall P Q W k R)) :
    y ∈ Icc (fun _ => -(R+1)) (fun _ => R+1) ∧
      eval y (normal P Q k) ≠ 0 ∧ eval y W ≠ 0 := by
  simp only [wall,shell,map_mul,map_sub,eval_C,map_sum,map_pow,eval_X] at h
  have s := sub_pos.mp (pos_of_mul_pos_left h (sq_nonneg _))
  have c (i : Fin 3) : -(R+1) ≤ y i ∧ y i ≤ R+1 := by
    have a : (y i)^2 < R := lt_of_le_of_lt
      (Finset.single_le_sum (f := fun i => (y i)^2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)) s
    constructor <;> nlinarith [sq_nonneg (y i+1/2),sq_nonneg (y i-1/2)]
  refine ⟨⟨fun i => (c i).1,fun i => (c i).2⟩,?_⟩
  apply mul_ne_zero_iff.mp
  intro bad
  simp [bad] at h

theorem sheets {J : Type*} [Fintype J] (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (hw : W.totalDegree ≤ w) (x : J → Point)
    (hit : ∀ j, x j ∈ locus P Q W k)
    (sep : Function.Injective (fun j => sheet P Q W k (x j))) :
    Fintype.card J ≤ charge d w := by
  obtain ⟨R,lim⟩ := (finite_range fun j => ∑ i : Fin 3, x j i ^ 2).bddAbove
  have start (j : J) : 0 < eval (x j) (wall P Q W k (R+1)) := by
    simp only [wall,shell,map_mul,map_sub,eval_C,map_sum,map_pow,eval_X]
    have e := (hit j).2.2
    exact mul_pos (sub_pos.mpr (lt_of_le_of_lt (lim (mem_range_self j)) (lt_add_one _)))
      (sq_pos_of_ne_zero (mul_ne_zero e.1 e.2))
  choose y member good using fun j =>
    peak (hit j) (start j) isCompact_Icc (live P Q W k (R+1))
  refine bound (by omega) (hp.trans (by omega)) (hq.trans (by omega))
    (wall_degree hp hq hw k (R+1)) y ?_ good
  intro i j eq
  have mi := member i
  rw [eq] at mi
  exact sep ((connectedComponentIn_eq mi).trans (connectedComponentIn_eq (member j)).symm)

theorem count (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (hw : W.totalDegree ≤ w) (T : Finset Point) (hit : ∀ x ∈ T, x ∈ locus P Q W k)
    {b : ℕ} (price : ∀ I f, Chart P Q k I f → (∀ t ∈ I, eval (f t) W ≠ 0) →
      ∀ U : Finset ℝ, (∀ t ∈ U, t ∈ I ∧ f t ∈ T) → U.card ≤ b) :
    T.card ≤ b * charge d w := by
  classical
  let L := sheet P Q W k
  let J := T.image L
  have existsX (j : J) : ∃ y ∈ T, L y = j := Finset.mem_image.mp j.property
  choose x mem eq using existsX
  have inj : Function.Injective fun j => L (x j) := by
    intro a b h
    exact Subtype.ext ((eq a).symm.trans (h.trans (eq b)))
  have cap : J.card ≤ charge d w := by
    simpa using sheets hp hq hw x (fun j => hit _ (mem j)) inj
  refine (Finset.card_le_mul_card_image (f := L) T b ?_).trans (Nat.mul_le_mul_left _ cap)
  intro S hs
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨I,f,C,left,right⟩ := chart P Q W k y
  let A := T.filter fun z => L z = L y
  have cover (z) (hz : z ∈ A) : z k ∈ I ∧ f (z k) = z := by
    obtain ⟨inT,e⟩ := Finset.mem_filter.mp hz
    apply right
    change z ∈ L y
    rw [← e]
    exact mem_connectedComponentIn (hit z inT)
  have monic : InjOn (proj k) (A : Set Point) := fun u hu v hv e =>
    (cover u hu).2.symm.trans ((congrArg f e).trans (cover v hv).2)
  change A.card ≤ b
  rw [← Finset.card_image_of_injOn monic]
  apply price I f C (fun _ h => (connectedComponentIn_subset _ _ (left _ h)).2.2.2)
  intro t h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  refine ⟨(cover z hz).1,?_⟩
  rw [proj,(cover z hz).2]
  exact (Finset.mem_filter.mp hz).1

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBarrier
