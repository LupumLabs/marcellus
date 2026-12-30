import Max.Hypotheses.PolyMax.Scratch.Diagonal.LiftSigns
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Partial

/-! # The joint multiplier has exact separation rank 2^n

This obstruction already holds on the physical off-site domain of
every array of distinct sites in three-dimensional space. A signed
sample makes the multiplier diagonal. Its nonzero determinant gives
a physical witness by continuation in the rows and columns. In
particular all squarefree products of physical radii are independent.

There is no restriction to equilibrium pairs in this result.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Weight

open Finset Signs
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Space}

def joint (p : I → Space) (x y : Point I) := ∏ i, (radius p i x + radius p i y)

theorem exchange (p : I → Space) (x y : Point I) : joint p x y = joint p y x :=
  prod_congr rfl fun _ _ => add_comm _ _

theorem physical_eq (p : I → Space) (x y : Roots.Domain p) :
    joint p (physical x) (physical y) = Partial.weight p univ x.val y.val := by
  simp [joint,physical,radius,sign,Partial.weight]

theorem formula (inj : Function.Injective p) (y : Point I) :
    Admits p (fun x => joint p x y) :=
  Signs.prod univ fun i _ => Signs.add (radial inj i) (Signs.const _)

theorem opposite {s t : Finset I} (ne : s ≠ t) : ∃ i, sign t i = -sign s i := by
  by_contra! h
  apply ne
  ext i
  specialize h i
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp_all [sign]

theorem signed {x : Space} (off : ∀ i, x ≠ p i) :
    (Matrix.of (fun s t : Finset I => joint p ⟨s,x⟩ ⟨t,x⟩)).det ≠ 0 := by
  have eq : Matrix.of (fun s t : Finset I => joint p ⟨s,x⟩ ⟨t,x⟩) =
      Matrix.diagonal fun s => joint p ⟨s,x⟩ ⟨s,x⟩ := by
    ext s t
    rw [Matrix.of_apply,Matrix.diagonal_apply]
    by_cases e : s = t
    · subst t
      rw [if_pos rfl]
    rw [if_neg e]
    obtain ⟨i,hi⟩ := opposite e
    unfold joint
    apply prod_eq_zero (mem_univ i)
    simp [radius,hi]
  rw [eq,Matrix.det_diagonal]
  refine prod_ne_zero_iff.mpr fun s _ => prod_ne_zero_iff.mpr fun i _ => ?_
  by_cases h : i ∈ s <;> simp [radius,sign,h,sub_ne_zero.mpr (off i)]

theorem witness (inj : Function.Injective p) :
    ∃ z w : Finset I → Roots.Domain p,
      (Matrix.of fun i j => Partial.weight p univ (z i).val (w j).val).det ≠ 0 := by
  obtain ⟨x,hx⟩ := ((Set.finite_range p).countable.dense_compl ℝ).nonempty
  have off (i : I) : x ≠ p i := fun eq => hx ⟨i,eq.symm⟩
  have r := LiftSigns.recover (p := p) (R := fun _ _ => True)
    (X := fun s => ⟨s,x⟩) (Y := fun s => ⟨s,x⟩)
    (exchange p) (fun _ _ _ => trivial)
    (fun _ => ⟨_,Signs.const 1,fun _ => by simp⟩)
    (fun y => Fractions.of_admits (formula inj y)) (fun _ _ => trivial) (signed off)
  simpa only [physical_eq] using r

theorem exact_cost (inj : Function.Injective p) (k : ℕ) :
    Separation.Fits k (fun x y : Roots.Domain p => Partial.weight p univ x.val y.val) ↔
      2^Fintype.card I ≤ k := by
  constructor
  · intro h
    obtain ⟨z,w,nz⟩ := witness inj
    have le := Separation.matrix h z w
    rwa [Matrix.rank_of_isUnit _ (by rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]),
      Fintype.card_finset] at le
  intro le
  let d (i : I) (x : Roots.Domain p) := ‖x.val-p i‖
  have h := Separation.product univ (fun i x y => d i x + d i y)
    (fun i _ => Separation.add (Separation.left (d i)) (Separation.right (d i)))
  rw [card_univ] at h
  exact Separation.enlarge h le

def monomial (p : I → Space) (s : Finset I) (x : Roots.Domain p) := ∏ i ∈ s, ‖x.val-p i‖

theorem independent (inj : Function.Injective p) : LinearIndependent ℝ (monomial p) := by
  obtain ⟨z,w,nz⟩ := witness inj
  let A := Matrix.of fun i j => monomial p j (z i)
  let B := Matrix.of fun i j => monomial p iᶜ (w j)
  have eq : Matrix.of (fun i j => Partial.weight p univ (z i).val (w j).val) = A * B := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply,Partial.weight,prod_add,powerset_univ]
    simp only [A,B,Matrix.of_apply,monomial,compl_eq_univ_sdiff]
  rw [eq,Matrix.det_mul] at nz
  have live := (mul_ne_zero_iff.mp nz).1
  have lin : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (by rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero])
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have e : c = 0 := by
    apply lin
    rw [Matrix.mulVec_zero]
    funext j
    have h := congrFun hc (z j)
    simpa only [A,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply,mul_comm] using h
  exact congrFun e i

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Weight
