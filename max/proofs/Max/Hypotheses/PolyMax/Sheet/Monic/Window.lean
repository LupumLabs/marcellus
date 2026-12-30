import Max.Hypotheses.PolyMax.Bidegree.Signature
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp
import Max.Hypotheses.PolyMax.Sheet.Monic.Basic

/-! # The signed window for monic reference coordinates

The norm and the squared reference coordinates account for t+1
spatial quadratics. Clearing the reference denominators raises the
first degree of the three force rows to 3t+1. The ratio cutoff only
needs the degrees in the m test coordinates.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Set
open Bidegree (Degree ReducesAt jacobian model)
open Bidegree.Truncated

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {j : Fin n} {E : Finset (Fin n)}

/-- Bidegrees in the original order of the signed system. -/
def degrees (j : Fin n) (E : Finset (Fin n)) : X j E ⊕ Test j E → Degree
  | .inl (.inl none) => (2,0)
  | .inl (.inr _) => (2,0)
  | .inl (.inl (some _)) => (3 * Fintype.card (Ref j E)+1,3)
  | .inr _ => (1,2)

private def groupRows (j : Fin n) (E : Finset (Fin n)) :
    (Option (Ref j E) ⊕ Fin 3) ≃ X j E where
  toFun
    | .inl none => .inl none
    | .inl (some i) => .inr i
    | .inr k => .inl (some k)
  invFun
    | .inl none => .inl none
    | .inl (some k) => .inr k
    | .inr i => .inl (some i)
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

private def order (j : Fin n) (E : Finset (Fin n)) :
    ((Option (Ref j E) ⊕ Fin 3) ⊕ Test j E) ≃ (X j E ⊕ Test j E) :=
  Equiv.sumCongr (groupRows j E) (Equiv.refl _)

private theorem test_card (hj : j ∉ E) : Fintype.card (Test j E) = E.card := by
  let e : Test j E ≃ E := {
    toFun := fun i => ⟨i.val.val,i.property⟩
    invFun := fun i => ⟨⟨i.val,fun eq => hj (eq ▸ i.property)⟩,i.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

private theorem count (j : Fin n) (E : Finset (Fin n)) :
    Fintype.card (Ref j E) + Fintype.card (Test j E) + 1 = n := by
  have full := Fintype.card_subtype_compl (fun i : Relative.Ratio j => i.val ∈ E)
  have test : Fintype.card (Test j E) ≤ Fintype.card (Relative.Ratio j) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have total : Fintype.card (Relative.Ratio j) = n-1 := by
    rw [Fintype.card_subtype_compl (fun i => i = j),Fintype.card_subtype_eq,Fintype.card_fin]
  change Fintype.card (Ref j E) = Fintype.card (Relative.Ratio j) -
    Fintype.card (Test j E) at full
  have := j.pos
  omega

private theorem x_card (j : Fin n) (E : Finset (Fin n)) :
    Fintype.card (X j E) = Fintype.card (Ref j E) + 4 := by
  simp [X,Relative.Spatial,Nat.add_comm]

private def slack (n t : ℕ) := 100*n + 100 + 2*(t+1) + 3*(3*t+1)

private def box (j : Fin n) (E : Finset (Fin n)) : Degree :=
  let m := Fintype.card (Test j E)
  (m + slack n (Fintype.card (Ref j E)), (m+36)/2)

private def size (j : Fin n) (E : Finset (Fin n)) : ℕ :=
  let t := Fintype.card (Ref j E)
  let m := Fintype.card (Test j E)
  Sharp.cut t (3*t+1) (slack n t) m ((m+36)/2)

private theorem reduced {u : X j E ⊕ Test j E → ℝ} (inj : Function.Injective u) :
    ReducesAt (range fun i => model (α := X j E) (β := Test j E) (u i) (degrees j E i))
      (box j E) (size j E) := by
  let e := order j E
  rw [← e.surjective.range_comp]
  exact Sharp.reduces Fintype.card_option (Fintype.card_fin _) (x_card j E)
    (inj.comp e.injective) (degrees j E ∘ e) (by rintro (_ | _) <;> rfl)
    (a := 3 * Fintype.card (Ref j E)+1) (fun _ => rfl) (fun _ => rfl)
    (by omega) (by dsimp [slack]; omega) le_rfl (by omega)

private theorem total (j : Fin n) (E : Finset (Fin n)) :
    Bidegree.budget (degrees j E) (Fintype.card (X j E)) =
      Sharp.total (Fintype.card (Ref j E)) (3 * Fintype.card (Ref j E)+1)
        (Fintype.card (Test j E)) := by
  let e := order j E
  rw [x_card, ← Sharp.budget_eq Fintype.card_option (Fintype.card_fin _)
    (degrees j E ∘ e) (by rintro (_ | _) <;> rfl) (fun _ => rfl) (fun _ => rfl)]
  unfold Bidegree.budget
  exact congrArg (fun p : Polynomial ℕ => p.coeff (Fintype.card (Ref j E)+4))
    (Fintype.prod_equiv e
    (fun i => Bidegree.factor ((degrees j E ∘ e) i))
    (fun i => Bidegree.factor (degrees j E i)) (fun _ => rfl)).symm

private theorem degree_sum (j : Fin n) (E : Finset (Fin n)) :
    let t := Fintype.card (Ref j E)
    let m := Fintype.card (Test j E)
    (∑ i, degrees j E i) = (2*(t+1) + 3*(3*t+1) + m, 9+2*m) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_option]
  simp [degrees,Prod.mk_add_mk]
  omega

private theorem split (a b : Degree)
    (le : a+b+(Fintype.card (X j E),Fintype.card (Test j E)) ≤
      ((100*n+100,27) : Degree) + ∑ i, degrees j E i) :
    a ≤ box j E ∨ b ≤ box j E := by
  rw [degree_sum] at le
  have h₁ := le.1
  have h₂ := le.2
  simp only [Prod.fst_add,Prod.snd_add] at h₁ h₂
  by_cases h : a.2 ≤ (Fintype.card (Test j E)+36)/2
  · exact Or.inl ⟨by dsimp [box,slack]; omega,h⟩
  exact Or.inr ⟨by dsimp [box,slack]; omega,by dsimp [box]; omega⟩

/-- Constant for samples with at least n/L test labels. -/
def K (L : ℕ) := Sharp.K (111*L+105)

private theorem window (hj : j ∉ E) (big : n ≤ L*E.card) :
    2 * size j E ≤ Bidegree.budget (degrees j E) (Fintype.card (X j E)) +
      K L * 2^n * n^2 * (n.sqrt+1) := by
  rw [total]
  rw [← test_card hj] at big
  have full := count j E
  let t := Fintype.card (Ref j E)
  let m := Fintype.card (Test j E)
  have pa : 3*t+1 ≤ (111*L+105)*(m+1) := by
    dsimp [m,t]
    rw [Nat.mul_succ (111*L+105),add_mul (111*L) 105,mul_assoc 111]
    omega
  have pw : slack n t ≤ (111*L+105)*(m+1) := by
    dsimp [m,t,slack]
    rw [Nat.mul_succ (111*L+105),add_mul (111*L) 105,mul_assoc 111]
    omega
  have ph : 2*((m+36)/2) ≤ m+(111*L+105) := by omega
  refine (Sharp.window_le pa pw ph).trans (Nat.add_le_add_left ?_ _)
  have le : m+1 ≤ n := by dsimp [m]; omega
  rw [show t+m+1 = n from full]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))
    (Nat.succ_le_succ (Nat.sqrt_le_sqrt le))

/-- Uniform signed bound for a complete simple real sample with the
displayed degrees and no escape on the pencil. -/
theorem signed_bound {F : Point j E → X j E ⊕ Test j E → ℝ}
    {H : Bidegree.Form (X j E) (Test j E)} {J : Type} [Fintype J] {x : J → Point j E}
    (hj : j ∉ E) (big : n ≤ L*E.card)
    (deg : ∀ i, (fun z => F z i) ∈ block j E (degrees j E i))
    (tight : Bidegree.Signature.NoEscape (degrees j E) F)
    (degH : H ∈ block j E (100*n+100,27))
    (inj : Function.Injective x) (exactly : ∀ z, F z = 0 ↔ z ∈ range x)
    (simple : ∀ i, Function.Bijective (fderiv ℝ F (x i))) (nz : ∀ i, H (x i) ≠ 0) :
    |∑ i, if 0 < H (x i) * (jacobian F (x i)).det then (1:ℝ) else -1| ≤
      ((K L * 2^n * n^2 * (n.sqrt+1) : ℕ) : ℝ) := by
  let u (i : X j E ⊕ Test j E) : ℝ := (Fintype.equivFin _ i).val
  have hu : Function.Injective u := fun _ _ he =>
    (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective (R := ℝ) he))
  have disc := Bidegree.Signature.discrepancy hu (reduced hu) deg tight degH
    split inj exactly simple nz
  refine disc.trans ?_
  rw [sub_le_iff_le_add,add_comm]
  exact_mod_cast window hj big

end
end Max.Hypotheses.PolyMax.Sheet.Monic
