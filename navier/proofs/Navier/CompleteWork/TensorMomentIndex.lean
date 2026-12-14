import Navier.CompleteWork.MomentBounds

/-! Serial nine-component and six-mode moment sums retain every tensor
entry. Each entry has one spatial phase, so its selected polynomial has the
same square moment as the separate cosine and sine catalog contributions. -/
namespace Navier.CompleteWork.TensorMomentIndex

open scoped BigOperators
open Navier.Semantics
set_option autoImplicit false

def tensorPolynomial (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (i j : Fin 3) (mode : Fin 6) : FreeSurfaceTriadScaling.Polynomial :=
  if (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2) then
    FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode
  else FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode

theorem squareMomentNum_zero :
    FreeSurfaceTriadScaling.squareMomentNum (fun _ _ => 0)=0 := by
  simp only [FreeSurfaceTriadScaling.squareMomentNum,zero_mul,Finset.sum_const_zero]

theorem tensor_square_eq (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (i j : Fin 3) (mode : Fin 6) :
    FreeSurfaceTriadScaling.squareMomentNum (tensorPolynomial a D dtNum dtDen i j mode)=
      FreeSurfaceTriadScaling.squareMomentNum (FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode)+
      FreeSurfaceTriadScaling.squareMomentNum (FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode) := by
  by_cases cross : (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2)
  · have no_cosine : FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode=(fun _ _ => 0) := by
      funext t d
      simp only [FreeSurfaceTriadScaling.cosineNum,if_neg cross.2,if_pos cross.1]
    simp only [tensorPolynomial,if_pos cross,no_cosine,squareMomentNum_zero,zero_add]
  · have no_sine : FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode=(fun _ _ => 0) := by
      funext t d
      by_cases both : i=2 ∧ j=2
      · simp only [FreeSurfaceTriadScaling.sineNum,if_pos both]
      · have neither : ¬(i=2 ∨ j=2) := fun either => cross ⟨either,both⟩
        simp only [FreeSurfaceTriadScaling.sineNum,if_neg both,if_neg neither]
    simp only [tensorPolynomial,if_neg cross,no_sine,squareMomentNum_zero,add_zero]

def componentChart : Fin 9 ≃ (Fin 3 × Fin 3) :=
  (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm

theorem componentChart_values (component : Fin 9) :
    (componentChart component).1.val=component.val/3 ∧
    (componentChart component).2.val=component.val%3 := ⟨rfl,rfl⟩

def componentTerm (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (mode : Fin 6) (component : Fin 9) : ℤ :=
  FreeSurfaceTriadScaling.squareMomentNum (tensorPolynomial a D dtNum dtDen
    (componentChart component).1 (componentChart component).2 mode)

def serialComponentTerm (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (mode : Fin 6) (component : ℕ) : ℤ :=
  if inside : component<9 then componentTerm a D dtNum dtDen mode ⟨component,inside⟩ else 0

def componentPrefix (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (mode : Fin 6) (count : ℕ) : ℤ :=
  ∑ component∈Finset.range count,serialComponentTerm a D dtNum dtDen mode component

theorem componentPrefix_zero (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ) (mode : Fin 6) :
    componentPrefix a D dtNum dtDen mode 0=0 := by
  simp only [componentPrefix,Finset.range_zero,Finset.sum_empty]

theorem componentPrefix_succ (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (mode : Fin 6) (count : ℕ) :
    componentPrefix a D dtNum dtDen mode (count+1)=
      componentPrefix a D dtNum dtDen mode count+serialComponentTerm a D dtNum dtDen mode count :=
  Finset.sum_range_succ _ _

theorem componentPrefix_complete (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (mode : Fin 6) :
    componentPrefix a D dtNum dtDen mode 9=
      ∑ i,∑ j,(FreeSurfaceTriadScaling.squareMomentNum (FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode)+
        FreeSurfaceTriadScaling.squareMomentNum (FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode)) := by
  calc
    _=∑ component,componentTerm a D dtNum dtDen mode component :=
      (Finset.sum_fin_eq_sum_range (componentTerm a D dtNum dtDen mode)).symm
    _=∑ i,∑ j,FreeSurfaceTriadScaling.squareMomentNum (tensorPolynomial a D dtNum dtDen i j mode) := by
      let term : Fin 3 × Fin 3 → ℤ := fun pair =>
        FreeSurfaceTriadScaling.squareMomentNum (tensorPolynomial a D dtNum dtDen pair.1 pair.2 mode)
      change (∑ component,term (componentChart component))=_
      rw [componentChart.sum_comp,Fintype.sum_prod_type]
    _=_ := by simp only [tensor_square_eq]

def modeTerm (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ) (mode : ℕ) : ℤ :=
  if inside : mode<6 then componentPrefix a D dtNum dtDen ⟨mode,inside⟩ 9 else 0

def completePrefix (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ) (count : ℕ) : ℤ :=
  ∑ mode∈Finset.range count,modeTerm a D dtNum dtDen mode

theorem completePrefix_zero (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ) :
    completePrefix a D dtNum dtDen 0=0 := by
  simp only [completePrefix,Finset.range_zero,Finset.sum_empty]

theorem completePrefix_succ (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen count : ℕ) :
    completePrefix a D dtNum dtDen (count+1)=
      completePrefix a D dtNum dtDen count+modeTerm a D dtNum dtDen count :=
  Finset.sum_range_succ _ _

theorem completePrefix_complete (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ) :
    completePrefix a D dtNum dtDen 6=FreeSurfaceTriadScaling.completeMomentNum a D dtNum dtDen := by
  calc
    _=∑ mode : Fin 6,componentPrefix a D dtNum dtDen mode 9 :=
      (Finset.sum_fin_eq_sum_range (fun mode : Fin 6 => componentPrefix a D dtNum dtDen mode 9)).symm
    _=∑ mode : Fin 6,∑ i,∑ j,
        (FreeSurfaceTriadScaling.squareMomentNum (FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode)+
        FreeSurfaceTriadScaling.squareMomentNum (FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode)) := by
      simp only [componentPrefix_complete]
    _=_ := by
      unfold FreeSurfaceTriadScaling.completeMomentNum
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]

theorem tensorPolynomial_natAbs_le (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen B : ℕ)
    (bounded : ∀ i j mode t d,
      (FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode t d).natAbs≤B ∧
      (FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode t d).natAbs≤B)
    (i j : Fin 3) (mode : Fin 6) (t : Fin 3) (d : Fin 5) :
    (tensorPolynomial a D dtNum dtDen i j mode t d).natAbs≤B := by
  unfold tensorPolynomial
  split
  · exact (bounded i j mode t d).2
  · exact (bounded i j mode t d).1

theorem componentTerm_natAbs_le (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen B : ℕ)
    (bounded : ∀ i j mode t d,
      (FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode t d).natAbs≤B ∧
      (FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode t d).natAbs≤B)
    (mode : Fin 6) (component : Fin 9) :
    (componentTerm a D dtNum dtDen mode component).natAbs≤225*(B*B*151200) := by
  unfold componentTerm
  rw [←MomentIndex.momentPrefix_complete]
  exact MomentBounds.momentPrefix_natAbs_le _ B 225
    (fun t d => tensorPolynomial_natAbs_le a D dtNum dtDen B bounded _ _ mode t d)

theorem componentPrefix_natAbs_le (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen B count : ℕ)
    (bounded : ∀ i j mode t d,
      (FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode t d).natAbs≤B ∧
      (FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode t d).natAbs≤B)
    (mode : Fin 6) :
    (componentPrefix a D dtNum dtDen mode count).natAbs≤count*(225*(B*B*151200)) := by
  calc
    _≤∑ component∈Finset.range count,(serialComponentTerm a D dtNum dtDen mode component).natAbs :=
      Int.natAbs_sum_le _ _
    _≤∑ _component∈Finset.range count,225*(B*B*151200) := by
      apply Finset.sum_le_sum
      intro component _
      unfold serialComponentTerm
      split
      · exact componentTerm_natAbs_le a D dtNum dtDen B bounded mode _
      · simp only [Int.natAbs_zero,Nat.zero_le]
    _=count*(225*(B*B*151200)) := by simp

theorem completePrefix_natAbs_le (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen B count : ℕ)
    (bounded : ∀ i j mode t d,
      (FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode t d).natAbs≤B ∧
      (FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode t d).natAbs≤B) :
    (completePrefix a D dtNum dtDen count).natAbs≤count*(9*(225*(B*B*151200))) := by
  calc
    _≤∑ mode∈Finset.range count,(modeTerm a D dtNum dtDen mode).natAbs := Int.natAbs_sum_le _ _
    _≤∑ _mode∈Finset.range count,9*(225*(B*B*151200)) := by
      apply Finset.sum_le_sum
      intro mode _
      unfold modeTerm
      split
      · exact componentPrefix_natAbs_le a D dtNum dtDen B 9 bounded _
      · simp only [Int.natAbs_zero,Nat.zero_le]
    _=count*(9*(225*(B*B*151200))) := by simp

end Navier.CompleteWork.TensorMomentIndex
