import Navier.CompleteWorkWitness.Moments

/-! The exact54 component terms and their serial prefixes. The trace charge
uses only the complete normal-normal entry; no mixed signs are removed from
the action sum. All bounds hold before the final lower clamp. -/
namespace Navier.CompleteWorkWitness.AggregateModel
open Navier.CompleteWork Navier.Semantics
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

abbrev Family := Fin 6 → Fin 9 → Moments.Polynomial

def chart : Fin 54 ≃ Fin 6×Fin 9 := (finProdFinEquiv : Fin 6×Fin 9 ≃ Fin 54).symm

def traceTerm (P : Family) (index : Fin 54) : ℤ :=
  let mc:=chart index
  if mc.2=8 then Moments.bilinear (P mc.1 mc.2) (P mc.1 mc.2) else 0

def actionTerm (P Q : Family) (index : Fin 54) : ℤ :=
  let mc:=chart index
  Moments.bilinear (P mc.1 mc.2) (Q mc.1 mc.2)

def strainTerm (Q : Family) (index : Fin 54) : ℤ := actionTerm Q Q index

def serial (f : Fin 54 → ℤ) (index : ℕ) : ℤ := if h:index<54 then f ⟨index,h⟩ else 0

def momentPrefix (f : Fin 54 → ℤ) (count : ℕ) : ℤ := ∑ index∈Finset.range count,serial f index

def trace (P : Family) (count : ℕ) : ℤ := momentPrefix (traceTerm P) count
def action (P Q : Family) (count : ℕ) : ℤ := momentPrefix (actionTerm P Q) count
def strain (Q : Family) (count : ℕ) : ℤ := momentPrefix (strainTerm Q) count

theorem prefix_zero (f : Fin 54 → ℤ) : momentPrefix f 0=0 := by simp [momentPrefix]
theorem prefix_succ (f : Fin 54 → ℤ) (count : ℕ) :
    momentPrefix f (count+1)=momentPrefix f count+serial f count := Finset.sum_range_succ _ _
theorem prefix_complete (f : Fin 54 → ℤ) : momentPrefix f 54=∑ index,f index :=
  (Finset.sum_fin_eq_sum_range f).symm

theorem prefix_bound (f : Fin 54 → ℤ) (B count : ℕ) (bounded : ∀ index,(f index).natAbs≤B) :
    (momentPrefix f count).natAbs≤count*B := by
  calc
    _≤∑ index∈Finset.range count,(serial f index).natAbs := Int.natAbs_sum_le _ _
    _≤∑ _index∈Finset.range count,B := by
      apply Finset.sum_le_sum
      intro index _
      unfold serial
      split
      · exact bounded _
      · simp
    _=count*B := by simp

theorem prefix_nonneg (f : Fin 54 → ℤ) (nonnegative : ∀ index,0≤f index) (count : ℕ) :
    0≤momentPrefix f count := by
  apply Finset.sum_nonneg
  intro index _
  unfold serial
  split
  · exact nonnegative _
  · rfl

theorem traceTerm_nonneg (P : Family) (index : Fin 54) : 0≤traceTerm P index := by
  change 0≤(if (chart index).2=8 then
    Moments.bilinear (P (chart index).1 (chart index).2) (P (chart index).1 (chart index).2) else 0)
  split
  · exact Moments.bilinear_self_nonneg _
  · rfl

theorem trace_nonneg (P : Family) (count : ℕ) : 0≤trace P count := prefix_nonneg _ (traceTerm_nonneg P) _
theorem strain_nonneg (Q : Family) (count : ℕ) : 0≤strain Q count :=
  prefix_nonneg _ (fun _ => Moments.bilinear_self_nonneg _) _

theorem trace_le_complete (P : Family) (count : ℕ) (inside : count≤54) : trace P count≤trace P 54 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono inside)
  intro index _ _
  unfold serial
  split
  · exact traceTerm_nonneg _ _
  · rfl

theorem trace_complete (P : Family) : trace P 54=∑ m,Moments.bilinear (P m 8) (P m 8) := by
  rw [trace,prefix_complete]
  let term : Fin 6×Fin 9 → ℤ := fun mc => if mc.2=8 then Moments.bilinear (P mc.1 mc.2) (P mc.1 mc.2) else 0
  change (∑ index,term (chart index))=_
  rw [chart.sum_comp]
  simp [term,Fintype.sum_prod_type]

theorem action_complete (P Q : Family) : action P Q 54=∑ m,∑ c,Moments.bilinear (P m c) (Q m c) := by
  rw [action,prefix_complete]
  let term : Fin 6×Fin 9 → ℤ := fun mc => Moments.bilinear (P mc.1 mc.2) (Q mc.1 mc.2)
  change (∑ index,term (chart index))=_
  rw [chart.sum_comp]
  simp only [term,Fintype.sum_prod_type]

theorem trace_le_raw (P : Family) (count : ℕ) (inside : count≤54) :
    trace P count≤∑ m,∑ c,Moments.bilinear (P m c) (P m c) := by
  calc
    _≤trace P 54 := trace_le_complete P count inside
    _=∑ m,Moments.bilinear (P m 8) (P m 8) := trace_complete P
    _≤∑ m,∑ c,Moments.bilinear (P m c) (P m c) := by
      apply Finset.sum_le_sum
      intro m _
      exact Finset.single_le_sum (fun c _ => Moments.bilinear_self_nonneg (P m c)) (Finset.mem_univ 8)

theorem bilinear_bound (p q : Moments.Polynomial) (P Q : ℕ)
    (hp : ∀ t d,(p t d).natAbs≤P) (hq : ∀ t d,(q t d).natAbs≤Q) :
    (Moments.bilinear p q).natAbs≤225*(P*Q*151200) := by
  rw [←Moments.prefix_complete]
  exact Moments.prefix_bound p q P Q 225 hp hq

theorem action_prefix_bound (p q : Family) (P Q count : ℕ)
    (hp : ∀ m c t d,(p m c t d).natAbs≤P) (hq : ∀ m c t d,(q m c t d).natAbs≤Q) :
    (action p q count).natAbs≤count*(225*(P*Q*151200)) :=
  prefix_bound _ _ _ (fun _ => bilinear_bound _ _ P Q (hp _ _) (hq _ _))

theorem trace_prefix_bound (p : Family) (P count : ℕ) (inside : count≤54)
    (hp : ∀ m c t d,(p m c t d).natAbs≤P) :
    (trace p count).natAbs≤6*(225*(P*P*151200)) := by
  have monotone : (trace p count).natAbs≤(trace p 54).natAbs := by
    rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs,Int.natCast_natAbs,
      abs_of_nonneg (trace_nonneg p count),abs_of_nonneg (trace_nonneg p 54)]
    exact trace_le_complete p count inside
  apply monotone.trans
  rw [trace_complete]
  calc
    _≤∑ m,(Moments.bilinear (p m 8) (p m 8)).natAbs := Int.natAbs_sum_le _ _
    _≤∑ _m : Fin 6,225*(P*P*151200) := by
      apply Finset.sum_le_sum
      intro m _
      exact bilinear_bound _ _ P P (hp _ _) (hp _ _)
    _=6*(225*(P*P*151200)) := by simp

end
end Navier.CompleteWorkWitness.AggregateModel
