import Max.Hypotheses.PolyMax.Sheet.Monic.System
import Max.Hypotheses.PolyMax.Sheet.Monic.Window

/-! # Degrees of the cleared monic system

A reference numerator omits its own squared-distance factor. The
corresponding reference coordinate restores that spatial degree.
Every numerator therefore fits the same box, including the anchor.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Finset
open Bidegree (Degree constant left_mem right_mem)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {E : Finset (Fin n)} {p : Fin n → Space} {t : ℝ}

private theorem factors_mem (s : Finset (Ref j E)) :
    (fun z => ∏ i ∈ s, D p j E t z i.val.val) ∈ block j E (s.card,0) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact constant _ _
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi]
    rw [show (s.card+1,0) = ((1,0) : Degree) + (s.card,0) by simp [Nat.add_comm]]
    exact Bidegree.mul (square_row (p := p) (j := j) (E := E) (t := t) i.val.val) ih

theorem product_mem :
    (fun z => product p t z) ∈ block j E (Fintype.card (Ref j E),0) := by
  simpa only [product,card_univ] using factors_mem (p := p) (t := t) (j := j) (E := E) univ

theorem numerator_mem (i : Fin n) :
    (fun z => numerator p t z i) ∈ block j E (Fintype.card (Ref j E),1) := by
  by_cases a : i = j
  · simp only [numerator,dif_pos a]
    exact Bidegree.mono (a := (Fintype.card (Ref j E),0))
      (b := (Fintype.card (Ref j E),1)) ⟨le_rfl,Nat.zero_le _⟩
      (product_mem (p := p) (j := j) (E := E) (t := t))
  by_cases b : i ∈ E
  · simp only [numerator,dif_neg a,dif_pos b]
    have v := Bidegree.mul (product_mem (p := p) (j := j) (E := E) (t := t))
      (right_mem (α := X j E) (β := Test j E) ⟨⟨i,a⟩,b⟩)
    rw [show ((Fintype.card (Ref j E),0) : Degree) + (0,1) =
      (Fintype.card (Ref j E),1) by simp] at v
    exact v
  let h : Ref j E := ⟨⟨i,a⟩,b⟩
  simp only [numerator,dif_neg a,dif_neg b]
  have card : (univ.erase h).card + 1 = Fintype.card (Ref j E) := by
    rw [card_erase_add_one (mem_univ h),card_univ]
  apply Bidegree.mono (a := ((1,0) : Degree) + ((univ.erase h).card,0))
  · exact ⟨((Nat.add_comm _ _).trans card).le,Nat.zero_le _⟩
  exact Bidegree.mul (left_mem (α := X j E) (β := Test j E) (.inr h))
    (factors_mem (p := p) (t := t) (univ.erase h))

private theorem sum_rows {ι : Type} [Fintype ι] {d : Degree} (f : ι → Point j E → ℝ)
    (hf : ∀ i, f i ∈ block j E d) : (fun z => ∑ i, f i z) ∈ block j E d := by
  simpa only [← Finset.sum_apply] using (block j E d).sum_mem (t := univ) (fun i _ => hf i)

private theorem force_row (q : Fin n → ℝ) (k : Fin 3) :
    (fun z => system p q j E t z (.inl (.inl (some k)))) ∈
      block j E (3 * Fintype.card (Ref j E) + 1,3) := by
  let r := Fintype.card (Ref j E)
  have d : 3 • ((r,1) : Degree) + (1,0) = (3*r+1,3) := by ext <;> simp
  have prod : (fun z => product p t z) ∈ block j E (r,1) :=
    Bidegree.mono (a := (r,0)) (b := (r,1)) ⟨le_rfl,Nat.zero_le _⟩
      (product_mem (p := p) (j := j) (E := E) (t := t))
  simp only [system, Sum.elim_inl, Option.elim]
  rw [← d]
  refine Submodule.sub_mem _ ?_ ?_
  · refine sum_rows (fun i z => q i * numerator p t z i ^ 3 *
      (z.1 (.inl (some k)) - p i k)) fun i => ?_
    exact Bidegree.mul ((block j E _).smul_mem (q i)
      (Bidegree.pow (numerator_mem (j := j) (E := E) (p := p) (t := t) i) 3))
      (Submodule.sub_mem (block j E (1,0)) (left_mem (α := X j E) (β := Test j E) (.inl (some k))) (constant _ _))
  rw [add_comm]
  have a := Bidegree.mul ((block j E (1,0)).smul_mem t
    (Submodule.sub_mem _ (square_row (p := p) (j := j) (E := E) (t := t) j) (constant (t^2) _)))
    (Bidegree.pow prod 3)
  simp_rw [mul_comm _ ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space) k)]
  exact (block j E _).smul_mem _ a

/-- All rows fit the same bidegrees used in the projective count. -/
theorem system_degrees (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (E : Finset (Fin n)) (t : ℝ) (i : X j E ⊕ Test j E) :
    (fun z => system p q j E t z i) ∈ block j E (degrees j E i) := by
  rcases i with ((_ | k) | i) | i
  · simp only [system,Sum.elim_inl,Option.elim,degrees]
    refine Submodule.sub_mem _ (Bidegree.mono (a := (1,0)) (by decide)
      (left_mem (α := X j E) (β := Test j E) (.inl none))) ?_
    refine sum_rows (fun k z => z.1 (.inl (some k))^2) fun k => ?_
    exact Bidegree.pow (left_mem (α := X j E) (β := Test j E) (.inl (some k))) 2
  · exact force_row q k
  · simp only [system,Sum.elim_inl,Sum.elim_inr,degrees]
    refine (block j E (2,0)).sub_mem ?_ ?_
    · exact Bidegree.pow (left_mem (α := X j E) (β := Test j E) (.inr i)) 2
    have v := Bidegree.mul (square_row (p := p) (j := j) (E := E) (t := t) i.val.val)
      (square_row (p := p) (j := j) (E := E) (t := t) j)
    rw [show ((1,0) : Degree) + (1,0) = (2,0) by decide] at v
    exact v
  simp only [system,Sum.elim_inr,degrees]
  refine (block j E (1,2)).sub_mem ?_ ?_
  · have v := Bidegree.mul (Bidegree.pow (right_mem (α := X j E) i) 2)
      (square_row (p := p) (j := j) (E := E) (t := t) i.val.val)
    rw [show 2 • ((0,1) : Degree) + (1,0) = (1,2) by decide] at v
    exact v
  exact Bidegree.mono (a := (1,0)) (b := (1,2)) (by decide)
    (square_row (p := p) (j := j) (E := E) (t := t) j)

end
end Max.Hypotheses.PolyMax.Sheet.Monic
