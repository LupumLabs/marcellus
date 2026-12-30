import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftChoice

/-! # Cancelling any selected exterior positions

The mask spends two factors for each exterior site and one for
the anchor of the distinguished site. All remaining sites may have
zero strength. This permits subsequent estimates after merging
arbitrary clusters while keeping the original frame.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMask

open Finset RayRationalFrame RayShiftFrame RayShiftNodes RaySeriesFilter RayShiftChoice
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {f : Chart n} {x : Space} {β : ℝ}
  {i : Fin n} {O : Finset (Fin n)}

def outside (i : Fin n) (O : Finset (Fin n)) : Finset (Token n) :=
  insert (i,false) (O ×ˢ univ)

def guard (p : Fin n → Space) (x : Space) (i : Fin n) (O : Finset (Fin n)) :=
  ∏ j ∈ O, apart p x i j ^ 2

def paid (p : Fin n → Space) (f : Chart n) (β : ℝ) (x : Space)
    (i : Fin n) (O : Finset (Fin n)) :=
  |mask (outside i O) (fun l => node p f β l x) (node p f β (i,true) x)|

theorem room (out : i ∉ O) : (outside i O).card < 2*n := by
  have lt : O.card < n := by
    have hs : O ⊂ univ := ⟨subset_univ _,fun bad => out (bad (mem_univ i))⟩
    simpa using card_lt_card hs
  simp only [outside,card_insert_of_notMem (show (i,false) ∉ O ×ˢ univ by simp [out]),
    card_product,card_univ,Fintype.card_bool]
  omega

theorem nonneg (p : Fin n → Space) (x : Space) (i : Fin n) (O : Finset (Fin n)) :
    0 ≤ guard p x i O := prod_nonneg (fun _ _ => sq_nonneg _)

variable [NeZero n]

theorem live (h : Fits p f x) (sep : ∀ j ∈ O, p i ≠ p j) :
    0 < guard p x i O :=
  prod_pos (fun j hj => pow_pos (RayShiftChoice.live h i j (sep j hj)) 2)

theorem lower (h : Fits p f x) (choose : Chosen p f x β) (out : i ∉ O) :
    diff p f β i x / 2 * guard p x i O ≤ paid p f β x i O := by
  have skip : (i,false) ∉ O ×ˢ univ := by simp [out]
  rw [paid,mask,outside,prod_insert skip,abs_mul,abs_prod,prod_product]
  apply mul_le_mul _ _ (nonneg ..) (abs_nonneg _)
  · have lo := part_le h choose.1 (i,true) (i,false)
    rw [diff,div_le_iff₀ (by norm_num),mul_comm]
    exact (le_abs_self _).trans lo
  refine prod_le_prod (fun _ _ => sq_nonneg _) (fun j _ => ?_)
  rw [Fintype.prod_bool,sq]
  exact mul_le_mul (choose.2 (i,true) (j,true)) (choose.2 (i,true) (j,false))
    (RayShiftChoice.nonneg ..) (abs_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMask
