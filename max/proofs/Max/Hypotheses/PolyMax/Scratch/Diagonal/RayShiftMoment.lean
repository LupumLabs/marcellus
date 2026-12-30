import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMask

/-! # The signed positive moments of the paired nodes

Both nodes of a site share one shifted amplitude. Their opposite
signs cancel the remote leading term before selecting a pivot.
The price of isolating an active site depends only on its own
separation from each exterior member of the support.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMoment

open Finset RayRationalFrame RayShiftFrame RayShiftNodes RayShiftChoice
open RaySeriesPower RaySeriesFilter RayShiftMask Resolution.SplitScale
set_option autoImplicit false
noncomputable section

abbrev Row (n : ℕ) := Fin 3 × Fin (2*n)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n}
  {x : Space} {β B : ℝ} {i : Fin n} {O : Finset (Fin n)}

def coeff (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (β : ℝ)
    (k : Fin 3) (l : Token n) (x : Space) :=
  (if l.2 then 1 else -1) * (q l.1 * (x-p l.1) k / span p f β l.1 x ^ 3)

def moment (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (β : ℝ) (r : Row n) :=
  term univ (node p f β) (coeff p q f β r.1) (r.2.val+1)

def Ceiling (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (β : ℝ)
    (x : Space) (B : ℝ) := ∀ r, |moment p q f β r x| ≤ B

theorem single (top : Ceiling p q f β x B) (out : i ∉ O)
    (support : ∀ j, j ≠ i → j ∉ O → q j = 0) (k : Fin 3) :
    |q i * (x-p i) k / span p f β i x ^ 3| * |node p f β (i,true) x| *
      RayShiftMask.paid p f β x i O ≤ B := by
  let u := fun l => node p f β l x
  let c := fun l => coeff p q f β k l x
  have small (j) (hj : j < 2*n) : |read u c j| ≤ B := top (k,⟨j,hj⟩)
  have h := cap (w := u) (k := 0) small (by simpa using room out)
  rw [test,sum_eq_single (i,true)] at h
  · simpa only [RayShiftMask.paid,c,u,coeff,if_true,one_mul,zero_add,pow_one,abs_mul] using h
  · rintro ⟨j,b⟩ _ ne
    by_cases present : (j,b) ∈ outside i O
    · rw [hide (show ∃ l ∈ outside i O, u (j,b) = u l from ⟨_,present,rfl⟩),mul_zero]
    have off : j ∉ O := fun hj =>
      present (mem_insert_of_mem (mem_product.mpr ⟨hj,mem_univ _⟩))
    have diff : j ≠ i := by
      rintro rfl
      cases b with
      | false => exact present (mem_insert_self ..)
      | true => exact ne rfl
    simp [c,coeff,support j diff off]
  simp

theorem amount [NeZero n] (h : Fits p f x) (choose : Chosen p f x β)
    (top : Ceiling p q f β x B) (out : i ∉ O)
    (support : ∀ j, j ≠ i → j ∉ O → q j = 0) :
    gap p x * |q i| / (1280000 * dist x (p i)^3) * RayShiftMask.guard p x i O ≤ B := by
  obtain ⟨k,big⟩ := RaySeriesLower.big x (p i)
  have off := (offset h choose.1 i).1
  have pos := spos h.pos choose.1 i
  have dp : 0 ≤ diff p f β i x := nonneg_of_mul_nonneg_right
    ((dist_nonneg.trans off) : 0 ≤ 8 * span p f β i x * diff p f β i x) (by positivity)
  have pay := RaySeriesLower.weight (q i) (rpos h i) pos dp
    (by norm_num : (0:ℝ) < 8) (span_le h choose.1 i) big ((nearest p x _).trans off)
  have lead := (interval h choose.1 (i,true)).1.trans (le_abs_self _)
  have cover := RayShiftMask.lower h choose out
  have valid := RayShiftMask.nonneg p x i O
  apply le_trans _ (single top out support k)
  calc
    _ = gap p x * |q i| / (1250*8 * dist x (p i)^3) * (1/128) *
        RayShiftMask.guard p x i O := by ring
    _ ≤ |q i * (x-p i) k / span p f β i x ^ 3| * diff p f β i x * (1/128) *
        RayShiftMask.guard p x i O := by gcongr
    _ = |q i * (x-p i) k / span p f β i x ^ 3| * (1/64) *
        (diff p f β i x / 2 * RayShiftMask.guard p x i O) := by ring
    _ ≤ _ := by gcongr

theorem physical [NeZero n] (h : Fits p f x) (choose : Chosen p f x β)
    (top : Ceiling p q f β x B) (i : Fin n) :
    gap p x * |q i| / (1280000 * dist x (p i)^3) *
      RayShiftMask.guard p x i (univ.erase i) ≤ B :=
  amount h choose top (notMem_erase i _) fun j ne miss =>
    (miss (mem_erase.mpr ⟨ne,mem_univ j⟩)).elim

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMoment
