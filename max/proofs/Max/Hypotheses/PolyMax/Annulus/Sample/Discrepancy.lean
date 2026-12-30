import Max.Hypotheses.PolyMax.Annulus.Sample.Basic

/-! # From cut discrepancy to truncated log means -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n m : ℕ} {u : Fin m → Fin n} {p : Fin n → Space} {δ : ℝ}

private theorem layers (hn : 0 < n) (hm : 0 < m) (hd : 0 ≤ δ)
    (s : Finset ℝ) {l b : ℝ} (le : l ≤ b) (hs : ∀ a ∈ s, l < a ∧ a ≤ b)
    (v : Fin n → ℝ) (vals : ∀ i, v i ∈ insert l s)
    (cut : ∀ t, l ≤ t → |average (above v t) - average (above v t ∘ u)| ≤ δ) :
    |average v - average (v ∘ u)| ≤ δ * (b-l) := by
  induction s using Finset.induction_on_max generalizing b v with
  | empty =>
    have eq : v = fun _ => l := by ext i; simpa using vals i
    rw [eq,average_const hn]
    simp only [Function.comp_def,average_const hm,sub_self,abs_zero]
    exact mul_nonneg hd (sub_nonneg.mpr le)
  | insert a s ha ih =>
    obtain ⟨la,ab⟩ := hs a (mem_insert_self ..)
    have ne : (insert l s).Nonempty := ⟨l,mem_insert_self ..⟩
    let c := (insert l s).max' ne
    have cm : c ∈ insert l s := max'_mem _ ne
    have low (x) (hx : x ∈ insert l s) : x ≤ c := le_max' _ x hx
    have lc := low l (mem_insert_self ..)
    have ca : c < a := (mem_insert.mp cm).elim (fun h => h.symm ▸ la) (ha c)
    have val (i) : v i ∈ insert l s ∨ v i = a := by
      simpa only [mem_insert,or_left_comm,or_assoc,or_comm] using vals i
    let w : Fin n → ℝ := fun i => min (v i) c
    have clip (i) : w i ∈ insert l s := by
      unfold w
      rcases val i with hi|hi
      · rwa [min_eq_left (low _ hi)]
      rwa [hi,min_eq_right ca.le]
    have base := ih lc (fun x hx => ⟨(hs x (mem_insert_of_mem hx)).1,
      low _ (mem_insert_of_mem hx)⟩) w clip (by
        intro t ht
        rcases le_or_gt c t with tc|tc
        · have zero : above w t = fun _ => 0 := by
            ext i
            exact if_neg ((min_le_right _ _).trans tc).not_gt
          simp [zero,average,hd]
        have eq : above w t = above v t := by ext i; simp [above,w,tc]
        rw [eq]
        exact cut _ ht)
    have decomp (i) : v i = w i + (a-c)*above v c i := by
      unfold w above
      rcases val i with h|h
      · simp [min_eq_left (low _ h),(low _ h).not_gt]
      rw [h,min_eq_right ca.le,if_pos ca]
      ring
    have eq : average v - average (v ∘ u) =
        (average w - average (w ∘ u)) +
          (a-c)*(average (above v c) - average (above v c ∘ u)) := by
      have first : v = fun i => w i + (a-c)*above v c i := funext decomp
      have second : v ∘ u = fun j => (w ∘ u) j + (a-c)*(above v c ∘ u) j :=
        funext fun j => decomp (u j)
      rw [second,congrArg average first,average_add,average_add,average_scale,average_scale]
      ring
    rw [eq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos (sub_pos.mpr ca)]
    linarith only [base,mul_le_mul_of_nonneg_left (cut c lc) (sub_nonneg.mpr ca.le),
      mul_le_mul_of_nonneg_left ab hd]

/-- Truncation costs only discrepancy times the retained logarithmic range. -/
theorem Tracks.logs (h : Tracks p u δ) (hn : 0 < n) (hm : 0 < m) (hd : 0 ≤ δ)
    (x : Fin 3 → ℂ) {b B : ℝ} (pb : 0 < b) (le : b ≤ B)
    (hi : ∀ i, ‖quad x (p i)‖ ≤ B) :
    let v := fun i => Real.log (max b ‖quad x (p i)‖)
    |average v - average (v ∘ u)| ≤ δ * (Real.log B - Real.log b) := by
  intro v
  have lo (i) : Real.log b ≤ v i := Real.log_le_log pb (le_max_left ..)
  have bound (i) : v i ≤ Real.log B :=
    Real.log_le_log (pb.trans_le (le_max_left ..)) (max_le le (hi i))
  refine layers hn hm hd ((univ.image v).filter (Real.log b < ·)) (Real.log_le_log pb le)
    ?_ v ?_ ?_
  · intro a ha
    obtain ⟨ha,lt⟩ := mem_filter.mp ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨lt,bound i⟩
  · intro i
    rcases (lo i).eq_or_lt with eq|lt
    · exact mem_insert.mpr (.inl eq.symm)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem v (mem_univ _),lt⟩)
  intro t ht
  have eq : above v t = above (fun i => ‖quad x (p i)‖) (Real.exp t) := by
    ext i
    have hb := (Real.log_le_iff_le_exp pb).mp ht
    simp only [above,v,Real.lt_log_iff_exp_lt (pb.trans_le (le_max_left ..)),
      lt_max_iff,hb.not_gt,false_or]
  rw [eq]
  exact h _ _

end
end Max.Hypotheses.PolyMax.Annulus.Sample
