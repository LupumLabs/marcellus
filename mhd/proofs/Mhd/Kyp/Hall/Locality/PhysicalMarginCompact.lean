import Mhd.Kyp.Hall.Locality.PhysicalMarginImage

/-!
# Attainment of the common margin

Above the zero design's margin of minus one, the fixed normalized
trace bounds every shifted diagonal. The minors bound the remaining
entries. Compactness is needed only in the affine image.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin
noncomputable section

open Separation Sampled Set

variable {m R : ℕ} {t : ℝ}

private theorem trace_eq (D : Design R) (i : Fin (m/2)) (t : ℝ) :
    let P := block (sample m D t (i,true))
    let Q := block (sample m D t (i,false))
    let y := gap (m := m) i
    y*(P.a+Q.a)+P.c+Q.c = y*(4/5-4*t) := by
  simp [sample,shift,block,A,B]
  ring

private theorem trace_le {D : Design R} (h : ∀ j, (block (sample m D t j)).PSD)
    (i : Fin (m/2)) :
    (block (sample m D t (i,true))).trace + (block (sample m D t (i,false))).trace ≤
      4/5-4*t := by
  apply le_of_mul_le_mul_left _ (gap_pos (m := m) i)
  have hc := add_nonneg (h (i,true)).2.1 (h (i,false)).2.1
  unfold Block.trace
  linarith only [trace_eq D i t,mul_nonneg (sub_nonneg.mpr (gap_le_one i)) hc]

theorem upper (hm : 2 ≤ m) (h : Admits m R t) : t ≤ 1/5 := by
  obtain ⟨D,hd⟩ := h
  let i : Fin (m/2) := ⟨0,by omega⟩
  linarith only [trace_le hd i,(hd (i,true)).trace_nonneg,(hd (i,false)).trace_nonneg]

private theorem entry_bound {x : Row} (hx : (block x).PSD) (ht : (block x).trace ≤ 5)
    (k : Fin 3) : |x k| ≤ 5 := by
  simp only [Block.PSD,Block.trace,block] at hx ht
  obtain ⟨ha,hc,hd⟩ := hx
  have hm : x 0 * x 2 ≤ 5*5 :=
    mul_le_mul (by linarith only [ht,hc]) (by linarith only [ht,ha]) hc (by norm_num)
  have hb : |x 1| ≤ 5 := by nlinarith only [sq_abs (x 1),hd,hm]
  fin_cases k
  · exact (abs_of_nonneg ha).trans_le (by linarith only [ht,hc])
  · exact hb
  exact (abs_of_nonneg hc).trans_le (by linarith only [ht,ha])

private theorem bounded {D : Design R} (h : ∀ j, (block (sample m D t j)).PSD)
    (ht : -1 ≤ t) (j : Grid m) (k : Fin 3) : |sample m D t j k| ≤ 5 := by
  apply entry_bound (h j)
  obtain ⟨i,_|_⟩ := j <;>
    linarith only [trace_le h i,(h (i,true)).trace_nonneg,(h (i,false)).trace_nonneg,ht]

private def region (m R : ℕ) : Set (ℝ × Image m) :=
  {p | -1 ≤ p.1 ∧ p ∈ graph m R ∧ ∀ j, (block (p.2 j)).PSD}

private theorem closed_region (m R : ℕ) : IsClosed (region m R) := by
  rw [region,setOf_and,setOf_and,setOf_forall]
  refine (isClosed_le continuous_const continuous_fst).inter
    ((graph m R).closed_of_finiteDimensional.inter (isClosed_iInter fun j => ?_))
  simp only [Block.PSD,block,setOf_and]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

private theorem compact_region (hm : 2 ≤ m) (R : ℕ) : IsCompact (region m R) := by
  let lo : ℝ × Image m := (-1,fun _ _ => -5)
  let hi : ℝ × Image m := (1/5,fun _ _ => 5)
  apply (isCompact_Icc (a := lo) (b := hi)).of_isClosed_subset (closed_region m R)
  rintro ⟨r,X⟩ ⟨hr,⟨D,hd⟩,hp⟩
  dsimp only at hd hr hp
  subst X
  exact ⟨⟨hr,fun j k => (abs_le.mp (bounded hp hr j k)).1⟩,
    ⟨upper hm (show Admits m R r from ⟨D,hp⟩),fun j k => (abs_le.mp (bounded hp hr j k)).2⟩⟩

theorem primal_attained (hm : 2 ≤ m) (R : ℕ) :
    ∃ t, IsGreatest {r | Admits m R r} t := by
  obtain ⟨D,hd⟩ := baseline m R
  have hn : (region m R).Nonempty := ⟨(-1,sample m D (-1)),le_rfl,⟨D,rfl⟩,hd⟩
  obtain ⟨⟨t,X⟩,⟨ht,⟨E,he⟩,hp⟩,hmax⟩ :=
    (compact_region hm R).exists_isMaxOn hn continuous_fst.continuousOn
  dsimp only at ht he hp
  subst X
  refine ⟨t,⟨E,hp⟩,?_⟩
  rintro r ⟨F,hf⟩
  rcases le_total r (-1) with hr|hr
  · exact hr.trans ht
  exact hmax (show (r,sample m F r) ∈ region m R from ⟨hr,⟨F,rfl⟩,hf⟩)

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin
