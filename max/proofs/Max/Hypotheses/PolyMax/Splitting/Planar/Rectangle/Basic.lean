import Max.Hypotheses.PolyMax.Splitting.Planar.Rectangle.Fixed

/-! # Strict rectangle principle

Orient the first displacement by its left face value at the same height,
and the second by its lower face value at the same abscissa. Clip the
result to the rectangle. A fixed point lies in the interior, where neither
coordinate can have been clipped.
-/

namespace Max.Hypotheses.PolyMax.Rectangle

open Set

set_option autoImplicit false
noncomputable section

private def clip (a b x : ℝ) := max a (min b x)

private theorem mem_clip {a b : ℝ} (lt : a < b) (x : ℝ) : clip a b x ∈ Icc a b :=
  ⟨le_max_left _ _,max_le lt.le (min_le_left _ _)⟩

private theorem clip_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) : clip a b x = x := by
  rw [clip,min_eq_right hx.2,max_eq_right hx.1]

private theorem clip_zero {a b x f g h : ℝ} (lt : a < b) (hx : x ∈ Icc a b)
    (sign : g * h < 0) (left : x = a → f = g) (right : x = b → f = h)
    (eq : clip a b (x + g * f) = x) : x ∈ Ioo a b ∧ f = 0 := by
  have ne : g ≠ 0 := left_ne_zero_of_mul sign.ne
  have lo : a < x := by
    refine lt_of_le_of_ne hx.1 fun same => ?_
    rw [left same.symm] at eq
    have pos := add_lt_add_right (mul_self_pos.mpr ne) x
    have inside : a < min b (x + g * g) := lt_min lt (by linarith)
    exact same.not_lt ((inside.trans_le (le_max_right _ _)).trans_eq eq)
  have hi : x < b := by
    refine lt_of_le_of_ne hx.2 fun same => ?_
    rw [right same] at eq
    have inside : min b (x + g * h) < b := (min_le_right _ _).trans_lt (by linarith)
    exact same.not_lt (eq.symm.trans_lt (max_lt lt inside))
  refine ⟨⟨lo,hi⟩,?_⟩
  have inside : x + g * f ∈ Icc a b := by
    constructor
    · by_contra! bad
      rw [clip,max_eq_left ((min_le_right _ _).trans bad.le)] at eq
      exact lo.ne eq
    · by_contra! bad
      rw [clip,min_eq_left bad.le,max_eq_right lt.le] at eq
      exact hi.ne' eq
  rw [clip_of_mem inside] at eq
  exact (mul_eq_zero.mp (add_eq_left.mp eq)).resolve_left ne

/-- Strict Poincaré-Miranda on a rectangle. -/
theorem miranda {a b c d : ℝ} {F : ℝ × ℝ → ℝ × ℝ} (ab : a < b) (cd : c < d)
    (cont : ContinuousOn F (Icc a b ×ˢ Icc c d))
    (vertical : ∀ y ∈ Icc c d, (F (a,y)).1 * (F (b,y)).1 < 0)
    (horizontal : ∀ x ∈ Icc a b, (F (x,c)).2 * (F (x,d)).2 < 0) :
    ∃ z ∈ Ioo a b ×ˢ Ioo c d, F z = 0 := by
  let Q := Icc a b ×ˢ Icc c d
  let clamp := fun z : ℝ × ℝ => (clip a b z.1,clip c d z.2)
  have cc : Continuous clamp := by unfold clamp clip; fun_prop
  have into (z) : clamp z ∈ Q := ⟨mem_clip ab _,mem_clip cd _⟩
  let step := fun z : ℝ × ℝ =>
    (z.1 + (F (a,z.2)).1 * (F z).1,z.2 + (F (z.1,c)).2 * (F z).2)
  have left : ContinuousOn (fun z : ℝ × ℝ => F (a,z.2)) Q :=
    cont.comp (continuousOn_const.prodMk continuousOn_snd) (fun _ hz => ⟨left_mem_Icc.mpr ab.le,hz.2⟩)
  have lower : ContinuousOn (fun z : ℝ × ℝ => F (z.1,c)) Q :=
    cont.comp (continuousOn_fst.prodMk continuousOn_const) (fun _ hz => ⟨hz.1,left_mem_Icc.mpr cd.le⟩)
  have cs : ContinuousOn step Q :=
    (continuousOn_fst.add (left.fst.mul cont.fst)).prodMk
      (continuousOn_snd.add (lower.snd.mul cont.snd))
  obtain ⟨z,hz,h⟩ := fixed (isCompact_Icc.prod isCompact_Icc)
    (cc.comp (cs.comp_continuous cc into)) (fun z => into (step (clamp z)))
  have same : clamp z = z := Prod.ext (clip_of_mem hz.1) (clip_of_mem hz.2)
  change clamp (step (clamp z)) = z at h
  rw [same] at h
  obtain ⟨hx,fx⟩ := clip_zero (f := (F z).1) ab hz.1 (vertical z.2 hz.2)
    (fun e => by rw [← e]) (fun e => by rw [← e]) (congrArg Prod.fst h)
  obtain ⟨hy,fy⟩ := clip_zero (f := (F z).2) cd hz.2 (horizontal z.1 hz.1)
    (fun e => by rw [← e]) (fun e => by rw [← e]) (congrArg Prod.snd h)
  exact ⟨z,⟨hx,hy⟩,Prod.ext fx fy⟩

/-- Face tests after choosing a quadrant, in positive coordinates. -/
structure Opposite (a b : ℝ) (F : ℝ × ℝ → ℝ × ℝ) : Prop where
  vertical : ∀ y ∈ Icc (0 : ℝ) 1, (F (a,y)).1 * (F (b,y)).1 < 0
  horizontal : ∀ x ∈ Icc a b, (F (x,0)).2 * (F (x,1)).2 < 0

theorem Opposite.zero {a b : ℝ} {F : ℝ × ℝ → ℝ × ℝ} (h : Opposite a b F) (lt : a < b)
    (cont : ContinuousOn F (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ∃ z ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 1, F z = 0 :=
  miranda lt zero_lt_one cont h.vertical h.horizontal

end
end Max.Hypotheses.PolyMax.Rectangle
