import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeSurface

/-! # The opposite corners of a rectangle

The two-contact problem for S1 is equivalent to finding a nonnegative
polynomial in an explicit eight-dimensional linear family vanishing at
the north-west and south-east corners of a rectangle in the positive
quadrant. The two prescribed corners must avoid the diagonal. The other
corners and all remaining test points may lie on it.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeRectangle

open ModeSurface ModePositiveLine Exclusion Angular

set_option autoImplicit false
noncomputable section

structure Support (W : Weights) (a b c d : ℝ) : Prop where
  ne : ModeChord.vector W ≠ 0
  first : surface W a b = 0
  second : surface W c d = 0
  all : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ surface W x y

variable {a b c d : ℝ} {W : Weights}

theorem swap (h : Support W a b c d) : Support W c d a b :=
  ⟨h.ne,h.second,h.first,h.all⟩

theorem transfer (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≠ b) (hcd : c ≠ d) :
    ModeChord.Support W (t a) (t b) (t c) (t d) ↔ Support W a b c d := by
  constructor
  · intro h
    exact ⟨h.ne,(zero ha hb hab).mp h.first,(zero hc hd hcd).mp h.second,quadrant.mp h.all⟩
  intro h
  exact ⟨h.ne,(zero ha hb hab).mpr h.first,(zero hc hd hcd).mpr h.second,quadrant.mpr h.all⟩

/-- The open support problem. Only positive numbers, strict ordering and
two exclusions from the diagonal are used for the input. -/
def Corners : Prop := ∀ a b c d : ℝ, 0 < a → 0 < d → a < c → d < b →
    a ≠ b → c ≠ d → ∃ W, Support W a b c d

theorem necessary (h : Separates) : Corners := by
  intro a b c d ha hd ac db ab cd
  have hb := hd.trans db
  have hc := ha.trans ac
  have str := mul_neg_of_neg_of_pos (sub_neg.mpr ((less ha hc).mpr ac))
    (sub_pos.mpr ((less hd hb).mpr db))
  obtain ⟨W,hW⟩ := ModeChord.ordered_iff.mp h _ _ _ _ ((ne ha hb).mpr ab)
    ((ne hc hd).mpr cd) str
  exact ⟨W,(transfer ha hb hc hd ab cd).mp hW⟩

theorem sufficient (h : Corners) : Separates := by
  apply ModeChord.ordered_iff.mpr
  intro p q r s hpq hrs str
  obtain ⟨a,ha,rfl⟩ := onto p
  obtain ⟨b,hb,rfl⟩ := onto q
  obtain ⟨c,hc,rfl⟩ := onto r
  obtain ⟨d,hd,rfl⟩ := onto s
  have ab := (ne ha hb).mp hpq
  have cd := (ne hc hd).mp hrs
  suffices ∃ W, Support W a b c d by
    exact this.imp fun _ w => (transfer ha hb hc hd ab cd).mpr w
  rcases mul_neg_iff.mp str with ⟨x,y⟩ | ⟨x,y⟩
  · obtain ⟨W,w⟩ := h c d a b hc hb ((less hc ha).mp (sub_pos.mp x))
      ((less hb hd).mp (sub_neg.mp y)) cd ab
    exact ⟨W,swap w⟩
  exact h a b c d ha hd ((less ha hc).mp (sub_neg.mp x))
    ((less hd hb).mp (sub_pos.mp y)) ab cd

theorem corners_iff : Separates ↔ Corners := ⟨necessary,sufficient⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeRectangle
