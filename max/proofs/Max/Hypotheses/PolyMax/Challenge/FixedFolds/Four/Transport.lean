import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Resultant

/-! # Transport of the elimination formulas -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

variable {R S : Type}

def System.map (f : R → S) (s : System R) : System S :=
  ⟨f s.A,f s.B,f s.C,f s.f₃,f s.f₂,f s.f₁,f s.f₀⟩

def Row.map (f : R → S) (s : Row R) : Row S := ⟨f s.L,f s.N,f s.E⟩

structure Preserves [Add R] [Sub R] [Mul R] [Add S] [Sub S] [Mul S] (f : R → S) : Prop where
  add (u v) : f (u+v) = f u + f v
  sub (u v) : f (u-v) = f u - f v
  mul (u v) : f (u*v) = f u * f v

section Map

variable [Add R] [Sub R] [Mul R] [Add S] [Sub S] [Mul S] {f : R → S}

theorem Preserves.row (h : Preserves f) (s : System R) :
    s.row.map f = (s.map f).row := by
  simp only [Row.map,System.row,System.map,h.sub,h.add,h.mul]

theorem Preserves.chart (h : Preserves f) (p q s a b t : R) :
    (chart p q s a b t).map f = chart (f p) (f q) (f s) (f a) (f b) (f t) := by
  simp only [System.map,Four.chart,sys,h.sub,h.add,h.mul]

theorem Preserves.eliminant (h : Preserves f) (p q s a b t : R) :
    (Four.eliminant p q s a b t).map f = Four.eliminant (f p) (f q) (f s) (f a) (f b) (f t) := by
  rw [Four.eliminant,h.row,h.chart]
  rfl

theorem Preserves.E (h : Preserves f) (p q s a b t : R) :
    f (Four.eliminant p q s a b t).E = (Four.eliminant (f p) (f q) (f s) (f a) (f b) (f t)).E :=
  congrArg Row.E (h.eliminant _ _ _ _ _ _)

theorem Preserves.L (h : Preserves f) (p q s a b t : R) :
    f (Four.eliminant p q s a b t).L = (Four.eliminant (f p) (f q) (f s) (f a) (f b) (f t)).L :=
  congrArg Row.L (h.eliminant _ _ _ _ _ _)

theorem Preserves.N (h : Preserves f) (p q s a b t : R) :
    f (Four.eliminant p q s a b t).N = (Four.eliminant (f p) (f q) (f s) (f a) (f b) (f t)).N :=
  congrArg Row.N (h.eliminant _ _ _ _ _ _)

end Map

theorem preserves [CommRing R] [CommRing S] (f : R →+* S) : Preserves f :=
  ⟨map_add f,map_sub f,map_mul f⟩

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
