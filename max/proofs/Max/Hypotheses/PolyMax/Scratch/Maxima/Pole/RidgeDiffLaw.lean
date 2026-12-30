import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiff

/-! # Soundness of iterating the directional derivative

A relation which respects scalar arithmetic also respects our jet computations
and their lifts to pairs. In particular it can express enclosure by intervals
or differentiation along a curve. The predicate s restricts the domain of the
two singular functions of squared distance.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffLaw

open RidgeBoxTest RidgeDiff

set_option autoImplicit false

variable {α β : Type} {o : Ops α} {p : Ops β} {r s : α → β → Prop}
    {P : Fin 6 → Site α} {Q : Fin 6 → Site β} {x y : α} {a b : β}

def Both (r : α → β → Prop) (z : D α) (w : D β) := r z.v w.v ∧ r z.d w.d

def Values (s : α → β → Prop) (z : D α) (w : D β) := s z.v w.v

structure Same (r : α → β → Prop) (z : Site α) (w : Site β) : Prop where
  a : r z.a w.a
  c : r z.c w.c
  q : r z.q w.q

structure Related (r : α → β → Prop) (z : Jet α) (w : Jet β) : Prop where
  B : r z.B w.B
  Bx : r z.Bx w.Bx
  By : r z.By w.By
  F : r z.F w.F
  Fx : r z.Fx w.Fx
  Fy : r z.Fy w.Fy

variable [Add α] [Sub α] [Neg α] [Mul α] [Add β] [Sub β] [Neg β] [Mul β]

/-- Preservation of each primitive operation. -/
structure Law (o : Ops α) (p : Ops β) (r s : α → β → Prop) : Prop where
  zero : r o.zero p.zero
  one : r o.one p.one
  half3 : r o.half3 p.half3
  add : ∀ {x y a b}, r x a → r y b → r (x + y) (a + b)
  sub : ∀ {x y a b}, r x a → r y b → r (x - y) (a - b)
  neg : ∀ {x a}, r x a → r (-x) (-a)
  mul : ∀ {x y a b}, r x a → r y b → r (x * y) (a * b)
  inv : ∀ {x a}, r x a → s x a → r (o.inv x) (p.inv a)
  ker : ∀ {x a}, r x a → s x a → r (o.ker x) (p.ker a)

variable (h : Law o p r s)
include h

theorem Law.up : Law o.up p.up (Both r) (Values s) := by
  refine ⟨⟨h.zero, h.zero⟩, ⟨h.one, h.zero⟩, ⟨h.half3, h.zero⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x y => ⟨h.add x.1 y.1, h.add x.2 y.2⟩
  · exact fun x y => ⟨h.sub x.1 y.1, h.sub x.2 y.2⟩
  · exact fun x => ⟨h.neg x.1, h.neg x.2⟩
  · exact fun x y => ⟨h.mul x.1 y.1, h.add (h.mul x.2 y.1) (h.mul x.1 y.2)⟩
  · intro u v x t
    have i := h.inv x.1 t
    exact ⟨i, h.mul (h.neg x.2) (h.mul i i)⟩
  intro u v x t
  have k := h.ker x.1 t
  exact ⟨k, h.mul (h.mul (h.mul (h.neg h.half3) k) (h.inv x.1 t)) x.2⟩

theorem Law.freeze (H : ∀ i, Same r (P i) (Q i)) (i : Fin 6) :
    Same (Both r) (o.freeze P i) (p.freeze Q i) :=
  ⟨⟨(H i).a, h.zero⟩, ⟨(H i).c, h.zero⟩, ⟨(H i).q, h.zero⟩⟩

private theorem Law.add_jet {j k : Jet α} {m n : Jet β} (u : Related r j m)
    (v : Related r k n) : Related r (j + k) (m + n) :=
  ⟨h.add u.B v.B, h.add u.Bx v.Bx, h.add u.By v.By,
    h.add u.F v.F, h.add u.Fx v.Fx, h.add u.Fy v.Fy⟩

variable (H : ∀ i, Same r (P i) (Q i)) (hx : r x a) (hy : r y b)
    (ok : ∀ i, s (radius x y (P i)) (radius a b (Q i)))

include H hx hy ok

theorem Law.row : Related r (rows o P x y) (rows p Q a b) := by
  have step (i) : Related r (summand o x y (P 2).a (P 2).c (P i))
      (summand p a b (Q 2).a (Q 2).c (Q i)) := by
    have u := h.sub hx (H i).a
    have v := h.sub hy (H i).c
    have hr : r (radius x y (P i)) (radius a b (Q i)) :=
      h.add (h.mul u u) (h.mul v v)
    have I := h.inv hr (ok i)
    have w := h.mul (H i).q (h.ker hr (ok i))
    have L := h.add (h.mul (h.sub hx (H 2).a) (h.sub (H 2).c (H i).c))
      (h.mul (h.sub (H 2).c hy) (h.sub (H 2).a (H i).a))
    have E := h.mul (h.add (h.add L L) L) I
    have U := h.add (h.add u u) u
    exact ⟨h.mul w L, h.mul w (h.sub (h.sub (H 2).c (H i).c) (h.mul u E)),
      h.mul w (h.sub (h.sub (H i).a (H 2).a) (h.mul v E)), h.mul w u,
      h.mul w (h.sub h.one (h.mul (h.mul U u) I)), h.neg (h.mul w (h.mul (h.mul U v) I))⟩
  exact h.add_jet (h.add_jet (h.add_jet (h.add_jet (step 0) (step 1)) (step 3))
    (step 4)) (step 5)

theorem Law.G : r (RidgeDiff.G o P x y) (RidgeDiff.G p Q a b) := by
  have j := h.row H hx hy ok
  have t := h.sub hx (H 2).a
  have s' := h.sub (H 2).c hy
  have R := h.add (h.mul t t) (h.mul s' s')
  exact h.add (h.mul (h.mul t R) (h.sub (h.mul j.By j.Fx) (h.mul j.Bx j.Fy)))
    (h.mul j.F (h.sub (h.mul (h.add (h.add t t) t) (h.add (h.mul t j.By) (h.mul s' j.Bx)))
      (h.mul R j.By)))

theorem Law.DG : r (RidgeDiff.DG o P x y) (RidgeDiff.DG p Q a b) := by
  have j := h.row H hx hy ok
  have X' : Both r ⟨x, X o P x y⟩ ⟨a, X p Q a b⟩ := ⟨hx, j.By⟩
  have Y' : Both r ⟨y, Y o P x y⟩ ⟨b, Y p Q a b⟩ := ⟨hy, h.neg j.Bx⟩
  exact (h.up.G (h.freeze H) X' Y' (fun i => ok i)).2

theorem Law.DDG : r (RidgeDiff.DDG o P x y) (RidgeDiff.DDG p Q a b) := by
  have j := h.row H hx hy ok
  have X' : Both r ⟨x, X o P x y⟩ ⟨a, X p Q a b⟩ := ⟨hx, j.By⟩
  have Y' : Both r ⟨y, Y o P x y⟩ ⟨b, Y p Q a b⟩ := ⟨hy, h.neg j.Bx⟩
  exact (h.up.DG (h.freeze H) X' Y' (fun i => ok i)).2

end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffLaw
