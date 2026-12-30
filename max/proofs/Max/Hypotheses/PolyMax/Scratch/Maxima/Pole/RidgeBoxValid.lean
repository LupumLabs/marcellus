import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxTest

/-! # Real consequences of the angular interval certificate -/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxValid

open RidgeBoxRange RidgeBoxTest

set_option autoImplicit false
noncomputable section

structure Fits (P : Site Band) (p : Site ℝ) : Prop where
  a : Covers P.a p.a
  c : Covers P.c p.c
  q : Covers P.q p.q

private structure Encloses (R : Row Band) (r : Row ℝ) : Prop where
  b : Covers R.b r.b
  dx : Covers R.dx r.dx
  dy : Covers R.dy r.dy
  f : Covers R.f r.f

private theorem Encloses.add {R S : Row Band} {r s : Row ℝ}
    (hr : Encloses R r) (hs : Encloses S s) : Encloses (R + S) (r + s) :=
  ⟨hr.b.add hs.b, hr.dx.add hs.dx, hr.dy.add hs.dy, hr.f.add hs.f⟩

private theorem enclose {X Y H K : Band} {x y h k : ℝ} {P : Site Band} {p : Site ℝ}
    (hx : Covers X x) (hy : Covers Y y) (hh : Covers H h) (hk : Covers K k)
    (hp : Fits P p) (hr : 0 < (radius X Y P).lo) :
    Encloses (term recip root X Y H K P) (term Inv.inv Real.sqrt x y h k p) := by
  have hu := hx.sub hp.a
  have hv := hy.sub hp.c
  have hR : Covers (radius X Y P) (radius x y p) := (hu.mul hu).add (hv.mul hv)
  have hI := hR.recip hr
  have hU : 0 < (radius X Y P).hi := by
    exact_mod_cast (mul_pos (hR.pos hr) scale_real).trans_le hR.2
  have hS := hI.root (Int.ediv_nonneg (mul_pos scale_pos scale_pos).le hU.le)
  have hw := hp.q.mul (hI.mul hS)
  have hL := ((hx.sub hh).mul (hk.sub hp.c)).add ((hk.sub hy).mul (hh.sub hp.a))
  have hD := ((hL.add hL).add hL).mul hI
  exact ⟨hw.mul hL, hw.mul ((hk.sub hp.c).sub (hu.mul hD)),
    hw.mul ((hp.a.sub hh).sub (hv.mul hD)), hw.mul hu⟩

def items (p : Fin 6 → Site ℝ) (x y : ℝ) (i : Fin 6) : Row ℝ :=
  term Inv.inv Real.sqrt x y (p 2).a (p 2).c (p i)

/-- Each bound concerns a point of the closed rectangle. The two horizontal
edges have opposite signs. At the right edge the final test is required
only on the angular zero set. -/
structure Bounds (p : Fin 6 → Site ℝ) (x y : ℝ) : Prop where
  vertical : 0 < (total (items p x y)).dy
  angular : 0 < ((p 2).c - y) * (total (items p x y)).dx +
    (x - (p 2).a) * (total (items p x y)).dy
  background : (total (items p x y)).f < 0
  bottom : y = -(3 / 32) → (total (items p x y)).b < 0
  top : y = 3 / 32 → 0 < (total (items p x y)).b
  exit : x = 3 / 8 → (total (items p x y)).b = 0 →
    (total (items p x y)).f + (items p x y 2).f < 0

variable {X Y : Band} {x y : ℝ} {p : Fin 6 → Site ℝ}

theorem sound (fit : ∀ i, Fits (data i) (p i)) (hx : Covers X x) (hy : Covers Y y)
    (test : good X Y = true) : Bounds p x y := by
  simp only [good, valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hdy⟩, hang⟩, hbg⟩, hb⟩, ht⟩, he⟩ := test
  let f := fun i => term recip root X Y (data 2).a (data 2).c (data i)
  have covers (i) (hi : 0 < (radius X Y (data i)).lo) : Encloses (f i) (items p x y i) :=
    enclose hx hy (fit 2).a (fit 2).c (fit i) hi
  have z : Encloses (total f) (total (items p x y)) :=
    ((((covers 0 h0).add (covers 1 h1)).add (covers 3 h3)).add (covers 4 h4)).add (covers 5 h5)
  have hz := (((fit 2).c.sub hy).mul z.dx).add ((hx.sub (fit 2).a).mul z.dy)
  refine ⟨z.dy.pos hdy, hz.pos hang, z.f.negative hbg, ?_, ?_, ?_⟩
  · intro eq
    apply z.b.negative
    apply hb.resolve_left
    have h := hy.1
    rw [eq] at h
    norm_num [scale] at h
    exact not_lt_of_ge (by unfold yBounds; norm_num; exact_mod_cast h)
  · intro eq
    apply z.b.pos
    apply ht.resolve_left
    have h := hy.2
    rw [eq] at h
    norm_num [scale] at h
    exact not_lt_of_ge (by unfold yBounds; norm_num; exact_mod_cast h)
  · intro eq hzero
    apply (z.f.add (covers 2 h2).f).negative
    apply he.resolve_left
    rintro ((h | h) | h)
    · have hc := hx.2
      rw [eq] at hc
      norm_num [scale] at hc
      exact (not_lt_of_ge (by unfold xBounds; norm_num; exact_mod_cast hc)) h
    · exact (z.b.negative h).ne hzero
    · exact (z.b.pos h).ne' hzero

/-- The test covers the entire closed rectangle. -/
theorem bounds (fit : ∀ i, Fits (data i) (p i))
    (hx : x ∈ Set.Icc (-(1 / 32768)) (3 / 8)) (hy : y ∈ Set.Icc (-(3 / 32)) (3 / 32)) :
    Bounds p x y := by
  have hX : Covers xBounds x := by
    norm_num [Covers, xBounds, scale]
    constructor <;> linarith [hx.1, hx.2]
  have hY : Covers yBounds y := by
    norm_num [Covers, yBounds, scale]
    constructor <;> linarith [hy.1, hy.2]
  obtain ⟨_, _, hx', hy', test⟩ := check_sound certified hX hY
  exact sound fit hx' hy' test

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxValid
