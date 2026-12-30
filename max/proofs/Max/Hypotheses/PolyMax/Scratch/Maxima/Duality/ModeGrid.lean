import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeCone

/-! # Rationality of the eight corner modes

Rational coordinates and the four rational mark-to-observation distances
suffice for the complete corner matrix. This also covers the source
derivatives without approximating them by physical sources.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeGrid

open Jet Dipole Rank DependGrid DependWeights

set_option autoImplicit false
noncomputable section

def Triple (m : Sym) : Prop := m.1 ∈ K ∧ Grid m.2

def Single (j : Jet.One) : Prop := Grid j.1 ∧ Triple j.2

variable {u v a b x y : V} {m n : Sym} {s : ℝ}

theorem Triple.sub (h : Triple m) (g : Triple n) : Triple (m - n) :=
  ⟨K.sub_mem h.1 g.1,h.2.sub g.2⟩

theorem Triple.smul (h : Triple m) (hs : s ∈ K) : Triple (s • m) :=
  ⟨K.mul_mem hs h.1,h.2.smul hs⟩

theorem outer_mem (h : Grid u) : Triple (outer u) :=
  ⟨K.pow_mem h.1 2, K.mul_mem h.1 h.2, K.pow_mem h.2 2⟩

theorem cross_mem (h : Grid u) (g : Grid v) : Triple (cross u v) :=
  ⟨K.mul_mem (K.mul_mem two h.1) g.1,
    K.add_mem (K.mul_mem h.1 g.2) (K.mul_mem h.2 g.1), K.mul_mem (K.mul_mem two h.2) g.2⟩

theorem tangent_mem (h : Grid u) (d : radius u ∈ K) (g : Grid v) : Single (tangent u v) := by
  have hd : dot u v ∈ K := K.add_mem (K.mul_mem h.1 g.1) (K.mul_mem h.2 g.2)
  have three : (3 : ℝ) ∈ K := by simp
  have five : (5 : ℝ) ∈ K := by simp
  exact ⟨(g.smul (K.div_mem K.one_mem (K.pow_mem d 3))).sub
      (h.smul (K.div_mem (K.mul_mem three hd) (K.pow_mem d 5))),
    ((cross_mem h g).smul (K.div_mem K.one_mem (K.pow_mem d 5))).sub
      ((outer_mem h).smul (K.div_mem (K.mul_mem five hd) (K.pow_mem d 7)))⟩

theorem single_entry {J : Jet.One} (h : Single J) (F : Form) (a : ℝ) :
    single F (a • J) = F a • J := by
  ext <;> simp only [single, LinearMap.prodMap_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exacts [mul_entry F a h.1.1, mul_entry F a h.1.2, mul_entry F a h.2.1,
    mul_entry F a h.2.2.1, mul_entry F a h.2.2.2]

theorem dipole_rat (hx : Grid x) (hy : Grid y) (ha : Good x y a) (hu : Grid u) :
    RationalJet (dipole x y a u) := fun F c =>
  Prod.ext (single_entry (tangent_mem (ha.1.sub hx) ha.2.1 hu) F c)
    (single_entry (tangent_mem (ha.1.sub hy) ha.2.2 hu) F c)

theorem uniform_rat (hu : Grid u) : RationalJet (Far.uniform u) := by
  have h : Single (u,0) := ⟨hu,K.zero_mem,K.zero_mem,K.zero_mem⟩
  exact fun F c => Prod.ext (single_entry h F c) (single_entry h F c)

theorem rows_rat (hx : Grid x) (hy : Grid y) (ha : Good x y a) (hb : Good x y b)
    (i : Fin 8) : RationalJet (rows x y a b i) := by
  have e : Grid (1,0) := ⟨K.one_mem,K.zero_mem⟩
  have f : Grid (0,1) := ⟨K.zero_mem,K.one_mem⟩
  fin_cases i
  exacts [source_rat hx hy ha, source_rat hx hy hb, uniform_rat e, uniform_rat f,
    dipole_rat hx hy ha e, dipole_rat hx hy ha f, dipole_rat hx hy hb e, dipole_rat hx hy hb f]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeGrid
