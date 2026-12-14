import Mhd.Kyp.Hall.Locality.PhysicalShortcutGrid
import Mhd.Kyp.Hall.Locality.PhysicalAffineSamples

/-!
# A radius-thirteen design on the nineteen-site grid

Use four monomial expansions with coefficients in multiples of 1/10000.
Horner evaluation on rational enclosures certifies both determinants.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
open Sampled Polynomial Mhd.Certificates

namespace Shortcut

private noncomputable def poly : List ℤ → ℝ[X]
  | [] => 0
  | a :: p => Polynomial.C ((a:ℝ)/10000) + X * poly p

private theorem degree (l : List ℤ) : (poly l).natDegree ≤ l.length - 1 := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    rw [poly]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    cases l with
    | nil => simp [poly]
    | cons b l =>
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      simp only [List.length_cons] at ih ⊢
      omega

private def horner (y : Band) : List ℤ → Band
  | [] => .pt 0
  | a :: p => (Band.pt a 10000).add (y.mul (horner y p))

private theorem horner_holds {y : Band} {x : ℝ} (h : y.Holds x) (p : List ℤ) :
    (horner y p).Holds ((poly p).eval x) := by
  induction p with
  | nil => simpa [poly,horner] using Band.zero
  | cons a p ih =>
    rw [poly,eval_add,eval_C,eval_mul,eval_X]
    have ha : (Band.pt a 10000).Holds ((a:ℝ)/10000) := by
      simpa using Band.point a 10000 (by decide)
    exact ha.add (h.mul ih)

def minor (a b c y : Band) : Bool :=
  decide (0 < a.lo ∧ 0 < ((a.mul c).add (y.mul (b.mul b)).neg).lo)

private theorem positive {a : Band} {x : ℝ} (h : a.Holds x) (ha : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast ha) h.pos) h.bounds.lo

theorem minor_sound {a b c y : Band} {l r s x : ℝ}
    (ha : a.Holds l) (hb : b.Holds r) (hc : c.Holds s) (hy : y.Holds x)
    (h : minor a b c y = true) : 0 < l ∧ x*r^2 < l*s := by
  simp only [minor,decide_eq_true_eq] at h
  exact ⟨positive ha h.1, sub_pos.mp (positive ((ha.mul hc).sub (hy.mul hb.sq)) h.2)⟩

private def check (y u p w v : Band) : Bool :=
  let z := (Band.pt 4).mul y
  minor ((z.mul (p.add u.neg)).add (.pt (-1))) ((p.add w.neg).add (y.mul v))
    ((Band.pt 7 5).add (z.mul v)) z &&
  minor ((z.mul u).add (.pt (-1))) ((p.add w.neg).add (y.mul u).neg)
    ((Band.pt 7 5).add (z.mul (p.add v)).neg) z

private theorem sound {y u p w v : Band} {x a b c d : ℝ}
    (hy : y.Holds x) (hu : u.Holds a) (hp : p.Holds b) (hw : w.Holds c) (hv : v.Holds d)
    (h : check y u p w v = true) : Test x a b c d := by
  have hf : (Band.pt 4).Holds 4 := by simpa using Band.point 4 1 (by decide)
  have ht : (Band.pt 7 5).Holds (7/5) := by simpa using Band.point 7 5 (by decide)
  have hz := hf.mul hy
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl,hd⟩ := minor_sound ((hz.mul (hp.sub hu)).sub Band.one)
    ((hp.sub hw).add (hy.mul hv)) (ht.add (hz.mul hv)) hz h₁
  exact ⟨hl,hd,minor_sound ((hz.mul hu).sub Band.one) ((hp.sub hw).sub (hy.mul hu))
    (ht.sub (hz.mul (hp.add hv))) hz h₂⟩

private def u : List ℤ := [126008,-1412166,6881197,-17198546,22994702,-15624420,4236343]
private def p : List ℤ := [259216,-3158807,16607556,-43994203,61457510,-43197631,12034085]
private def w : List ℤ := [257730,-3205386,16989812,-45338877,63762762,-45097943,12636834]
private def v : List ℤ := [-96074,963847,-4475630,10812613,-14018848,9245677,-2435097]

private def replay (j : ℕ) : Bool :=
  let y := sample 19 j
  check y (horner y u) (horner y p) (horner y w) (horner y v)

private theorem checked (i : Fin (19/2)) : replay (i.val+1) = true := by
  change Fin 9 at i
  fin_cases i <;> decide +kernel

noncomputable def nineteen : Design 13 :=
  ⟨poly u,poly p,poly w,poly v,
    Or.inr (by have h : (poly u).natDegree ≤ 6 := degree u; omega),
    by have h : (poly p).natDegree ≤ 6 := degree p; omega,
    by have h : (poly w).natDegree ≤ 6 := degree w; omega,
    Or.inr (by have h : (poly v).natDegree ≤ 6 := degree v; omega)⟩

theorem nineteen_passes (i : Fin (19/2)) : nineteen.Passes (gap (m := 19) i) := by
  have h := sample_holds i
  exact sound h (horner_holds h u) (horner_holds h p) (horner_holds h w)
    (horner_holds h v) (checked i)

end Shortcut

theorem fits_nineteen : Fits 19 13 := ⟨Shortcut.nineteen,Shortcut.nineteen_passes⟩

end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
