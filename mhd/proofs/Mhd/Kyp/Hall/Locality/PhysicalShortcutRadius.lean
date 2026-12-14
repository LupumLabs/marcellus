import Mhd.Kyp.Hall.Locality.PhysicalShortcutNineteen
import Mhd.Kyp.Hall.Locality.PhysicalAdjointComplement

/-!
# The two physical minima at nineteen

Scale the complementary coefficients and free coordinates by 1000,
round to integers and add one to every F. The four moments remain exact
and both blocks are positive definite at each sample.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
open Polynomial Sampled Finset Adjoint Mhd.Certificates

namespace Shortcut

private noncomputable def line (a b : ℤ) : ℝ[X] :=
  Polynomial.C (a:ℝ) + X * Polynomial.C (b:ℝ)

private noncomputable def quad (a b c : ℤ) : ℝ[X] :=
  Polynomial.C (a:ℝ) + X * line b c

private theorem line_degree (a b : ℤ) : (line a b).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))

private theorem quad_degree (a b c : ℤ) : (quad a b c).natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans (max_le (by simp)
    (natDegree_mul_le.trans (by rw [natDegree_X]; have := line_degree b c; omega)))

private noncomputable def certificate : Complement 19 12 :=
  ⟨quad 91 (-694) 779,line 496 (-732),line (-190) 272,quad (-30) 565 (-745),
    Or.inr (by have := quad_degree 91 (-694) 779; omega),
    Or.inr (by have := line_degree 496 (-732); omega),
    Or.inr (by have := line_degree (-190) 272; omega),
    Or.inr (by have := quad_degree (-30) 565 (-745); omega)⟩

private def b : Fin 9 → ℤ := ![0,-8,13,0,8,0,0,7,0]
private def f : Fin 9 → ℤ := ![8,135,1,53,1,1,17,1,9]

private theorem minor_pd {l r s : Band} {x y z : ℝ}
    (hl : l.Holds x) (hr : r.Holds y) (hs : s.Holds z) (h : minor l r s (.pt 1) = true) :
    (Block.mk x y z).PD := by
  simpa only [Block.PD,one_mul] using minor_sound hl hr hs Band.one h

private def check (y u p w v b f : Band) : Bool :=
  minor (y.mul ((p.add w).add f)) b ((f.add b.neg).add v) (.pt 1) &&
  minor (y.mul ((((u.add p).add (((Band.pt 1).add y.neg).mul w)).add f).add b.neg))
    ((y.neg.mul w).add b.neg) f (.pt 1)

private theorem check_sound {y u p w v b f : Band} {x r s t z l g : ℝ}
    (hy : y.Holds x) (hu : u.Holds r) (hp : p.Holds s) (hw : w.Holds t)
    (hv : v.Holds z) (hb : b.Holds l) (hf : f.Holds g) (h : check y u p w v b f = true) :
    (scaled x ⟨r,s,t,z⟩ l g).PSD := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(minor_pd (hy.mul ((hp.add hw).add hf)) hb ((hf.sub hb).add hv) h₁).psd,
    (minor_pd (hy.mul ((((hu.add hp).add ((Band.one.sub hy).mul hw)).add hf).sub hb))
      ((hy.neg.mul hw).sub hb) hf h₂).psd⟩

private def affine (y : Band) (a b : ℤ) : Band :=
  (Band.pt a).add (y.mul (.pt b))

private def quadratic (y : Band) (a b c : ℤ) : Band :=
  (Band.pt a).add (y.mul (affine y b c))

private theorem int_holds (a : ℤ) : (Band.pt a).Holds (a:ℝ) := by
  simpa using Band.point a 1 (by decide)

private theorem affine_holds {y : Band} {x : ℝ} (hy : y.Holds x) (a b : ℤ) :
    (affine y a b).Holds ((line a b).eval x) := by
  rw [line,eval_add,eval_C,eval_mul,eval_X,eval_C]
  exact (int_holds a).add (hy.mul (int_holds b))

private theorem quadratic_holds {y : Band} {x : ℝ} (hy : y.Holds x) (a b c : ℤ) :
    (quadratic y a b c).Holds ((quad a b c).eval x) := by
  rw [quad,eval_add,eval_C,eval_mul,eval_X]
  exact (int_holds a).add (hy.mul (affine_holds hy b c))

private def verify (i : Fin 9) : Bool :=
  let y := sample 19 (i.val+1)
  let t := (weight 9 i.val).mul (.pt 1 4)
  check y (t.mul (quadratic y 91 (-694) 779)) (t.mul (affine y 496 (-732)))
    (t.mul (affine y (-190) 272)) (t.mul (quadratic y (-30) 565 (-745)))
    (.pt (b i)) (.pt (f i))

private theorem verified (i : Fin 9) : verify i = true := by
  fin_cases i <;> decide +kernel

private theorem blocks (i : Fin (19/2)) :
    (scaled (gap (m := 19) i) (certificate.atNode i) (b i) (f i)).PSD := by
  have hy := sample_holds i
  have hq : (Band.pt 1 4).Holds (1/4) := by simpa using Band.point 1 4 (by decide)
  have ht := (weight_holds (n := 9) i).mul hq
  rw [← mul_div_assoc,mul_one] at ht
  exact check_sound hy (ht.mul (quadratic_holds hy 91 (-694) 779))
    (ht.mul (affine_holds hy 496 (-732))) (ht.mul (affine_holds hy (-190) 272))
    (ht.mul (quadratic_holds hy (-30) 565 (-745))) (int_holds (b i)) (int_holds (f i)) (verified i)

theorem no_closed_twelve : ¬ ClosedFits 19 12 := by
  apply certificate.closed_obstruction (fun i => b i) (fun i => f i) blocks
  have hs : (∑ i : Fin 9, (2*(f i:ℝ)-(b i:ℝ))) = 432 := by
    norm_num [Fin.sum_univ_succ,f,b]
  rw [hs]
  norm_num [certificate,line,quad]

end Shortcut

theorem not_fits_nineteen : ¬ Fits 19 12 := fun h =>
  Shortcut.no_closed_twelve (ClosedFits.of_fits h)

theorem radii_nineteen :
    scalarDegree 19 = 7 ∧ weakRadius 19 = 13 ∧ strictRadius 19 = 13 := by
  obtain ⟨hw,_,hb,hle,hu⟩ := radius_bracket (m := 19) (by decide)
  have h₁ : strictRadius 19 ≤ 13 :=
    Nat.sInf_le (s := {R | (localStrictRates 19 R).Nonempty}) (fits_nineteen.strict (by decide))
  have h₂ : 12 < weakRadius 19 := by
    by_contra! hr
    obtain ⟨l,hl,inst,B,hB,h⟩ := hw
    exact not_fits_nineteen ((weak_iff (by decide)).mp
      ⟨l,hl,inst,B,fun i j hij => hB i j (by omega),h⟩)
  omega

/-- Realize the pointwise exchange as a second design at the same radius. -/
def Design.SwappedBy {R : ℕ} (D E : Design R) (m : ℕ) : Prop :=
  ∀ i, let y := gap (m := m) i
       let first (F : Design R) := A y (F.u.eval y) (F.p.eval y) (F.w.eval y) (F.v.eval y)
       let second (F : Design R) := B y (F.u.eval y) (F.p.eval y) (F.w.eval y) (F.v.eval y)
       first E = second D ∧ second E = first D

private theorem swapped_entry {y u p w v a b c d : ℝ} (hy : 0 < y)
    (h : A y a b c d = B y u p w v ∧ B y a b c d = A y u p w v) :
    (w+c)/2 = w + y*(u-p-v)/2 := by
  simp only [A,B,Block.mk.injEq] at h
  have ha : a = p-u := by
    apply mul_left_cancel₀ (by positivity : 4*y ≠ 0)
    linarith only [h.2.1]
  have hb : b = p := by
    apply mul_left_cancel₀ (by positivity : 4*y ≠ 0)
    linarith only [h.1.1,h.2.1]
  have hc : b-c-y*a = p-w+y*v := mul_left_cancel₀ (by positivity : 2*y ≠ 0) h.2.2.1
  rw [ha,hb] at hc
  linarith only [hc]

theorem Design.SwappedBy.averageFits {m R : ℕ} {D E : Design R} (h : D.SwappedBy E m) :
    D.AverageFits m := by
  refine ⟨(D.w+E.w)*Polynomial.C (1/2),?_,fun i => ?_⟩
  · have hd : ((D.w+E.w)*Polynomial.C (1/2)).natDegree ≤ R/2 :=
      natDegree_mul_le.trans (by rw [natDegree_C,add_zero]
                                 exact (natDegree_add_le _ _).trans
                                   (by have := D.hw; have := E.hw; omega))
    omega
  simp only [eval_mul,eval_C,eval_add]
  rw [mul_one_div]
  exact swapped_entry (gap_pos i) (h i)

/-- At odd radius the mixed entry is the only possible obstruction to a swap. -/
theorem Design.swap_iff {m d : ℕ} (D : Design (2*d+1)) :
    (∃ E, D.SwappedBy E m) ↔ m/2 ≤ d+1 ∨ (D.u-D.p-D.v).coeff d = 0 := by
  have hd : (2*d+1)/2 = d := by omega
  have ht := D.averageFits_iff (m := m)
  rw [hd] at ht
  rw [← ht]
  constructor
  · rintro ⟨E,h⟩
    exact h.averageFits
  rintro ⟨q,hq,he⟩
  have hp : D.p.natDegree ≤ d := by have := D.hp; omega
  have odd (p : ℝ[X]) (h : p = 0 ∨ 2*p.natDegree+1 ≤ 2*d+1) : p.natDegree ≤ d := by
    rcases h with rfl|h
    · simp
    omega
  have hu := (natDegree_sub_le D.p D.u).trans (max_le hp (odd D.u D.hu))
  have hv := (natDegree_sub_le (-D.p) D.v).trans (max_le (by simpa using hp) (odd D.v D.hv))
  have hw : (Polynomial.C 2*q-D.w).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by omega))
      (by have := D.hw; omega))
  refine ⟨⟨D.p-D.u,D.p,Polynomial.C 2*q-D.w,-D.p-D.v,Or.inr (by omega),D.hp,
    by omega,Or.inr (by omega)⟩,fun i => ?_⟩
  dsimp only at he
  simp only [A,B,Block.mk.injEq,eval_sub,eval_mul,eval_C,eval_neg,he]
  refine ⟨⟨?_,?_,?_⟩,⟨trivial,?_,?_⟩⟩ <;> ring

theorem no_swap_nineteen (D : Design 13) (h : ∀ i, D.Passes (gap (m := 19) i)) :
    ¬ ∃ E, D.SwappedBy E 19 := by
  rintro ⟨E,hE⟩
  exact Shortcut.no_average D h hE.averageFits

end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
