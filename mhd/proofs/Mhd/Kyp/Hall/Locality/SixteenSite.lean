import Mhd.Kyp.Hall.Model.Cycle
import Mhd.Kyp.Hall.Locality.SixteenSamples
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# A velocity obstruction on the sixteen-site homogeneous cycle

One velocity test forces positive exchange. The other three channels
bound the same exchange from above. Summing phase pairs on one parity
class leaves only offsets one and three for a radius-four matrix.
The signed quadratic moments annihilate those entries individually.
No translation invariance or ambient symmetry is assumed.
-/

namespace Mhd.Kyp.Hall.Locality.Sixteen
noncomputable section

open Matrix Mhd.HallCycle

open Mhd.Kyp.Hall.Model

abbrev Field := Cycle.Field 8
abbrev C := Cycle.C (m := 8)
abbrev G := Cycle.G (m := 8) 0
abbrev supply := Cycle.supply (m := 8)
abbrev Affine := Cycle.Affine (m := 8) 0
abbrev Weak := Cycle.Weak (m := 8) 0

private def put (k : Fin 4) (f : Field) : State 8 :=
  fun (j,i) => if k = j then f i else 0

private def energy (f : Field) := ∑ i, (f i)^2

private def balanced (f : Field) : Prop :=
  f 0 + f 2 + f 4 + f 6 + f 8 + f 10 + f 12 + f 14 = 0 ∧
  f 1 + f 3 + f 5 + f 7 + f 9 + f 11 + f 13 + f 15 = 0

private theorem sum16 (f : Field) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
      f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem live_put {f : Field} (k : Fin 4) (hf : balanced f) : Live (put k f) := by
  rintro ⟨j,p⟩
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [put, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sum16]
  by_cases hk : k = j
  · subst j
    by_cases he : 0 = p
    · subst p
      norm_num [mask,block,hf.1]
    by_cases ho : 1 = p
    · subst p
      norm_num [mask,block,hf.2]
    norm_num [mask,block,he,ho]
  · simp [mask,block,hk]

private theorem balanced_C (f : Field) : balanced (C f) := by
  simp only [balanced, C, Cycle.C, Fin.add_def, Fin.sub_def]
  norm_num
  constructor <;> ring

private theorem supply_put (k : Fin 4) (f : Field) :
    supply (put k f) = (if k.val < 2 then -1 else 7/5) * energy f := by
  unfold supply Cycle.supply energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases k <;> norm_num [put, Fin.ext_iff]

private theorem energy_C (f : Field) (h : ℝ) (he : C (C f) = (-h) • f) :
    energy (C f) = h * energy f := by
  have skew (g : Field) : (∑ i, C f i * g i) = - ∑ i, f i * C g i := by
    have plus : (∑ i, f (i+1)*g i) = ∑ i, f i*g (i-1) := by
      simpa using Equiv.sum_comp (Equiv.addRight (1 : Fin 16)) (fun i => f i*g (i-1))
    have minus : (∑ i, f (i-1)*g i) = ∑ i, f i*g (i+1) := by
      simpa using Equiv.sum_comp (Equiv.subRight (1 : Fin 16)) (fun i => f i*g (i+1))
    simp only [C, Cycle.C, div_mul_eq_mul_div, ← mul_div_assoc, sub_mul, mul_sub,
      ← Finset.sum_div, Finset.sum_sub_distrib, plus, minus]
    ring
  have eq : energy (C f) = - ∑ i, f i * C (C f) i := by
    simpa only [energy,sq] using skew (C f)
  rw [eq, he, energy, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul]
  ring

private theorem C_mul (f : Field) (a : ℝ) : C (a • f) = a • C f := by
  ext i
  simp [C, Cycle.C]
  ring

private theorem actions (f : Field) (h : ℝ) (he : C (C f) = (-h) • f) :
    G (put 0 (C f)) = (-h) • put 1 f + h • put 2 (C f) ∧
    G (put 1 f) = put 0 (C f) ∧
    G (put 2 (C f)) = (-h) • put 0 (C f) + (-h) • put 3 f ∧
    G (put 3 f) = put 2 (C f) := by
  have hz : C (fun _ => 0) = 0 := by ext; simp [C, Cycle.C]
  refine ⟨?_,?_,?_,?_⟩ <;> funext ⟨k,i⟩ <;> fin_cases k <;>
    simp [G, Cycle.G_zero, put,Matrix.cons_val,Fin.ext_iff,he,-neg_smul,C_mul,hz,show C 0 = 0 from hz]

variable {B : Storage 8}

private def exchange (B : Storage 8) (f : Field) :=
  (B *ᵥ put 1 f) ⬝ᵥ put 0 (C f)

private theorem symmetry (hs : LiveSymm B) (x y : State 8) (hx : Live x) (hy : Live y) :
    (B *ᵥ x) ⬝ᵥ y = (B *ᵥ y) ⬝ᵥ x :=
  (hs x y hx hy).symm.trans (dotProduct_comm _ _)

private theorem exchange_bounds (hs : LiveSymm B) (hp : Affine B)
    (f : Field) (hf : balanced f) (h : ℝ) (hh : 0 < h) (he : C (C f) = (-h) • f) :
    energy f ≤ 4 * exchange B f ∧ 4 * exchange B f ≤ 9/5 * energy f := by
  have ha := live_put 0 (balanced_C f)
  have hb := live_put 1 hf
  have hc := live_put 2 (balanced_C f)
  have hd := live_put 3 hf
  obtain ⟨ga,gb,gc,gd⟩ := actions f h he
  have a := hp _ ha
  have b := hp _ hb
  have c := hp _ hc
  have d := hp _ hd
  norm_num [supply_put,energy_C f h he,ga,gb,gc,gd,dotProduct_add,dotProduct_smul,
    symmetry hs _ _ ha hb, symmetry hs _ _ hc ha, symmetry hs _ _ hc hd] at a b c d
  unfold exchange
  constructor
  · linarith only [b]
  · apply le_of_mul_le_mul_left _ hh
    linarith only [a,c,mul_nonneg hh.le d]

/-! ## Real phase pairs on the even sites

The three frequencies used by the dual have cosines r, 0 and -1.
The last frequency has only one real phase. -/

private def evenSites (a b c d e f g h : ℝ) : Field := fun i =>
  match i.val with
  | 0 => a
  | 2 => b
  | 4 => c
  | 6 => d
  | 8 => e
  | 10 => f
  | 12 => g
  | 14 => h
  | _ => 0

private def a := evenSites 1 r 0 (-r) (-1) (-r) 0 r
private def b := evenSites 0 r 1 r 0 (-r) (-1) (-r)
private def d := evenSites 1 0 (-1) 0 1 0 (-1) 0
private def e := evenSites 0 1 0 (-1) 0 1 0 (-1)
private def u := evenSites 1 (-1) 1 (-1) 1 (-1) 1 (-1)

private def Wave (f : Field) (h n : ℝ) : Prop :=
  balanced f ∧ C (C f) = (-h) • f ∧ energy f = n

private theorem wa : Wave a ((1-r)/2) 4 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [balanced,a,evenSites]
  · funext i
    fin_cases i <;> simp only [C, Cycle.C, Fin.add_def,Fin.sub_def,Pi.smul_apply,smul_eq_mul] <;>
      norm_num [a,evenSites] <;> linarith only [r_sq]
  · norm_num [energy,sum16,a,evenSites]
    linarith only [r_sq]

private theorem wb : Wave b ((1-r)/2) 4 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [balanced,b,evenSites]
  · funext i
    fin_cases i <;> simp only [C, Cycle.C, Fin.add_def,Fin.sub_def,Pi.smul_apply,smul_eq_mul] <;>
      norm_num [b,evenSites] <;> linarith only [r_sq]
  · norm_num [energy,sum16,b,evenSites]
    linarith only [r_sq]

private theorem wd : Wave d (1/2) 4 := by
  refine ⟨by norm_num [balanced,d,evenSites],?_,by norm_num [energy,sum16,d,evenSites]⟩
  funext i
  fin_cases i <;> simp only [C, Cycle.C, Fin.add_def,Fin.sub_def,Pi.smul_apply,smul_eq_mul] <;>
    norm_num [d,evenSites]

private theorem we : Wave e (1/2) 4 := by
  refine ⟨by norm_num [balanced,e,evenSites],?_,by norm_num [energy,sum16,e,evenSites]⟩
  funext i
  fin_cases i <;> simp only [C, Cycle.C, Fin.add_def,Fin.sub_def,Pi.smul_apply,smul_eq_mul] <;>
    norm_num [e,evenSites]

private theorem wu : Wave u 1 8 := by
  refine ⟨by norm_num [balanced,u,evenSites],?_,by norm_num [energy,sum16,u,evenSites]⟩
  funext i
  fin_cases i <;> simp only [C, Cycle.C, Fin.add_def,Fin.sub_def,Pi.smul_apply,smul_eq_mul] <;>
    norm_num [u,evenSites]

private theorem Wave.bounds {f : Field} {h n : ℝ} (hw : Wave f h n)
    (hs : LiveSymm B) (hp : Affine B) (hh : 0 < h) :
    n ≤ 4 * exchange B f ∧ 4 * exchange B f ≤ 9/5 * n := by
  rw [← hw.2.2]
  exact exchange_bounds hs hp f hw.1 h hh hw.2.1

private theorem exchange_sum (B : Storage 8) (f : Field) :
    exchange B f = ∑ i : Fin 16, ∑ j : Fin 16, B (0,i) (1,j) * f j * C f i := by
  simp [exchange, dotProduct, Fintype.sum_prod_type, put, mulVec, Finset.sum_ite_irrel,
    Finset.sum_mul]

set_option maxHeartbeats 2400000 in
/-- Each permitted coefficient has zero signed contribution. Odd source
sites and even target sites give zero separately. The surviving offsets
have absolute value one or three. -/
private theorem kernel (i j : Fin 16) (h : distance (m := 8) (0,i) (1,j) ≤ 4) :
    (8*r-4) * (a j * C a i + b j * C b i) +
    (2-4*r) * (d j * C d i + e j * C e i) + (3-4*r) * (u j * C u i) = 0 := by
  have cube : r^3 = r/2 := by rw [pow_succ,r_sq]; ring
  fin_cases i <;> simp only [C, Cycle.C, Fin.add_def,Fin.sub_def] <;>
    norm_num [a,b,d,e,u,evenSites]
  all_goals fin_cases j <;> norm_num [distance] at h
  all_goals norm_num [evenSites] <;> linarith only [r_sq,cube]

private theorem signed_exchange (hr : Radius 4 B) :
    (8*r-4) * (exchange B a + exchange B b) +
    (2-4*r) * (exchange B d + exchange B e) + (3-4*r) * exchange B u = 0 := by
  simp only [exchange_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : 4 < distance (m := 8) (0,i) (1,j)
  · simp only [hr _ _ h,zero_mul,add_zero,mul_zero]
  have hk := congrArg (B (0,i) (1,j) * ·) (kernel i j (le_of_not_gt h))
  linarith only [hk]

/-- Even the affine inequality on live inputs rules out all radius-four
realizations, without a storage norm bound or a preservation hypothesis. -/
theorem radius_four_excluded (hr : Radius 4 B) (hs : LiveSymm B) : ¬ Affine B := by
  intro hp
  have h : 0 < (1-r)/2 := by linarith only [r_bounds.2]
  obtain ⟨al,ah⟩ := wa.bounds hs hp h
  obtain ⟨bl,bh⟩ := wb.bounds hs hp h
  obtain ⟨dl,dh⟩ := wd.bounds hs hp (by norm_num)
  obtain ⟨el,eh⟩ := we.bounds hs hp (by norm_num)
  obtain ⟨ul,uh⟩ := wu.bounds hs hp (by norm_num)
  apply exchange_exclusion ((exchange B a + exchange B b)/2)
    ((exchange B d + exchange B e)/2) (exchange B u/2)
  · constructor <;> linarith only [al,ah,bl,bh]
  · constructor <;> linarith only [dl,dh,el,eh]
  · constructor <;> linarith only [ul,uh]
  · linarith only [signed_exchange hr]

/-- The nonnegative finite-rate penalty can only make performance harder. -/
theorem finite_excluded (hr : Radius 4 B) (hs : LiveSymm B) (l : ℝ) : ¬ Weak l B := by
  intro hw
  apply radius_four_excluded (B := l • B)
  · intro i j hij
    simp [hr i j hij]
  · intro x y hx hy
    rw [smul_mulVec, smul_mulVec, dotProduct_smul, smul_dotProduct, hs x y hx hy]
  exact Cycle.Weak.affine hw

/-- Physical support is measured before restriction to the live space. -/
theorem radius_lower {R : ℕ} (hr : Radius R B) (hs : LiveSymm B) {l : ℝ}
    (hw : Weak l B) : 5 ≤ R := by
  by_contra h
  exact finite_excluded (fun i j hij => hr i j (by omega)) hs l hw

end
end Mhd.Kyp.Hall.Locality.Sixteen
