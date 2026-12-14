import Mhd.Kyp.Hall.Locality.PhysicalExamples

/-!
# Averaging the two residual blocks

The pointwise average passes. Its mixed entry costs an extra degree
unless one coefficient vanishes. A stronger discounted test applies
whenever the average can be represented on the live grid.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Polynomial Real Finset Sampled Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m d R : ℕ} {y u p w v : ℝ}

private theorem average_minor {a b c e f g : ℝ} (hy : 0 ≤ y)
    (ha : 0 < a) (hb : 4*y*b^2 < a*c) (he : 0 < e) (hf : 4*y*f^2 < e*g) :
    4*y*(b+f)^2 < (a+e)*(c+g) := by
  apply lt_of_mul_lt_mul_left _ (mul_pos ha he).le
  linarith only [mul_pos (mul_pos he (add_pos ha he)) (sub_pos.mpr hb),
    mul_pos (mul_pos ha (add_pos ha he)) (sub_pos.mpr hf),mul_nonneg hy (sq_nonneg (e*b-a*f))]

/-- The average of both blocks has a uniquely prescribed mixed entry. -/
theorem Test.average (h : Test y u p w v) (hy : 0 ≤ y) :
    Test y (p/2) p (w+y*(u-p-v)/2) (-(p/2)) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have he := average_minor hy ha hb hc hd
  unfold Test
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hc,he]

/-- The determinant of either equal block describes an ellipse. -/
theorem Test.ellipse (h : Test y (p/2) p w (-(p/2))) :
    (6-10*y*p)^2 + y*(10*(p-w)-5*y*p)^2 < 1 := by
  linarith only [h.2.1]

private theorem discount {q h : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) (he : q^2+y*h^2 < 1) :
    |(1-y/5)*q + 2/5*y*h| < 1-y/10 := by
  have h₁ : 0 < (1-y/5)^2 + 4/25*y :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith only [hu])) (by positivity)
  apply lt_of_pow_lt_pow_left₀ 2 (by linarith only [hu])
  rw [sq_abs]
  linarith only [mul_pos h₁ (sub_pos.mpr he),mul_nonneg hy (sq_nonneg ((1-y/5)*h-2/5*q)),
    mul_nonneg hy (sub_nonneg.mpr hu),hy]

theorem Test.equal_discount (h : Test y (p/2) p w (-(p/2))) (hy : 0 ≤ y) (hu : y ≤ 1) :
    |6 + y*(-10*p+4*(p-w-3/10))| < 1-y/10 := by
  convert discount hy hu h.ellipse using 2
  ring

/-- The two blocks coincide at every live frequency. -/
def Design.EqualBlocks (D : Design R) (m : ℕ) : Prop :=
  ∀ i, let y := gap (m := m) i
       D.u.eval y = D.p.eval y / 2 ∧ D.v.eval y = -(D.p.eval y / 2)

/-- The averaged mixed entry fits the original degree budget on the grid. -/
def Design.AverageFits (D : Design R) (m : ℕ) : Prop :=
  ∃ q : ℝ[X], 2*q.natDegree ≤ R ∧ ∀ i, let y := gap (m := m) i
    q.eval y = D.w.eval y + y*(D.u.eval y-D.p.eval y-D.v.eval y)/2

theorem Design.EqualBlocks.averageFits {D : Design R} (h : D.EqualBlocks m) :
    D.AverageFits m := by
  refine ⟨D.w,D.hw,fun i => ?_⟩
  dsimp only
  rw [(h i).1,(h i).2]
  ring

/-- Interpolation can remove the extra degree exactly at saturation.
Below saturation the top coefficient has to cancel. -/
theorem Design.averageFits_iff (D : Design R) :
    D.AverageFits m ↔ m/2 ≤ R/2+1 ∨ (D.u-D.p-D.v).coeff (R/2) = 0 := by
  let r := D.u-D.p-D.v
  let f := D.w+Polynomial.C (1/2)*(X*r)
  have odd (p : ℝ[X]) (hp : p = 0 ∨ 2*p.natDegree+1 ≤ R) : p.natDegree ≤ R/2 := by
    rcases hp with rfl|hp
    · simp
    omega
  have hr : r.natDegree ≤ R/2 := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le (odd D.u D.hu) (by have := D.hp; omega)))
    (odd D.v D.hv))
  have hw : D.w.natDegree ≤ R/2 := by have := D.hw; omega
  have hf : f.natDegree ≤ R/2+1 := (natDegree_add_le _ _).trans (max_le
    (by omega) ((natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (by rw [natDegree_X]; omega))))
  have he (x : ℝ) : f.eval x = D.w.eval x + x*(D.u.eval x-D.p.eval x-D.v.eval x)/2 := by
    simp only [f,r,eval_add,eval_mul,eval_C,eval_X,eval_sub]
    ring
  have hc : f.coeff (R/2+1) = 0 ↔ r.coeff (R/2) = 0 := by
    simp [f,coeff_add,coeff_C_mul,coeff_X_mul,coeff_eq_zero_of_natDegree_lt
      (show D.w.natDegree < R/2+1 by omega)]
  let y := gap (m := m)
  have hy : Function.Injective y := by
    intro i j hij
    apply node_injective m
    unfold y gap at hij
    linarith only [hij]
  constructor
  · rintro ⟨q,hq,h⟩
    apply or_iff_not_imp_left.mpr
    intro hn
    have eq : f = q := by
      apply eq_of_natDegree_lt_card_of_eval_eq f q hy
      · exact fun i => (he _).trans (h i).symm
      rw [Fintype.card_fin]
      omega
    apply hc.mp
    rw [eq]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rintro (hn|hz)
  · let q := Lagrange.interpolate univ y (fun i => f.eval (y i))
    refine ⟨q,?_,fun i =>
      (Lagrange.eval_interpolate_at_node _ hy.injOn (mem_univ i)).trans (he _)⟩
    by_cases hq : q = 0
    · simp [hq]
    have h := (natDegree_lt_iff_degree_lt hq).mpr
      (Lagrange.degree_interpolate_lt (fun i => f.eval (y i)) hy.injOn)
    rw [card_univ,Fintype.card_fin] at h
    omega
  have hd := natDegree_le_pred hf (hc.mpr hz)
  exact ⟨f,by omega,fun i => he _⟩

private theorem weighted {a : Fin (m/2) → ℝ} (ha : Moments d (node m) a)
    (f : ℝ[X]) (hf : f.natDegree ≤ d)
    {b : Fin (m/2) → ℝ} (hb : ∀ i, |f.eval (gap (m := m) i)| < b i) :
    f.eval 0 < ∑ i, |a i| * b i := by
  let t : ℝ[X] := Polynomial.C (1/2)*(1-X)
  have ht : t.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le _ _).trans (by simp))
  have h := reproduce_polynomial ha (p := f.comp t) (Nat.lt_succ_of_le
    (natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hf ht)))
  have he (x : ℝ) : t.eval x = (1-x)/2 := by simp [t]; ring
  have hn : ∃ i, a i ≠ 0 := by
    by_contra! hz
    have ht := ha.total
    simp [hz] at ht
  obtain ⟨i,hi⟩ := hn
  calc
    _ = ∑ k, a k * f.eval (gap (m := m) k) := by
      simpa only [eval_comp,he,sub_self,zero_div,gap] using h.symm
    _ ≤ ∑ k, |a k * f.eval (gap (m := m) k)| := sum_le_sum fun _ _ => le_abs_self _
    _ < _ := by
      simp only [abs_mul]
      exact sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hb k).le (abs_nonneg _))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hb i) (abs_pos.mpr hi)⟩

theorem Design.average_mass {D : Design R} (hr : R < 2*d)
    (h : ∀ i, D.Passes (gap (m := m) i)) (hx : D.AverageFits m)
    {a : Fin (m/2) → ℝ} (ha : Moments d (node m) a) :
    6 < ∑ i, |a i| * (1-gap (m := m) i/10) := by
  obtain ⟨w,hw,he⟩ := hx
  let q := Polynomial.C (-10)*D.p + Polynomial.C 4*(D.p-w-Polynomial.C (3/10))
  let f := Polynomial.C 6 + X*q
  have hd : f.natDegree ≤ d := by
    have hp := D.hp
    have hq : q.natDegree ≤ d-1 := (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by omega)) ((natDegree_C_mul_le _ _).trans
        ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (by omega))
          (by simp)))))
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by rw [natDegree_X]; omega)))
  rw [show (6:ℝ) = f.eval 0 by simp [f]]
  apply weighted ha f hd
  intro i
  have hu : gap (m := m) i ≤ 1 := by
    unfold gap node
    linarith only [neg_one_le_cos (angle m i)]
  have ht := Test.average (h i) (gap_pos i).le
  dsimp only at he
  rw [← he i] at ht
  simpa only [f,q,eval_add,eval_mul,eval_sub,eval_C,eval_X,neg_mul] using
    ht.equal_discount (gap_pos i).le hu

/-- At even radius the equality of just the leading entries loses a degree. -/
theorem Design.leading_degree {D : Design R} (h : ∀ i, D.Passes (gap (m := m) i))
    (he : ∀ i, D.u.eval (gap (m := m) i) = D.p.eval (gap (m := m) i) / 2) :
    scalarDegree m ≤ (R+1)/2 := by
  let f := Polynomial.C 1 - Polynomial.C (10/3)*(X*D.u)
  have hd : f.natDegree ≤ (R+1)/2 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans ?_))
    by_cases hu : D.u = 0
    · simp [hu]
    rw [natDegree_X_mul hu]
    have := D.hu.resolve_left hu
    omega
  apply Nat.sInf_le (s := {d | Sampled.Passes m d})
  apply (passes_iff _ _).mpr
  intro a ha
  have hb (k) : |f.eval (gap (m := m) k)| < 1/6 := by
    obtain ⟨ha,hb,hc,hd⟩ := h k
    have hy := gap_pos k
    have hc' := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hb) ha.le
    have hd' := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hd) hc.le
    simp only [f,eval_sub,eval_C,eval_mul,eval_X,he,abs_lt]
    rw [he k] at hc
    constructor <;> linarith only [hc,hc',hd']
  have hh : 1 < mass a * (1/6) := by
    simpa [mass,f,sum_mul] using weighted ha f hd (b := fun _ => 1/6) hb
  linarith only [hh]

theorem shortcut_six :
    Fits 6 4 ∧ ∀ D : Design 4, (∀ i, D.Passes (gap (m := 6) i)) →
      ∃ i, D.u.eval (gap (m := 6) i) ≠ D.p.eval (gap (m := 6) i) / 2 := by
  refine ⟨fits_six,fun D h => ?_⟩
  by_contra! he
  have hd := D.leading_degree h he
  rw [degree_six] at hd
  omega

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
