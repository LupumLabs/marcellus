import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialStrong

/-! # Uniform determinant atoms for both mass regimes

The determinant-valued singletons cost at most 2^72 as operators on
every mixed moment in the same chart. There is no lower determinant
hypothesis in this estimate. Counting uses the additional transverse
contraction test and a reciprocal determinant budget.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialAtom

open Electrostatics Conditioned LiftProject HeightLaurentCost HeightLaurentPoint
open HeightLaurentMatrix HeightAdaptiveRadialStrong BranchFlatMoment Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z u : ι → ℝ} {U T M : ℝ} {c : Space}
  {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem atom [DecidableEq ι] (h : Cone v z U T) (ready : Ready p q c U T v)
    (inj : Function.Injective (point c T v)) (roots : ∀ i, Equilibrium p q (point c T v i))
    (b : ι) :
    Multiplier v z (fun i => if i = b then relative p q (point c T v b) else 0) (2^72) := by
  obtain ⟨w,wb,all⟩ := entries h ready roots b
  let D (i) := w i • mat p q c U T v z b i
  let s := slope p q (point c T v b)
  have nn : 0 ≤ s := by unfold s Conditioned.slope; positivity
  have bd : |s⁻¹^3| * (6*(2^23*s)^3) ≤ 2^72 := by
    rw [abs_of_nonneg (by positivity)]
    by_cases eq : s = 0
    · norm_num [eq]
    field_simp
    norm_num
  have det := HeightLaurentIsolation.determinant (D := D) all
  refine ((det.scale (s⁻¹^3)).mono bd).congr fun i => ?_
  split
  · subst i
    dsimp only [D]
    rw [wb,one_smul,diagonal h (roots b).1]
    rfl
  rename_i ne
  dsimp only [D]
  rw [Matrix.det_smul,
    vanish h (roots b) (roots i) (inj.ne ne),mul_zero,mul_zero]

theorem isolate (h : Cone v z U T) (ready : Ready p q c U T v)
    (inj : Function.Injective (point c T v)) (roots : ∀ i, Equilibrium p q (point c T v i))
    (b : ι) (hm : 0 ≤ M) (test : Test v z u M) :
    |u b| * |relative p q (point c T v b)| ≤ 2^72 * M := by
  classical
  have eq := ((atom h ready inj roots b).control hm test).base 0
  simpa [moment,mon_zero,abs_mul] using eq

theorem weighted (h : Cone v z U T) (ready : Ready p q c U T v)
    (inj : Function.Injective (point c T v)) (roots : ∀ i, Equilibrium p q (point c T v i))
    (fit : HeightLaurentRank.Fit v z)
    {b : ι → ℝ} (large : ∀ i, 1 ≤ b i * |relative p q (point c T v i)|)
    (budget : 2^73 * (∑ i, (max |z i| |v i 0|)^m * b i) ≤ 1) :
    Fintype.card ι ≤ 2*m := by
  have one : Function.Injective v := by
    intro i j eq
    exact inj (by simp [point,time,eq])
  apply HeightLaurentRank.rank one h.box h.small h.link fit
  intro u M hm test
  have est (i : ι) : |u i| ≤ b i * (2^72*M) := by
    have weight := large i
    have nn := (pos_of_mul_pos_left (zero_lt_one.trans_le weight) (abs_nonneg _)).le
    refine (le_mul_of_one_le_right (abs_nonneg (u i)) weight).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (isolate h ready inj roots i hm test) nn
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (est i)
    (pow_nonneg ((abs_nonneg _).trans (le_max_left ..)) m)).trans ?_
  simp only [← mul_assoc,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right budget hm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialAtom
