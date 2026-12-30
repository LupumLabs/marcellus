import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentWeight

/-! # Atom isolation across an arbitrarily long empty annulus

The signed measure is tested against products of ordinary monomials
and inverse powers of the axial variable. Under the separation and
mass assumptions its maximal moment bounds each individual mass times
the absolute relative determinant, independently of T/U.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentIsolation

open HeightLaurentCost HeightLaurentPoint HeightLaurentMatrix HeightLaurentWeight
open Electrostatics Conditioned LiftProject Finset BranchFlatMoment

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z u : ι → ℝ} {U T M : ℝ} {c : Space}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem determinant {D : ι → HeightMomentSecant.Mat} {B : ℝ}
    (h : ∀ j k, Multiplier v z (fun i => D i j k) B) :
    Multiplier v z (fun i => (D i).det) (6*B^3) := by
  have triple (a b c : Fin 3) := ((h 0 a).mul (h 1 b)).mul (h 2 c)
  have first := ((triple 0 1 2).sub (triple 0 2 1)).sub (triple 1 0 2)
  have both := ((first.add (triple 1 2 0)).add (triple 2 0 1)).sub (triple 2 1 0)
  exact (both.mono (le_of_eq (by ring))).congr fun i => (Matrix.det_fin_three (D i)).symm

theorem isolate (h : Cone v z U T) (split : Clear p c U T)
    (weak : interior p q c U ≤ exterior p q c U) (live : ∃ i, q i ≠ 0)
    (inj : Function.Injective (point c T v)) (roots : ∀ i, Equilibrium p q (point c T v i))
    (b : ι) (hm : 0 ≤ M) (test : Test v z u M) :
    |u b| * |relative p q (point c T v b)| ≤ 2^51 * M := by
  classical
  let D := mat p q c U T v z b
  have off (i : ι) (ne : i ≠ b) : (D i).det = 0 :=
    vanish h (roots b) (roots i) (inj.ne ne)
  have diag : (D b).det = (fderiv ℝ (field p q) (point c T v b)).det :=
    diagonal h (roots b).1 q
  have bd := (determinant (D := D) (entries h split weak b)).control hm test
  have eq := bd.base 0
  rw [moment, sum_eq_single_of_mem b (mem_univ b) (fun i _ ne => by simp [off i ne]),
    mon_zero, mul_one, diag, abs_mul] at eq
  let s := slope p q (point c T v b)
  have sp : 0 < s := slope_pos live (roots b).1
  change _ ≤ 6 * (2^16*s)^3 * M at eq
  have transfer : |u b| * |relative p q (point c T v b)| =
      (|u b| * |(fderiv ℝ (field p q) (point c T v b)).det|) / s^3 := by
    rw [relative,abs_mul _ (ContinuousLinearMap.det _),
      abs_of_pos (by positivity : 0 < s⁻¹ ^ 3)]
    field_simp
  rw [transfer,div_le_iff₀ (by positivity : 0 < s^3)]
  exact eq.trans (by nlinarith only [mul_nonneg (pow_nonneg sp.le 3) hm])

theorem weighted (h : Cone v z U T) (split : Clear p c U T)
    (weak : interior p q c U ≤ exterior p q c U) (live : ∃ i, q i ≠ 0)
    (inj : Function.Injective (point c T v)) (roots : ∀ i, Equilibrium p q (point c T v i))
    (fit : HeightLaurentRank.Fit v z)
    {b : ι → ℝ} (large : ∀ i, 1 ≤ b i * |relative p q (point c T v i)|)
    {m : ℕ} (budget : 2^52 * (∑ i, (max |z i| |v i 0|)^m * b i) ≤ 1) :
    Fintype.card ι ≤ 2*m := by
  have one : Function.Injective v := by
    intro i j eq
    exact inj (by simp [point,time,eq])
  apply HeightLaurentRank.rank one h.box h.small h.link fit
  intro u M hm test
  have atom (i : ι) : |u i| ≤ b i * (2^51*M) := by
    have weight := large i
    have nonneg : 0 ≤ b i :=
      (pos_of_mul_pos_left (zero_lt_one.trans_le weight) (abs_nonneg _)).le
    refine (le_mul_of_one_le_right (abs_nonneg (u i)) weight).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (isolate h split weak live inj roots i hm test) nonneg
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (atom i)
    (pow_nonneg ((abs_nonneg _).trans (le_max_left ..)) m)).trans ?_
  simp only [← mul_assoc,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right budget hm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentIsolation
