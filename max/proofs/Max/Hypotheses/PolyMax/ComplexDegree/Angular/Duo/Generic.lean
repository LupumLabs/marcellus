import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Duo.Mass
import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Dense
import Max.Hypotheses.PolyMax.ComplexDegree.Rational
import Max.Hypotheses.PolyMax.Annulus.Duo.Gap
import Max.Hypotheses.PolyMax.Annulus.Duo.Open

/-! # Every general geometry carries two competing strong strengths

Take strengths four and one on two labels and one small value elsewhere.
In general position no third site lies on their axis, so both zeros
are clear of the weak sites once the bound is large. The class
contains a neighborhood of these strengths, and full simple fibers
accumulate at every rational strength vector.
-/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Sheet Electrostatics

variable {n : ℕ} {p : Fin n → Space}

/-- Four and one on the two strong labels and the same small value elsewhere. -/
private def model (a b : Fin n) (m : ℕ) (i : Fin n) : ℚ :=
  if i = a then 4 else if i = b then 1 else 1 / (m:ℚ)^48

/-- In general position no third site lies on the line through two sites. -/
theorem off_axis (gp : General p) {a b i : Fin n} (ab : a ≠ b) (ia : i ≠ a) (ib : i ≠ b)
    (t : ℝ) : p i ≠ p a + t • (p b - p a) := by
  intro eq
  let f : Fin n → ℝ := fun j => if j = a then 1 - t else if j = b then t else -1
  have fa : f a = 1 - t := by simp [f]
  have fb : f b = t := by simp [f, ab.symm]
  have fi : f i = -1 := by simp [f, ia, ib]
  have out : a ∉ ({b, i} : Finset (Fin n)) := by simp [ab, ia.symm]
  have total : ∑ j ∈ ({a, b, i} : Finset (Fin n)), f j = 0 := by
    rw [sum_insert out, sum_pair ib.symm, fa, fb, fi]
    ring
  have moment : ∑ j ∈ ({a, b, i} : Finset (Fin n)), f j • p j = 0 := by
    rw [sum_insert out, sum_pair ib.symm, fa, fb, fi, eq]
    module
  have z := gp.free (card_le_three.trans (by norm_num)) total moment i (by simp)
  rw [fi] at z
  norm_num at z

/-- Strengths with two competing strong labels exist over every general
geometry and for any two labels. No label dominates at any bound, the
fiber is full and simple, and the nonreal mass is strictly positive. -/
theorem duo_inhabited (gp : General p) (four : 4 ≤ n) {a b : Fin n} (ab : a ≠ b) :
    ∃ (q : Fin n → ℝ) (M : ℝ), Duo p q a b M ∧ (∀ o N, ¬ Dominant p q o N) ∧
      Full p (fun i => (q i : ℂ)) ∧
      ∀ (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space),
        0 < nonrealMass p q e (univ.erase k) y := by
  let c : Bool → Space := fun s => p a + (2 / (2 + polarity s)) • (p b - p a)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have geometry : ∀ᶠ m : ℕ in atTop, (4:ℝ) ≤ m ∧ (n:ℝ) ≤ m ∧
      (∀ i j, i ≠ j → 4 ≤ (m:ℝ) * dist (p i) (p j)) ∧ (∀ i j, dist (p i) (p j) ≤ m) ∧
      ∀ i, i ≠ a → i ≠ b → ∀ s, 1/(m:ℝ) < dist (p i) (c s) := by
    have e₃ : ∀ᶠ m : ℕ in atTop, ∀ i j, i ≠ j → 4 ≤ (m:ℝ) * dist (p i) (p j) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        eventually_imp_distrib_left.mpr fun ne =>
          (cast.atTop_mul_const (dist_pos.mpr (gp.injective.ne ne))).eventually_ge_atTop 4
    have e₄ : ∀ᶠ m : ℕ in atTop, ∀ i j, dist (p i) (p j) ≤ m :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => cast.eventually_ge_atTop _
    have e₅ : ∀ᶠ m : ℕ in atTop, ∀ i, i ≠ a → i ≠ b → ∀ s, 1/(m:ℝ) < dist (p i) (c s) :=
      eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun ia =>
        eventually_imp_distrib_left.mpr fun ib => eventually_all.mpr fun s =>
          tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const
            (dist_pos.mpr (off_axis gp ab ia ib _))
    filter_upwards [cast.eventually_ge_atTop 4, cast.eventually_ge_atTop n, e₃, e₄, e₅]
      with m h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨m, large, size, sep, diam, clear⟩ := geometry.exists
  have pm : (0:ℝ) < m := by linarith only [large]
  let q₀ : Fin n → ℝ := fun i => (model a b m i : ℝ)
  have qa : q₀ a = 4 := by simp [q₀, model]
  have qb : q₀ b = 1 := by simp [q₀, model, ab.symm]
  have qi (i : Fin n) (ia : i ≠ a) (ib : i ≠ b) : q₀ i = 1 / (m:ℝ)^48 := by
    simp [q₀, model, ia, ib]
  have ratio : Duo.ratio (q₀ a) (q₀ b) = 2 := by
    have e : |(4:ℝ)| / |(1:ℝ)| = 2^2 := by norm_num
    rw [Duo.ratio, qa, qb, e, Real.sqrt_sq (by norm_num)]
  have zero (s : Bool) : Duo.zero p q₀ a b s = c s := by rw [Duo.zero, ratio]
  have inside : ∀ᶠ w in 𝓝 q₀, Duo p w a b m := by
    refine Duo.eventually large size sep diam ab (by rw [qb]; norm_num)
      (by rw [qa, qb]; norm_num) ?_ (fun i ia ib => ?_) (fun i ia ib s => ?_)
    · rw [qa, qb, abs_one, mul_one, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) large 24)
    · rw [qi i ia ib, qa, abs_of_pos (by positivity), mul_one_div_cancel (by positivity)]
      norm_num
    · rw [zero]
      exact clear i ia ib s
  have gap : ∀ᶠ w in 𝓝 q₀, |w a| < 4^24 * |w b| :=
    (continuous_apply a).abs.continuousAt.eventually_lt
      (continuousAt_const.mul (continuous_apply b).abs.continuousAt)
      (by rw [qa, qb]; norm_num)
  have active : ∀ᶠ w in 𝓝 q₀, ∀ i, w i ≠ 0 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_ne (by
      by_cases ia : i = a
      · rw [ia, qa]
        norm_num
      by_cases ib : i = b
      · rw [ib, qb]
        norm_num
      rw [qi i ia ib]
      positivity)
  obtain ⟨w, ⟨full, -⟩, h, free, nz⟩ :=
    ((rational_near gp a (model a b m)).and_eventually (inside.and (gap.and active))).exists
  exact ⟨w, m, h, h.free free, full, duo_positive gp four h nz full⟩

/-- The class is inhabited for every number of sites from four on. -/
theorem duo_exists (four : 4 ≤ n) :
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) (M : ℝ), General p ∧
      Duo p q a b M ∧ (∀ o N, ¬ Dominant p q o N) ∧ Full p (fun i => (q i : ℂ)) ∧
      ∀ (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space),
        0 < nonrealMass p q e (univ.erase k) y := by
  obtain ⟨p, gp⟩ := (dense_general (n := n)).nonempty
  have ab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨q, M, h⟩ := duo_inhabited gp four ab
  exact ⟨p, q, _, _, M, gp, h⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
