import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Rigidity at a triple zero of projective weight coordinates

This module works over ℂ. At a triple zero in a projective plane of weights,
write the first coordinate as h³ and the second as h³ times a slope. Write z
for the displacement of that slope from its limiting value. After dividing
out limiting nonzero constants, the cube roots of the three vanishing forms
have shape h Uᵢ, with Uᵢ³ = 1 + δᵢ z. The remaining roots have shape Vⱼ,
with Vⱼ³ = 1 + h³ (bⱼ + eⱼ z).

With nonzero coefficients and three distinct slopes, the value and
angular gradient equations force z to be eventually zero.
This local assertion uses a convergent sequence, with no differentiability
assumption on that sequence. It does not assert that every infinite physical
exceptional set has such a complex boundary point.
-/

namespace Max.Hypotheses.Electrostatics.SevenBoundary

open Filter Topology

set_option autoImplicit false

noncomputable section

/-! ## Incompatible orders at zero -/

private theorem order_le {h u v : ℕ → ℂ} {a b : ℂ} {m n : ℕ}
    (hh : Tendsto h atTop (𝓝 0)) (hn : ∀ᶠ i in atTop, h i ≠ 0)
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) (ha : a ≠ 0)
    (he : ∀ᶠ i in atTop, h i ^ m * u i = h i ^ n * v i) : n ≤ m := by
  by_contra! hmn
  have hz : Tendsto (fun i => h i ^ (n - m) * v i) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : n - m ≠ 0)] using (hh.pow (n - m)).mul hv
  apply ha
  apply tendsto_nhds_unique_of_eventuallyEq hu hz
  filter_upwards [he, hn] with i hi hi'
  apply mul_left_cancel₀ (pow_ne_zero m hi')
  rw [hi, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hmn.le]

/-- Eliminating the angular displacement equates orders 3m and 5 + 6n.
If either analytic germ is zero, a nonzero limiting coefficient forces the
displacement itself to vanish. -/
theorem rigidity {h z P Q : ℕ → ℂ} {p q : ℂ} {A B : ℂ → ℂ}
    (hh : Tendsto h atTop (𝓝 0)) (hn : ∀ᶠ i in atTop, h i ≠ 0)
    (hP : Tendsto P atTop (𝓝 p)) (hp : p ≠ 0)
    (hQ : Tendsto Q atTop (𝓝 q)) (hq : q ≠ 0)
    (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0)
    (he : ∀ᶠ i in atTop, A (h i ^ 3) + h i * z i ^ 2 * P i = 0)
    (hf : ∀ᶠ i in atTop, h i ^ 2 * B (h i ^ 3) + z i * Q i = 0) :
    ∀ᶠ i in atTop, z i = 0 := by
  have h₃ : Tendsto (fun i => h i ^ 3) atTop (𝓝 0) := by simpa using hh.pow 3
  by_cases h₁ : ∀ᶠ s in 𝓝 0, A s = 0
  · filter_upwards [he, hn, h₃.eventually h₁, hP.eventually_ne hp] with i hi hi' ha hpi
    by_contra hzi
    rw [ha, zero_add] at hi
    exact mul_ne_zero (mul_ne_zero hi' (pow_ne_zero _ hzi)) hpi hi
  by_cases h₂ : ∀ᶠ s in 𝓝 0, B s = 0
  · filter_upwards [hf, h₃.eventually h₂, hQ.eventually_ne hq] with i hi hb hqi
    rw [hb, mul_zero, zero_add] at hi
    exact (mul_eq_zero.mp hi).resolve_right hqi
  obtain ⟨m, a, ha, ha₀, ha'⟩ := hA.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h₁
  obtain ⟨n, b, hb, hb₀, hb'⟩ := hB.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h₂
  have hu := (ha.continuousAt.tendsto.comp h₃).mul (hQ.pow 2)
  have hv := ((hb.continuousAt.tendsto.comp h₃).pow 2).mul hP.neg
  have eq : ∀ᶠ i in atTop, h i ^ (3 * m) * (a (h i ^ 3) * Q i ^ 2) =
      h i ^ (5 + 6 * n) * (b (h i ^ 3) ^ 2 * -P i) := by
    filter_upwards [he, hf, h₃.eventually ha', h₃.eventually hb'] with i ha₁ hb₁ ha₂ hb₂
    simp only [sub_zero, smul_eq_mul] at ha₂ hb₂
    have e : A (h i ^ 3) * Q i ^ 2 = h i ^ 5 * (B (h i ^ 3) ^ 2 * -P i) := by
      linear_combination Q i ^ 2 * ha₁ +
        h i * P i * (h i ^ 2 * B (h i ^ 3) - z i * Q i) * hb₁
    rw [ha₂, hb₂] at e
    rw [pow_mul, pow_add, show 6 * n = 3 * n * 2 by omega, pow_mul, pow_mul]
    convert e using 1 <;> ring
  have hmn := order_le hh hn hu hv (mul_ne_zero ha₀ (pow_ne_zero _ hq)) eq
  have hnm := order_le hh hn hv hu (mul_ne_zero (pow_ne_zero _ hb₀) (neg_ne_zero.mpr hp))
    (eq.mono fun _ h' => h'.symm)
  omega

/-! ## Exact divided differences for the cubic

The root v is evaluated along the limiting direction, and u at the displaced
direction. Their cubes differ by d t. All the denominators below are nonzero
in a neighbourhood of u = v = 1.
-/

private def S (u v : ℂ) : ℂ := u ^ 2 + u * v + v ^ 2

private def valueCoeff (d u v : ℂ) : ℂ := d ^ 2 * (2 * u + v) / (S u v ^ 2 * u ^ 2)

private def gradCoeff (d u v : ℂ) : ℂ := -d ^ 2 * (u + v) / (S u v * u ^ 2 * v ^ 2)

private theorem differences {d t u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : S u v ≠ 0) (h : u ^ 3 - v ^ 3 = d * t) :
    3 * (u - v) - d * t / u ^ 2 = t ^ 2 * valueCoeff d u v ∧
    d / u ^ 2 - d / v ^ 2 = t * gradCoeff d u v := by
  have he : d * t = (u - v) * S u v := by rw [← h, S]; ring
  constructor
  · calc
      _ = (u - v) ^ 2 * (2 * u + v) / u ^ 2 := by rw [← h]; field_simp; ring
      _ = _ := by
        unfold valueCoeff
        field_simp
        linear_combination -(2 * u + v) * ((u - v) * S u v + d * t) * he
  · calc
      _ = -d * (u - v) * (u + v) / (u ^ 2 * v ^ 2) := by field_simp; ring
      _ = _ := by
        unfold gradCoeff
        field_simp
        linear_combination d * (u + v) * he

variable {I : Type*} [Fintype I]

private theorem sum_differences (a d U V : I → ℂ) (t : ℂ)
    (h : ∀ i, U i ^ 3 - V i ^ 3 = d i * t)
    (hu : ∀ i, U i ≠ 0) (hv : ∀ i, V i ≠ 0) (hs : ∀ i, S (U i) (V i) ≠ 0) :
    3 * ((∑ i, a i * U i) - ∑ i, a i * V i) - t * (∑ i, a i * d i / U i ^ 2) =
      t ^ 2 * (∑ i, a i * valueCoeff (d i) (U i) (V i)) ∧
    (∑ i, a i * d i / U i ^ 2) - (∑ i, a i * d i / V i ^ 2) =
      t * (∑ i, a i * gradCoeff (d i) (U i) (V i)) := by
  constructor
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination a i * (differences (hu i) (hv i) (hs i) (h i)).1
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination a i * (differences (hu i) (hv i) (hs i) (h i)).2

private theorem tendsto_S {u v : ℕ → ℂ}
    (hu : Tendsto u atTop (𝓝 1)) (hv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun i => S (u i) (v i)) atTop (𝓝 3) := by
  simpa [S, show (1 : ℂ) + 1 + 1 = 3 by norm_num] using
    ((hu.pow 2).add (hu.mul hv)).add (hv.pow 2)

private theorem tendsto_coeffs (a d : I → ℂ) (U V : ℕ → I → ℂ)
    (hu : ∀ i, Tendsto (fun k => U k i) atTop (𝓝 1))
    (hv : ∀ i, Tendsto (fun k => V k i) atTop (𝓝 1)) :
    Tendsto (fun k => ∑ i, a i * valueCoeff (d i) (U k i) (V k i)) atTop
      (𝓝 ((∑ i, a i * d i ^ 2) / 3)) ∧
    Tendsto (fun k => ∑ i, a i * gradCoeff (d i) (U k i) (V k i)) atTop
      (𝓝 ((∑ i, a i * d i ^ 2) * (-2 / 3))) := by
  rw [Finset.sum_div, Finset.sum_mul]
  constructor
  · refine tendsto_finsetSum _ fun i _ => ?_
    have hs := tendsto_S (hu i) (hv i)
    have h := (tendsto_const_nhds (x := a i)).mul
      (((tendsto_const_nhds (x := d i ^ 2)).mul
        (((tendsto_const_nhds (x := (2 : ℂ))).mul (hu i)).add (hv i))).div
          ((hs.pow 2).mul ((hu i).pow 2)) (by norm_num))
    convert h using 2
    congr 1
    ring
  · refine tendsto_finsetSum _ fun i _ => ?_
    have hs := tendsto_S (hu i) (hv i)
    have h := (tendsto_const_nhds (x := a i)).mul
      (((tendsto_const_nhds (x := -d i ^ 2)).mul ((hu i).add (hv i))).div
        ((hs.mul ((hu i).pow 2)).mul ((hv i).pow 2)) (by norm_num))
    convert h using 2
    congr 1
    ring

private def root (b s : ℂ) : ℂ := (1 + b * s) ^ ((1 : ℂ) / 3)

private theorem root_cubed (b s : ℂ) : root b s ^ 3 = 1 + b * s := by
  rw [root, ← Complex.cpow_mul_nat]
  norm_num

private theorem root_zero (b : ℂ) : root b 0 = 1 := by simp [root]

private theorem analytic_root (b : ℂ) : AnalyticAt ℂ (root b) 0 := by
  unfold root
  apply AnalyticAt.cpow (by fun_prop) analyticAt_const
  simp

private theorem regular {U V : ℕ → I → ℂ}
    (hu : ∀ i, Tendsto (fun k => U k i) atTop (𝓝 1))
    (hv : ∀ i, Tendsto (fun k => V k i) atTop (𝓝 1)) :
    ∀ᶠ k in atTop, (∀ i, U k i ≠ 0) ∧ (∀ i, V k i ≠ 0) ∧
      (∀ i, S (U k i) (V k i) ≠ 0) := by
  exact (eventually_all.mpr fun i => (hu i).eventually_ne one_ne_zero).and
    ((eventually_all.mpr fun i => (hv i).eventually_ne one_ne_zero).and
      (eventually_all.mpr fun i => (tendsto_S (hu i) (hv i)).eventually_ne (by norm_num)))

variable {J : Type*} [Fintype J]

/-- Local rigidity for a cluster of vanishing forms with nonzero second
angular moment. The other forms may have arbitrary complex coefficients.
The limits of their normalized roots fix the relevant analytic branches. -/
theorem angular_rigidity {h z : ℕ → ℂ} {U : ℕ → I → ℂ} {V : ℕ → J → ℂ}
    {a d : I → ℂ} {b c e : J → ℂ}
    (hh : Tendsto h atTop (𝓝 0)) (hn : ∀ᶠ k in atTop, h k ≠ 0)
    (hu : ∀ i, Tendsto (fun k => U k i) atTop (𝓝 1))
    (hv : ∀ j, Tendsto (fun k => V k j) atTop (𝓝 1))
    (ha : ∑ i, a i = 0) (hd : ∑ i, a i * d i = 0)
    (hne : ∑ i, a i * d i ^ 2 ≠ 0)
    (hu₃ : ∀ᶠ k in atTop, ∀ i, U k i ^ 3 = 1 + d i * z k)
    (hv₃ : ∀ᶠ k in atTop, ∀ j, V k j ^ 3 = 1 + h k ^ 3 * (b j + e j * z k))
    (value : ∀ᶠ k in atTop, h k * (∑ i, a i * U k i) + (∑ j, c j * V k j) = 0)
    (grad : ∀ᶠ k in atTop, (∑ i, a i * d i / U k i ^ 2) +
      h k ^ 2 * (∑ j, c j * e j / V k j ^ 2) = 0) :
    ∀ᶠ k in atTop, z k = 0 := by
  let W (k : ℕ) (j : J) := root (b j) (h k ^ 3)
  let A (s : ℂ) := 3 * ∑ j, c j * root (b j) s
  let B (s : ℂ) := ∑ j, c j * e j / root (b j) s ^ 2
  have hA : AnalyticAt ℂ A 0 := by
    refine AnalyticAt.mul analyticAt_const (Finset.analyticAt_fun_sum _ fun j _ => ?_)
    exact analyticAt_const.mul (analytic_root (b j))
  have hB : AnalyticAt ℂ B 0 := by
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact analyticAt_const.div ((analytic_root (b j)).pow 2) (by simp [root_zero])
  have hw (j : J) : Tendsto (fun k => W k j) atTop (𝓝 1) := by
    have h₃ : Tendsto (fun k => h k ^ 3) atTop (𝓝 0) := by simpa using hh.pow 3
    exact root_zero (b j) ▸ (analytic_root (b j)).continuousAt.tendsto.comp h₃
  have ho (i : I) : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  obtain ⟨hp₁, hq₁⟩ := tendsto_coeffs a d U (fun _ _ => 1) hu ho
  obtain ⟨hp₂, hq₂⟩ := tendsto_coeffs c e V W hv hw
  let P (k : ℕ) := (∑ i, a i * valueCoeff (d i) (U k i) 1) +
    h k ^ 5 * (∑ j, c j * valueCoeff (e j) (V k j) (W k j))
  let Q (k : ℕ) := (∑ i, a i * gradCoeff (d i) (U k i) 1) +
    h k ^ 5 * (∑ j, c j * gradCoeff (e j) (V k j) (W k j))
  have hP : Tendsto P atTop (𝓝 ((∑ i, a i * d i ^ 2) / 3)) := by
    simpa only [zero_pow (by decide : 5 ≠ 0), zero_mul, add_zero] using
      hp₁.add ((hh.pow 5).mul hp₂)
  have hQ : Tendsto Q atTop (𝓝 ((∑ i, a i * d i ^ 2) * (-2 / 3))) := by
    simpa only [zero_pow (by decide : 5 ≠ 0), zero_mul, add_zero] using
      hq₁.add ((hh.pow 5).mul hq₂)
  have both : ∀ᶠ k in atTop, (A (h k ^ 3) + h k * z k ^ 2 * P k = 0) ∧
      (h k ^ 2 * B (h k ^ 3) + z k * Q k = 0) := by
    filter_upwards [regular (V := fun _ _ => 1) hu ho, regular hv hw, hu₃, hv₃,
      value, grad] with k ru rv ku kv eq ge
    obtain ⟨pu, qu⟩ := sum_differences a d (U k) (fun _ => 1) (z k)
      (fun i => by rw [ku]; ring) ru.1 ru.2.1 ru.2.2
    obtain ⟨pv, qv⟩ := sum_differences c e (V k) (W k) (h k ^ 3 * z k)
      (fun j => by unfold W; rw [kv, root_cubed]; ring) rv.1 rv.2.1 rv.2.2
    simp only [mul_one, one_pow, div_one, ha, hd, sub_zero] at pu qu
    constructor
    · change 3 * (∑ j, c j * W k j) + _ = 0
      unfold P
      linear_combination 3 * eq - h k * z k * ge - h k * pu - pv
    · change h k ^ 2 * (∑ j, c j * e j / W k j ^ 2) + _ = 0
      unfold Q
      linear_combination ge - qu - h k ^ 2 * qv
  exact rigidity hh hn hP (div_ne_zero hne (by norm_num)) hQ (mul_ne_zero hne (by norm_num))
    hA hB (both.mono fun _ he => he.1) (both.mono fun _ he => he.2)

/-! ## The three concurrent forms x, y and A x + B y

Here X and Y denote the second and third cube roots divided by the first.
The two gradient components determine the limiting squares of X and Y.
Squaring the relation Y³ = A + B X³ then determines the limit of X³ as
well. This avoids having to choose subsequences of the vanishing roots.
-/

private theorem ratio_limit {X Y : ℕ → ℂ} {A B s t : ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hx : Tendsto (fun k => X k ^ 2) atTop (𝓝 s))
    (hy : Tendsto (fun k => Y k ^ 2) atTop (𝓝 t))
    (cube : ∀ᶠ k in atTop, Y k ^ 3 = A + B * X k ^ 3) :
    ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ Tendsto X atTop (𝓝 u) ∧ Tendsto Y atTop (𝓝 v) := by
  let r := (t ^ 3 - A ^ 2 - B ^ 2 * s ^ 3) / (2 * A * B)
  have h₃ : Tendsto (fun k => X k ^ 3) atTop (𝓝 r) := by
    apply ((((hy.pow 3).sub tendsto_const_nhds).sub ((hx.pow 3).const_mul (B ^ 2))).div_const
      (2 * A * B)).congr'
    filter_upwards [cube] with k he
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hA) hB)).mpr
    linear_combination (Y k ^ 3 + A + B * X k ^ 3) * he
  have h₄ : Tendsto (fun k => Y k ^ 3) atTop (𝓝 (A + B * r)) :=
    (tendsto_const_nhds.add (h₃.const_mul B)).congr' (cube.mono fun _ he => he.symm)
  have hu : Tendsto X atTop (𝓝 (r / s)) := by
    apply (h₃.div hx hs).congr'
    filter_upwards [hx.eventually_ne hs] with k he
    apply (div_eq_iff he).mpr
    ring
  have hv : Tendsto Y atTop (𝓝 ((A + B * r) / t)) := by
    apply (h₄.div hy ht).congr'
    filter_upwards [hy.eventually_ne ht] with k he
    apply (div_eq_iff he).mpr
    ring
  refine ⟨_, _, ?_, ?_, hu, hv⟩
  · have he := tendsto_nhds_unique hx (hu.pow 2)
    exact fun h => hs (he.trans (by rw [h]; norm_num))
  · have he := tendsto_nhds_unique hy (hv.pow 2)
    exact fun h => ht (he.trans (by rw [h]; norm_num))

private theorem background_limit {h : ℕ → ℂ} {V : ℕ → J → ℂ} {w : J → ℂ}
    (hh : Tendsto h atTop (𝓝 0)) (hw : ∀ j, w j ≠ 0)
    (hv : ∀ j, Tendsto (fun k => V k j) atTop (𝓝 (w j))) (c d : J → ℂ) :
    Tendsto (fun k => h k ^ 2 * ∑ j, c j * d j / V k j ^ 2) atTop (𝓝 0) := by
  have hg : Tendsto (fun k => ∑ j, c j * d j / V k j ^ 2) atTop
      (𝓝 (∑ j, c j * d j / w j ^ 2)) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.div ((hv j).pow 2) (pow_ne_zero _ (hw j))
  simpa using (hh.pow 2).mul hg

private theorem resolve_square {X F : ℕ → ℂ} {a b : ℂ}
    (ha : a ≠ 0) (hf : Tendsto F atTop (𝓝 a))
    (he : ∀ᶠ k in atTop, F k + b / X k ^ 2 = 0) :
    Tendsto (fun k => X k ^ 2) atTop (𝓝 (-b / a)) := by
  apply ((tendsto_const_nhds (x := -b)).div hf ha).congr'
  filter_upwards [he, hf.eventually_ne ha] with k h₁ h₂
  have h₃ : X k ^ 2 ≠ 0 := by
    intro h
    rw [h, div_zero, add_zero] at h₁
    exact h₂ h₁
  apply (div_eq_iff h₂).mpr
  have he' := (div_eq_iff h₃).mp (eq_neg_of_add_eq_zero_right h₁)
  linear_combination -he'

private theorem normalized_limits {X Y h : ℕ → ℂ} {a b c A B : ℂ}
    {V : ℕ → J → ℂ} {w : J → ℂ} (C D E : J → ℂ)
    (hh : Tendsto h atTop (𝓝 0)) (hw : ∀ j, w j ≠ 0)
    (hv : ∀ j, Tendsto (fun k => V k j) atTop (𝓝 (w j)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (cube : ∀ᶠ k in atTop, Y k ^ 3 = A + B * X k ^ 3)
    (gx : ∀ᶠ k in atTop, a + c * A / Y k ^ 2 + h k ^ 2 * (∑ j, C j * D j / V k j ^ 2) = 0)
    (gy : ∀ᶠ k in atTop, b / X k ^ 2 + c * B / Y k ^ 2 +
      h k ^ 2 * (∑ j, C j * E j / V k j ^ 2) = 0) :
    ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ Tendsto X atTop (𝓝 u) ∧ Tendsto Y atTop (𝓝 v) ∧
       v ^ 3 = A + B * u ^ 3 ∧ a + c * A / v ^ 2 = 0 ∧ b / u ^ 2 + c * B / v ^ 2 = 0 := by
  have hd := background_limit hh hw hv C D
  have he := background_limit hh hw hv C E
  have hd' := (tendsto_const_nhds (x := a)).add hd
  rw [add_zero] at hd'
  have hy := resolve_square (X := Y) (b := c * A) ha hd'
    (gx.mono fun k h' => by linear_combination h')
  have ht := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc hA)) ha
  have he' := ((tendsto_const_nhds (x := c * B)).div hy ht).add he
  rw [add_zero] at he'
  have hcb := div_ne_zero (mul_ne_zero hc hB) ht
  have hx := resolve_square (X := X) (b := b) hcb he'
    (gy.mono fun k h' => by simp only [Pi.div_apply]; linear_combination h')
  obtain ⟨u, v, hu, hv', hX, hY⟩ := ratio_limit hA hB
    (div_ne_zero (neg_ne_zero.mpr hb) hcb) ht hx hy cube
  refine ⟨u, v, hu, hv', hX, hY,
    tendsto_nhds_unique_of_eventuallyEq (hY.pow 3)
      (tendsto_const_nhds.add ((hX.pow 3).const_mul B)) cube, ?_, ?_⟩
  · have hl := (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := c * A)).div (hY.pow 2) (pow_ne_zero _ hv'))
    simpa using tendsto_nhds_unique_of_eventuallyEq (hl.add hd)
      (tendsto_const_nhds (x := (0 : ℂ))) gx
  · have hl := ((tendsto_const_nhds (x := b)).div (hX.pow 2) (pow_ne_zero _ hu)).add
      ((tendsto_const_nhds (x := c * B)).div (hY.pow 2) (pow_ne_zero _ hv'))
    simpa using tendsto_nhds_unique_of_eventuallyEq (hl.add he)
      (tendsto_const_nhds (x := (0 : ℂ))) gy

private theorem moments {a b c A B u v : ℂ} (hc : c ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (rel : v ^ 3 = A + B * u ^ 3)
    (hx : a + c * A / v ^ 2 = 0) (hy : b / u ^ 2 + c * B / v ^ 2 = 0) :
    let α := ![a, b * u, c * v]
    let δ := ![(0 : ℂ), 1 / u ^ 3, B / v ^ 3]
    (∑ i, α i) = 0 ∧ (∑ i, α i * δ i) = 0 ∧ (∑ i, α i * δ i ^ 2) ≠ 0 := by
  simp [Fin.sum_univ_three, -one_div]
  field_simp at hx hy
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hv)
    linear_combination hx + u * hy + c * rel
  · field_simp
    linear_combination hy
  · have h : b * u * (1 / u ^ 3) ^ 2 + c * v * (B / v ^ 3) ^ 2 =
        -(c * B * A) / (u ^ 3 * v ^ 5) := by
      field_simp
      linear_combination v ^ 3 * hy - c * B * u ^ 2 * rel
    exact h.trans_ne (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc hB) hA))
      (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)))

private theorem normalized_triple {X Y h : ℕ → ℂ} {a b c A B : ℂ}
    {V : ℕ → J → ℂ} {w : J → ℂ} (C D E : J → ℂ)
    (hh : Tendsto h atTop (𝓝 0)) (hn : ∀ᶠ k in atTop, h k ≠ 0) (hw : ∀ j, w j ≠ 0)
    (hv : ∀ j, Tendsto (fun k => V k j) atTop (𝓝 (w j)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (cube : ∀ᶠ k in atTop, Y k ^ 3 = A + B * X k ^ 3)
    (bg : ∀ᶠ k in atTop, ∀ j, V k j ^ 3 = w j ^ 3 + h k ^ 3 * (D j + E j * X k ^ 3))
    (value : ∀ᶠ k in atTop, h k * (a + b * X k + c * Y k) + (∑ j, C j * V k j) = 0)
    (gx : ∀ᶠ k in atTop, a + c * A / Y k ^ 2 + h k ^ 2 * (∑ j, C j * D j / V k j ^ 2) = 0)
    (gy : ∀ᶠ k in atTop, b / X k ^ 2 + c * B / Y k ^ 2 +
      h k ^ 2 * (∑ j, C j * E j / V k j ^ 2) = 0) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ᶠ k in atTop, X k ^ 3 = r := by
  obtain ⟨u, v, hu, hv', hX, hY, rel, hx, hy⟩ :=
    normalized_limits C D E hh hw hv ha hb hc hA hB cube gx gy
  obtain ⟨h₀, h₁, h₂⟩ := moments hc hA hB hu hv' rel hx hy
  let U (k : ℕ) := ![1, X k / u, Y k / v]
  let W (k : ℕ) (j : J) := V k j / w j
  let β (j : J) := C j * w j
  let d (j : J) := (D j + E j * u ^ 3) / w j ^ 3
  let e (j : J) := E j / w j ^ 3
  have hU (i : Fin 3) : Tendsto (fun k => U k i) atTop (𝓝 1) := by
    fin_cases i
    · exact tendsto_const_nhds
    · simpa [U, div_self hu] using hX.div_const u
    · simpa [U, div_self hv'] using hY.div_const v
  have hW (j : J) : Tendsto (fun k => W k j) atTop (𝓝 1) := by
    simpa [div_self (hw j)] using (hv j).div_const (w j)
  refine ⟨u ^ 3, pow_ne_zero _ hu, ?_⟩
  suffices hz : ∀ᶠ k in atTop, X k ^ 3 - u ^ 3 = 0 from hz.mono fun _ h => sub_eq_zero.mp h
  refine angular_rigidity (b := d) (c := β) (e := e) hh hn hU hW h₀ h₁ h₂ ?_ ?_ ?_ ?_
  · filter_upwards [cube] with k h'
    intro i
    fin_cases i <;> simp [U]
    · field_simp
      ring
    · rw [div_pow, h']
      field_simp
      linear_combination -rel
  · filter_upwards [bg] with k h'
    intro j
    unfold W d e
    rw [div_pow, h']
    have hn' := hw j
    field_simp
    ring
  · filter_upwards [value] with k h'
    have sum : (∑ j, β j * W k j) = ∑ j, C j * V k j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold β W
      have hn' := hw j
      field_simp
    rw [sum, Fin.sum_univ_three]
    simp [U]
    convert h' using 2
    field_simp
  · filter_upwards [gy, hX.eventually_ne hu, hY.eventually_ne hv',
      eventually_all.mpr fun j => (hv j).eventually_ne (hw j)] with k h' hu' hv'' hw'
    have sum : (∑ j, β j * e j / W k j ^ 2) = ∑ j, C j * E j / V k j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold β e W
      have hn' := hw j
      have hn'' := hw' j
      field_simp
    rw [sum, Fin.sum_univ_three]
    simp [U]
    convert h' using 2
    field_simp

/-- The raw equations at a point where exactly three distinct coordinate
lines concur. In the affine chart whose coordinates are h³ and y³, the third
vanishing form is A h³ + B y³ and the remaining forms have nonzero constant
terms wⱼ³. The coefficients a, b, c, Cⱼ multiply the corresponding cube roots.
The last two equations test the gradient in the chart directions.

The sequence of projected points eventually lies on a fixed line through
the boundary point. No limit for the ratios of vanishing coordinates is
assumed. The background roots need only converge to nonzero limits. -/
theorem triple_rigidity {h y t : ℕ → ℂ} {a b c A B : ℂ}
    {V : ℕ → J → ℂ} {w : J → ℂ} (C D E : J → ℂ)
    (hh : Tendsto h atTop (𝓝 0)) (hn : ∀ᶠ k in atTop, h k ≠ 0)
    (hw : ∀ j, w j ≠ 0) (hv : ∀ j, Tendsto (fun k => V k j) atTop (𝓝 (w j)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (cube : ∀ᶠ k in atTop, t k ^ 3 = A * h k ^ 3 + B * y k ^ 3)
    (bg : ∀ᶠ k in atTop, ∀ j, V k j ^ 3 = w j ^ 3 + D j * h k ^ 3 + E j * y k ^ 3)
    (value : ∀ᶠ k in atTop, a * h k + b * y k + c * t k + (∑ j, C j * V k j) = 0)
    (gx : ∀ᶠ k in atTop, a / h k ^ 2 + c * A / t k ^ 2 + (∑ j, C j * D j / V k j ^ 2) = 0)
    (gy : ∀ᶠ k in atTop, b / y k ^ 2 + c * B / t k ^ 2 + (∑ j, C j * E j / V k j ^ 2) = 0) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ᶠ k in atTop, y k ^ 3 = r * h k ^ 3 := by
  let X (k : ℕ) := y k / h k
  let Y (k : ℕ) := t k / h k
  have rescale (k : ℕ) (hk : h k ≠ 0) (w z : ℂ) :
      w / (z / h k) ^ 2 = h k ^ 2 * (w / z ^ 2) := by
    rw [div_pow, div_div_eq_mul_div]
    ring
  have line : ∃ r : ℂ, r ≠ 0 ∧ ∀ᶠ k in atTop, X k ^ 3 = r := by
    refine normalized_triple (Y := Y) C D E hh hn hw hv ha hb hc hA hB ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hn, cube] with k hk he
      unfold X Y
      rw [div_pow, div_pow, he]
      field_simp
    · filter_upwards [hn, bg] with k hk he
      intro j
      unfold X
      rw [he, div_pow]
      field_simp
      ring
    · filter_upwards [hn, value] with k hk he
      unfold X Y
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc]
      field_simp
      linear_combination he
    · filter_upwards [hn, gx] with k hk he
      unfold Y
      rw [rescale k hk]
      have h₁ : h k ^ 2 * (a / h k ^ 2) = a := by field_simp
      linear_combination h k ^ 2 * he - h₁
    · filter_upwards [hn, gy] with k hk he
      unfold X Y
      rw [rescale k hk, rescale k hk]
      linear_combination h k ^ 2 * he
  obtain ⟨r, hr, he⟩ := line
  refine ⟨r, hr, ?_⟩
  filter_upwards [hn, he] with k hk he'
  unfold X at he'
  rw [div_pow] at he'
  exact (div_eq_iff (pow_ne_zero _ hk)).mp he'

end

end Max.Hypotheses.Electrostatics.SevenBoundary
