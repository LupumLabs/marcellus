import Mhd.Restart.FoldedMagneticMemory
import Mhd.Restart.InductiveRestart

/-!
# Physical heat observations at a magnetic restart

In a real damping eigenbasis a hidden coordinate with initial amplitude `z i` has
value `z i * exp (-d i * t)`. A quadratic channel is evaluated on this physical
trajectory. Its exponential coefficients aggregate all ordered pairs with the
same sum of damping rates. The rates may repeat, their sums may collide, and a
coefficient can vanish. The definitions also cover the empty hidden space.
-/

namespace Mhd.RestartChannelObservability

open Finset Matrix MeasureTheory
open scoped BigOperators
open Mhd.FoldedMagneticMemory (relaxationSum)
open Mhd.InductiveRestart (form)

noncomputable section

variable {ι κ α : Type*}

section FiniteRates

variable [Fintype ι]

/-- The actual distinct values taken by a finite list of exponents. -/
def rates (d : ι → ℝ) : Finset ℝ := univ.image d

/-- The coefficient of one exponential after collecting its entire fiber. -/
def coefficient (d b : ι → ℝ) (r : ℝ) : ℝ := ∑ i ∈ univ.filter (d · = r), b i

private theorem regroup (d b : ι → ℝ) (t : ℝ) :
    relaxationSum d b t =
      relaxationSum (fun r : ↥(rates d) ↦ (r : ℝ)) (fun r ↦ coefficient d b r) t := by
  classical
  let label (i : ι) : ↥(rates d) := ⟨d i, mem_image_of_mem _ (mem_univ i)⟩
  unfold relaxationSum
  rw [← sum_fiberwise univ label (fun i ↦ b i * Real.exp (-d i * t))]
  apply sum_congr rfl
  intro r _
  change (∑ i ∈ univ.filter (label · = r), b i * Real.exp (-d i * t)) =
    (∑ i ∈ univ.filter (d · = r.val), b i) * Real.exp (-r.val * t)
  rw [sum_mul]
  have fibers (i : ι) : label i = r ↔ d i = r.val := Subtype.ext_iff
  simp only [fibers]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

/-- Reindex the existing Vandermonde theorem by an arbitrary finite type. -/
private theorem distinct_samples {d b c : ι → ℝ} (hd : Function.Injective d)
    (h : ∀ j : Fin (Fintype.card ι), relaxationSum d b j.val = relaxationSum d c j.val) :
    b = c := by
  classical
  let e := (Fintype.equivFin ι).symm
  have reindex (x : ι → ℝ) (t : ℝ) :
      relaxationSum (d ∘ e) (x ∘ e) t = relaxationSum d x t :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have he := Mhd.FoldedMagneticMemory.initial_load_samples_injective
    (d ∘ e) (hd.comp e.injective) (a₁ := b ∘ e) (a₂ := c ∘ e) (by
      funext j
      exact (reindex b j.val).trans ((h j).trans (reindex c j.val).symm))
  funext i
  simpa using congrFun he (e.symm i)

private theorem resample (d b : ι → ℝ) (s h t : ℝ) :
    relaxationSum d b (s + h * t) =
      relaxationSum (fun i ↦ d i * h) (fun i ↦ b i * Real.exp (-d i * s)) t := by
  unfold relaxationSum
  exact sum_congr rfl fun i _ ↦ by
    rw [mul_add, Real.exp_add, mul_assoc, show -d i * (h * t) = -(d i * h) * t by ring]

private theorem distinct_shifted_samples {d b c : ι → ℝ} (hd : Function.Injective d)
    {s h : ℝ} (hh : h ≠ 0) (hs : ∀ j : Fin (Fintype.card ι),
      relaxationSum d b (s + h * j.val) = relaxationSum d c (s + h * j.val)) : b = c := by
  have he : (fun i ↦ b i * Real.exp (-d i * s)) = fun i ↦ c i * Real.exp (-d i * s) := by
    apply distinct_samples (d := fun i ↦ d i * h) (fun i j he ↦ hd (mul_right_cancel₀ hh he))
    intro j
    simpa only [resample] using hs j
  funext i
  exact mul_right_cancel₀ (Real.exp_ne_zero _) (congrFun he i)

/-- Arbitrarily spaced arithmetic progressions of samples recover all grouped
coefficients when the step is nonzero. -/
private theorem shifted_samples_iff (d b c : ι → ℝ) (s h : ℝ) (hh : h ≠ 0) :
    (∀ j : Fin (rates d).card,
      relaxationSum d b (s + h * j.val) = relaxationSum d c (s + h * j.val)) ↔
    ∀ r ∈ rates d, coefficient d b r = coefficient d c r := by
  classical
  let ρ (r : ↥(rates d)) : ℝ := r
  let B (r : ↥(rates d)) := coefficient d b r
  let C (r : ↥(rates d)) := coefficient d c r
  constructor
  · intro hs
    have eq : B = C := by
      apply distinct_shifted_samples (d := ρ) Subtype.val_injective (s := s) hh
      intro j
      exact (regroup d b _).symm.trans ((hs ⟨j, by simpa using j.isLt⟩).trans (regroup d c _))
    intro r hr
    exact congrFun eq ⟨r, hr⟩
  · intro hf j
    rw [regroup d b, regroup d c]
    exact sum_congr rfl fun r _ ↦ congrArg (· * _) (hf r r.property)

end FiniteRates

section Hidden

variable [Fintype ι]

/-- Hidden amplitudes in orthonormal real damping coordinates. -/
def hidden (d z : ι → ℝ) (t : ℝ) (i : ι) : ℝ := z i * Real.exp (-d i * t)

def pairRate (d : ι → ℝ) (p : ι × ι) : ℝ := d p.1 + d p.2

/-- Both orientations of an off-diagonal pair occur in the quadratic form. -/
def pairTerm (Q : Matrix ι ι ℝ) (z : ι → ℝ) (p : ι × ι) : ℝ := z p.1 * Q p.1 p.2 * z p.2

def power (d : ι → ℝ) (Q : Matrix ι ι ℝ) (z : ι → ℝ) (t : ℝ) : ℝ :=
  form Q (hidden d z t)

def heat (d : ι → ℝ) (Q : Matrix ι ι ℝ) (z : ι → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, power d Q z t

/-- The signed hidden quadratic statistic observable at exponent `r`. -/
def groupedPower (d : ι → ℝ) (Q : Matrix ι ι ℝ) (z : ι → ℝ) (r : ℝ) : ℝ :=
  coefficient (pairRate d) (pairTerm Q z) r

private theorem power_expansion (d : ι → ℝ) (Q : Matrix ι ι ℝ) (z : ι → ℝ) (t : ℝ) :
    power d Q z t = relaxationSum (pairRate d) (pairTerm Q z) t := by
  simp only [power, form, Matrix.mulVec, dotProduct, hidden, mul_sum, relaxationSum,
    Fintype.sum_prod_type, pairRate, pairTerm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show -(d i + d j) * t = -d i * t + -d j * t by ring, Real.exp_add]
  ring

theorem power_eq_grouped (d : ι → ℝ) (Q : Matrix ι ι ℝ) (z : ι → ℝ) (t : ℝ) :
    power d Q z t = ∑ r : ↥(rates (pairRate d)), groupedPower d Q z r * Real.exp (-r.val * t) :=
  (power_expansion d Q z t).trans (regroup _ _ _)

/-- A full forward power history for each channel is equivalent to its finite list
of signed coefficients, indexed by distinct sums of hidden rates. -/
theorem forward_power_iff (d : ι → ℝ) (Q : κ → Matrix ι ι ℝ) (z w : ι → ℝ) :
    (∀ k t, 0 ≤ t → power d (Q k) z t = power d (Q k) w t) ↔
    ∀ k r, r ∈ rates (pairRate d) → groupedPower d (Q k) z r = groupedPower d (Q k) w r := by
  constructor
  · intro h k
    apply (shifted_samples_iff _ _ _ 0 1 one_ne_zero).mp
    intro j
    simpa only [one_mul, zero_add, ← power_expansion] using h k j.val (Nat.cast_nonneg _)
  · intro h k t _
    rw [power_eq_grouped, power_eq_grouped]
    exact sum_congr rfl fun r _ ↦ by rw [h k r r.property]

/-- The strictly positive response of a rate over a window of positive width.
At a zero rate the integral is just the width. -/
def exposure (r h : ℝ) : ℝ := ∫ t in (0 : ℝ)..h, Real.exp (-r * t)

private theorem exposure_pos (r : ℝ) {h : ℝ} (hh : 0 < h) : 0 < exposure r h :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((show Continuous fun t : ℝ ↦ Real.exp (-r * t) by fun_prop).intervalIntegrable 0 h)
    (fun _ ↦ Real.exp_pos _) hh

private theorem integrated_relaxation {σ : Type*} [Fintype σ] (d b : σ → ℝ) (a h : ℝ) :
    (∫ t in a..a + h, relaxationSum d b t) =
      relaxationSum d (fun r ↦ b r * exposure (d r) h) a := by
  have shift := intervalIntegral.integral_comp_add_left (a := 0) (b := h) (relaxationSum d b) a
  rw [add_zero] at shift
  rw [← shift]
  simp only [relaxationSum, mul_add, Real.exp_add, ← mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · exact sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const_mul, exposure]; ring
  · intro i _
    exact (show Continuous fun t : ℝ ↦ (b i * Real.exp (-d i * a)) * Real.exp (-d i * t)
      by fun_prop).intervalIntegrable _ _

theorem heat_eq_grouped (d : ι → ℝ) (Q : Matrix ι ι ℝ) (z : ι → ℝ) (a h : ℝ) :
    heat d Q z a (a + h) =
      relaxationSum (fun r : ↥(rates (pairRate d)) ↦ (r : ℝ))
        (fun r ↦ groupedPower d Q z r * exposure r h) a := by
  have he : power d Q z = relaxationSum (fun r : ↥(rates (pairRate d)) ↦ (r : ℝ))
      (fun r ↦ groupedPower d Q z r) := by funext t; exact power_eq_grouped _ _ _ _
  rw [heat, he]
  exact integrated_relaxation _ _ _ _

/-- With `N` distinct pair-rate sums, `N` windows of the same positive width
and equally spaced starts determine exactly the same statistics as the full
power history. Overlapping windows and arbitrary real rates are allowed. -/
theorem window_samples_iff (d : ι → ℝ) (Q : κ → Matrix ι ι ℝ) (z w : ι → ℝ)
    (start step width : ℝ) (hs : step ≠ 0) (hw : 0 < width) :
    (∀ k (j : Fin (rates (pairRate d)).card),
      let a := start + step * j.val
      heat d (Q k) z a (a + width) = heat d (Q k) w a (a + width)) ↔
    ∀ k r, r ∈ rates (pairRate d) → groupedPower d (Q k) z r = groupedPower d (Q k) w r := by
  classical
  constructor
  · intro h k
    let ρ (r : ↥(rates (pairRate d))) : ℝ := r
    have he : (fun r ↦ groupedPower d (Q k) z (ρ r) * exposure (ρ r) width) =
        fun r ↦ groupedPower d (Q k) w (ρ r) * exposure (ρ r) width := by
      apply distinct_shifted_samples (d := ρ) Subtype.val_injective (s := start) hs
      intro j
      let j' : Fin (rates (pairRate d)).card := ⟨j, by simpa using j.isLt⟩
      exact (heat_eq_grouped d (Q k) z _ _).symm.trans
        ((h k j').trans (heat_eq_grouped d (Q k) w _ _))
    intro r hr
    exact mul_right_cancel₀ (exposure_pos r hw).ne' (congrFun he ⟨r, hr⟩)
  · intro h k j
    dsimp only
    rw [heat_eq_grouped, heat_eq_grouped]
    exact sum_congr rfl fun r _ ↦ congrArg (fun v ↦ v * _ * _) (h k r r.property)

/-- Equality of all forward window heats is classified by the same finite
coefficients, without restrictions on multiplicity or pair-sum collisions. -/
theorem forward_heat_iff (d : ι → ℝ) (Q : κ → Matrix ι ι ℝ) (z w : ι → ℝ) :
    (∀ k a b, 0 ≤ a → a ≤ b → heat d (Q k) z a b = heat d (Q k) w a b) ↔
    ∀ k r, r ∈ rates (pairRate d) → groupedPower d (Q k) z r = groupedPower d (Q k) w r := by
  constructor
  · intro h
    apply (window_samples_iff _ _ _ _ 0 1 1 one_ne_zero zero_lt_one).mp
    intro k j
    simp only [one_mul, zero_add]
    exact h k _ _ (Nat.cast_nonneg _) (by linarith)
  · intro h k a b _ _
    rw [show b = a + (b - a) by ring, heat_eq_grouped, heat_eq_grouped]
    exact sum_congr rfl fun r _ ↦ congrArg (fun v ↦ v * _ * _) (h k r r.property)

/-- An ordered block entry before collecting rate sums. -/
def ratePair (d : ι → ℝ) (Q : Matrix ι ι ℝ) (z : ι → ℝ) (a b : ℝ) : ℝ :=
  ∑ p ∈ univ.filter (fun p : ι × ι ↦ d p.1 = a ∧ d p.2 = b), pairTerm Q z p

/-- Magnetic energy within one damping eigenspace. -/
def rateStock (d z : ι → ℝ) (r : ℝ) : ℝ := coefficient d (fun i ↦ (z i)^2 / 2) r

end Hidden

section Controlled

variable [Fintype ι] [Fintype α]

/-- Full power in the given physical block form, with the same active value in
the two runs. The active/hidden off-diagonal block is `N`. -/
def blockPower (d : ι → ℝ) (M : Matrix α α ℝ) (N : Matrix α ι ℝ) (Q : Matrix ι ι ℝ)
    (y : α → ℝ) (z : ι → ℝ) (t : ℝ) : ℝ :=
  form (fromBlocks M N Nᵀ Q) (Sum.elim y (hidden d z t))

theorem blockPower_eq (d : ι → ℝ) (M : Matrix α α ℝ) (N : Matrix α ι ℝ) (Q : Matrix ι ι ℝ)
    (y : α → ℝ) (z : ι → ℝ) (t : ℝ) :
    blockPower d M N Q y z t = form M y + 2 * (y ⬝ᵥ (N *ᵥ hidden d z t)) + power d Q z t := by
  have cross (x : ι → ℝ) : x ⬝ᵥ (Nᵀ *ᵥ y) = y ⬝ᵥ (N *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [blockPower, form, power, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  change y ⬝ᵥ (M *ᵥ y + N *ᵥ hidden d z t) +
      hidden d z t ⬝ᵥ (Nᵀ *ᵥ y + Q *ᵥ hidden d z t) = _
  rw [dotProduct_add, dotProduct_add, cross]
  ring

/-- Signed linear hidden coefficient seen by a given active coordinate. -/
def crossCoefficient (d : ι → ℝ) (N : Matrix α ι ℝ) (z : ι → ℝ) (j : α) (r : ℝ) : ℝ :=
  coefficient d (fun i ↦ N j i * z i) r

omit [Fintype α] in
private theorem cross_expansion (d : ι → ℝ) (N : Matrix α ι ℝ) (z : ι → ℝ) (j : α) (t : ℝ) :
    (N *ᵥ hidden d z t) j = relaxationSum d (fun i ↦ N j i * z i) t := by
  simp only [mulVec, dotProduct, hidden, relaxationSum, mul_assoc]

/-- Two finite tests, one on each single-rate linear fiber and one on each
rate-sum quadratic fiber. -/
def SameFeatures (d : ι → ℝ) (N : κ → Matrix α ι ℝ) (Q : κ → Matrix ι ι ℝ)
    (z w : ι → ℝ) : Prop :=
  (∀ k j r, r ∈ rates d → crossCoefficient d (N k) z j r = crossCoefficient d (N k) w j r) ∧
  ∀ k r, r ∈ rates (pairRate d) → groupedPower d (Q k) z r = groupedPower d (Q k) w r

private theorem blockPower_of_features {d : ι → ℝ} {N : κ → Matrix α ι ℝ}
    {Q : κ → Matrix ι ι ℝ} {z w : ι → ℝ} (h : SameFeatures d N Q z w)
    (k : κ) (M : Matrix α α ℝ) (y : α → ℝ) (t : ℝ) :
    blockPower d M (N k) (Q k) y z t = blockPower d M (N k) (Q k) y w t := by
  have hv : N k *ᵥ hidden d z t = N k *ᵥ hidden d w t := by
    funext j
    rw [cross_expansion, cross_expansion, regroup d (fun i ↦ N k j i * z i),
      regroup d (fun i ↦ N k j i * w i)]
    exact sum_congr rfl fun r _ ↦ congrArg (· * _) (h.1 k j r r.property)
  rw [blockPower_eq, blockPower_eq, hv, power_eq_grouped, power_eq_grouped]
  congr 1
  exact sum_congr rfl fun r _ ↦ congrArg (· * _) (h.2 k r r.property)

/-- When the allowed drives can attain each active endpoint at positive time,
the full physical powers for all drives classify exactly the linear and
quadratic fibers. Every drive is compared with itself for the two starts. -/
theorem controlled_power_iff {P : Type*} (y : P → ℝ → α → ℝ)
    (reach : ∀ t, 0 < t → Function.Surjective (fun p ↦ y p t))
    (d : ι → ℝ) (M : κ → Matrix α α ℝ) (N : κ → Matrix α ι ℝ)
    (Q : κ → Matrix ι ι ℝ) (z w : ι → ℝ) :
    (∀ p k t, 0 < t →
      blockPower d (M k) (N k) (Q k) (y p t) z t = blockPower d (M k) (N k) (Q k) (y p t) w t) ↔
    SameFeatures d N Q z w := by
  classical
  constructor
  · intro h
    have test (k : κ) (t : ℝ) (ht : 0 < t) (x : α → ℝ) :
        form (M k) x + 2 * (x ⬝ᵥ (N k *ᵥ hidden d z t)) + power d (Q k) z t =
        form (M k) x + 2 * (x ⬝ᵥ (N k *ᵥ hidden d w t)) + power d (Q k) w t := by
      obtain ⟨p, hp⟩ := reach t ht x
      simpa only [hp, blockPower_eq] using h p k t ht
    have hp (k : κ) (t : ℝ) (ht : 0 < t) : power d (Q k) z t = power d (Q k) w t := by
      simpa using test k t ht 0
    have hc (k : κ) (j : α) (t : ℝ) (ht : 0 < t) :
        (N k *ᵥ hidden d z t) j = (N k *ᵥ hidden d w t) j := by
      have eq := test k t ht (Pi.single j 1)
      simp only [single_dotProduct, one_mul, hp k t ht] at eq
      linarith
    constructor
    · intro k j
      apply (shifted_samples_iff _ _ _ 1 1 one_ne_zero).mp
      intro n
      simpa only [cross_expansion] using hc k j (1 + 1 * (n.val : ℝ)) (by positivity)
    · intro k
      apply (shifted_samples_iff _ _ _ 1 1 one_ne_zero).mp
      intro n
      rw [← power_expansion, ← power_expansion]
      exact hp k _ (by positivity)
  · intro h p k t _
    exact blockPower_of_features h k (M k) (y p t) t

private theorem positive_power_of_heats {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a b, 0 ≤ a → a ≤ b → (∫ x in a..b, f x) = ∫ x in a..b, g x)
    {t : ℝ} (ht : 0 < t) : f t = g t := by
  have primitive (v : ℝ → ℝ) (hv : Continuous v) :
      HasDerivAt (fun b ↦ ∫ x in (0 : ℝ)..b, v x) (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  have eventual : (fun b ↦ ∫ x in (0 : ℝ)..b, g x) =ᶠ[nhds t] (fun b ↦ ∫ x in (0 : ℝ)..b, f x) :=
    (lt_mem_nhds ht).mono fun b hb ↦ (h 0 b le_rfl hb.le).symm
  exact ((primitive f hf).congr_of_eventuallyEq eventual).unique (primitive g hg)

private theorem blockPower_continuous (d : ι → ℝ) (M : Matrix α α ℝ) (N : Matrix α ι ℝ)
    (Q : Matrix ι ι ℝ) (y : ℝ → α → ℝ) (hy : ∀ j, Continuous (fun t ↦ y t j)) (z : ι → ℝ) :
    Continuous (fun t ↦ blockPower d M N Q (y t) z t) := by
  simp only [blockPower_eq, power, form, dotProduct, mulVec, hidden]
  fun_prop (disch := exact hy _)

/-- Complete classification for continuous shared active histories under the
specified endpoint reachability condition, with actual physical window integrals. -/
theorem controlled_heat_iff {P : Type*} (y : P → ℝ → α → ℝ)
    (hy : ∀ p j, Continuous fun t ↦ y p t j)
    (reach : ∀ t, 0 < t → Function.Surjective (fun p ↦ y p t))
    (d : ι → ℝ) (M : κ → Matrix α α ℝ) (N : κ → Matrix α ι ℝ)
    (Q : κ → Matrix ι ι ℝ) (z w : ι → ℝ) :
    (∀ p k a b, 0 ≤ a → a ≤ b →
      (∫ t in a..b, blockPower d (M k) (N k) (Q k) (y p t) z t) =
       ∫ t in a..b, blockPower d (M k) (N k) (Q k) (y p t) w t) ↔
    SameFeatures d N Q z w := by
  constructor
  · intro h
    apply (controlled_power_iff y reach d M N Q z w).mp
    intro p k t ht
    exact positive_power_of_heats (blockPower_continuous _ _ _ _ _ (hy p) z)
      (blockPower_continuous _ _ _ _ _ (hy p) w) (h p k) ht
  · intro h p k a b _ _
    exact intervalIntegral.integral_congr fun t _ ↦ blockPower_of_features h k (M k) (y p t) t

end Controlled

section Mechanical

variable {ν : Type*} [Fintype ν] [Fintype α]

/-- Active magnetic paths from a fixed velocity and active restart, with a
continuous mechanical force in the paired finite-dimensional ODE. -/
def MechanicallyDriven (A : Matrix ν ν ℝ) (C : Matrix α ν ℝ) (d : α → ℝ)
    (u₀ : ν → ℝ) (y₀ : α → ℝ) (y : ℝ → α → ℝ) : Prop :=
  ∃ u f : ℝ → ν → ℝ, u 0 = u₀ ∧ y 0 = y₀ ∧ (∀ j, Continuous (fun t ↦ f t j)) ∧
    (∀ t j, HasDerivAt (fun s ↦ u s j) (f t j - (A *ᵥ u t) j - (Cᵀ *ᵥ y t) j) t) ∧
    ∀ t j, HasDerivAt (fun s ↦ y s j) ((C *ᵥ u t) j - d j * y t j) t

private theorem parabola (a b c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a + x*b + x^2*c) (b + 2*t*c) t := by
  convert! ((((hasDerivAt_id t).mul_const b).const_add a).add
    (((hasDerivAt_id t).pow 2).mul_const c)) using 1
  simp only [id_eq]
  ring

/-- For a surjective source matrix `C`, a quadratic active path reaches any
prescribed endpoint while keeping both restart values fixed. Two preimages under
`C` set the linear and quadratic coefficients of the physical velocity. -/
theorem mechanical_endpoint_surjective (A : Matrix ν ν ℝ) (C : Matrix α ν ℝ)
    (onto : Function.Surjective C.mulVec) (d : α → ℝ) (u₀ : ν → ℝ) (y₀ : α → ℝ)
    (t : ℝ) (ht : 0 < t) : Function.Surjective
      (fun y : {y // MechanicallyDriven A C d u₀ y₀ y} ↦ y.val t) := by
  intro target
  let v (j : α) := (C *ᵥ u₀) j - d j * y₀ j
  let c (j : α) := (target j - y₀ j - t*v j) / t^2
  let y (s : ℝ) (j : α) := y₀ j + s*v j + s^2*c j
  obtain ⟨l, hl⟩ := onto (fun j ↦ 2*c j + d j*v j)
  obtain ⟨q, hq⟩ := onto (fun j ↦ d j*c j)
  let u (s : ℝ) : ν → ℝ := u₀ + s • l + s^2 • q
  let f (s : ℝ) (i : ν) := l i + 2*s*q i + (A *ᵥ u s) i + (Cᵀ *ᵥ y s) i
  have cu (s : ℝ) (j : α) : (C *ᵥ u s) j =
      (C *ᵥ u₀) j + s*(2*c j + d j*v j) + s^2*(d j*c j) := by
    simp only [u, mulVec_add, mulVec_smul, hl, hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have sol : MechanicallyDriven A C d u₀ y₀ y := by
    refine ⟨u, f, by simp [u], ?_, ?_, ?_, ?_⟩
    · funext j
      simp [y]
    · intro i
      dsimp [f, mulVec, dotProduct, u, y, Pi.smul_apply]
      fun_prop
    · intro s i
      change HasDerivAt (fun x ↦ u₀ i + x*l i + x^2*q i) _ _
      rw [show f s i - (A *ᵥ u s) i - (Cᵀ *ᵥ y s) i = l i + 2*s*q i by dsimp [f]; ring]
      exact parabola _ _ _ _
    · intro s j
      rw [cu, show (C *ᵥ u₀) j + s*(2*c j + d j*v j) + s^2*(d j*c j) - d j * y s j =
        v j + 2*s*c j by dsimp [y, v]; ring]
      exact parabola _ _ _ _
  refine ⟨⟨y, sol⟩, ?_⟩
  funext j
  change y₀ j + t*v j + t^2 * ((target j - y₀ j - t*v j) / t^2) = target j
  field_simp [ht.ne']
  ring

/-- For this physical actuation class the window criterion has no independent
reachability premise. All admissible tests share the same prescribed initial
velocity, initial active magnetic state and feedback matrix. -/
theorem mechanical_heat_iff [Fintype ι] (A : Matrix ν ν ℝ) (C : Matrix α ν ℝ)
    (onto : Function.Surjective C.mulVec) (dₐ : α → ℝ) (d : ι → ℝ)
    (u₀ : ν → ℝ) (y₀ : α → ℝ) (M : κ → Matrix α α ℝ) (N : κ → Matrix α ι ℝ)
    (Q : κ → Matrix ι ι ℝ) (z w : ι → ℝ) :
    (∀ (y : {y // MechanicallyDriven A C dₐ u₀ y₀ y}) k a b, 0 ≤ a → a ≤ b →
      (∫ t in a..b, blockPower d (M k) (N k) (Q k) (y.val t) z t) =
       ∫ t in a..b, blockPower d (M k) (N k) (Q k) (y.val t) w t) ↔
    SameFeatures d N Q z w := by
  apply controlled_heat_iff (fun (y : {y // MechanicallyDriven A C dₐ u₀ y₀ y}) ↦ y.val) _
    (mechanical_endpoint_surjective A C onto dₐ u₀ y₀)
  intro y j
  obtain ⟨u, f, _, _, _, _, dy⟩ := y.property
  exact continuous_iff_continuousAt.mpr fun t ↦ (dy t j).continuousAt

end Mechanical

namespace Collision

abbrev Vec := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def damping : Vec := ![1, 2, 2, 3]
def leftState : Vec := ![1, 0, 1, 1]
def rightState : Vec := ![1, 1, 0, -1]

def plus : Mat := !![1/2, 0, 0, 1/4; 0, 1, 0, 0; 0, 0, 0, 0; 1/4, 0, 0, 3/2]
def minus : Mat := diagonal damping - plus

def channel : Bool → Mat
  | true => plus
  | false => minus

private theorem plus_form (x : Vec) : form plus x =
    (x 0)^2 / 2 + (x 1)^2 + 3 * (x 3)^2 / 2 + x 0 * x 3 / 2 := by
  simp [form, plus, mulVec, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three]
  ring

private theorem minus_form (x : Vec) : form minus x =
    (x 0)^2 / 2 + (x 1)^2 + 2 * (x 2)^2 + 3 * (x 3)^2 / 2 - x 0 * x 3 / 2 := by
  simp [form, minus, plus, damping, mulVec, dotProduct, diagonal_apply, Fin.sum_univ_four,
    cons_val_two, cons_val_three]
  ring

/-- Two positive semidefinite physical channels partition precisely the positive
definite damping matrix, including the repeated eigenspace at rate two. -/
theorem partition :
    plus.PosSemidef ∧ minus.PosSemidef ∧ plus + minus = diagonal damping ∧
      (diagonal damping).PosDef := by
  have hs : plus.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hd : (diagonal damping).IsSymm := isSymm_diagonal _
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hs)
    intro x
    change 0 ≤ form plus x
    rw [plus_form]
    nlinarith only [sq_nonneg (x 0 + x 3), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
  · apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (hd.sub hs))
    intro x
    change 0 ≤ form minus x
    rw [minus_form]
    nlinarith only [sq_nonneg (x 0 - x 3), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
      sq_nonneg (x 3)]
  · unfold minus
    abel
  · apply posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [damping, cons_val_two, cons_val_three]

theorem equal_stock (r : ℝ) : rateStock damping leftState r = rateStock damping rightState r := by
  simp [rateStock, coefficient, sum_filter, Fin.sum_univ_four, damping, leftState, rightState,
    cons_val_two, cons_val_three]

theorem equal_power (k : Bool) (t : ℝ) :
    power damping (channel k) leftState t = power damping (channel k) rightState t := by
  have collision : Real.exp (-t) * Real.exp (-(3 * t)) = Real.exp (-(2 * t))^2 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  cases k <;> simp only [channel, power, minus_form, plus_form] <;>
    norm_num [hidden, damping, leftState, rightState, cons_val_two, cons_val_three] <;>
    nlinarith only [collision]

theorem equal_heat (k : Bool) (a b : ℝ) :
    heat damping (channel k) leftState a b = heat damping (channel k) rightState a b := by
  simp only [heat, equal_power]

/-- The four powers from the ordered blocks (1,3) and (2,2) in the plus channel
are unequal before grouping. The two contributions to exponent four agree only
after both orientations of (1,3) have been added to (2,2). -/
theorem colliding_entries :
    ratePair damping plus leftState 1 3 = 1/4 ∧ ratePair damping plus rightState 1 3 = -1/4 ∧
    ratePair damping plus leftState 2 2 = 0 ∧ ratePair damping plus rightState 2 2 = 1 ∧
    groupedPower damping plus leftState 4 = 1/2 ∧ groupedPower damping plus rightState 4 = 1/2 := by
  norm_num [ratePair, groupedPower, coefficient, pairTerm, pairRate, sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_four, plus, leftState, rightState, damping,
    cons_val_two, cons_val_three]

end Collision

namespace DrivenSign

abbrev Vec := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def damping : Mat := diagonal (fun _ ↦ 2)
def meter (s : ℝ) : Mat := !![1, s; s, 1]

theorem meter_form (s : ℝ) (x : Vec) : form (meter s) x =
    (x 0)^2 + (x 1)^2 + 2 * s * x 0 * x 1 := by
  simp [form, meter, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem partition :
    (meter 1).PosSemidef ∧ (meter (-1)).PosSemidef ∧ meter 1 + meter (-1) = damping ∧
      ∀ s : ℝ, Commute (meter s) damping := by
  have psd (s : ℝ) (hs : s ^ 2 = 1) : (meter s).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (by
      ext i j; fin_cases i <;> fin_cases j <;> rfl))
    intro x
    change 0 ≤ form (meter s) x
    rw [meter_form, show (x 0)^2 + (x 1)^2 + 2 * s * x 0 * x 1 = (x 0 + s * x 1)^2 by
      linear_combination -(x 1)^2 * hs]
    exact sq_nonneg _
  refine ⟨psd 1 (by norm_num), psd (-1) (by norm_num), ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [meter, damping, diagonal_apply]
  · intro s
    change meter s * diagonal _ = diagonal _ * meter s
    ext i j
    simp [mul_diagonal, diagonal_mul, mul_comm]

def velocity (t : ℝ) : ℝ := 1 + 2 * t
def drive (t : ℝ) : ℝ := 2 + t
def active (t : ℝ) : ℝ := t
def free (σ t : ℝ) : ℝ := σ * Real.exp (-(2 * t))
def state (σ t : ℝ) : Vec := ![active t, free σ t]

def reading (s σ t : ℝ) : ℝ := form (meter s) (state σ t)

def window (s σ a b : ℝ) : ℝ := ∫ t in a..b, reading s σ t

/-- Both signs solve the same mechanically forced paired system with
`A = 0`, `B u = (u,0)` and `D = 2 I`; neither sign enters the velocity equation. -/
theorem trajectory (σ t : ℝ) :
    HasDerivAt velocity (drive t - active t) t ∧
    HasDerivAt active (velocity t - 2 * active t) t ∧
    HasDerivAt (free σ) (-2 * free σ t) t := by
  refine ⟨?_, ?_, ?_⟩
  · change HasDerivAt (fun x : ℝ ↦ 1 + 2*x) ((2+t)-t) t
    convert! (((hasDerivAt_id t).const_mul 2).const_add 1) using 1
    ring
  · change HasDerivAt (fun x : ℝ ↦ x) ((1+2*t)-2*t) t
    convert! hasDerivAt_id t using 1
    ring
  · have he : HasDerivAt (fun x : ℝ ↦ -(2*x)) (-2) t := by
      convert! ((hasDerivAt_id t).const_mul 2).neg using 1
      ring
    unfold free
    convert! he.exp.const_mul σ using 1
    ring

theorem checkpoint :
    active 0 = 0 ∧ velocity 0 = 1 ∧ (free 1 0)^2 / 2 = 1/2 ∧ (free (-1) 0)^2 / 2 = 1/2 ∧
    active 0 * free 1 0 = active 0 * free (-1) 0 ∧
    ∀ s, reading s 1 0 = reading s (-1) 0 := by
  norm_num [active, velocity, free, reading, meter_form, state]

/-- The total physical dissipation agrees at every time. The channel gaps have
opposite signs and are strictly separated for every positive time. -/
theorem sign_gaps (t : ℝ) :
    reading 1 1 t - reading 1 (-1) t = 4 * t * Real.exp (-(2*t)) ∧
    reading (-1) 1 t - reading (-1) (-1) t = -(4 * t * Real.exp (-(2*t))) ∧
    reading 1 1 t + reading (-1) 1 t = reading 1 (-1) t + reading (-1) (-1) t := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [reading, meter_form, state, active, free] <;> ring

private theorem reading_continuous (s σ : ℝ) : Continuous (reading s σ) := by
  change Continuous (fun t ↦ form (meter s) (state σ t))
  simp only [meter_form, state, active, free, cons_val_zero, cons_val_one]
  fun_prop

/-- Exact directional heat discrepancy on every window, including windows that
start strictly after the checkpoint. -/
theorem window_gap (a b : ℝ) :
    window 1 1 a b - window 1 (-1) a b =
      (2*a + 1) * Real.exp (-(2*a)) - (2*b + 1) * Real.exp (-(2*b)) := by
  have hf (t : ℝ) : HasDerivAt (fun x : ℝ ↦ -(2*x + 1) * Real.exp (-(2*x)))
      (4*t * Real.exp (-(2*t))) t := by
    have h2 : HasDerivAt (fun x : ℝ ↦ 2*x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have he : HasDerivAt (fun x : ℝ ↦ -(2*x)) (-2) t := h2.neg
    have hp : HasDerivAt (fun x : ℝ ↦ -(2*x+1)) (-2) t := (h2.add_const 1).neg
    convert! hp.mul he.exp using 1
    ring
  rw [window, window, ← intervalIntegral.integral_sub
    ((reading_continuous _ _).intervalIntegrable a b)
    ((reading_continuous _ _).intervalIntegrable a b)]
  simp_rw [(sign_gaps _).1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t)
    ((show Continuous (fun t : ℝ ↦ 4*t * Real.exp (-(2*t))) by fun_prop).intervalIntegrable a b)]
  ring

theorem forward_window_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    window 1 (-1) a b < window 1 1 a b := by
  rw [← sub_pos, window, window, ← intervalIntegral.integral_sub
    ((reading_continuous _ _).intervalIntegrable a b)
    ((reading_continuous _ _).intervalIntegrable a b)]
  simp_rw [(sign_gaps _).1]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((show Continuous (fun t : ℝ ↦ 4*t * Real.exp (-(2*t))) by fun_prop).intervalIntegrable a b)
    (fun t ht ↦ mul_pos (mul_pos (by norm_num) (ha.trans_lt ht.1)) (Real.exp_pos _)) hab

end DrivenSign

end

/-- info: 'Mhd.RestartChannelObservability.forward_power_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forward_power_iff

/-- info: 'Mhd.RestartChannelObservability.window_samples_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_samples_iff

/-- info: 'Mhd.RestartChannelObservability.forward_heat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forward_heat_iff

/-- info: 'Mhd.RestartChannelObservability.controlled_heat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlled_heat_iff

/-- info: 'Mhd.RestartChannelObservability.mechanical_endpoint_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mechanical_endpoint_surjective

/-- info: 'Mhd.RestartChannelObservability.mechanical_heat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mechanical_heat_iff

/-- info: 'Mhd.RestartChannelObservability.Collision.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Collision.partition

/-- info: 'Mhd.RestartChannelObservability.Collision.equal_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Collision.equal_stock

/-- info: 'Mhd.RestartChannelObservability.Collision.equal_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Collision.equal_heat

/-- info: 'Mhd.RestartChannelObservability.Collision.colliding_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Collision.colliding_entries

/-- info: 'Mhd.RestartChannelObservability.DrivenSign.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DrivenSign.partition

/-- info: 'Mhd.RestartChannelObservability.DrivenSign.trajectory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DrivenSign.trajectory

/-- info: 'Mhd.RestartChannelObservability.DrivenSign.checkpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DrivenSign.checkpoint

/-- info: 'Mhd.RestartChannelObservability.DrivenSign.sign_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DrivenSign.sign_gaps

/-- info: 'Mhd.RestartChannelObservability.DrivenSign.window_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DrivenSign.window_gap

/-- info: 'Mhd.RestartChannelObservability.DrivenSign.forward_window_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DrivenSign.forward_window_strict

end Mhd.RestartChannelObservability
