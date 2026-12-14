import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Magnetic memory in a finite signed paired block

For one real polarization, `u' = -a*u - ∑ qᵣ*bᵣ` and
`bᵣ' = qᵣ*u - dᵣ*bᵣ`. The signed couplings include the polarization factors.
General enriched bins may have a matrix-valued transfer between two-dimensional
planes. The scalar model below applies when the chosen polarization has this
paired form.
-/

namespace Mhd.FoldedMagneticMemory

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

variable {ι κ : Type*}

/-- Signed magnetic load from a set of fine modes. -/
def moment (s : Finset ι) (q b : ι → ℝ) : ℝ := ∑ i ∈ s, q i * b i

/-- The weight left by the paired source and return terms. -/
def weight (s : Finset ι) (q : ι → ℝ) : ℝ := ∑ i ∈ s, q i ^ 2

/-- Magnetic energy in coordinates normalized by the mass metric. -/
def energy (s : Finset ι) (b : ι → ℝ) : ℝ := (∑ i ∈ s, b i ^ 2) / 2

/-- Ohmic power in the selected modes. -/
def ohmic (s : Finset ι) (d b : ι → ℝ) : ℝ := ∑ i ∈ s, d i * b i ^ 2

def velocityRate [Fintype ι] (a : ℝ) (q : ι → ℝ) (u : ℝ) (b : ι → ℝ) : ℝ :=
  -a * u - moment univ q b

def magneticRate (q d : ι → ℝ) (u : ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  q i * u - d i * b i

/-- A classical trajectory with arbitrary initial fine magnetic amplitudes. -/
def IsSolution [Fintype ι] (a : ℝ) (q d : ι → ℝ) (u : ℝ → ℝ) (b : ℝ → ι → ℝ) : Prop :=
  (∀ t, HasDerivAt u (velocityRate a q (u t) (b t)) t) ∧
  ∀ t i, HasDerivAt (fun x ↦ b x i) (magneticRate q d (u t) (b t) i) t

theorem weight_nonneg (s : Finset ι) (q : ι → ℝ) : 0 ≤ weight s q :=
  sum_nonneg fun i _ ↦ sq_nonneg (q i)

theorem weight_pos_iff (s : Finset ι) (q : ι → ℝ) :
    0 < weight s q ↔ ∃ i ∈ s, q i ≠ 0 := by
  unfold weight
  rw [sum_pos_iff_of_nonneg (fun i _ ↦ sq_nonneg (q i))]
  simp [sq_pos_iff]

/-- At a common active damping rate, the signed moment is a closed memory
coordinate driven by the velocity with a nonnegative weight. -/
theorem moment_rate (s : Finset ι) (q d b : ι → ℝ) (u δ : ℝ)
    (hd : ∀ i ∈ s, q i ≠ 0 → d i = δ) :
    moment s q (magneticRate q d u b) = weight s q * u - δ * moment s q b := by
  unfold moment weight
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases hz : q i = 0
  · simp [magneticRate, hz]
  · rw [magneticRate, hd i hi hz]
    ring

/-- A partition may refine equal rates and may contain empty classes. -/
def rateClass [Fintype ι] [DecidableEq κ] (label : ι → κ) (k : κ) : Finset ι :=
  univ.filter fun i ↦ label i = k

/-- Combining the group readings gives the full velocity equation. -/
theorem grouped_velocity [Fintype ι] [Fintype κ] [DecidableEq κ] (a u : ℝ) (q b : ι → ℝ)
    (label : ι → κ) :
    velocityRate a q u b = -a * u - ∑ k, moment (rateClass label k) q b := by
  unfold velocityRate moment rateClass
  rw [sum_fiberwise univ label]

/-- On every solution each group obeys its own scalar driven relaxation. -/
theorem grouped_derivative [Fintype ι] [DecidableEq κ] {a : ℝ} {q : ι → ℝ} (label : ι → κ)
    (δ : κ → ℝ) {u : ℝ → ℝ} {b : ℝ → ι → ℝ}
    (sol : IsSolution a q (δ ∘ label) u b) (k : κ) (t : ℝ) :
    HasDerivAt (fun x ↦ moment (rateClass label k) q (b x))
      (weight (rateClass label k) q * u t - δ k * moment (rateClass label k) q (b t)) t := by
  rw [← moment_rate (rateClass label k) q (δ ∘ label) (b t) (u t) (δ k)
    (fun i hi _ ↦ congrArg δ (mem_filter.mp hi).2)]
  exact HasDerivAt.fun_sum fun i _ ↦ (sol.2 t i).const_mul (q i)

/-- One signed moment admits an exact instantaneous update for all states,
even with an arbitrary nonlinear decoder, precisely when all active modes
have the same damping rate. Inactive modes place no restriction on damping. -/
theorem single_moment_closure_iff [Fintype ι] (q d : ι → ℝ) :
    (∃ F : ℝ → ℝ → ℝ, ∀ u b, moment univ q (magneticRate q d u b) = F u (moment univ q b)) ↔
    ∃ δ : ℝ, ∀ i, q i ≠ 0 → d i = δ := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨-F 0 1, fun i hi ↦ ?_⟩
    let b : ι → ℝ := fun j ↦ if j = i then (q i)⁻¹ else 0
    have m : moment univ q b = 1 := by simp [moment, b, mul_ite, hi]
    have dm : moment univ q (magneticRate q d 0 b) = -d i := by
      simp [moment, magneticRate, b, mul_ite, ← mul_assoc, mul_comm (q i) (d i), hi]
    have h := hF 0 b
    rw [m, dm] at h
    linarith
  · rintro ⟨δ, hd⟩
    exact ⟨fun u m ↦ weight univ q * u - δ * m,
      fun u b ↦ moment_rate univ q d b u δ (fun i _ ↦ hd i)⟩

/-- The group energy evolves from the signed moment and itself. This provides
an additional scalar per rate for applications that need the full heat. -/
theorem group_energy_rate (s : Finset ι) (q d b : ι → ℝ) (u δ : ℝ)
    (hd : ∀ i ∈ s, d i = δ) :
    (∑ i ∈ s, b i * magneticRate q d u b i) = u * moment s q b - 2 * δ * energy s b := by
  unfold moment energy
  have h : (∑ i ∈ s, b i * magneticRate q d u b i) =
      u * (∑ i ∈ s, q i * b i) - δ * ∑ i ∈ s, b i ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi ↦ by rw [magneticRate, hd i hi]; ring
  rw [h]
  ring

theorem group_ohmic (s : Finset ι) (d b : ι → ℝ) (δ : ℝ) (hd : ∀ i ∈ s, d i = δ) :
    ohmic s d b = 2 * δ * energy s b := by
  unfold ohmic energy
  rw [show (∑ i ∈ s, d i * b i ^ 2) = δ * ∑ i ∈ s, b i ^ 2 by
    rw [mul_sum]; exact sum_congr rfl fun i hi ↦ by rw [hd i hi]]
  ring

/-- With the principal magnetic amplitude fixed at zero, opposite hidden
amplitudes preserve the energy and heat. Their nonzero velocity rates have
opposite signs. -/
theorem hidden_sign_control (a p c d₀ d₁ : ℝ) (hc : c ≠ 0) :
    let q : Fin 2 → ℝ := ![p, c]
    let d : Fin 2 → ℝ := ![d₀, d₁]
    let x : Fin 2 → ℝ := ![0, 1]
    let y : Fin 2 → ℝ := ![0, -1]
    x 0 = y 0 ∧ energy univ x = energy univ y ∧ ohmic univ d x = ohmic univ d y ∧
      velocityRate a q 0 x = -c ∧ velocityRate a q 0 y = c ∧
      velocityRate a q 0 x ≠ velocityRate a q 0 y := by
  simp [energy, ohmic, velocityRate, moment, Fin.sum_univ_two]
  exact fun h ↦ hc (by linarith)

/-- The principal mode, signed sum, velocity rate, energy and Ohmic power
agree for both states. Unequal hidden damping splits their moment derivatives. -/
theorem unequal_rate_control (a d₀ d₁ d₂ : ℝ) (hd : d₁ ≠ d₂) :
    let q : Fin 3 → ℝ := fun _ ↦ 1
    let d : Fin 3 → ℝ := ![d₀, d₁, d₂]
    let x : Fin 3 → ℝ := ![0, 1, -1]
    let y : Fin 3 → ℝ := ![0, -1, 1]
    x 0 = y 0 ∧ moment univ q x = 0 ∧ moment univ q y = 0 ∧
      velocityRate a q 0 x = velocityRate a q 0 y ∧
      energy univ x = energy univ y ∧ ohmic univ d x = ohmic univ d y ∧
      moment univ q (magneticRate q d 0 x) = d₂ - d₁ ∧
      moment univ q (magneticRate q d 0 y) = d₁ - d₂ ∧
      moment univ q (magneticRate q d 0 x) ≠ moment univ q (magneticRate q d 0 y) := by
  simp [energy, ohmic, velocityRate, moment, magneticRate, Fin.sum_univ_three]
  grind

/-- A finite sum of relaxations, used for both the initial magnetic load
and the convolution kernel. -/
def relaxationSum [Fintype κ] (δ m : κ → ℝ) (t : ℝ) : ℝ :=
  ∑ k, m k * Real.exp (-δ k * t)

/-- Zero and repeated classes are allowed. An active class has a positive
kernel coefficient for every lag. -/
theorem kernel_nonneg [Fintype ι] [Fintype κ] [DecidableEq κ] (label : ι → κ)
    (δ : κ → ℝ) (q : ι → ℝ) (t : ℝ) :
    0 ≤ relaxationSum δ (fun k ↦ weight (rateClass label k) q) t :=
  sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg _ _) (Real.exp_pos _).le

private theorem relaxation_formula (δ Q : ℝ) {u m : ℝ → ℝ} (hu : Continuous u)
    (hm : ∀ s, HasDerivAt m (Q * u s - δ * m s) s) (t : ℝ) :
    m t = m 0 * Real.exp (-δ * t) +
      ∫ s in 0..t, Q * Real.exp (-δ * (t - s)) * u s := by
  have hder (s : ℝ) : HasDerivAt (fun x ↦ Real.exp (-δ * (t - x)) * m x)
      (Q * Real.exp (-δ * (t - s)) * u s) s := by
    have harg : HasDerivAt (fun x : ℝ ↦ -δ * (t - x)) δ s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-δ)
    convert! harg.exp.mul (hm s) using 1
    ring
  have hcont : Continuous fun s ↦ Q * Real.exp (-δ * (t - s)) * u s := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s)
    (hcont.intervalIntegrable 0 t)
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero] at h
  rw [mul_comm (m 0)]
  linarith

/-- Exact scalar memory for the full velocity trajectory. Arbitrary initial
magnetic data contribute their signed free load. The history kernel coefficients
are the sums of squared paired couplings within each damping class. -/
theorem velocity_memory [Fintype ι] [Fintype κ] [DecidableEq κ]
    (label : ι → κ) (δ : κ → ℝ) {a : ℝ} {q : ι → ℝ}
    {u : ℝ → ℝ} {b : ℝ → ι → ℝ} (sol : IsSolution a q (δ ∘ label) u b) (t : ℝ) :
    HasDerivAt u (-a * u t - relaxationSum δ (fun k ↦ moment (rateClass label k) q (b 0)) t -
      ∫ s in 0..t, relaxationSum δ (fun k ↦ weight (rateClass label k) q) (t - s) * u s) t := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (sol.1 s).continuousAt
  let Q := fun k ↦ weight (rateClass label k) q
  let m := fun k s ↦ moment (rateClass label k) q (b s)
  have hm (k : κ) := relaxation_formula (δ k) (Q k) hu
    (fun s ↦ grouped_derivative label δ sol k s) t
  have hintegral :
      (∫ s in 0..t, relaxationSum δ Q (t - s) * u s) =
      ∑ k, ∫ s in 0..t, Q k * Real.exp (-δ k * (t - s)) * u s := by
    simp only [relaxationSum, sum_mul]
    apply intervalIntegral.integral_finsetSum
    intro k _
    exact (show Continuous fun s ↦ Q k * Real.exp (-δ k * (t - s)) * u s by
      fun_prop).intervalIntegrable 0 t
  have he : ∑ k, m k t = relaxationSum δ (fun k ↦ m k 0) t +
      ∫ s in 0..t, relaxationSum δ Q (t - s) * u s := by
    rw [hintegral, relaxationSum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ hm k
  have du := sol.1 t
  rw [grouped_velocity a (u t) q (b t) label] at du
  change HasDerivAt u (-a * u t - ∑ k, m k t) t at du
  rw [he, ← sub_sub] at du
  exact du

/-- At distinct rates, the first `n` integer-time samples of the initial load
determine all `n` grouped signed moments. The sample matrix is Vandermonde
in `exp(-δₖ)`. -/
theorem initial_load_samples_injective {n : ℕ} (δ : Fin n → ℝ) (hd : Function.Injective δ) :
    Function.Injective (fun m : Fin n → ℝ ↦ fun j : Fin n ↦ relaxationSum δ m j.val) := by
  intro x y h
  have hr : Function.Injective (fun k ↦ Real.exp (-δ k)) :=
    fun i j hij ↦ hd (neg_inj.mp (Real.exp_injective hij))
  have hp (k : Fin n) (j : ℕ) : Real.exp (-δ k * j) = Real.exp (-δ k) ^ j := by
    rw [mul_comm, Real.exp_nat_mul]
  have hz : (fun k ↦ x k - y k) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hr
    intro j
    have e := congrFun h j
    simp only [relaxationSum, hp] at e
    simpa only [sub_mul, sum_sub_distrib, sub_eq_zero] using e
  funext k
  exact sub_eq_zero.mp (congrFun hz k)

/-- If two classical solutions have the same velocity history, each initial
group moment agrees, provided distinct labels denote distinct rates. -/
theorem velocity_determines_initial_moments [Fintype ι] {n : ℕ} (label : ι → Fin n)
    (δ : Fin n → ℝ) (hd : Function.Injective δ) {a : ℝ} {q : ι → ℝ}
    {u : ℝ → ℝ} {b c : ℝ → ι → ℝ}
    (hb : IsSolution a q (δ ∘ label) u b) (hc : IsSolution a q (δ ∘ label) u c) :
    (fun k ↦ moment (rateClass label k) q (b 0)) =
      (fun k ↦ moment (rateClass label k) q (c 0)) := by
  apply initial_load_samples_injective δ hd
  funext j
  have h := (velocity_memory label δ hb j.val).unique (velocity_memory label δ hc j.val)
  linarith

/-- A vector in the signed kernel within a common rate is a pure magnetic
diffusion trajectory at identically zero velocity. Its heat is explicit. -/
theorem invisible_diffusion [Fintype ι] (a δ : ℝ) (q z : ι → ℝ)
    (hz : moment univ q z = 0) :
    let b := fun t i ↦ z i * Real.exp (-δ * t)
    IsSolution a q (fun _ ↦ δ) (fun _ ↦ 0) b ∧
      ∀ t, moment univ q (b t) = 0 ∧
        ohmic univ (fun _ ↦ δ) (b t) = δ * (∑ i, z i ^ 2) * Real.exp (-δ * t) ^ 2 := by
  let b := fun t i ↦ z i * Real.exp (-δ * t)
  have hm (t : ℝ) : moment univ q (b t) = 0 := by
    rw [show moment univ q (b t) = moment univ q z * Real.exp (-δ * t) by
      simp only [moment, sum_mul, b, mul_assoc], hz, zero_mul]
  constructor
  · constructor
    · intro t
      change HasDerivAt (fun _ : ℝ ↦ 0) (-a * 0 - moment univ q (b t)) t
      rw [hm t, mul_zero, sub_zero]
      exact hasDerivAt_const t 0
    · intro t i
      change HasDerivAt (fun x ↦ z i * Real.exp (-δ * x))
        (magneticRate q (fun _ ↦ δ) 0 (b t) i) t
      convert! (((hasDerivAt_id t).const_mul (-δ)).exp.const_mul (z i)) using 1
      simp [magneticRate, b]
      ring
  · intro t
    refine ⟨hm t, ?_⟩
    simp only [ohmic, mul_pow, mul_sum, sum_mul, mul_assoc]

/-- Two opposite active magnetic amplitudes give the same zero return load
as the zero solution and strictly positive instantaneous Ohmic power. -/
theorem invisible_positive_ohmic_power (a δ : ℝ) (hδ : 0 < δ) :
    let q : Fin 2 → ℝ := fun _ ↦ 1
    let d : Fin 2 → ℝ := fun _ ↦ δ
    ∃ b c : ℝ → Fin 2 → ℝ,
      IsSolution a q d (fun _ ↦ 0) b ∧ IsSolution a q d (fun _ ↦ 0) c ∧
      ∀ t, moment univ q (b t) = moment univ q (c t) ∧
        0 < ohmic univ d (b t) ∧ ohmic univ d (c t) = 0 := by
  let q : Fin 2 → ℝ := fun _ ↦ 1
  let z : Fin 2 → ℝ := ![1, -1]
  have h := invisible_diffusion a δ q z (by norm_num [moment, Fin.sum_univ_two, q, z])
  have h0 := invisible_diffusion a δ q 0 (by simp [moment])
  refine ⟨_, _, h.1, h0.1, fun t ↦ ⟨(h.2 t).1.trans (h0.2 t).1.symm, ?_, ?_⟩⟩
  · rw [(h.2 t).2]
    simp [z, Fin.sum_univ_two]
    positivity
  · rw [(h0.2 t).2]
    simp

end

/-- info: 'Mhd.FoldedMagneticMemory.single_moment_closure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_moment_closure_iff

/-- info: 'Mhd.FoldedMagneticMemory.velocity_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms velocity_memory

end Mhd.FoldedMagneticMemory
