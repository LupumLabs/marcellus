import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Prescribed transient peaks

Finite orthogonal sums of damped Jordan shears realize any finite list of positive
winning times. Repeating a time changes the maximizing space. These examples
test implications between certificate hypotheses, independently of the lattice.
-/

namespace Navier.Analysis.PeakCounterexamples

open Real Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Log gain in the time coordinate of a single block. -/
def profile (u : ℝ) := arsinh (5 / 3 * u) - u

private theorem profile_deriv (u : ℝ) :
    HasDerivAt profile ((√(1 + (5 / 3 * u) ^ 2))⁻¹ * (5 / 3) - 1) u := by
  simpa [profile] using! (((hasDerivAt_id' u).const_mul (5 / 3)).arsinh.sub (hasDerivAt_id' u))

private theorem profile_anti : StrictAntiOn (deriv profile) (Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  rw [(profile_deriv x).deriv, (profile_deriv y).deriv]
  gcongr

private theorem profile_cont : Continuous profile :=
  continuous_iff_continuousAt.mpr fun x => (profile_deriv x).continuousAt

theorem profile_strictConcave : StrictConcaveOn ℝ (Ici 0) profile :=
  StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _) profile_cont.continuousOn
    (profile_anti.mono interior_subset)

private theorem profile_peak {u : ℝ} (hu : 0 ≤ u) (hne : u ≠ 4 / 5) :
    profile u < profile (4 / 5) := by
  have dz : deriv profile (4 / 5) = 0 := by
    rw [(profile_deriv _).deriv, show (1 : ℝ) + (5 / 3 * (4 / 5)) ^ 2 = (5 / 3) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rcases lt_or_gt_of_ne hne with lt | gt
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (4 / 5)) profile_cont.continuousOn ?_
      ⟨hu, lt.le⟩ ⟨by norm_num, le_rfl⟩ lt
    rw [interior_Icc]
    exact fun x hx => dz ▸ profile_anti hx.1.le (by norm_num) hx.2
  · refine strictAntiOn_of_deriv_neg (convex_Ici (4 / 5)) profile_cont.continuousOn ?_
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr gt.le) gt
    rw [interior_Ici]
    intro x hx
    rw [← dz]
    exact profile_anti (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (le_trans (by norm_num) hx.le)) hx

def gain (u : ℝ) := Real.exp (profile u)

theorem transient : 1 < gain (4 / 5) := by
  have h := profile_peak (u := 0) le_rfl (by norm_num)
  simpa [gain, profile] using Real.exp_lt_exp.mpr h

variable {ι : Type*} [Fintype ι]

abbrev Space (ι : Type*) := EuclideanSpace ℝ (ι × Bool)

/-- Rescale each block so its prescribed peak occurs at time τ. -/
def clock (τ t : ℝ) := (4 / 5) * t / τ

def flow (τ : ι → ℝ) (t : ℝ) : Space ι →L[ℝ] Space ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun p =>
      let u := clock (τ p.1) t
      Real.exp (-u) * (if p.2 then x p else x p + 10 / 3 * u * x (p.1, true))
    map_add' := by
      intro x y
      ext ⟨i, b⟩
      cases b <;> simp <;> ring
    map_smul' := by
      intro c x
      ext ⟨i, b⟩
      cases b <;> simp <;> ring }

private theorem fst (τ : ι → ℝ) (t : ℝ) (x : Space ι) (i : ι) :
    flow τ t x (i, false) = Real.exp (-clock (τ i) t) *
      (x (i, false) + 10 / 3 * clock (τ i) t * x (i, true)) := rfl

private theorem snd (τ : ι → ℝ) (t : ℝ) (x : Space ι) (i : ι) :
    flow τ t x (i, true) = Real.exp (-clock (τ i) t) * x (i, true) := rfl

theorem flow_zero (τ : ι → ℝ) : flow τ 0 = 1 := by
  ext x ⟨i, b⟩
  cases b <;> simp [fst, snd, clock]

theorem flow_add (τ : ι → ℝ) (s t : ℝ) :
    flow τ (s + t) = flow τ s * flow τ t := by
  have add (a : ℝ) : clock a (s + t) = clock a s + clock a t := by unfold clock; ring
  ext x ⟨i, b⟩
  cases b <;> simp only [mul_apply_eq_comp, fst, snd, add, neg_add, Real.exp_add] <;> ring

theorem flow_continuous (τ : ι → ℝ) (x : Space ι) : Continuous (fun t => flow τ t x) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  rintro ⟨i, b⟩
  cases b <;> simp [clock] <;> fun_prop

private def stretch (u : ℝ) := Real.exp (arsinh (5 / 3 * u))

private theorem stretch_pos (u : ℝ) : 0 < stretch u := Real.exp_pos _

private theorem stretch_eq (u : ℝ) : stretch u ^ 2 = 1 + 10 / 3 * u * stretch u := by
  rw [stretch, exp_arsinh]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + (5 / 3 * u) ^ 2)]

private theorem gain_eq (u : ℝ) : gain u = Real.exp (-u) * stretch u := by
  rw [gain, profile, sub_eq_neg_add, exp_add, stretch]

private def energy (x : Space ι) (i : ι) := x (i, true) ^ 2 + x (i, false) ^ 2

private theorem energy_sum (x : Space ι) : ‖x‖ ^ 2 = ∑ i, energy x i := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool, energy]

private theorem slack (u x y : ℝ) :
    gain u ^ 2 * (y ^ 2 + x ^ 2) -
      ((Real.exp (-u) * y) ^ 2 + (Real.exp (-u) * (x + 10 / 3 * u * y)) ^ 2) =
    (Real.exp (-u) ^ 2 * (10 / 3 * u) / stretch u) * (stretch u * x - y) ^ 2 := by
  rw [gain_eq, div_mul_eq_mul_div _ _ ((stretch u * x - y) ^ 2), eq_div_iff (stretch_pos u).ne']
  linear_combination Real.exp (-u) ^ 2 * (stretch u * (x ^ 2 + y ^ 2) + 10 / 3 * u *
    y ^ 2) * stretch_eq u

variable {τ : ι → ℝ} {t : ℝ}

private theorem block_bound (hτ : ∀ i, 0 < τ i) (ht : 0 ≤ t) (x : Space ι) (i : ι) :
    energy (flow τ t x) i ≤ gain (clock (τ i) t) ^ 2 * energy x i := by
  have hu : 0 ≤ clock (τ i) t := by unfold clock; exact div_nonneg (by positivity) (hτ i).le
  apply sub_nonneg.mp
  rw [energy, energy, fst, snd, slack]
  have := stretch_pos (clock (τ i) t)
  positivity

/-- Each block supplies an exact Gram eigenvector, even when a rival wins. -/
def direction (τ : ι → ℝ) (t : ℝ) (i : ι) : Space ι := by
  classical
  exact WithLp.toLp 2 fun p =>
    if p.1 = i then (if p.2 then stretch (clock (τ i) t) else 1) else 0

omit [Fintype ι] in
private theorem direction_ne (τ : ι → ℝ) (t : ℝ) (i : ι) : direction τ t i ≠ 0 := by
  intro eq
  have := congrArg (fun x : Space ι => x (i, false)) eq
  simp [direction] at this

theorem direction_independent (τ : ι → ℝ) (t : ℝ) :
    LinearIndependent ℝ (direction τ t) := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero (direction_ne τ t)
  intro i j h
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  rintro ⟨k, b⟩ _
  by_cases e : k = i
  · simp [direction, e, h]
  · simp [direction, e]

private theorem gram_scalar (u x y : ℝ) :
    (Real.exp (-u) * y) * (Real.exp (-u) * stretch u) +
      (Real.exp (-u) * (x + 10 / 3 * u * y)) *
        (Real.exp (-u) * (1 + 10 / 3 * u * stretch u)) =
    gain u ^ 2 * (y * stretch u + x * 1) := by
  rw [gain_eq, ← stretch_eq]
  linear_combination Real.exp (-u) ^ 2 * (-y * stretch u) * stretch_eq u

theorem gram_direction (τ : ι → ℝ) (t : ℝ) (i : ι) :
    (flow τ t).adjoint (flow τ t (direction τ t i)) =
      gain (clock (τ i) t) ^ 2 • direction τ t i := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left, PiLp.inner_apply,
    PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    simpa [Fintype.sum_bool, fst, snd, direction, real_inner_eq_re_inner] using
      gram_scalar (clock (τ i) t) (v (i, false)) (v (i, true))
  · simp [fst, snd, direction, h]

theorem direction_gain (τ : ι → ℝ) (t : ℝ) (i : ι) :
    ‖flow τ t (direction τ t i)‖ = gain (clock (τ i) t) * ‖direction τ t i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (exp_pos _).le (norm_nonneg _))).mp
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left,
    ContinuousLinearMap.comp_apply, gram_direction, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mul_pow, RCLike.re_to_real]
  rfl

theorem gain_le_norm (τ : ι → ℝ) (t : ℝ) (i : ι) : gain (clock (τ i) t) ≤ ‖flow τ t‖ := by
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (direction_ne τ t i))
  rw [← direction_gain]
  exact (flow τ t).le_opNorm _

private theorem block_le (hτ : ∀ i, 0 < τ i) (ht : 0 ≤ t) (x : Space ι) (i : ι)
    {M : ℝ} (hi : gain (clock (τ i) t) ≤ M) :
    energy (flow τ t x) i ≤ M ^ 2 * energy x i := by
  refine (block_bound hτ ht x i).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact pow_le_pow_left₀ (exp_pos _).le hi _
  · unfold energy
    positivity

theorem norm_eq_block [Nonempty ι] (hτ : ∀ i, 0 < τ i) (ht : 0 ≤ t) :
    ∃ i, ‖flow τ t‖ = gain (clock (τ i) t) := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => gain (clock (τ j) t))
    Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ (gain_le_norm τ t i)⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ gain (clock (τ i) t) from (exp_pos _).le)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow, energy_sum, energy_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => block_le hτ ht x j (hi j hj)

private theorem clock_peak {a : ℝ} (ha : 0 < a) : clock a a = 4 / 5 :=
  mul_div_cancel_right₀ _ ha.ne'

private theorem gain_short {a : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (h : t ≠ a) :
    gain (clock a t) < gain (4 / 5) := by
  apply Real.exp_lt_exp.mpr
  refine profile_peak (div_nonneg (by positivity) ha.le) ?_
  exact fun eq => h (mul_left_cancel₀ (by norm_num : (4 : ℝ) / 5 ≠ 0) ((div_eq_iff ha.ne').mp eq))

private theorem gain_bound {a : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    gain (clock a t) ≤ gain (4 / 5) := by
  by_cases h : t = a
  · rw [h, clock_peak ha]
  · exact (gain_short ha ht h).le

theorem norm_bound [Nonempty ι] (hτ : ∀ i, 0 < τ i) (ht : 0 ≤ t) :
    ‖flow τ t‖ ≤ gain (4 / 5) := by
  obtain ⟨i, eq⟩ := norm_eq_block hτ ht
  rw [eq]
  exact gain_bound (hτ i) ht

theorem norm_peak_iff [Nonempty ι] (hτ : ∀ i, 0 < τ i) (ht : 0 ≤ t) :
    ‖flow τ t‖ = gain (4 / 5) ↔ t ∈ range τ := by
  constructor
  · obtain ⟨i, eq⟩ := norm_eq_block hτ ht
    exact fun h => ⟨i, by_contra fun ne => (gain_short (hτ i) ht (Ne.symm ne)).ne (eq.symm.trans h)⟩
  · rintro ⟨i, rfl⟩
    refine le_antisymm (norm_bound hτ ht) ?_
    simpa only [clock_peak (hτ i)] using gain_le_norm τ (τ i) i

/-- Every finite nonempty set of positive times is an exact global winning set. -/
theorem prescribed_peak_times [Nonempty ι] (hτ : ∀ i, 0 < τ i) :
    {s : ℝ | 0 ≤ s ∧ IsMaxOn (fun t => ‖flow τ t‖) (Ici 0) s} = range τ := by
  ext s
  constructor
  · rintro ⟨hs, win⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    have eq := (norm_peak_iff hτ (hτ i).le).mpr ⟨i, rfl⟩
    exact (norm_peak_iff hτ hs).mp (le_antisymm (norm_bound hτ hs)
      (eq.symm.trans_le (win (mem_Ici.mpr (hτ i).le))))
  · rintro ⟨i, rfl⟩
    exact ⟨(hτ i).le, fun _ hs => (norm_bound hτ hs).trans_eq
      ((norm_peak_iff hτ (hτ i).le).mpr ⟨i, rfl⟩).symm⟩

/-- Even an exact singular pair within an invariant sector can miss the global peak. -/
theorem wrong_sector (hτ : ∀ i, 0 < τ i) {i j : ι} (h : τ i ≠ τ j) :
    ∃ (v : Space ι) (μ : ℝ), v ≠ 0 ∧
      (flow τ (τ i)).adjoint (flow τ (τ i) v) = μ • v ∧ μ < ‖flow τ (τ i)‖ ^ 2 := by
  letI : Nonempty ι := ⟨i⟩
  refine ⟨direction τ (τ i) j, _, direction_ne _ _ _, gram_direction _ _ _, ?_⟩
  rw [(norm_peak_iff hτ (hτ i).le).mpr ⟨i, rfl⟩]
  exact pow_lt_pow_left₀ (gain_short (hτ j) (hτ i).le h) (exp_pos _).le (by decide)

/-- Copying the same block gives one winning time with as many independent
top Gram eigenvectors as there are copies. -/
theorem repeated_peak [Nonempty ι] {a : ℝ} (ha : 0 < a) :
    let F := flow (fun _ : ι => a)
    {s : ℝ | 0 ≤ s ∧ IsMaxOn (fun t => ‖F t‖) (Ici 0) s} = {a} ∧
      ∃ v : ι → Space ι, LinearIndependent ℝ v ∧
        ∀ i, (F a).adjoint (F a (v i)) = ‖F a‖ ^ 2 • v i := by
  dsimp only
  refine ⟨by rw [prescribed_peak_times (fun _ => ha), range_const],
    direction (fun _ : ι => a) a, direction_independent _ a, fun i => ?_⟩
  rw [gram_direction, clock_peak ha, (norm_peak_iff (τ := fun _ : ι => a) (fun _ => ha)
    ha.le).mpr ⟨i, rfl⟩]

/-- With distinct times each winning singular line is simple, despite the global tie. -/
theorem simple_winner (hτ : ∀ i, 0 < τ i) (inj : Function.Injective τ) (i : ι) (x : Space ι) :
    ‖flow τ (τ i) x‖ = ‖flow τ (τ i)‖ * ‖x‖ ↔ ∃ c : ℝ, x = c • direction τ (τ i) i := by
  letI : Nonempty ι := ⟨i⟩
  rw [(norm_peak_iff hτ (hτ i).le).mpr ⟨i, rfl⟩]
  constructor
  · intro win
    have sum := congrArg (fun z : ℝ => z ^ 2) win
    rw [mul_pow, energy_sum, energy_sum, Finset.mul_sum] at sum
    have eq (j : ι) : energy (flow τ (τ i) x) j = gain (4 / 5) ^ 2 * energy x j :=
      (Finset.sum_eq_sum_iff_of_le (fun k _ => block_le hτ (hτ i).le x k
        (gain_bound (hτ k) (hτ i).le))).mp sum j (Finset.mem_univ _)
    have line : stretch (4 / 5) * x (i, false) = x (i, true) := by
      have zero := sub_eq_zero.mpr (eq i).symm
      rw [energy, energy, fst, snd, clock_peak (hτ i), slack] at zero
      have := stretch_pos (4 / 5)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero
        (by positivity) zero))
    refine ⟨x (i, false), ?_⟩
    ext ⟨j, b⟩
    by_cases hij : j = i
    · subst j
      cases b <;> simp [direction, clock_peak (hτ i), ← line, mul_comm]
    have gap := gain_short (hτ j) (hτ i).le (fun h => hij (inj h.symm))
    have null : energy x j ≤ 0 := by
      by_contra! pos
      have lt := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ gap (exp_pos _).le
        (by decide : 2 ≠ 0)) pos
      exact lt.not_ge ((eq j).symm.trans_le (block_bound hτ (hτ i).le x j))
    unfold energy at null
    have ht : x (j, true) = 0 := by nlinarith [sq_nonneg (x (j, false))]
    have hf : x (j, false) = 0 := by nlinarith [sq_nonneg (x (j, true))]
    cases b <;> simp [direction, hij, ht, hf]
  · rintro ⟨c, rfl⟩
    rw [map_smul, norm_smul, norm_smul, direction_gain, clock_peak (hτ i)]
    ring

private theorem near_peak (hτ : ∀ i, 0 < τ i) (i : ι) :
    (fun t => Real.log ‖flow τ t‖) =ᶠ[𝓝 (τ i)] profile ∘ clock (τ i) := by
  letI : Nonempty ι := ⟨i⟩
  have cont (j : ι) : ContinuousAt (fun t => gain (clock (τ j) t)) (τ i) :=
    (profile_cont.comp (show Continuous (clock (τ j)) by unfold clock; fun_prop)).rexp.continuousAt
  have dom : ∀ᶠ t in 𝓝 (τ i), ∀ j, gain (clock (τ j) t) ≤ gain (clock (τ i) t) := by
    refine eventually_all.mpr fun j => ?_
    by_cases eq : τ i = τ j
    · simp only [eq, le_refl, eventually_true]
    have lt := gain_short (hτ j) (hτ i).le eq
    exact ((cont j).eventually_lt (cont i) (by rw [clock_peak (hτ i)]; exact lt)).mono
      fun _ h => h.le
  filter_upwards [dom, lt_mem_nhds (hτ i)] with t h ht
  obtain ⟨j, hj⟩ := norm_eq_block hτ ht.le
  rw [le_antisymm (hj.trans_le (h j)) (gain_le_norm τ t i), gain, Real.log_exp]
  rfl

private theorem profile_curvature : HasDerivAt (deriv profile) (-(4 / 5)) (4 / 5) := by
  rw [show deriv profile = _ from funext fun u => (profile_deriv u).deriv]
  have h := ((((hasDerivAt_id' ((4 : ℝ) / 5)).const_mul (5 / 3)).pow 2).const_add 1)
  have he := (((h.sqrt (by norm_num)).inv (by norm_num)).mul_const (5 / 3)).sub_const 1
  convert! he using 1
  simp only [Pi.pow_apply]
  rw [show (1 : ℝ) + (5 / 3 * (4 / 5)) ^ 2 = (5 / 3) ^ 2 by ring,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
  norm_num

/-- The full log norm has strictly negative curvature at every prescribed time,
even if that time is repeated or other peaks are arbitrarily close. -/
theorem winner_curvature (hτ : ∀ i, 0 < τ i) (i : ι) :
    deriv (deriv (fun t => Real.log ‖flow τ t‖)) (τ i) = -(4 / 5) * (4 / 5 / τ i) ^ 2 := by
  have dc (t : ℝ) : HasDerivAt (clock (τ i)) (4 / 5 / τ i) t := by
    simpa only [mul_one, clock] using! ((hasDerivAt_id' t).const_mul (4 / 5)).div_const (τ i)
  have dp : deriv (profile ∘ clock (τ i)) = fun t => deriv profile (clock (τ i) t) * (4 / 5 / τ i) :=
    funext fun t => by
      rw [((profile_deriv _).comp t (dc t)).deriv, (profile_deriv _).deriv]
  have dd : HasDerivAt (deriv profile) (-(4 / 5)) (clock (τ i) (τ i)) := by
    rw [clock_peak (hτ i)]
    exact profile_curvature
  rw [(near_peak hτ i).deriv.deriv_eq, dp]
  exact ((dd.comp _ (dc (τ i))).mul_const (4 / 5 / τ i)).deriv.trans (by ring)

private theorem gain_decay {u : ℝ} (hu : 0 ≤ u) :
    gain u ≤ 20 / 3 * Real.exp (-(u / 2)) := by
  have hs : stretch u ≤ 1 + 10 / 3 * u := by
    by_contra! h
    nlinarith [stretch_eq u, mul_pos (stretch_pos u) (sub_pos.mpr h)]
  have maj : stretch u ≤ 20 / 3 * Real.exp (u / 2) := by
    linarith [Real.add_one_le_exp (u / 2)]
  rw [gain_eq]
  refine (mul_le_mul_of_nonneg_left maj (exp_pos (-u)).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, show -u + u / 2 = -(u / 2) by ring]

theorem exponential_stability [Nonempty ι] (hτ : ∀ i, 0 < τ i) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ‖flow τ t‖ ≤ 20 / 3 * Real.exp (-c * t) := by
  obtain ⟨j, _, top⟩ := Finset.univ.exists_max_image τ Finset.univ_nonempty
  have hj := hτ j
  refine ⟨2 / 5 / τ j, by positivity, fun t ht => ?_⟩
  obtain ⟨i, eq⟩ := norm_eq_block hτ ht
  have hi := hτ i
  rw [eq]
  refine (gain_decay (u := clock (τ i) t) (by unfold clock; positivity)).trans ?_
  have cmp : clock (τ j) t ≤ clock (τ i) t :=
    div_le_div_of_nonneg_left (by positivity) hi (top i (Finset.mem_univ i))
  rw [show -(2 / 5 / τ j) * t = -(clock (τ j) t / 2) by unfold clock; ring]
  gcongr

end
end Navier.Analysis.PeakCounterexamples

/-- info: 'Navier.Analysis.PeakCounterexamples.profile_strictConcave' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.profile_strictConcave

/-- info: 'Navier.Analysis.PeakCounterexamples.transient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.transient

/-- info: 'Navier.Analysis.PeakCounterexamples.flow_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.flow_zero

/-- info: 'Navier.Analysis.PeakCounterexamples.flow_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.flow_add

/-- info: 'Navier.Analysis.PeakCounterexamples.flow_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.flow_continuous

/-- info: 'Navier.Analysis.PeakCounterexamples.direction_independent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.direction_independent

/-- info: 'Navier.Analysis.PeakCounterexamples.gram_direction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.gram_direction

/-- info: 'Navier.Analysis.PeakCounterexamples.direction_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.direction_gain

/-- info: 'Navier.Analysis.PeakCounterexamples.gain_le_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.gain_le_norm

/-- info: 'Navier.Analysis.PeakCounterexamples.norm_eq_block' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.norm_eq_block

/-- info: 'Navier.Analysis.PeakCounterexamples.norm_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.norm_bound

/-- info: 'Navier.Analysis.PeakCounterexamples.norm_peak_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.norm_peak_iff

/-- info: 'Navier.Analysis.PeakCounterexamples.prescribed_peak_times' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.prescribed_peak_times

/-- info: 'Navier.Analysis.PeakCounterexamples.wrong_sector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.wrong_sector

/-- info: 'Navier.Analysis.PeakCounterexamples.repeated_peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.repeated_peak

/-- info: 'Navier.Analysis.PeakCounterexamples.simple_winner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.simple_winner

/-- info: 'Navier.Analysis.PeakCounterexamples.winner_curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.winner_curvature

/-- info: 'Navier.Analysis.PeakCounterexamples.exponential_stability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCounterexamples.exponential_stability
