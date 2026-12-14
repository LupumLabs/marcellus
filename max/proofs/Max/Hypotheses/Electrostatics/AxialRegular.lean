import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Simultaneous regularity in an axial gap

The moving strength is eliminated after forming the three spatial entries.
Clearing the poles extends each obstruction analytically across both ends
of the gap. The outer pole gives a nonzero endpoint value.
-/

namespace Max.Hypotheses.Electrostatics.AxialRegular

set_option autoImplicit false
noncomputable section

open Set

def F (a c : ℝ) (B : ℝ → ℝ) (u z : ℝ) : ℝ :=
  B z + c / (z - a) ^ 2 + c / (z + a) ^ 2 + (1 - u) / (1 + z) ^ 2 - 1 / (1 - z) ^ 2

def entry (a c : ℝ) (J : ℝ → ℝ) (e u z : ℝ) : ℝ :=
  J z + e * (c / (z - a) ^ 3 + c / (z + a) ^ 3 + 1 / (1 - z) ^ 3 + (1 - u) / (1 + z) ^ 3)

variable {ι : Type*} [Fintype ι]

def B (r q : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i, q i * z / √(z ^ 2 + r i ^ 2) ^ 3

def Jx (r q : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i, q i * (z ^ 2 - 2 * r i ^ 2) / √(z ^ 2 + r i ^ 2) ^ 5

def Jy (r q : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i, q i / √(z ^ 2 + r i ^ 2) ^ 3

def Jz (r q : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i, q i * (r i ^ 2 - 2 * z ^ 2) / √(z ^ 2 + r i ^ 2) ^ 5

def Regular (a c : ℝ) (r q : ι → ℝ) (u : ℝ) : Prop :=
  ∀ z ∈ Ioo a 1, F a c (B r q) u z = 0 →
    entry a c (Jx r q) 1 u z ≠ 0 ∧ entry a c (Jy r q) 1 u z ≠ 0 ∧
    entry a c (Jz r q) (-2) u z ≠ 0

variable {a z : ℝ} {r : ι → ℝ}

private theorem finite_zeros {f : ℝ → ℝ} (ha1 : a < 1)
    (hf : AnalyticOnNhd ℝ f (Icc a 1)) (hone : f 1 ≠ 0) :
    {z ∈ Ioo a 1 | f z = 0}.Finite := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc with h | h
  · exact (hone (h (right_mem_Icc.mpr ha1.le))).elim
  refine (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin h).subset ?_
  rintro z ⟨hz, hz'⟩
  exact ⟨Ioo_subset_Icc_self hz, fun hn => hn hz'⟩

private def poles (a : ℝ) (n : ℕ) (f : ℝ → ℝ) (l m t z : ℝ) : ℝ :=
  f z + l / (z - a) ^ n + m / (z + a) ^ n + t / (1 - z) ^ n

private theorem finite_poles (ha : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : n ≠ 0)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Icc a 1)) (l m : ℝ) {t : ℝ} (ht : t ≠ 0) :
    {z ∈ Ioo a 1 | poles a n f l m t z = 0}.Finite := by
  let g (z : ℝ) := ((f z * (z - a) ^ n + l) * (z + a) ^ n + m * (z - a) ^ n) *
    (1 - z) ^ n + t * (z - a) ^ n * (z + a) ^ n
  have hg : AnalyticOnNhd ℝ g (Icc a 1) := by
    intro z hz
    have := hf z hz
    unfold g
    fun_prop
  have h1 : g 1 ≠ 0 := by
    simp only [g, sub_self, zero_pow hn, mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero ht (pow_ne_zero _ (sub_pos.mpr ha1).ne'))
      (pow_ne_zero _ (by positivity))
  refine (finite_zeros ha1 hg h1).subset ?_
  rintro z ⟨hz, he⟩
  refine ⟨hz, ?_⟩
  have hp := ha.trans hz.1
  have hm := sub_pos.mpr hz.1
  have hu := sub_pos.mpr hz.2
  calc
    g z = poles a n f l m t z * (z - a) ^ n * (z + a) ^ n * (1 - z) ^ n := by
      unfold poles g
      field_simp
    _ = 0 := by rw [he]; ring

/-- The unique moving strength at a gap root. -/
def G (a c : ℝ) (b : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 + z) ^ 2 * F a c b 0 z

theorem G_eq (hz : 0 < z) (a c : ℝ) (b : ℝ → ℝ) (u : ℝ) :
    G a c b z = (1 + z) ^ 2 * F a c b u z + u := by
  have h : (1 + z) ^ 2 ≠ 0 := by positivity
  unfold G F
  simp only [mul_sub, mul_add, mul_div_cancel₀ _ h]
  ring

theorem root_iff (ha : 0 < a) (hz : z ∈ Ioo a 1) (c : ℝ) (b : ℝ → ℝ) (u : ℝ) :
    F a c b u z = 0 ↔ G a c b z = u := by
  have hp := ha.trans hz.1
  have h : (1 + z) ^ 2 ≠ 0 := by positivity
  rw [G_eq hp a c b u, add_eq_right, mul_eq_zero_iff_left h]

private theorem scaled (c x y : ℝ) (hx : x ≠ 0) :
    y * (c / x ^ 3) - c / x ^ 2 = c * (y - x) / x ^ 3 := by
  field_simp

private theorem scaled_entry (ha : 0 < a) (hz : z ∈ Ioo a 1) {c u : ℝ}
    {b : ℝ → ℝ} (hF : F a c b u z = 0) (j : ℝ → ℝ) (e : ℝ) :
    (1 + z) * entry a c j e u z =
      poles a 3 (fun x => (1 + x) * j x - e * b x)
        (e * (c * (1 + a))) (e * (c * (1 - a))) (e * 2) z := by
  have hp := ha.trans hz.1
  have h₁ := scaled c (z - a) (1 + z) (sub_pos.mpr hz.1).ne'
  have h₂ := scaled c (z + a) (1 + z) (by positivity)
  have h₃ := scaled (1 - u) (1 + z) (1 + z) (by positivity)
  have h₄ : (1 + z) * (1 / (1 - z) ^ 3) + 1 / (1 - z) ^ 2 = 2 / (1 - z) ^ 3 := by
    have := sub_pos.mpr hz.2
    field_simp
    ring
  rw [show 1 + z - (z - a) = 1 + a by ring] at h₁
  rw [show 1 + z - (z + a) = 1 - a by ring] at h₂
  rw [sub_self, mul_zero, zero_div] at h₃
  unfold F at hF
  unfold entry poles
  linear_combination e * hF + e * h₁ + e * h₂ + e * h₃ + e * h₄

/-- A single diagonal entry fails at gap roots for only finitely many strengths.
The backgrounds can be arbitrary analytic functions near the closed gap. -/
theorem finite_bad_entry (ha : 0 < a) (ha1 : a < 1) (c : ℝ) {b j : ℝ → ℝ}
    (hb : AnalyticOnNhd ℝ b (Icc a 1)) (hj : AnalyticOnNhd ℝ j (Icc a 1))
    {e : ℝ} (he : e ≠ 0) :
    {u | ∃ z ∈ Ioo a 1, F a c b u z = 0 ∧ entry a c j e u z = 0}.Finite := by
  have hf : AnalyticOnNhd ℝ (fun x => (1 + x) * j x - e * b x) (Icc a 1) := by
    intro z hz
    have := hb z hz
    have := hj z hz
    fun_prop
  have fin := finite_poles ha ha1 (n := 3) (by decide) hf
    (e * (c * (1 + a))) (e * (c * (1 - a))) (mul_ne_zero he two_ne_zero)
  refine (fin.image (G a c b)).subset ?_
  rintro u ⟨z, hz, hF, hjz⟩
  refine ⟨z, ⟨hz, ?_⟩, (root_iff ha hz c b u).mp hF⟩
  rw [← scaled_entry ha hz hF j e, hjz, mul_zero]

private theorem sqrt_analytic {s : ℝ} (hs : 0 < s) (z : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => √(x ^ 2 + s ^ 2)) z := by
  have h (x : ℝ) : 0 < x ^ 2 + s ^ 2 := by positivity
  simp_rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (h _)]
  fun_prop (disch := exact h _)

private theorem shell_analytic (hr : ∀ i, 0 < r i) (n : ℕ) (p : ι → ℝ → ℝ)
    (hp : ∀ i z, AnalyticAt ℝ (p i) z) :
    AnalyticOnNhd ℝ (fun x => ∑ i, p i x / √(x ^ 2 + r i ^ 2) ^ n) (Icc a 1) := by
  intro z _
  apply Finset.analyticAt_fun_sum
  intro i _
  have := hr i
  exact (hp i z).fun_div ((sqrt_analytic this z).pow n) (by positivity)

private theorem analytic_B (hr : ∀ i, 0 < r i) (q : ι → ℝ) :
    AnalyticOnNhd ℝ (B r q) (Icc a 1) :=
  shell_analytic hr 3 (fun i z => q i * z) (by intros; fun_prop)

theorem finite_roots (ha : 0 < a) (ha1 : a < 1) (hr : ∀ i, 0 < r i)
    (c : ℝ) (q : ι → ℝ) (u : ℝ) :
    {z ∈ Ioo a 1 | F a c (B r q) u z = 0}.Finite := by
  have hf : AnalyticOnNhd ℝ (fun x => B r q x + (1 - u) / (1 + x) ^ 2) (Icc a 1) := by
    intro z hz
    have := analytic_B hr q z hz
    have hp := ha.trans_le hz.1
    fun_prop (disch := positivity)
  refine (finite_poles ha ha1 (n := 2) (by decide) hf c c (t := -1) (by norm_num)).subset ?_
  rintro z ⟨hz, hF⟩
  refine ⟨hz, ?_⟩
  unfold F at hF
  unfold poles
  linear_combination hF

/-- One strength controls all three entries at every root in the open gap. -/
theorem finite_bad (ha : 0 < a) (ha1 : a < 1) (hr : ∀ i, 0 < r i)
    (c : ℝ) (q : ι → ℝ) : {u | ¬ Regular a c r q u}.Finite := by
  have hx : AnalyticOnNhd ℝ (Jx r q) (Icc a 1) :=
    shell_analytic hr 5 (fun i z => q i * (z ^ 2 - 2 * r i ^ 2)) (by intros; fun_prop)
  have hy : AnalyticOnNhd ℝ (Jy r q) (Icc a 1) :=
    shell_analytic hr 3 (fun i _ => q i) (by intros; fun_prop)
  have hz : AnalyticOnNhd ℝ (Jz r q) (Icc a 1) :=
    shell_analytic hr 5 (fun i z => q i * (r i ^ 2 - 2 * z ^ 2)) (by intros; fun_prop)
  have bad {j : ℝ → ℝ} (hj : AnalyticOnNhd ℝ j (Icc a 1)) {e : ℝ} (he : e ≠ 0) :=
    finite_bad_entry ha ha1 c (analytic_B hr q) hj he
  refine ((bad hx one_ne_zero).union
    ((bad hy one_ne_zero).union (bad hz (e := -2) (by norm_num)))).subset ?_
  intro u h
  by_contra hn
  exact h fun z hz hF =>
    ⟨fun he => hn (.inl ⟨z, hz, hF, he⟩), fun he => hn (.inr (.inl ⟨z, hz, hF, he⟩)),
      fun he => hn (.inr (.inr ⟨z, hz, hF, he⟩))⟩

theorem exists_regular_rat (ha : 0 < a) (ha1 : a < 1) (hr : ∀ i, 0 < r i)
    (c : ℝ) (q : ι → ℝ) {l h : ℝ} (hlh : l < h) :
    ∃ u : ℚ, (u : ℝ) ∈ Ioo l h ∧ Regular a c r q u := by
  have fin := finite_bad ha ha1 hr c q
  obtain ⟨x, hx, hx'⟩ := (Ioo_infinite hlh).exists_notMem_finite fin
  obtain ⟨u, hu, hu'⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioo.sdiff fin.isClosed) ⟨x, hx, hx'⟩
  exact ⟨u, hu, not_not.mp hu'⟩

private theorem hasDerivAt_B (hr : ∀ i, 0 < r i) (q : ι → ℝ) (z : ℝ) :
    HasDerivAt (B r q) (Jz r q z) z := by
  unfold B Jz
  apply HasDerivAt.fun_sum
  intro i _
  have hi := hr i
  have h : 0 < z ^ 2 + r i ^ 2 := by positivity
  have hd := (((hasDerivAt_id' z).fun_pow 2).add_const (r i ^ 2)).sqrt h.ne'
  convert! ((hasDerivAt_id' z).const_mul (q i)).fun_div (hd.fun_pow 3)
    (by positivity) using 1
  norm_num
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

private theorem pole_deriv {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v z)
    (hn : f z ≠ 0) (c : ℝ) :
    HasDerivAt (fun x => c / f x ^ 2) (-2 * v * (c / f z ^ 3)) z := by
  convert! (hasDerivAt_const z c).fun_div (hf.fun_pow 2) (pow_ne_zero _ hn) using 1
  norm_num
  field_simp

/-- Strength is held fixed in the spatial derivative. -/
theorem hasDerivAt_F (ha : 0 < a) (hr : ∀ i, 0 < r i) (c : ℝ) (q : ι → ℝ)
    (u : ℝ) (hz : z ∈ Ioo a 1) :
    HasDerivAt (F a c (B r q) u) (entry a c (Jz r q) (-2) u z) z := by
  have hp := ha.trans hz.1
  have hid := hasDerivAt_id' z
  have h₁ := pole_deriv (hid.sub_const a) (sub_pos.mpr hz.1).ne' c
  have h₂ := pole_deriv (hid.add_const a) (by positivity) c
  have h₃ := pole_deriv (hid.const_add 1) (by positivity) (1 - u)
  have h₄ := pole_deriv (hid.const_sub 1) (sub_pos.mpr hz.2).ne' 1
  convert! ((((hasDerivAt_B hr q z).add h₁).add h₂).add h₃).sub h₄ using 1
  unfold entry
  ring

/-- The slope of the root graph is a positive multiple of the fixed-strength
axial derivative. -/
theorem hasDerivAt_G_of_root (ha : 0 < a) (hr : ∀ i, 0 < r i) {c u : ℝ} {q : ι → ℝ}
    (hz : z ∈ Ioo a 1) (hF : F a c (B r q) u z = 0) :
    HasDerivAt (G a c (B r q)) ((1 + z) ^ 2 * entry a c (Jz r q) (-2) u z) z := by
  have hg := ((((hasDerivAt_id' z).const_add 1).fun_pow 2).fun_mul
    (hasDerivAt_F ha hr c q u hz)).add_const u
  rw [hF, mul_zero, zero_add] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (ha.trans hz.1)] with x hx
  exact G_eq hx a c (B r q) u

end
end Max.Hypotheses.Electrostatics.AxialRegular
