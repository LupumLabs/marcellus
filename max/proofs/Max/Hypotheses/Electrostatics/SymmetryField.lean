import Max.Hypotheses.Electrostatics.Coulomb
import Max.Hypotheses.Electrostatics.Symmetry

/-! # Equatorial clouds and axial pairs

The cloud need not have rotational symmetry. It suffices that each radial
shell has zero charge-weighted first moment in the equatorial hyperplane.
In particular, one unit shell can be an equilateral triangle.
-/

namespace Max.Hypotheses.Electrostatics.Symmetry

set_option autoImplicit false
noncomputable section

open Set

variable {σ ι V : Type*} [Fintype σ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Cloud (σ V : Type*) [Fintype σ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  e : V
  unit : ‖e‖ = 1
  p : σ → V
  q : σ → ℝ
  away : ∀ i, p i ≠ 0
  pos : ∀ i, 0 < q i
  equator : ∀ i, inner ℝ e (p i) = 0
  balanced : ∀ f : ℝ → ℝ, ∑ i, (q i * f ‖p i‖) • p i = 0

namespace Cloud

variable (C : Cloud σ V)

def sites (a : ι → ℝ) : σ ⊕ ι ⊕ ι → V :=
  Sum.elim C.p (Sum.elim (fun i => a i • C.e) (fun i => -a i • C.e))

def charges (m n : ι → ℝ) : σ ⊕ ι ⊕ ι → ℝ := Sum.elim C.q (Sum.elim m n)

theorem dist_equator (z : ℝ) (i : σ) :
    dist (z • C.e) (C.p i) = √(z ^ 2 + ‖C.p i‖ ^ 2) := by
  have h : inner ℝ (z • C.e) (C.p i) = 0 := by rw [inner_smul_left, C.equator, mul_zero]
  rw [dist_eq_norm, norm_sub_eq_sqrt_iff_real_inner_eq_zero.mpr h, norm_smul,
    C.unit, mul_one, Real.norm_eq_abs, ← sq, sq_abs, ← sq]

theorem dist_axis (z a : ℝ) : dist (z • C.e) (a • C.e) = |z - a| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, C.unit, mul_one, Real.norm_eq_abs]

theorem off_sites (a : ι → ℝ) (z : ℝ) :
    (∀ i, z • C.e ≠ C.sites a i) ↔ ∀ i, z ≠ a i ∧ z ≠ -a i := by
  have off (i : σ) : z • C.e ≠ C.p i := by
    have hp := norm_pos_iff.mpr (C.away i)
    rw [← dist_pos, C.dist_equator]
    positivity
  have eq (x : ℝ) : z • C.e ≠ x • C.e ↔ z ≠ x := by
    rw [← dist_pos, C.dist_axis, abs_pos, sub_ne_zero]
  simp only [Sum.forall, sites, Sum.elim_inl, Sum.elim_inr,
    ← forall_and, eq]
  exact and_iff_right off

variable [Nonempty σ]

def background : Background where
  B z := ∑ i, C.q i / √(z ^ 2 + ‖C.p i‖ ^ 2) ^ 3
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply tendsto_finsetSum
    intro i _
    have hp := norm_pos_iff.mpr (C.away i)
    change ContinuousAt (fun x : ℝ => C.q i / √(x ^ 2 + ‖C.p i‖ ^ 2) ^ 3) z
    fun_prop (disch := positivity)
  pos := by
    intro z
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    have hp := norm_pos_iff.mpr (C.away i)
    have hq := C.pos i
    positivity
  dec := by
    intro x hx y hy h
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ?_)
    have hp := norm_pos_iff.mpr (C.away i)
    apply div_lt_div_of_pos_left (C.pos i) (by positivity)
    exact pow_lt_pow_left₀
      (Real.sqrt_lt_sqrt (by positivity) (add_lt_add_left ((sq_lt_sq₀ hx hy).mpr h) _))
      (by positivity) (by decide)

theorem background_zero : C.background.B 0 = ∑ i, C.q i / ‖C.p i‖ ^ 3 := by
  simp [background, Real.sqrt_sq (norm_nonneg _)]

theorem field_cloud (z : ℝ) :
    field C.p C.q (z • C.e) = (C.background.B |z| * z) • C.e := by
  have h : ∑ i, weight C.p C.q (z • C.e) i • C.p i = 0 := by
    simpa only [weight, C.dist_equator, div_eq_mul_inv] using
      C.balanced (fun r => (√(z ^ 2 + r ^ 2) ^ 3)⁻¹)
  rw [field_eq, h, sub_zero, smul_smul]
  simp only [weight, C.dist_equator, background, sq_abs]

/-- This version allows unequal strengths at opposite poles. -/
def axialTerm (a m n z : ℝ) : ℝ :=
  m / |z - a| ^ 3 * (z - a) + n / |z + a| ^ 3 * (z + a)

variable [Fintype ι]

theorem field_axis (a m n : ι → ℝ) (z : ℝ) :
    field (C.sites a) (C.charges m n) (z • C.e) =
      (C.background.B |z| * z + ∑ i, axialTerm (a i) (m i) (n i) z) • C.e := by
  rw [add_smul, ← C.field_cloud]
  simp only [field, weight, Fintype.sum_sum_type, sites, charges, Sum.elim_inl, Sum.elim_inr,
    C.dist_axis, ← sub_smul, smul_smul]
  simp only [sub_neg_eq_add, axialTerm, Finset.sum_add_distrib, add_smul, Finset.sum_smul]

private theorem axialTerm_nonneg {a m z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hne : z ≠ a) :
    axialTerm a m m z = kernel a m z * z := by
  have hp := add_pos_of_nonneg_of_pos hz ha
  rw [axialTerm, abs_of_pos hp, kernel]
  rcases lt_or_gt_of_ne hne with h | h
  · have hn := sub_neg.mpr h
    rw [if_pos h, abs_of_neg hn, sq_sub_sq]
    field_simp
    ring
  · have hn := sub_pos.mpr h
    have hz' := ha.trans h
    rw [if_neg h.not_gt, abs_of_pos hn]
    field_simp

theorem axialTerm_eq {a m z : ℝ} (ha : 0 < a) (hne : |z| ≠ a) :
    axialTerm a m m z = kernel a m |z| * z := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h] at hne ⊢
    exact axialTerm_nonneg ha h hne
  · rw [abs_of_nonpos h] at hne ⊢
    have he := axialTerm_nonneg (m := m) ha (neg_nonneg.mpr h) hne
    rw [show axialTerm a m m z = -axialTerm a m m (-z) by
      rw [axialTerm, axialTerm, show -z - a = -(z + a) by ring,
        show -z + a = -(z - a) by ring, abs_neg, abs_neg]
      ring, he]
    ring

/-- All signed heights, including the center. The pole exclusion is explicit. -/
theorem equilibrium_iff (P : Pairs ι) (z : ℝ) :
    Equilibrium (C.sites P.a) (C.charges P.m P.m) (z • C.e) ↔
      (∀ i, |z| ≠ P.a i) ∧ (z = 0 ∨ reduced P C.background |z| = 0) := by
  have off : (∀ i, z ≠ P.a i ∧ z ≠ -P.a i) ↔ ∀ i, |z| ≠ P.a i := by
    simp only [ne_eq, abs_eq (P.ha _).le, not_or]
  rw [Equilibrium, C.off_sites, off]
  apply and_congr_right
  intro h
  have he : C.e ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  rw [C.field_axis]
  simp only [fun i => axialTerm_eq (m := P.m i) (P.ha i) (h i), ← Finset.sum_mul,
    ← add_mul, smul_eq_zero, mul_eq_zero, he, or_false, reduced]
  exact or_comm

theorem interlace (P : Pairs ι) (i j : ι) (h : P.a i < P.a j)
    (g : Gap P (P.a i) (P.a j)) :
    ∃! z, z ∈ Ioo (P.a i) (P.a j) ∧
      Equilibrium (C.sites P.a) (C.charges P.m P.m) (z • C.e) := by
  have hiff (z : ℝ) (hz : z ∈ Ioo (P.a i) (P.a j)) :
      Equilibrium (C.sites P.a) (C.charges P.m P.m) (z • C.e) ↔
        reduced P C.background z = 0 := by
    have hp := (P.ha i).trans hz.1
    rw [C.equilibrium_iff, abs_of_pos hp, and_iff_right (g.away hz), or_iff_right hp.ne']
  obtain ⟨z, ⟨hz, hr⟩, hu⟩ := Symmetry.interlace C.background i j h g
  exact ⟨z, ⟨hz, (hiff z hz).mpr hr⟩, fun w hw => hu w ⟨hw.1, (hiff w hw.1).mp hw.2⟩⟩

theorem central (P : Pairs ι) (i : ι) (first : ∀ j, P.a i ≤ P.a j) :
    (∃! z, z ∈ Ioo 0 (P.a i) ∧
      Equilibrium (C.sites P.a) (C.charges P.m P.m) (z • C.e)) ↔
    (∑ j, 4 * P.m j / P.a j ^ 3) < ∑ k, C.q k / ‖C.p k‖ ^ 3 := by
  rw [← C.background_zero, ← Symmetry.central C.background i first]
  apply existsUnique_congr
  intro z
  apply and_congr_right
  intro hz
  have g : Gap P 0 (P.a i) := fun j => Or.inr (first j)
  rw [C.equilibrium_iff, abs_of_pos hz.1, and_iff_right (g.away hz), or_iff_right hz.1.ne']

theorem central_absent (P : Pairs ι) {z : ℝ} (hz : z ≠ 0) (inside : ∀ i, |z| < P.a i)
    (h : (∑ k, C.q k / ‖C.p k‖ ^ 3) ≤ ∑ j, 4 * P.m j / P.a j ^ 3) :
    ¬ Equilibrium (C.sites P.a) (C.charges P.m P.m) (z • C.e) := by
  rw [← C.background_zero] at h
  exact fun he => (central_negative C.background (abs_pos.mpr hz) inside h).ne
    (((C.equilibrium_iff P z).mp he).2.resolve_left hz)

end Cloud
end
end Max.Hypotheses.Electrostatics.Symmetry
