import Max.Hypotheses.Electrostatics.KernelMomentRule
import Max.Hypotheses.Electrostatics.KernelOuterRank

/-! # Multiplication by a homogeneous linear factor

Antipodal parity removes the middle degree. Orthogonality removes
all degrees below the two adjacent ones. The two remaining radial
multipliers differ by exactly a factor of the squared radius.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open MeasureTheory Module

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem parity_parts {n : ℕ} {f : V → ℝ} (hf : f ∈ space V (n+1)) :
    ∃ a ∈ space V (n+1), ∃ b ∈ space V n, ∀ z, ‖z‖ = 1 →
      a z + b z = f z ∧ a (-z) = (-1 : ℝ)^(n+1) * a z ∧ b (-z) = (-1 : ℝ)^n * b z := by
  have h : (fun z : UnitNode V => f z.val) ∈ restrictions V (n+1) := (restrict hf).property
  rw [← parity_sup] at h
  obtain ⟨_, ⟨⟨a, ha, rfl⟩, ea⟩, _, ⟨⟨b, hb, rfl⟩, eb⟩, e⟩ := Submodule.mem_sup.mp h
  exact ⟨a, ha, b, hb, fun z hz => ⟨congrFun e ⟨z,hz⟩, ea ⟨z,hz⟩, eb ⟨z,hz⟩⟩⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem HarmonicLayer.antipode {n : ℕ} {f : V → ℝ} (hf : HarmonicLayer n f)
    (z : V) (hz : ‖z‖ = 1) : f (-z) = (-1 : ℝ)^n * f z := by
  cases n with
  | zero =>
    have h := hf.mem
    rw [space, pow_zero] at h
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp h
    simp
  | succ n =>
    obtain ⟨a, ha, b, hb, e⟩ := parity_parts hf.mem
    have odd (x : Metric.sphere (0 : V) 1) : (a*b) (-x.val) = -(a*b) x.val := by
      obtain ⟨_, ea, eb⟩ := e x.val (by simp)
      have sq : ((-1 : ℝ)^n)^2 = 1 := by
        rw [← pow_mul, mul_comm n, pow_mul, neg_sq, one_pow, one_pow]
      rw [Pi.mul_apply, Pi.mul_apply, ea, eb, pow_succ]
      linear_combination -(a x.val * b x.val) * sq
    have h := area_invariant (LinearIsometryEquiv.neg ℝ) (a*b) (continuous_of_mem (mul_mem ha hb))
    have neg (x : V) : LinearIsometryEquiv.neg ℝ x = -x := rfl
    simp only [neg, odd, average_eq, integral_neg, smul_neg] at h
    have orth : Band.pair a b = 0 := by
      rw [Band.pair, average_eq]
      exact self_eq_neg.mp h
    have eq : restrict hf.mem = restrict ha + restrict (mono (Nat.le_succ n) hb) :=
      Subtype.ext (funext fun x => (e _ x.property).1.symm)
    have zero : gram (restrict hf.mem) (restrict (mono (Nat.le_succ n) hb)) = 0 :=
      (show Band.Layer n f from hf).2 _ hb
    rw [eq, map_add, LinearMap.add_apply] at zero
    change Band.pair a b + gram _ _ = 0 at zero
    rw [orth, zero_add] at zero
    have bz (y : V) (hy : ‖y‖ = 1) : b y = 0 :=
      congrArg (fun g : restrictions V (n+1) => g.val ⟨y,hy⟩) (gram_detects zero)
    rw [← (e _ ((norm_neg z).trans hz)).1, ← (e _ hz).1, bz _ hz,
      bz _ ((norm_neg z).trans hz), (e _ hz).2.1, add_zero, add_zero]

private theorem drop_opposite {n : ℕ} {f : V → ℝ} (hf : f ∈ space V n)
    (opposite : ∀ z, ‖z‖ = 1 → f (-z) = (-1 : ℝ)^(n+1) * f z) :
    ∃ d ∈ space V (n-1), (n = 0 → d = 0) ∧ ∀ z, ‖z‖ = 1 → d z = f z := by
  cases n with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, fun _ => rfl, fun z hz => ?_⟩
    have eq := opposite z hz
    rw [HarmonicLayer.antipode (n := 0) hf z hz, pow_zero, one_mul, pow_one, neg_one_mul] at eq
    exact (self_eq_neg.mp eq).symm
  | succ n =>
    obtain ⟨a, _, b, hb, e⟩ := parity_parts hf
    refine ⟨b, hb, by simp, fun z hz => ?_⟩
    have eq := opposite z hz
    rw [← (e _ ((norm_neg z).trans hz)).1, ← (e _ hz).1, (e _ hz).2.1,
      (e _ hz).2.2, pow_succ, pow_succ] at eq
    have zero : a z = 0 := by
      apply (mul_eq_zero.mp (show (-1 : ℝ)^n * a z = 0 from ?_)).resolve_left (by simp)
      linear_combination -eq / 2
    simpa only [zero, zero_add] using (e z hz).1

/-- A degree-one harmonic times layer n has only the two adjacent layers. -/
theorem plane_split (dim : finrank ℝ V = 3) {n : ℕ} {a g : V → ℝ}
    (ha : HarmonicLayer 1 a) (hg : HarmonicLayer n g) :
    ∃ u d : V → ℝ, HarmonicLayer (n+1) u ∧ HarmonicLayer (n-1) d ∧
      (n = 0 → d = 0) ∧ ∀ z, ‖z‖ = 1 → u z + d z = a z * g z := by
  have hm : a*g ∈ space V (n+1) := mono (by omega) (mul_mem ha.mem hg.mem)
  obtain ⟨f, hf, hu⟩ := split_layer dim hm
  have upper : HarmonicLayer (n+1) (a*g-f) := hu
  have opp (z : V) (hz : ‖z‖ = 1) : f (-z) = (-1 : ℝ)^(n+1) * f z := by
    have e := upper.antipode z hz
    simp only [Pi.sub_apply, Pi.mul_apply, ha.antipode z hz, hg.antipode z hz,
      pow_succ, pow_zero] at e
    rw [pow_succ]
    linear_combination -e
  obtain ⟨d, hd, hz, eq⟩ := drop_opposite hf opp
  refine ⟨_, d, upper, ?_, hz, fun z h => by rw [eq z h, Pi.sub_apply, sub_add_cancel]; rfl⟩
  match n with
  | 0 | 1 => exact hd
  | k+2 =>
    refine ⟨hd, fun b hb => ?_⟩
    have h1 := hu.2 b (mono (by omega) hb)
    have h2 := (show Band.Layer (k+1) g from hg).2 (a*b)
      (mono (by omega) (mul_mem ha.mem hb))
    have h3 : Band.pair (a*g) b = 0 := by
      rwa [Band.pair, show (fun z : Metric.sphere (0 : V) 1 => (a*g) z.val * b z.val) =
        (fun z => g z.val * (a*b) z.val) from funext fun z => by
          simp only [Pi.mul_apply]; ring]
    have h4 : Band.pair f b = 0 := by
      change Band.pairing (restrict hm - restrict (mono (Nat.le_succ _) hf)) (restrict hb) = 0 at h1
      rw [map_sub, LinearMap.sub_apply] at h1
      exact (sub_eq_zero.mp h1).symm.trans h3
    simpa only [Band.pair, eq _ (by simp : ‖(_ : Metric.sphere (0 : V) 1).val‖ = 1)] using h4

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r : ℝ} {D : ℕ}

/-- On the inner latitude, the three layers satisfy a pointwise relation.
Exactness transports it to the outer shell with explicit radial factors. -/
theorem plane_balance (mom : TwoRadius x y w v r D) {n : ℕ} (hn : n+1 ≤ D)
    {u d g : V → ℝ} {c : ℝ} (hu : HarmonicLayer (n+1) u) (hd : HarmonicLayer (n-1) d)
    (hg : HarmonicLayer n g) (hz : n = 0 → d = 0)
    (zero : ∀ z ∈ Band.support y v, u z.val + d z.val = c * g z.val)
    (dim : finrank ℝ V = 3) :
    evaluate x w u + r^2 * evaluate x w d - r*c * evaluate x w g =
      r^2 * (⨍ z, d z.val ∂(volume : Measure V).toSphere) -
      r*c * (⨍ z, g z.val ∂(volume : Measure V).toSphere) := by
  have he : evaluate y v u + evaluate y v d = c * evaluate y v g := by
    rw [evaluate, evaluate, evaluate, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add]
    rcases (mom.inner i).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul, mul_zero]
    rw [zero _ (active_node y mom.inner h), mul_left_comm]
  have upper := mom.balance n hn u hu
  obtain ⟨T, one, layers⟩ := exists_multiplier dim r D
  have exact_layer {k : ℕ} {f : V → ℝ} (h : k ≤ D) (hf : HarmonicLayer k f) :
      evaluate x w f + r^k * evaluate y v f =
        ⨍ z, f z.val ∂(volume : Measure V).toSphere := by
    rw [← mom.rule dim one layers _ (mono h hf.mem), evaluate, evaluate, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [layers.apply one h hf, mul_left_comm]
  rw [← exact_layer (by omega) hd, ← exact_layer (by omega) hg]
  cases n with
  | zero =>
    rw [hz rfl] at he ⊢
    simp only [show evaluate y v 0 = 0 by simp [evaluate], add_zero, pow_zero, one_mul] at he ⊢
    rw [pow_one] at upper
    linear_combination upper - r*he
  | succ n =>
    rw [Nat.succ_sub_one, show n.succ + 1 = 2+n by omega, pow_add] at *
    rw [pow_succ]
    linear_combination upper - r^2*r^n*he

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
