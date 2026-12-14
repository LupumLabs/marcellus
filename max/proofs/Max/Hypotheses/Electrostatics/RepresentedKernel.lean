import Max.Hypotheses.Electrostatics.SphereBand
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Bounded polynomial witnesses for represented kernels

A single annihilator can be very small over most of the sphere. Replace it
by the diagonal of the reproducing kernel of its polynomial multiples.
After division by the full diagonal the witness takes values in [0,1].
Its area average is exactly the dimension ratio, independent of the
coefficients of the original annihilator.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open MeasureTheory Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m j k : ℕ}

abbrev gram : restrictions V m →ₗ[ℝ] Dual ℝ (restrictions V m) := Band.pairing

theorem gram_comm (f g : restrictions V m) : gram f g = gram g f := by
  change areaMoment V _ (Band.product f g) = areaMoment V _ (Band.product g f)
  exact congrArg _ (Subtype.ext (mul_comm f.val g.val))

theorem gram_square {f : V → ℝ} (hf : f ∈ space V m) :
    gram (restrict hf) (restrict hf) = ⨍ x, f x.val ^ 2 ∂(volume : Measure V).toSphere := by
  simp only [sq]
  rfl

theorem gram_nonneg (f : restrictions V m) : 0 ≤ gram f f := by
  obtain ⟨_, a, ha, rfl⟩ := f
  rw [show (⟨_, _, ha, rfl⟩ : restrictions V m) = restrict ha from rfl, gram_square,
    average_eq, smul_eq_mul]
  exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)

theorem gram_detects {f : restrictions V m} (zero : gram f f = 0) : f = 0 := by
  obtain ⟨_, a, ha, rfl⟩ := f
  change gram (restrict ha) (restrict ha) = 0 at zero
  rw [gram_square] at zero
  exact Subtype.ext (funext (square_detects ha zero))

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The diagonal, in its extremal form. -/
private theorem diagonal (A : E →ₗ[ℝ] restrictions V m) (inj : Function.Injective A) :
    ∃ d : restrictions V (m+m), areaMoment V _ d = finrank ℝ E ∧
      ∀ x, IsGreatest (Set.range fun f => 2 * (A f).val x - gram (A f) (A f)) (d.val x) := by
  let G : E →ₗ[ℝ] Dual ℝ E := LinearMap.mk₂ ℝ (fun f g => gram (A f) (A g))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  have ginj : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun f hf => inj ?_
    rw [map_zero]
    exact gram_detects (LinearMap.congr_fun hf f)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp ginj
  let b := finBasis ℝ E
  choose c hc using fun i => surj (b.coord i)
  have dual i f : gram (A (c i)) (A f) = b.repr f i := LinearMap.congr_fun (hc i) f
  let d := ∑ i, Band.product (A (c i)) (A (b i))
  refine ⟨d, ?_, fun x => ?_⟩
  · unfold d
    rw [map_sum]
    change ∑ i, gram (A (c i)) (A (b i)) = _
    simp [dual]
  let u := ∑ i, (A (b i)).val x • c i
  have rep (f : E) : gram (A u) (A f) = (A f).val x := by
    have eq := congrArg (fun v => (A v).val x) (b.sum_repr f)
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eq
    simp only [u, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dual,
      smul_eq_mul]
    simpa only [mul_comm] using eq
  have ev : d.val x = (A u).val x := by
    simp only [d, u, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Band.product, Pi.mul_apply, mul_comm]
  rw [ev]
  refine ⟨⟨u, by dsimp only; rw [rep]; ring⟩, ?_⟩
  rintro _ ⟨f, rfl⟩
  have h := gram_nonneg (A u - A f)
  simp only [map_sub, LinearMap.sub_apply, gram_comm (A f) (A u), rep] at h
  dsimp only
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem precompose (T : V →ₗ[ℝ] V) {f : V → ℝ} (hf : f ∈ space V m) :
    (f ∘ T) ∈ space V m := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun n g _ => (g ∘ T) ∈ space V n) ?_ ?_ ?_ hf
  · intro r
    exact const_mem r
  · exact fun _ _ _ _ _ ha hb => (space V _).add_mem ha hb
  · intro a ha _ _ _ hb
    rw [Nat.succ_eq_add_one, add_comm]
    refine mul_mem (f := a ∘ T) ?_ hb
    obtain ⟨c, l, h⟩ := mem_affine.mp ha
    rw [space_one]
    exact ⟨c, l.comp T, fun x => h (T x)⟩

private theorem full_diagonal (dim : finrank ℝ V = 3)
    (x : {x : V // ‖x‖ = 1}) (m : ℕ) :
    IsGreatest (Set.range fun f : restrictions V m => 2 * f.val x - gram f f)
      (((m:ℝ)+1)^2) := by
  haveI := (restrictions_dimension dim m).1
  obtain ⟨d, hd, ext⟩ := diagonal (LinearMap.id (R := ℝ) (M := restrictions V m))
    Function.injective_id
  have le (u v : {x : V // ‖x‖ = 1}) : d.val u ≤ d.val v := by
    obtain ⟨⟨_, a, ha, rfl⟩, eq⟩ := (ext u).1
    let T := (ℝ ∙ (v.val - u.val))ᗮ.reflection
    have ht : T v.val = u.val := Submodule.reflection_sub (v.property.trans u.property.symm)
    have hc := precompose T.toLinearEquiv.toLinearMap ha
    rw [← eq]
    refine (le_of_eq ?_).trans ((ext v).2 (Set.mem_range_self (restrict hc)))
    change 2 * a u.val - gram (restrict ha) (restrict ha) =
      2 * a (T v.val) - gram (restrict hc) (restrict hc)
    rw [ht, gram_square, gram_square, area_invariant T _ ((continuous_of_mem ha).pow 2)]
    rfl
  haveI : Nontrivial V := ⟨x.val, 0, norm_ne_zero_iff.mp (x.property.trans_ne one_ne_zero)⟩
  haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  have const : d = restrict (n := m+m) (V := V) (const_mem (d.val x)) :=
    Subtype.ext (funext fun y => le_antisymm (le y x) (le x y))
  have eq : d.val x = ((m:ℝ)+1)^2 := by
    have h := congrArg (areaMoment V _) const
    rw [hd, restrictions_finrank dim, areaMoment_apply, average_const] at h
    exact_mod_cast h.symm
  rw [← eq]
  exact ext x

private theorem full_bound (dim : finrank ℝ V = 3)
    (x : {x : V // ‖x‖ = 1}) (f : restrictions V m) :
    2 * f.val x - gram f f ≤ ((m:ℝ)+1)^2 :=
  (full_diagonal dim x m).2 (Set.mem_range_self f)

/-- The diagonal bound is attained by a polynomial with positive square integral. -/
theorem evaluation_peak (dim : finrank ℝ V = 3)
    (x : {x : V // ‖x‖ = 1}) (m : ℕ) :
    ∃ g ∈ space V m, 0 < (⨍ y, g y.val ^ 2 ∂(volume : Measure V).toSphere) ∧
      ((m:ℝ)+1)^2 * (⨍ y, g y.val ^ 2 ∂(volume : Measure V).toSphere) ≤ g x.val ^ 2 := by
  obtain ⟨⟨_, g, hg, rfl⟩, eq⟩ := (full_diagonal dim x m).1
  change 2 * g x.val - gram (restrict hg) (restrict hg) = _ at eq
  rw [gram_square] at eq
  have hn := gram_nonneg (restrict hg)
  rw [gram_square] at hn
  refine ⟨g, hg, lt_of_le_of_ne hn (fun h => ?_), ?_⟩
  · have z := square_detects hg h.symm x
    rw [z, ← h, mul_zero, sub_zero] at eq
    exact (show 0 < ((m:ℝ)+1)^2 by positivity).ne eq
  · rw [← eq]
    nlinarith [sq_nonneg (g x.val - (⨍ y, g y.val ^ 2 ∂(volume : Measure V).toSphere))]

/-- Projection onto the preceding degree splits off one orthogonal layer. -/
theorem split_layer (dim : finrank ℝ V = 3) {g : V → ℝ} (hg : g ∈ space V (m+1)) :
    ∃ f ∈ space V m, Band.Layer m (g - f) := by
  haveI := (restrictions_dimension dim m).1
  have inj : Function.Injective (gram (V := V) (m := m)) := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr fun f hf => gram_detects (LinearMap.congr_fun hf f)
  let A : restrictions V m →ₗ[ℝ] restrictions V (m+1) :=
    Submodule.inclusion (Submodule.map_mono (mono (Nat.le_succ m)))
  obtain ⟨⟨_, f, hf, rfl⟩, eq⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj ((gram (restrict hg)).comp A)
  have hf' := mono (Nat.le_succ m) hf
  refine ⟨f, hf, (space V _).sub_mem hg hf', fun h hh => ?_⟩
  change gram (restrict hg - restrict hf') (A (restrict hh)) = 0
  rw [map_sub, LinearMap.sub_apply]
  exact sub_eq_zero.mpr (LinearMap.congr_fun eq.symm (restrict hh))

/-- Pythagoras for one orthogonal layer with an arbitrary scalar coefficient. -/
theorem layer_square {f g : V → ℝ} (hf : f ∈ space V m) (hg : Band.Layer m g)
    (a : ℝ) :
    (⨍ x, (f + a • g) x.val ^ 2 ∂(volume : Measure V).toSphere) =
      (⨍ x, f x.val ^ 2 ∂(volume : Measure V).toSphere) +
        a^2 * (⨍ x, g x.val ^ 2 ∂(volume : Measure V).toSphere) := by
  have hf' := mono (Nat.le_succ m) hf
  have orth : gram (restrict hg.1) (restrict hf') = 0 := hg.2 _ hf
  rw [← gram_square ((space V _).add_mem hf' ((space V _).smul_mem a hg.1)),
    ← gram_square hf', ← gram_square hg.1]
  change gram (restrict hf' + a • restrict hg.1) (restrict hf' + a • restrict hg.1) = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    gram_comm (restrict hf') (restrict hg.1), orth]
  ring

/-- The increment in the full diagonal is realized on the new layer. -/
theorem layer_peak (dim : finrank ℝ V = 3)
    (x : {x : V // ‖x‖ = 1}) (m : ℕ) :
    ∃ f : V → ℝ, Band.Layer m f ∧
      2 * ((m:ℝ)+1) + 1 ≤ 2 * f x.val - (⨍ y, f y.val ^ 2 ∂(volume : Measure V).toSphere) := by
  obtain ⟨⟨_, g, hg, rfl⟩, eq⟩ := (full_diagonal dim x (m+1)).1
  change 2 * g x.val - gram (restrict hg) (restrict hg) = _ at eq
  rw [gram_square, Nat.cast_add, Nat.cast_one] at eq
  obtain ⟨a, ha, layer⟩ := split_layer dim hg
  have prev := full_bound dim x (restrict ha)
  change 2 * a x.val - gram (restrict ha) (restrict ha) ≤ _ at prev
  rw [gram_square] at prev
  have sep := layer_square ha layer 1
  rw [one_smul, add_sub_cancel, one_pow, one_mul] at sep
  refine ⟨g-a, layer, ?_⟩
  rw [Pi.sub_apply]
  linarith only [prev, eq, sep]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
def multiply {p : V → ℝ} (hp : p ∈ space V j) (k : ℕ) :
    restrictions V k →ₗ[ℝ] restrictions V (j+k) where
  toFun := Band.product (restrict hp)
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm _ _ _)

omit [MeasurableSpace V] [BorelSpace V] in
theorem multiply_injective (dim : finrank ℝ V = 3) {p : V → ℝ} (hp : p ∈ space V j)
    (active : ¬ ∀ x, ‖x‖ = 1 → p x = 0) (k : ℕ) :
    Function.Injective (multiply hp k) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  rintro ⟨_, f, hf, rfl⟩ hz
  have h := (product_zero dim hp hf
    (fun x hx => congrFun (congrArg Subtype.val hz) ⟨x, hx⟩)).resolve_left active
  exact Subtype.ext (funext fun x => h x.val x.property)

/-- Any embedded polynomial subspace admits a bounded witness on its
common zero set. Its average is the dimension fraction. -/
theorem witness_of_injection (dim : finrank ℝ V = 3)
    (A : E →ₗ[ℝ] restrictions V m) (inj : Function.Injective A) :
    ∃ F ∈ space V (m+m), (∀ x, ‖x‖ = 1 → 0 ≤ F x ∧ F x ≤ 1) ∧
      (∀ x : {x : V // ‖x‖ = 1}, (∀ a, (A a).val x = 0) → F x.val = 0) ∧
      (⨍ x, F x.val ∂(volume : Measure V).toSphere) =
        (finrank ℝ E : ℝ) / ((m:ℝ)+1)^2 := by
  obtain ⟨⟨_, d, hd, rfl⟩, area, ext⟩ := diagonal A inj
  let M := ((m:ℝ)+1)^2
  have pos : 0 < M := by unfold M; positivity
  have nonneg (x : {x : V // ‖x‖ = 1}) : 0 ≤ d x.val := by
    have h := (ext x).2 (Set.mem_range_self 0)
    simpa using h
  refine ⟨M⁻¹ • d, (space V _).smul_mem _ hd, fun x hx => ?_, fun x hz => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (ext ⟨x, hx⟩).1
    change 0 ≤ M⁻¹ * d x ∧ M⁻¹ * d x ≤ 1
    exact ⟨mul_nonneg (inv_pos.mpr pos).le (nonneg ⟨x,hx⟩),
      (inv_mul_le_iff₀ pos).mpr (by rw [mul_one]; exact ha.symm.trans_le (full_bound dim ⟨x,hx⟩ (A a)))⟩
  · obtain ⟨a, ha⟩ := (ext x).1
    change 2 * (A a).val x - gram (A a) (A a) = d x.val at ha
    have z : d x.val = 0 := le_antisymm (by rw [← ha, hz]; linarith [gram_nonneg (A a)])
      (nonneg x)
    simp only [Pi.smul_apply, z, smul_zero]
  · change areaMoment V _ (M⁻¹ • restrict hd) = _
    change areaMoment V _ (restrict hd) = _ at area
    rw [map_smul, area, smul_eq_mul, div_eq_inv_mul]

/-- For a degree-j kernel polynomial, a degree-2(j+k) witness of
average (k+1)²/(j+k+1)² exists for every k. No measure or separation
assumptions on the zeros are required. -/
theorem bounded_witness (dim : finrank ℝ V = 3) {p : V → ℝ} (hp : p ∈ space V j)
    (active : ¬ ∀ x, ‖x‖ = 1 → p x = 0) (k : ℕ) :
    ∃ F ∈ space V (j+k+(j+k)), (∀ x, ‖x‖ = 1 → 0 ≤ F x ∧ F x ≤ 1) ∧
      (∀ x, ‖x‖ = 1 → p x = 0 → F x = 0) ∧
      (⨍ x, F x.val ∂(volume : Measure V).toSphere) =
        ((k:ℝ)+1)^2 / ((j:ℝ)+k+1)^2 := by
  haveI := (restrictions_dimension dim k).1
  have inj := multiply_injective dim hp active k
  obtain ⟨F,hF,hb,hz,ha⟩ := witness_of_injection dim _ inj
  refine ⟨F, hF, hb, fun x hx h => hz ⟨x,hx⟩ (fun a => ?_), ?_⟩
  · change p x * _ = 0
    rw [h, zero_mul]
  · simpa only [restrictions_finrank dim, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using ha

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
