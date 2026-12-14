import Max.Hypotheses.Electrostatics.RepresentedKernelWitness

/-! # Inner support near the outer sphere

Sum orthogonal extremizers with their radial multipliers to bound
every physical inner weight. Inverting the extension on each layer
also bounds the norm of a lift of arbitrary polynomial data.
Independently, a bounded polynomial from the outer kernel forces a lower
bound on the total inner mass. Both bounds are uniform in separation
between directions. The dependence on radius is explicit.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open MeasureTheory Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {r : ℝ} {m j b : ℕ} {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)}

/-- The cutoff is the largest harmonic degree on which the law is known. -/
def Multipliers (T : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (r : ℝ) (b : ℕ) : Prop :=
  ∀ n < b, ∀ g, Band.Layer n g → ∀ x : UnitNode V, T g x.val = r^(n+1) * g x.val

/-- Analytic inputs for the angular extension. Only its values at unit
directions matter. The layers are specified by area orthogonality. -/
structure Radial (T : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (r : ℝ) (m : ℕ) : Prop where
  radius : 0 < r ∧ r ≤ 1
  one : ∀ x : UnitNode V, T 1 x.val = 1
  positive : ∀ f ∈ space V (2*m), (∀ z, ‖z‖ = 1 → 0 ≤ f z) →
    ∀ x : UnitNode V, 0 ≤ T f x.val
  layer : Multipliers T r m

/-- Solving on one layer at a time supplies the inverse estimate,
without assuming any positivity of the inverse. -/
theorem Radial.lift (rad : Radial T r m) (dim : finrank ℝ V = 3)
    (hb : b ≤ m) {g : V → ℝ} (hg : g ∈ space V b) :
    ∃ f ∈ space V b, (∀ x : UnitNode V, T f x.val = g x.val) ∧
      r^(2*b) * (⨍ x, f x.val ^ 2 ∂(volume : Measure V).toSphere) ≤
        ⨍ x, g x.val ^ 2 ∂(volume : Measure V).toSphere := by
  induction b generalizing g with
  | zero =>
    refine ⟨g, hg, ?_, by simp⟩
    intro x
    rw [space, pow_zero] at hg
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hg
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, Pi.smul_apply, rad.one,
      Pi.one_apply]
  | succ n ih =>
    obtain ⟨a, ha, layer⟩ := split_layer dim hg
    obtain ⟨f,hf,eval,bound⟩ := ih (by omega) ha
    have pos := pow_pos rad.radius.1 (n+1)
    let c := (r^(n+1))⁻¹
    refine ⟨f + c • (g-a), (space V _).add_mem (mono (Nat.le_succ n) hf)
      ((space V _).smul_mem c layer.1), fun x => ?_, ?_⟩
    · rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eval,
        rad.layer n hb _ layer, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul, Pi.sub_apply]
      ring
    · have eq := layer_square ha layer 1
      rw [one_smul, add_sub_cancel, one_pow, one_mul] at eq
      rw [layer_square hf layer c, eq, mul_add, ← mul_assoc, mul_comm 2 (n+1), pow_mul,
        ← mul_pow, show r^(n+1) * c = 1 from mul_inv_cancel₀ pos.ne', one_pow, one_mul]
      refine add_le_add_left ?_ _
      refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) bound
      · rw [← pow_mul, mul_comm]
        exact pow_le_pow_of_le_one rad.radius.1.le rad.radius.2 (by omega)
      · rw [average_eq, smul_eq_mul]
        exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem Radial.jensen (rad : Radial T r m) (hb : b ≤ m)
    {f : V → ℝ} (hf : f ∈ space V b) (x : UnitNode V) :
    T f x.val ^ 2 ≤ T (f^2) x.val := by
  let a := T f x.val
  have deg : f^2 - (2*a) • f + a^2 • (1 : V → ℝ) ∈ space V (2*m) :=
    (space V _).add_mem ((space V _).sub_mem (mono (by omega) (pow_mem hf 2))
      ((space V _).smul_mem _ (mono (by omega) hf))) ((space V _).smul_mem _ (const_mem 1))
  have h := rad.positive _ deg (fun z _ => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul,
      Pi.one_apply]
    nlinarith [sq_nonneg (f z - a)]) x
  rw [map_add, map_sub, map_smul, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, rad.one] at h
  unfold a at h
  nlinarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}

/-- Effective dimension of the radial evaluation functional. -/
def radialDimension (r : ℝ) (b : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (b+1), (2*l+1 : ℝ) * r^(2*l)

theorem radialDimension_lower (hr : 0 < r) (hle : r ≤ 1) (b : ℕ) :
    r^(2*b) * ((b:ℝ)+1)^2 ≤ radialDimension r b := by
  induction b with
  | zero => simp [radialDimension]
  | succ b ih =>
    rw [radialDimension, Finset.sum_range_succ]
    have h := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hle
      (show 2*b ≤ 2*(b+1) by omega)) (sq_nonneg ((b:ℝ)+1))).trans ih
    rw [Nat.cast_succ]
    unfold radialDimension at h
    linarith only [h]

@[simp] theorem radialDimension_one (b : ℕ) :
    radialDimension 1 b = ((b:ℝ)+1)^2 := by
  induction b with
  | zero => simp [radialDimension]
  | succ b ih =>
    unfold radialDimension at *
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, one_pow]
    ring

/-- Sum extremizers on the orthogonal layers with the radial multipliers. -/
theorem Radial.peak (rad : Radial T r m) (dim : finrank ℝ V = 3)
    (hb : b ≤ m) (u : UnitNode V) :
    ∃ f ∈ space V b, radialDimension r b ≤
      2 * T f u.val - (⨍ z, f z.val ^ 2 ∂(volume : Measure V).toSphere) := by
  induction b with
  | zero =>
    haveI : Nontrivial V := ⟨u.val, 0, norm_ne_zero_iff.mp (u.property.trans_ne one_ne_zero)⟩
    haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
    refine ⟨1, const_mem 1, ?_⟩
    rw [rad.one]
    norm_num [radialDimension, average_const]
  | succ b ih =>
    obtain ⟨f,hf,prev⟩ := ih (by omega)
    obtain ⟨g,hg,peak⟩ := layer_peak dim u b
    refine ⟨f + r^(b+1) • g, (space V _).add_mem (mono (by omega) hf)
      ((space V _).smul_mem _ hg.1), ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rad.layer b hb g hg u,
      layer_square hf hg, radialDimension, Finset.sum_range_succ, Nat.cast_succ,
      mul_comm 2 (b+1), pow_mul]
    unfold radialDimension at prev
    linarith only [prev, mul_le_mul_of_nonneg_left peak (sq_nonneg (r^(b+1)))]

/-- A single inner atom consumes at most one unit of radial dimension. -/
theorem atom_radial (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hb : b ≤ m) (i : ι) :
    v i * radialDimension r b ≤ 1 := by
  obtain ⟨f, hf, peak⟩ := rad.peak dim hb (y i)
  have hf2 : f^2 ∈ space V (2*m) := mono (by omega) (pow_mem hf 2)
  have outer : 0 ≤ ∑ j, w j * (f^2) (x j).val :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have inner (j) : 0 ≤ v j * T (f^2) (y j).val :=
    mul_nonneg (hv j) (rad.positive _ hf2 (fun z _ => sq_nonneg _) (y j))
  have cap : v i * T f (y i).val ^ 2 ≤ ⨍ z, f z.val ^ 2 ∂(volume : Measure V).toSphere := by
    calc
      _ ≤ v i * T (f^2) (y i).val := mul_le_mul_of_nonneg_left (rad.jensen hb hf _) (hv i)
      _ ≤ ∑ j, v j * T (f^2) (y j).val :=
        Finset.single_le_sum (fun j _ => inner j) (Finset.mem_univ i)
      _ ≤ _ := (le_add_of_nonneg_left outer).trans_eq (rule _ hf2)
  linarith only [mul_le_mul_of_nonneg_left peak (hv i), mul_le_mul_of_nonneg_left cap (hv i),
    sq_nonneg (v i * T f (y i).val - 1)]

/-- Uniformly attenuating all layers gives a simpler bound at degree b. -/
theorem atom_capacity (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hb : b ≤ m) (i : ι) :
    v i * (r^(2*b) * ((b:ℝ)+1)^2) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (radialDimension_lower rad.radius.1 rad.radius.2 b)
    (hv i)).trans (atom_radial dim rad rule hw hv hb i)

omit [Fintype ι] [Fintype κ] in
private theorem radial_le_one (rad : Radial T r m)
    {F : V → ℝ} (hF : F ∈ space V (m+m))
    (bF : ∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1) (u : UnitNode V) : T F u.val ≤ 1 := by
  have deg : 1 - F ∈ space V (2*m) :=
    (space V _).sub_mem (const_mem 1) (mono (by omega) hF)
  have h := rad.positive _ deg (fun z hz => sub_nonneg.mpr (bF z hz).2) u
  rw [map_sub, Pi.sub_apply, rad.one] at h
  exact sub_nonneg.mp h

theorem witness_mass (rad : Radial T r m) (rule : Rule x y w v T (2*m)) (hv : ∀ i, 0 ≤ v i)
    {F : V → ℝ} (hF : F ∈ space V (m+m)) (bF : ∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1)
    (zero : ∀ i, F (x i).val = 0) :
    (⨍ z, F z.val ∂(volume : Measure V).toSphere) ≤ ∑ i, v i := by
  have sum := rule _ (mono (by omega) hF)
  simp only [zero, mul_zero, Finset.sum_const_zero, zero_add] at sum
  rw [← sum]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hv i) (radial_le_one rad hF bF _)

theorem rank_mass (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hv : ∀ i, 0 ≤ v i) :
    1 - (sampleRank x m : ℝ) / ((m:ℝ)+1)^2 ≤ ∑ i, v i := by
  obtain ⟨F, hF, bF, zero, area⟩ := sample_witness dim x m
  rw [← area]
  exact witness_mass rad rule hv hF bF zero

/-- The outer annihilator alone forces a lower bound on total inner mass. -/
theorem kernel_mass (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hv : ∀ i, 0 ≤ v i)
    {p : V → ℝ} (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
    (zeros : ∀ i, p (x i).val = 0) (hj : j ≤ m) :
    (((m-j:ℕ):ℝ)+1)^2 / ((m:ℝ)+1)^2 ≤ ∑ i, v i := by
  have wit := bounded_witness dim hp active (m-j)
  have he : j + (m-j) = m := by omega
  rw [he, ← Nat.cast_add, he] at wit
  obtain ⟨F, hF, bF, zero, area⟩ := wit
  rw [← area]
  exact witness_mass rad rule hv hF bF (fun i => zero _ (x i).property (zeros i))

/-- The radius-dependent kernel/source estimate at every test degree.
In particular taking b=m cancels the factor (m+1)^2. -/
theorem kernel_rim (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    {p : V → ℝ} (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
    (zeros : ∀ i, p (x i).val = 0) (hj : j ≤ m) (hb : b ≤ m) :
    (((m-j:ℕ):ℝ)+1)^2 * r^(2*b) * ((b:ℝ)+1)^2 ≤ Fintype.card ι * ((m:ℝ)+1)^2 := by
  have cap := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    atom_capacity dim rad rule hw hv hb i
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at cap
  have h := (mul_le_mul_of_nonneg_right
    (kernel_mass dim rad rule hv hp active zeros hj)
    (mul_nonneg (pow_nonneg rad.radius.1.le (2*b)) (sq_nonneg ((b:ℝ)+1)))).trans cap
  rw [div_mul_eq_mul_div, ← mul_assoc] at h
  exact (div_le_iff₀ (by positivity)).mp h

/-- Using the full available degree recovers the exponential radius factor. -/
theorem kernel_rim_full (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    {p : V → ℝ} (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
    (zeros : ∀ i, p (x i).val = 0) (hj : j ≤ m) :
    (((m-j:ℕ):ℝ)+1)^2 * r^(2*m) ≤ Fintype.card ι :=
  le_of_mul_le_mul_right (kernel_rim dim rad rule hw hv hp active zeros hj le_rfl)
    (by positivity)

private theorem select_degree (m : ℕ) {D : ℝ} (hr : 0 < r)
    (hd : 1 ≤ D) (gap : 4 * ((m:ℝ)+1) * (1-r) ≤ D) :
    ∃ b ≤ m, 1/2 ≤ r^(2*b) ∧ ((m:ℝ)+1)^2 ≤ ((b:ℝ)+1)^2 * D^2 := by
  have pos : 0 < D := lt_of_lt_of_le zero_lt_one hd
  let s := ((m:ℝ)+1)/D
  have hs : 0 < s := by unfold s; positivity
  have hi : 0 < ⌈s⌉₊ := Nat.ceil_pos.mpr hs
  have hm : ⌈s⌉₊ ≤ m+1 := by
    rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
    exact div_le_self (by positivity) hd
  let b := ⌈s⌉₊ - 1
  have hb : (b:ℝ) = ⌈s⌉₊ - (1:ℝ) := by
    unfold b
    rw [Nat.cast_sub hi, Nat.cast_one]
  have small : (b:ℝ) < s := by rw [hb]; linarith [Nat.ceil_lt_add_one hs.le]
  have large : s ≤ (b:ℝ)+1 := by rw [hb, sub_add_cancel]; exact Nat.le_ceil _
  refine ⟨b, by unfold b; omega, ?_, ?_⟩
  · have rbound := one_add_mul_le_pow (a := r-1) (by linarith) (2*b)
    rw [add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat] at rbound
    have upper := (lt_div_iff₀ pos).mp small
    have h := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) b)
    have key : 4 * (b:ℝ) * (1-r) ≤ 1 :=
      le_of_mul_le_mul_right (a := (m:ℝ)+1) (by linarith) (by positivity)
    linarith
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ pos).mp large) _

/-- A polynomial loss in the scaled gap, uniform over all kernel
degrees, weights and directions. Within 1/(4(m+1)) of the boundary
this gives at least half the dimension of the multiples. -/
theorem kernel_rim_scaled (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    {p : V → ℝ} (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
    (zeros : ∀ i, p (x i).val = 0) (hj : j ≤ m) :
    (((m-j:ℕ):ℝ)+1)^2 ≤
      2 * Fintype.card ι * (max 1 (4 * ((m:ℝ)+1) * (1-r)))^2 := by
  let D := max 1 (4 * ((m:ℝ)+1) * (1-r))
  obtain ⟨b,hb,hr,hd⟩ := select_degree (D := D) m rad.radius.1
    (le_max_left _ _) (le_max_right _ _)
  let A := (((m-j:ℕ):ℝ)+1)^2
  have h := kernel_rim dim rad rule hw hv hp active zeros hj hb
  apply le_of_mul_le_mul_right _ (show 0 < ((m:ℝ)+1)^2 by positivity)
  calc
    A * ((m:ℝ)+1)^2 ≤ A * (((b:ℝ)+1)^2 * D^2) :=
      mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ ≤ 2 * (A * r^(2*b) * ((b:ℝ)+1)^2) * D^2 := by
      have hn : 0 ≤ A * ((b:ℝ)+1)^2 * D^2 := by unfold A; positivity
      linarith only [mul_le_mul_of_nonneg_right hr hn]
    _ ≤ 2 * (Fintype.card ι * ((m:ℝ)+1)^2) * D^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) (sq_nonneg _)
    _ = _ := by unfold D; ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
