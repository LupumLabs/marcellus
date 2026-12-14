import Navier.Stokes3Analytic.Gluing
import Navier.Stokes3Analytic.Trace
import Mathlib.Analysis.Real.Pi.Bounds

/-! Lattice invariance and the gap embedding.

A field is `Λ`-supported for an additive subgroup `Λ` of the integer modes when it vanishes off
`Λ`. Sums, scalar multiples, the Leray projector, the heat action, `B`, the pressure and the
coefficientwise integrals preserve support, hence so does the mild map. A mild solution with
supported datum and forcing is supported: its off-lattice part is bounded by the Duhamel
difference against its restriction to `Λ`, and the restart estimate on short pieces forces
it to vanish. If every nonzero `l ∈ Λ` has `|kappa l| ≥ k0`, a supported mean-zero field has
`A_0 ≤ e^(-ρ k0) A_ρ`, which gives the `gap` and `real_gap` multiplier rows of the bridge.
The fixture lattice `K Z^3` of `support.rs` has gap `(2π)^2 361/900`. -/

namespace Navier.Stokes3Analytic.Lattice

open Set MeasureTheory Filter Topology Bilinear Mild Local Pressure

/-! ### Supported fields -/

/-- `z` vanishes off `Λ`. -/
def Supported {E : Type*} [Zero E] (Λ : AddSubgroup Mode) (z : Mode → E) : Prop :=
  ∀ l, l ∉ Λ → z l = 0

variable {Λ : AddSubgroup Mode}

theorem supported_zero {E : Type*} [Zero E] : Supported Λ (0 : Mode → E) := fun _ _ => rfl

theorem Supported.add {E : Type*} [AddZeroClass E] {z w : Mode → E} (hz : Supported Λ z)
    (hw : Supported Λ w) : Supported Λ (z + w) := fun l hl => by
  rw [Pi.add_apply, hz l hl, hw l hl, add_zero]

theorem Supported.sub {E : Type*} [AddGroup E] {z w : Mode → E} (hz : Supported Λ z)
    (hw : Supported Λ w) : Supported Λ (z - w) := fun l hl => by
  rw [Pi.sub_apply, hz l hl, hw l hl, sub_zero]

theorem Supported.smul {R E : Type*} [Zero E] [SMulZeroClass R E] (c : R) {z : Mode → E}
    (hz : Supported Λ z) : Supported Λ (c • z) := fun l hl => by
  rw [Pi.smul_apply, hz l hl, smul_zero]

theorem leray_zero (L : Lengths) (l : Mode) : leray L l 0 = 0 := by simp [leray]

theorem supported_leray (L : Lengths) {z : Coeff} (hz : Supported Λ z) :
    Supported Λ (fun l => leray L l (z l)) := fun l hl => by
  simp only [hz l hl, leray_zero]

theorem supported_S (nu t : ℝ) (L : Lengths) {z : Coeff} (hz : Supported Λ z) :
    Supported Λ (S nu t L z) := fun l hl => by
  simp only [S, hz l hl, smul_zero]

/-- Off `Λ`, one of `l - m`, `m` is off `Λ`. -/
theorem split_not_mem {l : Mode} (hl : l ∉ Λ) (m : Mode) (hm : m ∈ Λ) : l - m ∉ Λ := fun h =>
  hl (by simpa using Λ.add_mem h hm)

theorem dot_zero (L : Lengths) (l : Mode) : dot L l 0 = 0 := by simp [dot]

theorem term_eq_zero (L : Lengths) {a b : Coeff} (ha : Supported Λ a) (hb : Supported Λ b)
    {l : Mode} (hl : l ∉ Λ) (m : Mode) : term L a b l m = 0 := by
  by_cases hm : m ∈ Λ
  · simp [term, ha _ (split_not_mem hl m hm), dot_zero]
  · simp [term, hb m hm]

/-- `B a b` is supported for supported `a`, `b`; no summability is needed. -/
theorem supported_B (L : Lengths) {a b : Coeff} (ha : Supported Λ a) (hb : Supported Λ b) :
    Supported Λ (B L a b) := fun l hl => by
  simp only [B, convolve, term_eq_zero L ha hb hl, tsum_zero, leray_zero]

/-- The pressure of supported `a`, `b` is supported. -/
theorem supported_pressure (L : Lengths) {a b : Coeff} (ha : Supported Λ a)
    (hb : Supported Λ b) : Supported Λ (pressure L a b) := fun l hl => by
  have zero : ∀ m, pair L a b l m = 0 := fun m => by
    by_cases hm : m ∈ Λ
    · simp [pair, ha _ (split_not_mem hl m hm), dot_zero]
    · simp [pair, hb m hm, dot_zero]
  simp only [pressure, zero, tsum_zero, neg_zero, zero_div]

theorem supported_forcing (nu : ℝ) (L : Lengths) {g : ℝ → Coeff} {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ s ∈ Icc 0 t, Supported Λ (g s)) : Supported Λ (forcing nu L g t) := fun l hl => by
  change ∫ s in (0 : ℝ)..t, (heat nu (t - s) L l : ℂ) • g s l = 0
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : EuclideanSpace ℂ (Fin 3))) fun s hs => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le ht] at hs
  simp only [hg s hs l hl, smul_zero]

theorem supported_duhamel (nu : ℝ) (L : Lengths) {a b : ℝ → Coeff} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s ∈ Icc 0 t, Supported Λ (a s)) (hb : ∀ s ∈ Icc 0 t, Supported Λ (b s)) :
    Supported Λ (duhamel nu L a b t) := fun l hl => by
  change ∫ s in (0 : ℝ)..t, (heat nu (t - s) L l : ℂ) • B L (a s) (b s) l = 0
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : EuclideanSpace ℂ (Fin 3))) fun s hs => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le ht] at hs
  simp only [supported_B L (ha s hs) (hb s hs) l hl, smul_zero]

/-- The mild map preserves support. -/
theorem supported_mild (nu : ℝ) (L : Lengths) {u0 : Coeff} {g u : ℝ → Coeff} {t : ℝ}
    (ht : 0 ≤ t) (h0 : Supported Λ u0) (hg : ∀ s ∈ Icc 0 t, Supported Λ (g s))
    (hu : ∀ s ∈ Icc 0 t, Supported Λ (u s)) : Supported Λ (mild nu L u0 g u t) :=
  ((supported_S nu t L h0).add (supported_forcing nu L ht hg)).sub
    (supported_duhamel nu L ht hu hu)

/-! ### The gap embedding -/

/-- Termwise `w_0 |z| ≤ e^(-ρ k0) w_ρ |z|` off the mean mode on `Λ`, summed. -/
theorem gap_tsum {E : Type*} [SeminormedAddCommGroup E] {ρ k0 : ℝ} {L : Lengths}
    {z : Mode → E} (radius : 0 ≤ ρ) (support : Supported Λ z) (mean : z 0 = 0)
    (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (finite : Summable fun l => weight ρ L l * ‖z l‖) :
    (Summable fun l => weight 0 L l * ‖z l‖) ∧
      ∑' l, weight 0 L l * ‖z l‖ ≤ Real.exp (-(ρ * k0)) * ∑' l, weight ρ L l * ‖z l‖ := by
  have term : ∀ l, weight 0 L l * ‖z l‖ ≤ Real.exp (-(ρ * k0)) * (weight ρ L l * ‖z l‖) := by
    intro l
    by_cases zero : z l = 0
    · simp [zero]
    have member : l ∈ Λ := by
      by_contra h
      exact zero (support l h)
    have nonzero : l ≠ 0 := by
      rintro rfl
      exact zero mean
    have one : 1 ≤ Real.exp (-(ρ * k0)) * weight ρ L l := by
      rw [weight, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [gap l member nonzero])
    rw [Trace.weight_zero, one_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) one
  have summable := (finite.mul_left (Real.exp (-(ρ * k0)))).of_nonneg_of_le
    (fun l => mul_nonneg (weight_pos 0 L l).le (norm_nonneg _)) term
  exact ⟨summable, (summable.tsum_le_tsum term (finite.mul_left _)).trans_eq tsum_mul_left⟩

/-- The gap embedding: a `Λ`-supported mean-zero field with `A_ρ` finite has `A_0` finite and
`A_0 ≤ e^(-ρ k0) A_ρ` when every nonzero `l ∈ Λ` has `|kappa l| ≥ k0`. -/
theorem gap_embedding {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ)
    (support : Supported Λ z) (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖)
    (finite : InX ρ L z) :
    InX 0 L z ∧ normRho 0 L z ≤ Real.exp (-(ρ * k0)) * normRho ρ L z :=
  gap_tsum radius support mean gap finite

/-- The scalar gap embedding, for `normS` as on the pressure. -/
theorem gap_embedding_scalar {ρ k0 : ℝ} {L : Lengths} {z : Scalar} (radius : 0 ≤ ρ)
    (support : Supported Λ z) (mean : z 0 = 0) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖)
    (finite : InS ρ L z) :
    InS 0 L z ∧ normS 0 L z ≤ Real.exp (-(ρ * k0)) * normS ρ L z :=
  gap_tsum radius support mean gap finite

/-! ### Restriction to the lattice -/

/-- The restriction of `z` to `Λ`. -/
noncomputable def restrict (Λ : AddSubgroup Mode) (z : Coeff) : Coeff :=
  (Λ : Set Mode).indicator z

theorem restrict_supported (z : Coeff) : Supported Λ (restrict Λ z) := fun _ hl =>
  Set.indicator_of_notMem hl z

theorem norm_restrict_le (z : Coeff) (l : Mode) : ‖restrict Λ z l‖ ≤ ‖z l‖ :=
  norm_indicator_le_norm_self z l

theorem restrict_sub (z w : Coeff) : restrict Λ (z - w) = restrict Λ z - restrict Λ w := by
  funext l
  by_cases h : l ∈ (Λ : Set Mode) <;> simp [restrict, h]

theorem restrict_solenoidal {L : Lengths} {z : Coeff} (sol : Solenoidal L z) :
    Solenoidal L (restrict Λ z) := fun l => by
  by_cases h : l ∈ (Λ : Set Mode)
  · rw [restrict, Set.indicator_of_mem h]
    exact sol l
  · simp [restrict, Set.indicator_of_notMem h]

theorem pathIn_restrict {ρ δ : ℝ} {L : Lengths} {u : ℝ → Coeff} (pu : PathIn ρ L δ u) :
    PathIn ρ L δ (fun s => restrict Λ (u s)) := by
  have member : ∀ s ∈ Icc 0 δ, InX ρ L (restrict Λ (u s)) := fun s hs =>
    (inX_of_norm_le (pu.inX hs) (norm_restrict_le _)).1
  refine pathIn_of_lift member ?_
  have cu := PathIn.continuousOn_lift pu
  rw [Metric.continuousOn_iff] at cu ⊢
  intro t ht ε hε
  obtain ⟨η, hη, near⟩ := cu t ht ε hε
  refine ⟨η, hη, fun s hs hst => ?_⟩
  have close := near s hs hst
  rw [dist_lift (pu.inX hs) (pu.inX ht)] at close
  rw [dist_lift (member s hs) (member t ht), ← restrict_sub]
  exact (inX_of_norm_le ((pu.inX hs).sub (pu.inX ht)) (norm_restrict_le _)).2.trans_lt close

/-- The off-lattice part of a mild solution with supported datum and forcing is bounded by the
Duhamel difference against its restriction `v`. -/
theorem off_le {nu ρ δ M : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff} (viscous : 0 < nu)
    (adm_u : Admissible ρ L δ M M u u)
    (adm_v : Admissible ρ L δ M M (fun s => restrict Λ (u s)) (fun s => restrict Λ (u s)))
    (h0 : Supported Λ u0) (hg : ∀ s ∈ Icc 0 δ, Supported Λ (g s))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    normRho ρ L (u t - restrict Λ (u t)) ≤ normRho ρ L
      (duhamel nu L (fun s => restrict Λ (u s)) (fun s => restrict Λ (u s)) t -
        duhamel nu L u u t) := by
  set v : ℝ → Coeff := fun s => restrict Λ (u s)
  refine (inX_of_norm_le ((adm_v.duhamel_bound viscous ht).1.sub
    (adm_u.duhamel_bound viscous ht).1) fun l => ?_).2
  by_cases h : l ∈ (Λ : Set Mode)
  · simp [restrict, Set.indicator_of_mem h]
  · have zero : mild nu L u0 g v t l = 0 := supported_mild nu L ht.1 h0
      (fun s hs => hg s ⟨hs.1, hs.2.trans ht.2⟩) (fun s _ => restrict_supported (u s)) l h
    have key : (u t - restrict Λ (u t)) l = (duhamel nu L v v t - duhamel nu L u u t) l := by
      rw [← mild_sub nu L u0 g u v t, Pi.sub_apply, Pi.sub_apply, ← eu t ht, zero, sub_zero,
        restrict, Set.indicator_of_notMem h, sub_zero]
    rw [key]

/-! ### Lattice invariance -/

/-- Restart estimate for the off-lattice part: if `u` is supported on `[0, a]` and
`2 M J_(δ - a) < 1`, it is supported on `[0, δ]`. -/
theorem supported_step {nu ρ δ M a : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (pu : PathIn ρ L δ u)
    (su : ∀ s ∈ Icc 0 δ, Solenoidal L (u s)) (bu : ∀ s ∈ Icc 0 δ, normRho ρ L (u s) ≤ M)
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) (h0 : Supported Λ u0)
    (hg : ∀ s ∈ Icc 0 δ, Supported Λ (g s)) (ha : 0 ≤ a) (had : a ≤ δ)
    (agree : ∀ s ∈ Icc 0 a, restrict Λ (u s) = u s) (small : 2 * M * J nu (δ - a) < 1) :
    ∀ t ∈ Icc 0 δ, restrict Λ (u t) = u t := by
  intro t ht
  set v : ℝ → Coeff := fun s => restrict Λ (u s) with v_def
  have pv : PathIn ρ L δ v := pathIn_restrict pu
  have M_nonneg : 0 ≤ M := (normRho_nonneg ρ L _).trans (bu a ⟨ha, had⟩)
  have bv : ∀ s ∈ Icc 0 δ, normRho ρ L (v s) ≤ M := fun s hs =>
    (inX_of_norm_le (pu.inX hs) (norm_restrict_le _)).2.trans (bu s hs)
  have adm_u : Admissible ρ L δ M M u u := ⟨radius, pu, pu, su, bu, bu⟩
  have adm_v : Admissible ρ L δ M M v v :=
    ⟨radius, pv, pv, fun s hs => restrict_solenoidal (su s hs), bv, bv⟩
  let yu : C(Icc (0 : ℝ) δ, Seq) :=
    ⟨fun s => lift ρ L (u s), continuousOn_iff_continuous_restrict.mp (PathIn.continuousOn_lift pu)⟩
  let yv : C(Icc (0 : ℝ) δ, Seq) :=
    ⟨fun s => lift ρ L (v s), continuousOn_iff_continuous_restrict.mp (PathIn.continuousOn_lift pv)⟩
  set D := dist yu yv with D_def
  have D_nonneg : 0 ≤ D := dist_nonneg
  set K := 2 * M * J nu (δ - a) with K_def
  have K_nonneg : 0 ≤ K := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have close : ∀ s ∈ Icc 0 δ, normRho ρ L (v s - u s) ≤ D := fun s hs => by
    rw [normRho_sub_comm, ← dist_lift (pu.inX hs) (pv.inX hs)]
    exact ContinuousMap.dist_apply_le_dist (f := yu) (g := yv) ⟨s, hs⟩
  have each : ∀ s ∈ Icc 0 δ, normRho ρ L (u s - v s) ≤ K * D := by
    intro s hs
    rcases le_total s a with early | late
    · rw [show v s = u s from agree s ⟨hs.1, early⟩, sub_self, normRho_zero]
      exact mul_nonneg K_nonneg D_nonneg
    · refine (off_le viscous adm_u adm_v h0 hg eu hs).trans ?_
      refine (duhamel_lipschitz_late viscous adm_v adm_u close agree ha late hs.2).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (J_mono viscous (by linarith [hs.2])) (by linarith)) D_nonneg
  have whole : D ≤ K * D := (ContinuousMap.dist_le (mul_nonneg K_nonneg D_nonneg)).mpr fun s => by
    change dist (lift ρ L (u s)) (lift ρ L (v s)) ≤ _
    rw [dist_lift (pu.inX s.2) (pv.inX s.2)]
    exact each s s.2
  have D_zero : D ≤ 0 := by nlinarith
  have vanish : normRho ρ L (u t - v t) = 0 :=
    le_antisymm ((each t ht).trans (mul_nonpos_of_nonneg_of_nonpos K_nonneg D_zero))
      (normRho_nonneg ρ L _)
  exact (sub_eq_zero.mp ((normRho_eq_zero_iff ((pu.inX ht).sub (pv.inX ht))).mp vanish)).symm

/-- Lattice invariance of mild solutions: a continuous solenoidal mild solution on `[0, T]`
bounded by `M`, with `Λ`-supported datum and forcing, is `Λ`-supported on `[0, T]`. The
restart estimate is chained over steps of length `e ν / (8 (M + 1)^2)`. -/
theorem supported_of_mild {nu ρ T M : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (pu : PathIn ρ L T u)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (bu : ∀ s ∈ Icc 0 T, normRho ρ L (u s) ≤ M)
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t) (h0 : Supported Λ u0)
    (hg : ∀ s ∈ Icc 0 T, Supported Λ (g s)) : ∀ t ∈ Icc 0 T, Supported Λ (u t) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have M_nonneg : 0 ≤ M := (normRho_nonneg ρ L _).trans (bu 0 ⟨le_rfl, hT⟩)
  set η := Real.exp 1 * nu / (8 * (M + 1) ^ 2) with η_def
  have hη : 0 < η := by positivity
  have Jη : J nu η = 1 / (2 * (M + 1)) := by
    unfold J
    have : M + 1 ≠ 0 := by linarith
    rw [show 2 * η / (Real.exp 1 * nu) = (1 / (2 * (M + 1))) ^ 2 by
      rw [η_def]
      field_simp
      ring]
    exact Real.sqrt_sq (by positivity)
  have small : 2 * M * J nu η < 1 := by
    rw [Jη, mul_one_div, div_lt_one (by positivity)]
    linarith
  have inside : ∀ {b : ℝ}, b ≤ T → ∀ s ∈ Icc 0 b, s ∈ Icc 0 T := fun h s hs => ⟨hs.1, hs.2.trans h⟩
  have claim : ∀ n : ℕ, ∀ s ∈ Icc 0 (min (n * η) T), restrict Λ (u s) = u s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [Nat.cast_zero, zero_mul, min_eq_left hT] at hs
      have at_zero : u 0 = u0 := by rw [eu 0 ⟨le_rfl, hT⟩, Gluing.mild_zero]
      rw [le_antisymm hs.2 hs.1, at_zero]
      funext l
      by_cases h : l ∈ (Λ : Set Mode)
      · rw [restrict, Set.indicator_of_mem h]
      · rw [restrict, Set.indicator_of_notMem h, h0 l h]
    | succ n ih =>
      have hb : min (((n + 1 : ℕ) : ℝ) * η) T ≤ T := min_le_right _ _
      have ha : 0 ≤ min ((n : ℝ) * η) T := le_min (by positivity) hT
      have hab : min ((n : ℝ) * η) T ≤ min (((n + 1 : ℕ) : ℝ) * η) T :=
        min_le_min (by push_cast; linarith) le_rfl
      have gap : min (((n + 1 : ℕ) : ℝ) * η) T - min ((n : ℝ) * η) T ≤ η := by
        have : min (((n + 1 : ℕ) : ℝ) * η) T ≤ min ((n : ℝ) * η) T + η := by
          rw [← min_add_add_right]
          exact min_le_min (by push_cast; linarith) (by linarith)
        linarith
      have small' : 2 * M * J nu (min (((n + 1 : ℕ) : ℝ) * η) T - min ((n : ℝ) * η) T) < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (J_mono viscous gap) (by linarith)) small
      exact supported_step viscous radius (PathIn.mono pu hb) (fun s hs => su s (inside hb s hs))
        (fun s hs => bu s (inside hb s hs)) (fun s hs => eu s (inside hb s hs)) h0
        (fun s hs => hg s (inside hb s hs)) ha hab ih small'
  obtain ⟨n, hn⟩ := exists_nat_ge (T / η)
  have cover : T ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hn
  rw [← claim n t (by rwa [min_eq_right cover])]
  exact restrict_supported (u t)

/-- `Gluing.Solves` with `Λ`-supported datum and forcing is `Λ`-supported on `[0, T]`. -/
theorem solves_supported {nu ρ T M : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (sol : Gluing.Solves nu ρ L M u0 g T u)
    (h0 : Supported Λ u0) (hg : ∀ s ∈ Icc 0 T, Supported Λ (g s)) :
    ∀ t ∈ Icc 0 T, Supported Λ (u t) :=
  supported_of_mild viscous radius sol.1 (fun s hs => (sol.2 s hs).2.2.1)
    (fun s hs => (sol.2 s hs).2.2.2.1) (fun s hs => (sol.2 s hs).2.2.2.2) h0 hg

/-- The Banach fixed point of the local problem is `Λ`-supported for supported data. -/
theorem lattice_invariance (p : Problem) (h0 : Supported Λ p.u0)
    (hg : ∀ s ∈ Icc 0 p.δ, Supported Λ (p.g s)) : ∀ t ∈ Icc 0 p.δ, Supported Λ (p.solution t) :=
  supported_of_mild p.viscous p.radius p.solution_spec.1
    (fun s hs => (p.solution_spec.2 s hs).2.2.1) (fun s hs => (p.solution_spec.2 s hs).2.2.2.1)
    (fun s hs => (p.solution_spec.2 s hs).2.2.2.2) h0 hg

/-! ### The gap rows of the bridge -/

open Trace in
/-- `bridge_of` with the multiplier bound stated against `R = A_ρ(u - v)` directly. -/
theorem bridge_radius {nu ρ Pm q : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (multiplier : normS 0 L (pressure L u u - pressure L v v) ≤
      Pm * normRho 0 L v * normRho ρ L (u - v) + q * normRho ρ L (u - v) ^ 2) :
    ‖traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        Pm * normRho 0 L v * normRho ρ L (u - v) + q * normRho ρ L (u - v) ^ 2) := by
  have split : traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f) =
      viscous nu L P (u - v) + (pressureTraction L P (pressure L u u + f) -
        pressureTraction L P (pressure L v v + f)) := by
    rw [traction, traction, ← viscous_sub P viscosity radius finite_u finite_v solenoidal_u
      solenoidal_v]
    abel
  have vis := viscous_trace_le P viscosity radius (finite_u.sub finite_v)
    (solenoidal_sub solenoidal_u solenoidal_v)
  have pre := pressure_trace_le P (inX_zero radius.le finite_u) (inX_zero radius.le finite_v)
    forcing
  have := mul_le_mul_of_nonneg_left multiplier P.area_nonneg
  rw [split]
  refine (norm_add_le _ _).trans ?_
  nlinarith

/-- The gap embedding of the velocity difference: `A_0(u - v) ≤ β A_ρ(u - v)`. -/
theorem difference_gap {ρ k0 : ℝ} {L : Lengths} {u v : Coeff} (radius : 0 ≤ ρ)
    (finite_u : InX ρ L u) (finite_v : InX ρ L v) (support_u : Supported Λ u)
    (support_v : Supported Λ v) (mean_u : MeanZero u) (mean_v : MeanZero v)
    (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) :
    normRho 0 L (u - v) ≤ Real.exp (-(ρ * k0)) * normRho ρ L (u - v) :=
  (gap_embedding radius (support_u.sub support_v) (meanZero_sub mean_u mean_v) gap
    (finite_u.sub finite_v)).2

theorem gap_square {A0 R V β Pm q : ℝ} (hA : 0 ≤ A0) (hV : 0 ≤ V) (hP : 0 ≤ Pm) (hq : 0 ≤ q)
    (embed : A0 ≤ β * R) :
    Pm * V * A0 + q * A0 ^ 2 ≤ Pm * β * V * R + q * β ^ 2 * R ^ 2 := by
  have sq : A0 ^ 2 ≤ (β * R) ^ 2 := pow_le_pow_left₀ hA embed 2
  have := mul_le_mul_of_nonneg_left embed (mul_nonneg hP hV)
  have := mul_le_mul_of_nonneg_left sq hq
  nlinarith

open Trace in
/-- The Rust `gap` row, `(Pm, q) = (2 β, β^2)`, `β = e^(-ρ k0)`: for `Λ`-supported mean-zero
solenoidal `u`, `v` with finite `A_ρ`, `ρ > 0`, and gap `k0` on `Λ`,
`‖traction u - traction v‖ ≤ area (ν/(e ρ) R + 2 β V0 R + β^2 R^2)`. -/
theorem bridge_gap {nu ρ k0 : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (support_u : Supported Λ u) (support_v : Supported Λ v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) :
    ‖traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        2 * Real.exp (-(ρ * k0)) * normRho 0 L v * normRho ρ L (u - v) +
          Real.exp (-(ρ * k0)) ^ 2 * normRho ρ L (u - v) ^ 2) :=
  bridge_radius P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v
    ((pressure_sub_le le_rfl (inX_zero radius.le finite_u) (inX_zero radius.le finite_v)).trans
      (by
        have := gap_square (Pm := 2) (q := 1) (normRho_nonneg 0 L (u - v))
          (normRho_nonneg 0 L v) zero_le_two zero_le_one
          (difference_gap radius.le finite_u finite_v support_u support_v mean_u mean_v gap)
        linarith))

open Trace in
/-- The Rust `real_gap` row, `(Pm, q) = (β, β^2 / 2)`, for real, `Λ`-supported, mean-zero,
solenoidal `u`, `v`. -/
theorem bridge_real_gap {nu ρ k0 : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (real_u : IsReal u) (real_v : IsReal v)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (support_u : Supported Λ u) (support_v : Supported Λ v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) :
    ‖traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        Real.exp (-(ρ * k0)) * normRho 0 L v * normRho ρ L (u - v) +
          Real.exp (-(ρ * k0)) ^ 2 / 2 * normRho ρ L (u - v) ^ 2) :=
  bridge_radius P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v
    ((pressure_sub_le_real le_rfl (inX_zero radius.le finite_u) (inX_zero radius.le finite_v)
      real_u real_v solenoidal_u solenoidal_v mean_u mean_v).trans (by
        have := gap_square (Pm := 1) (q := 1 / 2) (normRho_nonneg 0 L (u - v))
          (normRho_nonneg 0 L v) zero_le_one (by norm_num)
          (difference_gap radius.le finite_u finite_v support_u support_v mean_u mean_v gap)
        linarith))

/-! ### The fixture lattice -/

/-- The lattice `K Z^3` of an integer matrix. -/
def latticeOf (K : Matrix (Fin 3) (Fin 3) ℤ) : AddSubgroup Mode :=
  (LinearMap.range (Matrix.mulVecLin K)).toAddSubgroup

theorem mem_latticeOf {K : Matrix (Fin 3) (Fin 3) ℤ} {l : Mode} :
    l ∈ latticeOf K ↔ ∃ m, K.mulVec m = l := by
  simp [latticeOf]

/-- `K` of `support.rs`, with the fixture frequencies `(1,1,1)`, `(1,-1,2)`, `(2,1,-1)` as
columns. -/
def fixtureK : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 2; 1, -1, 1; 1, 2, -1]

/-- The fixture lattice `Λ_K = K Z^3`. -/
def fixtureLattice : AddSubgroup Mode := latticeOf fixtureK

theorem fixtureK_det : fixtureK.det = 7 := by
  simp [fixtureK, Matrix.det_fin_three]

/-- `adj K` as in `support.rs`; membership is `7 ∣ adj K l` componentwise. -/
theorem fixtureK_adjugate : fixtureK.adjugate = !![-1, 5, 3; 2, -3, 1; 3, -1, -2] := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fixtureK]

theorem fixture_modes : (![1, 1, 1] : Mode) ∈ fixtureLattice ∧
    (![1, -1, 2] : Mode) ∈ fixtureLattice ∧ (![2, 1, -1] : Mode) ∈ fixtureLattice := by
  refine ⟨mem_latticeOf.mpr ⟨![1, 0, 0], ?_⟩, mem_latticeOf.mpr ⟨![0, 1, 0], ?_⟩,
    mem_latticeOf.mpr ⟨![0, 0, 1], ?_⟩⟩ <;>
  · ext i
    fin_cases i <;> simp [fixtureK, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The sine pairs: the negated fixture modes are lattice points. -/
theorem fixture_modes_neg : -(![1, 1, 1] : Mode) ∈ fixtureLattice ∧
    -(![1, -1, 2] : Mode) ∈ fixtureLattice ∧ -(![2, 1, -1] : Mode) ∈ fixtureLattice :=
  ⟨neg_mem fixture_modes.1, neg_mem fixture_modes.2.1, neg_mem fixture_modes.2.2⟩

/-- The integer gap: `225 l_1^2 + 100 l_2^2 + 36 l_3^2 ≥ 361` on nonzero lattice points, by
bounding the box and solving `K m = l` in each of its 63 points with `omega`. -/
theorem fixture_form {l : Mode} (member : l ∈ fixtureLattice) (nonzero : l ≠ 0) :
    361 ≤ 225 * l 0 ^ 2 + 100 * l 1 ^ 2 + 36 * l 2 ^ 2 := by
  obtain ⟨m, hm⟩ := mem_latticeOf.mp member
  have entry : ∀ i, l i = ∑ j, fixtureK i j * m j := fun i => by
    rw [← hm]
    rfl
  have h0 : l 0 = m 0 + m 1 + 2 * m 2 := by
    rw [entry]
    simp [fixtureK, Fin.sum_univ_three]
  have h1 : l 1 = m 0 - m 1 + m 2 := by
    rw [entry]
    simp [fixtureK, Fin.sum_univ_three]
    ring
  have h2 : l 2 = m 0 + 2 * m 1 - m 2 := by
    rw [entry]
    simp [fixtureK, Fin.sum_univ_three]
    ring
  have ne : ¬(l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0) := fun ⟨a, b, c⟩ =>
    nonzero (funext fun i => by fin_cases i <;> assumption)
  clear hm entry member nonzero
  by_contra! small
  generalize l 0 = a at *
  generalize l 1 = b at *
  generalize l 2 = c at *
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg c]
  have hc : -3 ≤ c ∧ c ≤ 3 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

/-- The fixture periods `L = (2, 3, 5)`. -/
noncomputable def fixtureLengths : Lengths := ⟨![2, 3, 5], fun i => by fin_cases i <;> norm_num⟩

/-- `|kappa l|^2 = (2π)^2 (l_1^2/4 + l_2^2/9 + l_3^2/25)` on the fixture periods. -/
theorem fixture_norm_sq (l : Mode) : ‖kappa fixtureLengths l‖ ^ 2 =
    (2 * Real.pi) ^ 2 * ((l 0 : ℝ) ^ 2 / 4 + (l 1 : ℝ) ^ 2 / 9 + (l 2 : ℝ) ^ 2 / 25) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, kappa_apply, Real.norm_eq_abs, sq_abs, fixtureLengths]
  simp
  ring

/-- The fixture gap `|kappa l|^2 ≥ (2π)^2 361/900`, i.e. `k0 = 19π/15`, on nonzero `l ∈ Λ_K`. -/
theorem fixture_gap {l : Mode} (member : l ∈ fixtureLattice) (nonzero : l ≠ 0) :
    19 * Real.pi / 15 ≤ ‖kappa fixtureLengths l‖ := by
  have form : (361 : ℝ) ≤ 225 * (l 0 : ℝ) ^ 2 + 100 * (l 1 : ℝ) ^ 2 + 36 * (l 2 : ℝ) ^ 2 := by
    exact_mod_cast fixture_form member nonzero
  have square : (19 * Real.pi / 15) ^ 2 ≤ ‖kappa fixtureLengths l‖ ^ 2 := by
    rw [fixture_norm_sq]
    have pi_sq := sq_nonneg Real.pi
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp square

/-- The Rust exact `beta` before dyadic rounding: `1 / T_8(x)`, `x = 2 (333/106) (1/50) (19/30)`,
with `T_8` the order-8 Taylor sum. Rust takes `rho` and the order as parameters; `rho = 1/50`
and order 8 are the arguments of the `pressure/tests.rs` call site
`gap_factor_is_rounded_to_an_operand`. -/
noncomputable def fixtureBetaExact : ℝ :=
  (∑ i ∈ Finset.range 8, (2109 / 26500 : ℝ) ^ i / i.factorial)⁻¹

/-- `β = e^(-19π/750) ≤ 1 / T_8(x)`, the Rust value before rounding up, from `π > 3.141592`. -/
theorem fixture_beta_le : Real.exp (-(19 * Real.pi / 750)) ≤ fixtureBetaExact := by
  rw [Real.exp_neg, fixtureBetaExact]
  have positive : 0 < ∑ i ∈ Finset.range 8, (2109 / 26500 : ℝ) ^ i / i.factorial :=
    Finset.sum_pos (fun i _ => by positivity) (by simp)
  refine inv_anti₀ positive ((Real.sum_le_exp_of_nonneg (by norm_num) 8).trans ?_)
  exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_d6])

/-- `β < 0.92350`. -/
theorem fixture_beta_lt : Real.exp (-(19 * Real.pi / 750)) < 92350 / 100000 := by
  refine fixture_beta_le.trans_lt ?_
  rw [fixtureBetaExact]
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The fixture gap embedding at `ρ = 1/50`: `A_0 ≤ e^(-19π/750) A_(1/50)` for
`Λ_K`-supported mean-zero fields. -/
theorem fixture_gap_embedding {z : Coeff} (support : Supported fixtureLattice z)
    (mean : MeanZero z) (finite : InX (1 / 50) fixtureLengths z) :
    normRho 0 fixtureLengths z ≤
      Real.exp (-(19 * Real.pi / 750)) * normRho (1 / 50) fixtureLengths z := by
  have := (gap_embedding (by norm_num) support mean (fun l hl h => fixture_gap hl h) finite).2
  rwa [show (1 / 50 : ℝ) * (19 * Real.pi / 15) = 19 * Real.pi / 750 by ring] at this

theorem fixture_gap_attained_sq :
    ‖kappa fixtureLengths ![1, 1, 1]‖ ^ 2 = (19 * Real.pi / 15) ^ 2 := by
  rw [fixture_norm_sq]
  simp
  ring

/-- The gap is attained at `(1, 1, 1)`. -/
theorem fixture_gap_attained : ‖kappa fixtureLengths ![1, 1, 1]‖ = 19 * Real.pi / 15 :=
  (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp fixture_gap_attained_sq

open Trace in
/-- The fixture `gap` row at `ρ = 1/50`: `(Pm, q) = (2 β, β^2)`, `β = e^(-19π/750)`. -/
theorem fixture_bridge_gap {nu : ℝ} (P : Patch) {u v : Coeff} {f : Scalar} (viscosity : 0 ≤ nu)
    (finite_u : InX (1 / 50) fixtureLengths u) (finite_v : InX (1 / 50) fixtureLengths v)
    (forcing : InS 0 fixtureLengths f) (solenoidal_u : Solenoidal fixtureLengths u)
    (solenoidal_v : Solenoidal fixtureLengths v) (support_u : Supported fixtureLattice u)
    (support_v : Supported fixtureLattice v) (mean_u : MeanZero u) (mean_v : MeanZero v) :
    ‖traction nu fixtureLengths P u (pressure fixtureLengths u u + f) -
        traction nu fixtureLengths P v (pressure fixtureLengths v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * (1 / 50)) * normRho (1 / 50) fixtureLengths (u - v) +
        2 * Real.exp (-(19 * Real.pi / 750)) * normRho 0 fixtureLengths v *
          normRho (1 / 50) fixtureLengths (u - v) +
        Real.exp (-(19 * Real.pi / 750)) ^ 2 * normRho (1 / 50) fixtureLengths (u - v) ^ 2) := by
  have := bridge_gap P viscosity (by norm_num) finite_u finite_v forcing solenoidal_u
    solenoidal_v support_u support_v mean_u mean_v fun l hl h => fixture_gap hl h
  rwa [show (1 / 50 : ℝ) * (19 * Real.pi / 15) = 19 * Real.pi / 750 by ring] at this

open Trace in
/-- The fixture `real_gap` row at `ρ = 1/50`: `(Pm, q) = (β, β^2 / 2)`, `β = e^(-19π/750)`. -/
theorem fixture_bridge_real_gap {nu : ℝ} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (finite_u : InX (1 / 50) fixtureLengths u)
    (finite_v : InX (1 / 50) fixtureLengths v) (forcing : InS 0 fixtureLengths f)
    (real_u : IsReal u) (real_v : IsReal v) (solenoidal_u : Solenoidal fixtureLengths u)
    (solenoidal_v : Solenoidal fixtureLengths v) (support_u : Supported fixtureLattice u)
    (support_v : Supported fixtureLattice v) (mean_u : MeanZero u) (mean_v : MeanZero v) :
    ‖traction nu fixtureLengths P u (pressure fixtureLengths u u + f) -
        traction nu fixtureLengths P v (pressure fixtureLengths v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * (1 / 50)) * normRho (1 / 50) fixtureLengths (u - v) +
        Real.exp (-(19 * Real.pi / 750)) * normRho 0 fixtureLengths v *
          normRho (1 / 50) fixtureLengths (u - v) +
        Real.exp (-(19 * Real.pi / 750)) ^ 2 / 2 * normRho (1 / 50) fixtureLengths (u - v) ^ 2) := by
  have := bridge_real_gap P viscosity (by norm_num) finite_u finite_v forcing real_u real_v
    solenoidal_u solenoidal_v support_u support_v mean_u mean_v fun l hl h => fixture_gap hl h
  rwa [show (1 / 50 : ℝ) * (19 * Real.pi / 15) = 19 * Real.pi / 750 by ring] at this

end Navier.Stokes3Analytic.Lattice

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_zero

/-- info: 'Navier.Stokes3Analytic.Lattice.Supported.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.Supported.add

/-- info: 'Navier.Stokes3Analytic.Lattice.Supported.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.Supported.sub

/-- info: 'Navier.Stokes3Analytic.Lattice.Supported.smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.Supported.smul

/-- info: 'Navier.Stokes3Analytic.Lattice.split_not_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.split_not_mem

/-- info: 'Navier.Stokes3Analytic.Lattice.leray_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.leray_zero

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_leray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_leray

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_S

/-- info: 'Navier.Stokes3Analytic.Lattice.dot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.dot_zero

/-- info: 'Navier.Stokes3Analytic.Lattice.term_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.term_eq_zero

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_B

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_pressure

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_forcing

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_duhamel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_duhamel

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_mild

/-- info: 'Navier.Stokes3Analytic.Lattice.gap_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.gap_tsum

/-- info: 'Navier.Stokes3Analytic.Lattice.gap_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.gap_embedding

/-- info: 'Navier.Stokes3Analytic.Lattice.gap_embedding_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.gap_embedding_scalar

/-- info: 'Navier.Stokes3Analytic.Lattice.restrict_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.restrict_supported

/-- info: 'Navier.Stokes3Analytic.Lattice.norm_restrict_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.norm_restrict_le

/-- info: 'Navier.Stokes3Analytic.Lattice.restrict_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.restrict_sub

/-- info: 'Navier.Stokes3Analytic.Lattice.restrict_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.restrict_solenoidal

/-- info: 'Navier.Stokes3Analytic.Lattice.pathIn_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.pathIn_restrict

/-- info: 'Navier.Stokes3Analytic.Lattice.off_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.off_le

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_step

/-- info: 'Navier.Stokes3Analytic.Lattice.supported_of_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.supported_of_mild

/-- info: 'Navier.Stokes3Analytic.Lattice.solves_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.solves_supported

/-- info: 'Navier.Stokes3Analytic.Lattice.lattice_invariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.lattice_invariance

/-- info: 'Navier.Stokes3Analytic.Lattice.bridge_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.bridge_radius

/-- info: 'Navier.Stokes3Analytic.Lattice.difference_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.difference_gap

/-- info: 'Navier.Stokes3Analytic.Lattice.gap_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.gap_square

/-- info: 'Navier.Stokes3Analytic.Lattice.bridge_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.bridge_gap

/-- info: 'Navier.Stokes3Analytic.Lattice.bridge_real_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.bridge_real_gap

/-- info: 'Navier.Stokes3Analytic.Lattice.mem_latticeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.mem_latticeOf

/-- info: 'Navier.Stokes3Analytic.Lattice.fixtureK_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixtureK_det

/-- info: 'Navier.Stokes3Analytic.Lattice.fixtureK_adjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixtureK_adjugate

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_modes

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_modes_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_modes_neg

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_form

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_norm_sq

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_gap

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_beta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_beta_le

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_beta_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_beta_lt

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_gap_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_gap_embedding

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_gap_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_gap_attained

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_bridge_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_bridge_gap

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_bridge_real_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_bridge_real_gap

/-- info: 'Navier.Stokes3Analytic.Lattice.fixture_gap_attained_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Lattice.fixture_gap_attained_sq
