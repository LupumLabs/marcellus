import Mhd.Hall.Layer.CellResidual
import Mhd.Hall.Layer.CellFilter
import Mhd.Hall.Layer.Propagation

/-! Transfer to the ideal cell generator without differentiating a rough field. -/

noncomputable section

namespace Mhd.HallLayer.CellLift

open SpectralCut Propagation
open CellFilter (HasEnergy)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : E →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] E} {K : H →L[ℂ] H} {B : E →ₗ[ℂ] E}
  {e δ r g : ℝ}

/-- The time derivative is required only after applying the physical inverse. -/
def WeakFlow (K : H →L[ℂ] H) (g : ℝ) (u : ℝ → H) : Prop :=
  ∀ t, HasDerivAt (fun s ↦ K (u s)) ((Complex.I * (g : ℂ)) • u t) t

/-- The inverse form of midpoint evolution allows rough physical states. -/
def WeakSchedule (K : H →L[ℂ] H) (d : ℕ → ℝ) (u : ℕ → H) : Prop :=
  ∀ n, K (u (n + 1)) - K (u n) =
    (Complex.I * (d n : ℂ)) • ((2 : ℂ)⁻¹ • (u (n + 1) + u n))

def WeakSteps (K : H →L[ℂ] H) (d : ℝ) (u : ℕ → H) : Prop :=
  WeakSchedule K (fun _ ↦ d) u

namespace Compression

variable (h : Compression J P K.toLinearMap B δ)

include h in
theorem initial_energy (he : 0 ≤ e) {x : H} (hx : HasEnergy K x e) :
    √(energy B (P x)) ≤ e := by
  have hb : 0 ≤ energy B (P x) := h.hB.re_inner_nonneg_right _
  rcases hb.eq_or_lt with hz | hz
  · rwa [← hz, Real.sqrt_zero]
  have test := hx (J (B (P x)))
  rw [h.adjoint_right, h.lift_energy] at test
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hz)
  rw [Real.mul_self_sqrt hb]
  exact (Complex.re_le_norm _).trans test

variable [FiniteDimensional ℂ E]

private def restrict (r : ℝ) : H →L[ℂ] E :=
  (low h.hB r).toContinuousLinearMap.comp (P.mkContinuous 1 fun x ↦ by
    rw [one_mul]; exact h.norm_P_le x)

variable (q : CellFilter.Filter K r)

private def residual (x : H) : E :=
  h.restrict r (q.F x) - B (h.restrict r (q.V x))

private theorem estimates (hr : 0 < r) (he : 0 ≤ e) {x : H} (hx : HasEnergy K x e) :
    ‖x - J (h.restrict r (q.V x))‖ ≤ (3 / r + δ) * e ∧
    ‖h.residual q x‖ ≤ δ ^ 2 * r ^ 3 * e := by
  obtain ⟨tail, first, second⟩ := q.bounds x e he hx
  have hd := h.nonneg
  have b₁ := Real.sqrt_le_iff.mpr ⟨he, first⟩
  have b₂ := Real.sqrt_le_iff.mpr ⟨show 0 ≤ r ^ 2 * e by positivity, second⟩
  constructor
  · have avg := (h.poincare (q.F x)).trans (mul_le_mul_of_nonneg_left b₁ hd)
    have cut := (cutoff h.hB hr (P (K (q.F x)))).1.trans
      (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (h.energy_le (q.F x))).trans b₁)
        (by positivity))
    refine (norm_sub_le_norm_sub_add_norm_sub x (q.V x) _).trans ?_
    refine (add_le_add tail ((norm_sub_le_norm_sub_add_norm_sub _
      (J (P (q.V x))) _).trans ?_)).trans_eq (show 2 / r * e + (δ * e + r⁻¹ * e) = _
        by ring)
    rw [← map_sub, J.norm_map, q.V_eq]
    exact add_le_add avg cut
  · change ‖low h.hB r (P (q.F x)) - B (low h.hB r (P (q.V x)))‖ ≤ _
    rw [← low_commute, ← map_sub, q.V_eq]
    refine (h.low_residual hr (q.F x)).trans ?_
    rw [q.F_eq]
    refine (mul_le_mul_of_nonneg_left ((h.poincare (q.T x)).trans
      (mul_le_mul_of_nonneg_left b₂ hd)) (by positivity : 0 ≤ δ * r)).trans_eq ?_
    ring

private theorem initial (hr : 0 < r) (he : 0 ≤ e) {x : H} (hx : HasEnergy K x e) :
    ‖h.restrict r (q.V x) - P x‖ ≤ (3 / r + δ) * e := by
  rw [norm_sub_rev, ← h.average_const (h.restrict r _), ← map_sub]
  exact (h.norm_P_le _).trans (h.estimates q hr he hx).1

private theorem force_bound (g : ℝ) (hr : 0 < r) (he : 0 ≤ e) {x : H} (hx : HasEnergy K x e) :
    ‖(Complex.I * (g : ℂ)) • h.residual q x‖ ≤ |g| * (δ ^ 2 * r ^ 3 * e) := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.estimates q hr he hx).2 (abs_nonneg _)

private theorem finish (hr : 0 < r) (he : 0 ≤ e) {x y : H} {z : E} {τ : ℝ}
    (hx : HasEnergy K x e) (hy : HasEnergy K y e)
    (bound : ‖h.restrict r (q.V y) - z‖ ≤ ‖h.restrict r (q.V x) - P x‖ +
      τ * (δ ^ 2 * r ^ 3 * e)) :
    ‖y - J z‖ ≤ (6 / r + 2 * δ + τ * δ ^ 2 * r ^ 3) * e := by
  refine (norm_sub_le_norm_sub_add_norm_sub y (J (h.restrict r (q.V y))) _).trans ?_
  rw [← map_sub, J.norm_map]
  refine (add_le_add (h.estimates q hr he hy).1
    (bound.trans (add_le_add (h.initial q hr he hx) le_rfl))).trans_eq ?_
  ring

variable [CompleteSpace H]

include h in
theorem flow {u : ℝ → H} {v : ℝ → E} {t : ℝ} (hu : WeakFlow K g u) (hv : Flow B g v)
    (init : v 0 = P (u 0)) (he : 0 ≤ e) (bound : ∀ s, HasEnergy K (u s) e)
    (ht : 0 ≤ t) (hr : 0 < r) :
    ‖u t - J (v t)‖ ≤ (6 / r + 2 * δ + t * |g| * δ ^ 2 * r ^ 3) * e := by
  let q := CellFilter.low h.hK hr
  let z := fun s ↦ h.restrict r (q.V (u s)) - v s
  let R := fun s ↦ (Complex.I * (g : ℂ)) • h.residual q (u s)
  have hz (s : ℝ) : HasDerivAt z ((Complex.I * (g : ℂ)) • B (z s) + R s) s := by
    have hd := (((h.restrict r).comp q.F).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      s (hu s)
    change HasDerivAt (fun t ↦ h.restrict r (q.F (K (u t))))
      (h.restrict r (q.F ((Complex.I * (g : ℂ)) • u s))) s at hd
    simp only [q.F_commute, ← q.V_eq, map_smul] at hd
    unfold z R residual
    rw [map_sub, ← smul_add, sub_add_sub_cancel', smul_sub]
    exact hd.sub (hv s)
  apply h.finish q hr he (bound 0) (bound t)
  simpa only [z, init, mul_assoc t] using flow_bound h.hB.isSymmetric hz
    (fun s ↦ h.force_bound q g hr he (bound s)) ht

include h in
theorem midpoint_schedule {u : ℕ → H} {v : ℕ → E} {d : ℕ → ℝ}
    (hu : WeakSchedule K d u) (hv : Schedule B d v)
    (init : v 0 = P (u 0)) (he : 0 ≤ e) (bound : ∀ n, HasEnergy K (u n) e)
    (m : ℕ) (hr : 0 < r) :
    ‖u m - J (v m)‖ ≤ (6 / r + 2 * δ + (∑ j ∈ Finset.range m, |d j|) * δ ^ 2 * r ^ 3) * e := by
  let q := CellFilter.low h.hK hr
  let z := fun n ↦ h.restrict r (q.V (u n)) - v n
  let force := fun n i ↦ (Complex.I * (d n : ℂ)) • h.residual q (u i)
  let R := fun n ↦ (2 : ℂ)⁻¹ • (force n (n + 1) + force n n)
  have hz (n : ℕ) : z (n + 1) - z n =
      (Complex.I * (d n : ℂ)) • B ((2 : ℂ)⁻¹ • (z (n + 1) + z n)) + R n := by
    have hd := congrArg (fun x ↦ h.restrict r (q.F x)) (hu n)
    simp only [map_sub, q.F_commute, ← q.V_eq, map_smul, map_add] at hd
    unfold z R force residual
    rw [sub_sub_sub_comm, hd, hv n]
    simp only [map_smul, map_add, map_sub, smul_add, smul_sub,
      smul_comm (2 : ℂ)⁻¹ (Complex.I * (d n : ℂ))]
    abel
  have hb (n : ℕ) : ‖R n‖ ≤ |d n| * (δ ^ 2 * r ^ 3 * e) := by
    unfold R
    rw [norm_smul, norm_inv, Complex.norm_two]
    have f (i : ℕ) : ‖force n i‖ ≤ _ := h.force_bound q (d n) hr he (bound i)
    linarith [norm_add_le (force n (n + 1)) (force n n), f (n + 1), f n]
  apply h.finish q hr he (bound 0) (bound m)
  simpa only [z, init] using schedule_bound h.hB.isSymmetric hz hb m

include h in
theorem midpoint {u : ℕ → H} {v : ℕ → E} {d : ℝ} (hu : WeakSteps K d u) (hv : Steps B d v)
    (init : v 0 = P (u 0)) (he : 0 ≤ e) (bound : ∀ n, HasEnergy K (u n) e)
    (m : ℕ) (hr : 0 < r) :
    ‖u m - J (v m)‖ ≤ (6 / r + 2 * δ + m * |d| * δ ^ 2 * r ^ 3) * e := by
  simpa using h.midpoint_schedule (d := fun _ ↦ d) hu hv init he bound m hr

end Compression

/-- Balancing the two cutoffs loses a square root of the cell Poincaré constant. -/
theorem balanced {τ : ℝ} (hd : 0 < δ) :
    6 / (√δ)⁻¹ + 2 * δ + τ * δ ^ 2 * (√δ)⁻¹ ^ 3 = (6 + τ) * √δ + 2 * δ := by
  have hs := Real.sqrt_pos.mpr hd
  generalize hx : √δ = s at *
  have hsq : δ = s ^ 2 := by rw [← hx, Real.sq_sqrt hd.le]
  rw [hsq]
  field_simp
  ring

end Mhd.HallLayer.CellLift
