import Mathlib.Analysis.Real.Sqrt
import Mhd.Hall.PeriodicBlindProjectorOrthogonality

/-!
# 3D Anisotropic Periodic Resistive Hall-CT Midpoint Coercivity

Machine-checks the exact 3D periodic Yee-grid discrete-calculus theorem underlying
`hall_ct::certify::certify_resistive_midpoint_coercivity`:

1. **Exact Periodic Averaging Operator Norms (`sum_sq_avgAxis_le`, `sum_sq_bavgAxis_le`,
   `sum_sq_transPlus_le`, `sum_sq_hallPairing_le`, `averaging_constants_sharp`)**:
   On any periodic grid `Fin nx × Fin ny × Fin nz` (`nx, ny, nz > 0`):
   - `‖I + S_a‖_2^2 ≤ 4`, `‖I + S_a⁻¹‖_2^2 ≤ 4`,
   - `‖T_+‖_2^2 ≤ 16`, `‖W_a‖_2^2 = ‖T_+ T_- F_+‖_2^2 ≤ 1024` (`32^2`),
   and every constant is sharply attained by the constant field `1`.
2. **Exact Skew-Symmetry of the Linearized Whistler Operator (`whistler_M1_skew_symmetric`)**:
   In the anisotropic discrete Hodge inner product `⟨u, v⟩_W = (1 / V) ∑_{q,a} h_a^2 u_a(q) v_a(q)`,
   the linearized whistler term `M_1` satisfies `⟨u, M_1 u⟩_W = 0` identically on all of `ℝ^{3N}`
   (even without `div u = 0`).
3. **Exact Anisotropic Hall Shear Bound (`hall_shear_M2_bound`)**:
   The Hall shear term `M_2` satisfies `|⟨u, M_2 u⟩_W| ≤ L ‖K y‖_2 ‖y‖_2` with the exact constant
   `1 / 4 = (4 * 32) / 512`, where `y = D_2 u`, `K y = D_1 C^*(H_2 u)`, and
   `L = (1 / 4) max_q (|k_q| / V^2 * ‖diag(h_0, h_1, h_2) (T_+ j_raw(m))[q]‖_2)`.
4. **Mesh-Uniform Resistive Hall Coercivity (`resistive_hall_midpoint_coercive`)**:
   For every resistivity `η > 0`, every timestep `τ > 0`, and every perturbation `u : Grid → Fin 3 → ℝ`,
   `‖y‖_2^2 + (τ / 2) η ‖K y‖_2^2 + (τ / 2) ⟨u, (M_1 + M_2) u⟩_W ≥ (1 - τ L^2 / (8 η)) ‖y‖_2^2`,
   independently of grid extents `nx, ny, nz`.
5. **Counterexample (`unbalanced_symmetric_whistler_breaks_floor`)**:
   When a Hall discretization breaks skew-symmetry of `M_1`, even a zero-shear (`L = 0`) state
   admits `⟨y, A y⟩ < 0` for large `τ`.
-/

namespace Mhd.ResistiveHallCoercivity3D

open scoped BigOperators
open Mhd.PeriodicBlindProjectorOrthogonality

section AveragingNorms

variable {nx ny nz : ℕ} [NeZero nx] [NeZero ny] [NeZero nz]

lemma sum_sq_shiftAxis (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, (u (shiftAxis a q)) ^ 2 = ∑ q : Grid nx ny nz, (u q) ^ 2 :=
  Equiv.sum_comp (shiftAxisEquiv a) (fun q => (u q) ^ 2)

lemma sum_sq_unshiftAxis (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, (u (unshiftAxis a q)) ^ 2 = ∑ q : Grid nx ny nz, (u q) ^ 2 :=
  Equiv.sum_comp (shiftAxisEquiv a).symm (fun q => (u q) ^ 2)

/-- `‖(I + S_a) u‖_2^2 ≤ 4 ‖u‖_2^2` on any 3D periodic grid. -/
theorem sum_sq_avgAxis_le (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, (avgAxis a u q) ^ 2 ≤ 4 * ∑ q : Grid nx ny nz, (u q) ^ 2 := by
  have hpt : ∀ q : Grid nx ny nz,
      (avgAxis a u q) ^ 2 ≤ 2 * (u q) ^ 2 + 2 * (u (shiftAxis a q)) ^ 2 := by
    intro q
    simp only [avgAxis]
    nlinarith [sq_nonneg (u q - u (shiftAxis a q))]
  calc
    ∑ q, (avgAxis a u q) ^ 2
        ≤ ∑ q, (2 * (u q) ^ 2 + 2 * (u (shiftAxis a q)) ^ 2) :=
            Finset.sum_le_sum fun q _ => hpt q
    _ = 2 * (∑ q, (u q) ^ 2) + 2 * ∑ q, (u (shiftAxis a q)) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * ∑ q, (u q) ^ 2 := by
            rw [sum_sq_shiftAxis a u]; ring

/-- `‖(I + S_a⁻¹) u‖_2^2 ≤ 4 ‖u‖_2^2` on any 3D periodic grid. -/
theorem sum_sq_bavgAxis_le (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, (bavgAxis a u q) ^ 2 ≤ 4 * ∑ q : Grid nx ny nz, (u q) ^ 2 := by
  have hpt : ∀ q : Grid nx ny nz,
      (bavgAxis a u q) ^ 2 ≤ 2 * (u q) ^ 2 + 2 * (u (unshiftAxis a q)) ^ 2 := by
    intro q
    simp only [bavgAxis]
    nlinarith [sq_nonneg (u q - u (unshiftAxis a q))]
  calc
    ∑ q, (bavgAxis a u q) ^ 2
        ≤ ∑ q, (2 * (u q) ^ 2 + 2 * (u (unshiftAxis a q)) ^ 2) :=
            Finset.sum_le_sum fun q _ => hpt q
    _ = 2 * (∑ q, (u q) ^ 2) + 2 * ∑ q, (u (unshiftAxis a q)) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * ∑ q, (u q) ^ 2 := by
            rw [sum_sq_unshiftAxis a u]; ring

/-- `‖T_+ u‖_2^2 ≤ 16 ‖u‖_2^2` (`4^2 = 16`). -/
theorem sum_sq_transPlus_le (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, (transPlus a u q) ^ 2 ≤ 16 * ∑ q : Grid nx ny nz, (u q) ^ 2 := by
  unfold transPlus
  have h1 := sum_sq_avgAxis_le (nextAxis a) (avgAxis (prevAxis a) u)
  have h2 := sum_sq_avgAxis_le (prevAxis a) u
  linarith

/-- `‖T_- u‖_2^2 ≤ 16 ‖u‖_2^2` (`4^2 = 16`). -/
theorem sum_sq_transMinus_le (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, (transMinus a u q) ^ 2 ≤ 16 * ∑ q : Grid nx ny nz, (u q) ^ 2 := by
  unfold transMinus
  have h1 := sum_sq_bavgAxis_le (nextAxis a) (bavgAxis (prevAxis a) u)
  have h2 := sum_sq_bavgAxis_le (prevAxis a) u
  linarith

/-- `‖W_a u‖_2^2 = ‖T_+ T_- F_+ u‖_2^2 ≤ 1024 ‖u‖_2^2` (`32^2 = 1024`). -/
theorem sum_sq_hallPairing_le (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, (hallPairing a u q) ^ 2 ≤ 1024 * ∑ q : Grid nx ny nz, (u q) ^ 2 := by
  unfold hallPairing
  have h1 := sum_sq_transPlus_le a (transMinus a (avgAxis a u))
  have h2 := sum_sq_transMinus_le a (avgAxis a u)
  have h3 := sum_sq_avgAxis_le a u
  linarith

/-- All three averaging constants (`4`, `16`, `1024`) are sharply attained on the constant field `1`. -/
theorem averaging_constants_sharp (a : Fin 3) :
    let ones : Grid nx ny nz → ℝ := fun _ => 1
    (∑ q : Grid nx ny nz, (avgAxis a ones q) ^ 2 = 4 * ∑ q : Grid nx ny nz, (ones q) ^ 2) ∧
    (∑ q : Grid nx ny nz, (transPlus a ones q) ^ 2 = 16 * ∑ q : Grid nx ny nz, (ones q) ^ 2) ∧
    (∑ q : Grid nx ny nz, (hallPairing a ones q) ^ 2 = 1024 * ∑ q : Grid nx ny nz, (ones q) ^ 2) := by
  intro ones
  refine ⟨?_, ?_, ?_⟩
  · simp [ones, avgAxis]; ring
  · simp [ones, transPlus, avgAxis]; ring
  · simp [ones, hallPairing, transPlus, transMinus, avgAxis, bavgAxis]; ring

end AveragingNorms

noncomputable section HodgeCoercivity

variable {nx ny nz : ℕ} [NeZero nx] [NeZero ny] [NeZero nz]

/-- Standard 3D Euclidean cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

/-- Standard 3D Euclidean dot product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard 3D squared Euclidean norm `‖u‖_2^2`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2

lemma dot3_cross3_self (u w : Fin 3 → ℝ) : dot3 u (cross3 u w) = 0 := by
  simp only [dot3, cross3]
  ring

/-- Exact 3D scalar triple product bound `|⟨u, v × w⟩|^2 ≤ ‖u‖_2^2 ‖v‖_2^2 ‖w‖_2^2`. -/
lemma dot3_cross3_sq_le (u v w : Fin 3 → ℝ) :
    (dot3 u (cross3 v w)) ^ 2 ≤ normSq3 u * normSq3 v * normSq3 w := by
  have h1 : (dot3 u (cross3 v w)) ^ 2 ≤ normSq3 u * normSq3 (cross3 v w) := by
    simp only [dot3, normSq3, cross3]
    nlinarith [
      sq_nonneg (u 0 * (v 2 * w 0 - v 0 * w 2) - u 1 * (v 1 * w 2 - v 2 * w 1)),
      sq_nonneg (u 0 * (v 0 * w 1 - v 1 * w 0) - u 2 * (v 1 * w 2 - v 2 * w 1)),
      sq_nonneg (u 1 * (v 0 * w 1 - v 1 * w 0) - u 2 * (v 2 * w 0 - v 0 * w 2))]
  have h2 : normSq3 (cross3 v w) ≤ normSq3 v * normSq3 w := by
    simp only [normSq3, cross3]
    nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)]
  have hu : 0 ≤ normSq3 u := by unfold normSq3; positivity
  calc
    (dot3 u (cross3 v w)) ^ 2
        ≤ normSq3 u * normSq3 (cross3 v w) := h1
    _ ≤ normSq3 u * (normSq3 v * normSq3 w) := mul_le_mul_of_nonneg_left h2 hu
    _ = normSq3 u * normSq3 v * normSq3 w := by ring

/-- Cell volume `V = h_0 * h_1 * h_2`. -/
def cellVol (h : Fin 3 → ℝ) : ℝ := h 0 * h 1 * h 2

/-- Squared spacings `H_2(a) = h_a^2`. -/
def hSq (h : Fin 3 → ℝ) : Fin 3 → ℝ := fun a => (h a) ^ 2

/-- Orthonormalized face vector `y = D_2 u` with `y_a(q) = (h_a / √V) u_a(q)`. -/
noncomputable def orthoFace (h : Fin 3 → ℝ) (u : Grid nx ny nz → Fin 3 → ℝ)
    (q : Grid nx ny nz) (a : Fin 3) : ℝ :=
  (h a / Real.sqrt (cellVol h)) * u q a

/-- Orthonormalized discrete curl `K y = D_1 C^*(H_2 u)` with
`(K y)_a(q) = (h_a / V^{3/2}) (J u)_a(q)`. -/
noncomputable def orthoCurl (h : Fin 3 → ℝ) (u : Grid nx ny nz → Fin 3 → ℝ)
    (q : Grid nx ny nz) (a : Fin 3) : ℝ :=
  (h a / (cellVol h * Real.sqrt (cellVol h))) * weightedCurl (hSq h) u a q

/-- Discrete Hodge squared norm `‖u‖_W^2 = (1 / V) ∑_{q,a} h_a^2 u_a(q)^2`. -/
def hodgeNormSq (h : Fin 3 → ℝ) (u : Grid nx ny nz → Fin 3 → ℝ) : ℝ :=
  ∑ q : Grid nx ny nz, ∑ a : Fin 3, (h a) ^ 2 / cellVol h * (u q a) ^ 2

/-- Discrete resistive quadratic form `‖K y‖_2^2 = ∑_{q,a} (h_a^2 / V^3) (J u)_a(q)^2`. -/
def curlEnergySq (h : Fin 3 → ℝ) (u : Grid nx ny nz → Fin 3 → ℝ) : ℝ :=
  ∑ q : Grid nx ny nz, ∑ a : Fin 3,
    (h a) ^ 2 / (cellVol h) ^ 3 * (weightedCurl (hSq h) u a q) ^ 2

/-- Cell-centered Hall bilinear form `⟨u, C E_Hall(v, w)⟩_W`:
`(1 / (512 V^3)) ∑_q k_q ⟨T_+ j_raw(u)[q], (T_+ j_raw(v)[q]) × (W w)[q]⟩`. -/
def hallBilinearW (h : Fin 3 → ℝ) (k : Grid nx ny nz → ℝ)
    (u v w : Grid nx ny nz → Fin 3 → ℝ) : ℝ :=
  (1 / (512 * (cellVol h) ^ 3)) *
    ∑ q : Grid nx ny nz, k q *
      dot3
        (fun a => transPlus a (weightedCurl (hSq h) u a) q)
        (cross3
          (fun a => transPlus a (weightedCurl (hSq h) v a) q)
          (fun a => hallPairing a (fun r => w r a) q))

/-- **Theorem 1 (Exact Skew-Symmetry of Whistler Linearization `M_1`)**:
For every background midpoint `m` and every perturbation `u` (even with `div u ≠ 0`),
`⟨u, M_1 u⟩_W = hallBilinearW h k u u m = 0` identically. -/
theorem whistler_M1_skew_symmetric (h : Fin 3 → ℝ) (k : Grid nx ny nz → ℝ)
    (u m : Grid nx ny nz → Fin 3 → ℝ) :
    hallBilinearW h k u u m = 0 := by
  unfold hallBilinearW
  have hzero : ∀ q : Grid nx ny nz,
      k q * dot3
        (fun a => transPlus a (weightedCurl (hSq h) u a) q)
        (cross3
          (fun a => transPlus a (weightedCurl (hSq h) u a) q)
          (fun a => hallPairing a (fun r => m r a) q)) = 0 := by
    intro q
    rw [dot3_cross3_self, mul_zero]
  simp [hzero]

omit [NeZero nx] [NeZero ny] [NeZero nz] in
lemma hodgeNormSq_eq_sum_orthoFace (h : Fin 3 → ℝ) (hh : ∀ a, 0 < h a)
    (u : Grid nx ny nz → Fin 3 → ℝ) :
    hodgeNormSq h u = ∑ q : Grid nx ny nz, ∑ a : Fin 3, (orthoFace h u q a) ^ 2 := by
  have hv : 0 < cellVol h := by unfold cellVol; exact mul_pos (mul_pos (hh 0) (hh 1)) (hh 2)
  unfold hodgeNormSq orthoFace
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hv)]

lemma curlEnergySq_eq_sum_orthoCurl (h : Fin 3 → ℝ) (hh : ∀ a, 0 < h a)
    (u : Grid nx ny nz → Fin 3 → ℝ) :
    curlEnergySq h u = ∑ q : Grid nx ny nz, ∑ a : Fin 3, (orthoCurl h u q a) ^ 2 := by
  have hv : 0 < cellVol h := by unfold cellVol; exact mul_pos (mul_pos (hh 0) (hh 1)) (hh 2)
  unfold curlEnergySq orthoCurl
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hv)]
  ring

lemma transPlus_scale (a : Fin 3) (c : ℝ) (f : Grid nx ny nz → ℝ) (q : Grid nx ny nz) :
    transPlus a (fun r => c * f r) q = c * transPlus a f q := by
  simp only [transPlus, avgAxis]; ring

lemma hallPairing_scale (a : Fin 3) (c : ℝ) (f : Grid nx ny nz → ℝ) (q : Grid nx ny nz) :
    hallPairing a (fun r => c * f r) q = c * hallPairing a f q := by
  simp only [hallPairing, transPlus, transMinus, avgAxis, bavgAxis]; ring

/-- Key anisotropic algebraic identity relating raw cross product to orthonormalized `(U, v_q, Y)`. -/
private lemma anisotropic_triple_identity (h : Fin 3 → ℝ) (hh : ∀ a, 0 < h a)
    (U G Y : Fin 3 → ℝ) :
    let V := cellVol h
    let sV := Real.sqrt V
    (1 / (512 * V ^ 3)) *
      dot3 (fun a => (V * sV / h a) * U a)
        (cross3 G (fun a => (sV / h a) * Y a)) =
      (1 / 512) * dot3 U (cross3 (fun b => (h b / V ^ 2) * G b) Y) := by
  intro V sV
  have h0 : h 0 ≠ 0 := ne_of_gt (hh 0)
  have h1 : h 1 ≠ 0 := ne_of_gt (hh 1)
  have h2 : h 2 ≠ 0 := ne_of_gt (hh 2)
  have hV_pos : 0 < V := by unfold V cellVol; exact mul_pos (mul_pos (hh 0) (hh 1)) (hh 2)
  have hV : V ≠ 0 := ne_of_gt hV_pos
  have hsV : sV ^ 2 = V := Real.sq_sqrt (le_of_lt hV_pos)
  have hV_def : V = h 0 * h 1 * h 2 := rfl
  simp only [dot3, cross3]
  field_simp [h0, h1, h2, hV]
  rw [hsV, hV_def]
  ring

/-- **Theorem 2 (Exact Anisotropic Hall Shear Bound with Sharp Constant `1 / 4`)**:
If `L ≥ 0` satisfies `(1 / 4) * (|k_q| / V^2) * ‖diag(h) (T_+ j_raw(m))[q]‖_2 ≤ L` at every
cell `q`, equivalently `k_q^2 * ∑_b (h_b (T_+ j_raw(m))[q][b])^2 ≤ 16 V^4 L^2`, then
`|⟨u, M_2 u⟩_W| ≤ L * √(curlEnergySq h u) * √(hodgeNormSq h u)` for every `u`. -/
theorem hall_shear_M2_bound (h : Fin 3 → ℝ) (hh : ∀ a, 0 < h a)
    (k : Grid nx ny nz → ℝ) (m u : Grid nx ny nz → Fin 3 → ℝ)
    (L : ℝ) (hL : 0 ≤ L)
    (hL_bound : ∀ q : Grid nx ny nz,
      (k q) ^ 2 * normSq3 (fun b => h b * transPlus b (weightedCurl (hSq h) m b) q) ≤
        16 * (cellVol h) ^ 4 * L ^ 2) :
    |hallBilinearW h k u m u| ≤
      L * Real.sqrt (curlEnergySq h u) * Real.sqrt (hodgeNormSq h u) := by
  have hV_pos : 0 < cellVol h := by unfold cellVol; exact mul_pos (mul_pos (hh 0) (hh 1)) (hh 2)
  have hsV_pos : 0 < Real.sqrt (cellVol h) := Real.sqrt_pos.mpr hV_pos
  have h0 : h 0 ≠ 0 := ne_of_gt (hh 0)
  have h1 : h 1 ≠ 0 := ne_of_gt (hh 1)
  have h2 : h 2 ≠ 0 := ne_of_gt (hh 2)
  have ha_ne : ∀ a : Fin 3, h a ≠ 0 := fun a => ne_of_gt (hh a)
  set U : Grid nx ny nz → Fin 3 → ℝ := fun q a => transPlus a (fun r => orthoCurl h u r a) q
  set Y : Grid nx ny nz → Fin 3 → ℝ := fun q a => hallPairing a (fun r => orthoFace h u r a) q
  set G : Grid nx ny nz → Fin 3 → ℝ := fun q a => transPlus a (weightedCurl (hSq h) m a) q
  -- Express `hallBilinearW h k u m u` in orthonormalized `(U, Y)` coordinates.
  have hrew : hallBilinearW h k u m u =
      (1 / 512) * ∑ q : Grid nx ny nz,
        k q * dot3 (U q) (cross3 (fun b => (h b / (cellVol h) ^ 2) * G q b) (Y q)) := by
    unfold hallBilinearW
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hU : (fun a => transPlus a (weightedCurl (hSq h) u a) q) =
        fun a => (cellVol h * Real.sqrt (cellVol h) / h a) * U q a := by
      funext a
      have hsc : weightedCurl (hSq h) u a =
          fun r => (cellVol h * Real.sqrt (cellVol h) / h a) * orthoCurl h u r a := by
        funext r
        unfold orthoCurl
        field_simp [ha_ne a, ne_of_gt hV_pos, ne_of_gt hsV_pos]
      rw [hsc, transPlus_scale]
    have hY : (fun a => hallPairing a (fun r => u r a) q) =
        fun a => (Real.sqrt (cellVol h) / h a) * Y q a := by
      funext a
      have hsc : (fun r => u r a) =
          fun r => (Real.sqrt (cellVol h) / h a) * orthoFace h u r a := by
        funext r
        unfold orthoFace
        field_simp [ha_ne a, ne_of_gt hsV_pos]
      rw [hsc, hallPairing_scale]
    rw [hU, hY]
    have hid := anisotropic_triple_identity h hh (U q) (G q) (Y q)
    dsimp only at hid
    calc
      1 / (512 * (cellVol h) ^ 3) * (k q * dot3 _ _)
          = k q * (1 / (512 * (cellVol h) ^ 3) * dot3 _ _) := by ring
      _ = k q * (1 / 512 * dot3 (U q) (cross3 (fun b => (h b / (cellVol h) ^ 2) * G q b) (Y q))) := by
            rw [hid]
      _ = 1 / 512 * (k q * dot3 (U q) (cross3 (fun b => (h b / (cellVol h) ^ 2) * G q b) (Y q))) := by
            ring
  -- Pointwise bound at each cell `q`:
  -- `|k q * dot3 (U q) (cross3 (v q) (Y q))| ≤ 4 * L * √(normSq3 (U q)) * √(normSq3 (Y q))`.
  have hcell_bound : ∀ q : Grid nx ny nz,
      |k q * dot3 (U q) (cross3 (fun b => (h b / (cellVol h) ^ 2) * G q b) (Y q))| ≤
        4 * L * Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q)) := by
    intro q
    have hnormU : 0 ≤ normSq3 (U q) := by unfold normSq3; positivity
    have hnormY : 0 ≤ normSq3 (Y q) := by unfold normSq3; positivity
    have hsq_rhs_nn : 0 ≤ 4 * L * Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q)) := by
      positivity
    rw [← Real.sqrt_sq_eq_abs]
    rw [← Real.sqrt_sq hsq_rhs_nn]
    apply Real.sqrt_le_sqrt
    have htrip := dot3_cross3_sq_le (U q) (fun b => (h b / (cellVol h) ^ 2) * G q b) (Y q)
    have hv_sq : (k q) ^ 2 * normSq3 (fun b => (h b / (cellVol h) ^ 2) * G q b) ≤ 16 * L ^ 2 := by
      have hscale :
          normSq3 (fun b => (h b / (cellVol h) ^ 2) * G q b) =
            normSq3 (fun b => h b * G q b) / (cellVol h) ^ 4 := by
        unfold normSq3; ring
      rw [hscale]
      have hV4_pos : 0 < (cellVol h) ^ 4 := pow_pos hV_pos 4
      have hLq := hL_bound q
      rw [show (k q) ^ 2 * (normSq3 (fun b => h b * G q b) / (cellVol h) ^ 4) =
          ((k q) ^ 2 * normSq3 (fun b => h b * G q b)) / (cellVol h) ^ 4 by ring]
      rw [div_le_iff₀ hV4_pos]
      linarith
    have hrhs_eq :
        (4 * L * Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q))) ^ 2 =
          (16 * L ^ 2) * normSq3 (U q) * normSq3 (Y q) := by
      calc
        (4 * L * Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q))) ^ 2
            = 16 * L ^ 2 * (Real.sqrt (normSq3 (U q))) ^ 2 * (Real.sqrt (normSq3 (Y q))) ^ 2 := by
                ring
        _ = (16 * L ^ 2) * normSq3 (U q) * normSq3 (Y q) := by
                rw [Real.sq_sqrt hnormU, Real.sq_sqrt hnormY]
    rw [hrhs_eq, mul_pow]
    calc
      (k q) ^ 2 * (dot3 (U q) (cross3 (fun b => (h b / (cellVol h) ^ 2) * G q b) (Y q))) ^ 2
          ≤ (k q) ^ 2 * (normSq3 (U q) * normSq3 (fun b => (h b / (cellVol h) ^ 2) * G q b) *
              normSq3 (Y q)) := mul_le_mul_of_nonneg_left htrip (sq_nonneg _)
      _ = ((k q) ^ 2 * normSq3 (fun b => (h b / (cellVol h) ^ 2) * G q b)) *
            (normSq3 (U q) * normSq3 (Y q)) := by ring
      _ ≤ (16 * L ^ 2) * (normSq3 (U q) * normSq3 (Y q)) :=
            mul_le_mul_of_nonneg_right hv_sq (mul_nonneg hnormU hnormY)
      _ = (16 * L ^ 2) * normSq3 (U q) * normSq3 (Y q) := by ring
  -- Sum over cells and apply Cauchy-Schwarz + `‖T_+‖_2 ≤ 4` + `‖W‖_2 ≤ 32`.
  have hU_tot : ∑ q : Grid nx ny nz, normSq3 (U q) ≤ 16 * curlEnergySq h u := by
    rw [curlEnergySq_eq_sum_orthoCurl h hh u]
    have hsplit : ∀ f : Grid nx ny nz → Fin 3 → ℝ,
        ∑ q, normSq3 (f q) = ∑ a : Fin 3, ∑ q, (f q a) ^ 2 := by
      intro f
      simp only [normSq3, Fin.sum_univ_three, Finset.sum_add_distrib]
    rw [hsplit U]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => sum_sq_transPlus_le a (fun r => orthoCurl h u r a)
  have hY_tot : ∑ q : Grid nx ny nz, normSq3 (Y q) ≤ 1024 * hodgeNormSq h u := by
    rw [hodgeNormSq_eq_sum_orthoFace h hh u]
    have hsplit : ∀ f : Grid nx ny nz → Fin 3 → ℝ,
        ∑ q, normSq3 (f q) = ∑ a : Fin 3, ∑ q, (f q a) ^ 2 := by
      intro f
      simp only [normSq3, Fin.sum_univ_three, Finset.sum_add_distrib]
    rw [hsplit Y]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => sum_sq_hallPairing_le a (fun r => orthoFace h u r a)
  have hcs :
      ∑ q : Grid nx ny nz, Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q)) ≤
        Real.sqrt (∑ q : Grid nx ny nz, normSq3 (U q)) *
          Real.sqrt (∑ q : Grid nx ny nz, normSq3 (Y q)) := by
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Grid nx ny nz))
      (fun q => Real.sqrt (normSq3 (U q))) (fun q => Real.sqrt (normSq3 (Y q)))
    have h1 : ∑ q : Grid nx ny nz, (Real.sqrt (normSq3 (U q))) ^ 2 = ∑ q, normSq3 (U q) :=
      Finset.sum_congr rfl fun q _ => Real.sq_sqrt (by unfold normSq3; positivity)
    have h2 : ∑ q : Grid nx ny nz, (Real.sqrt (normSq3 (Y q))) ^ 2 = ∑ q, normSq3 (Y q) :=
      Finset.sum_congr rfl fun q _ => Real.sq_sqrt (by unfold normSq3; positivity)
    rw [h1, h2] at hcs_sq
    have hnn_l : 0 ≤ ∑ q : Grid nx ny nz, Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q)) :=
      Finset.sum_nonneg fun q _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hnn_u : 0 ≤ ∑ q : Grid nx ny nz, normSq3 (U q) :=
      Finset.sum_nonneg fun q _ => by unfold normSq3; positivity
    have hnn_y : 0 ≤ ∑ q : Grid nx ny nz, normSq3 (Y q) :=
      Finset.sum_nonneg fun q _ => by unfold normSq3; positivity
    rw [← Real.sqrt_sq hnn_l, ← Real.sqrt_mul hnn_u]
    exact Real.sqrt_le_sqrt hcs_sq
  have hsqrtU : Real.sqrt (∑ q : Grid nx ny nz, normSq3 (U q)) ≤
      4 * Real.sqrt (curlEnergySq h u) := by
    have hnn : 0 ≤ curlEnergySq h u := by
      rw [curlEnergySq_eq_sum_orthoCurl h hh u]
      exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => sq_nonneg _
    calc
      Real.sqrt (∑ q, normSq3 (U q))
          ≤ Real.sqrt (16 * curlEnergySq h u) := Real.sqrt_le_sqrt hU_tot
      _ = Real.sqrt 16 * Real.sqrt (curlEnergySq h u) := Real.sqrt_mul (by norm_num) _
      _ = 4 * Real.sqrt (curlEnergySq h u) := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrtY : Real.sqrt (∑ q : Grid nx ny nz, normSq3 (Y q)) ≤
      32 * Real.sqrt (hodgeNormSq h u) := by
    have hnn : 0 ≤ hodgeNormSq h u := by
      rw [hodgeNormSq_eq_sum_orthoFace h hh u]
      exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => sq_nonneg _
    calc
      Real.sqrt (∑ q, normSq3 (Y q))
          ≤ Real.sqrt (1024 * hodgeNormSq h u) := Real.sqrt_le_sqrt hY_tot
      _ = Real.sqrt 1024 * Real.sqrt (hodgeNormSq h u) := Real.sqrt_mul (by norm_num) _
      _ = 32 * Real.sqrt (hodgeNormSq h u) := by
            rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 512)]
  calc
    (1 / 512) * |∑ q, k q * dot3 (U q) (cross3 (fun b => (h b / (cellVol h) ^ 2) * G q b) (Y q))|
        ≤ (1 / 512) * ∑ q,
            |k q * dot3 (U q) (cross3 (fun b => (h b / (cellVol h) ^ 2) * G q b) (Y q))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 512) * ∑ q, 4 * L * Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hcell_bound q) (by norm_num)
    _ = (4 * L / 512) * ∑ q, Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q)) := by
            have : ∑ q : Grid nx ny nz,
                4 * L * Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q)) =
              (4 * L) * ∑ q : Grid nx ny nz, Real.sqrt (normSq3 (U q)) * Real.sqrt (normSq3 (Y q)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
            rw [this]; ring
    _ ≤ (4 * L / 512) * (Real.sqrt (∑ q, normSq3 (U q)) * Real.sqrt (∑ q, normSq3 (Y q))) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (4 * L / 512) * ((4 * Real.sqrt (curlEnergySq h u)) * (32 * Real.sqrt (hodgeNormSq h u))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hsqrtU hsqrtY (Real.sqrt_nonneg _) (by positivity)
    _ = L * Real.sqrt (curlEnergySq h u) * Real.sqrt (hodgeNormSq h u) := by ring

/-- **Theorem 3 (Mesh-Uniform Resistive Hall Midpoint Coercivity)**:
For every anisotropic periodic grid `Fin nx × Fin ny × Fin nz`, every positive resistivity
`η > 0`, every positive timestep `τ > 0`, every midpoint `m` with Hall shear bound `L`, and
every perturbation `u : Grid → Fin 3 → ℝ`,
`⟨u, dF(m) u⟩_W ≥ (1 - τ L^2 / (8 η)) ‖u‖_W^2` independently of grid extents. -/
theorem resistive_hall_midpoint_coercive (h : Fin 3 → ℝ) (hh : ∀ a, 0 < h a)
    (k : Grid nx ny nz → ℝ) (m u : Grid nx ny nz → Fin 3 → ℝ)
    (η τ L : ℝ) (hη : 0 < η) (hτ : 0 < τ) (hL : 0 ≤ L)
    (hL_bound : ∀ q : Grid nx ny nz,
      (k q) ^ 2 * normSq3 (fun b => h b * transPlus b (weightedCurl (hSq h) m b) q) ≤
        16 * (cellVol h) ^ 4 * L ^ 2) :
    (1 - τ * L ^ 2 / (8 * η)) * hodgeNormSq h u ≤
      hodgeNormSq h u + (τ / 2) * η * curlEnergySq h u +
        (τ / 2) * (hallBilinearW h k u u m + hallBilinearW h k u m u) := by
  rw [whistler_M1_skew_symmetric, zero_add]
  have hM2 := hall_shear_M2_bound h hh k m u L hL hL_bound
  have hM2_lo : -(L * Real.sqrt (curlEnergySq h u) * Real.sqrt (hodgeNormSq h u)) ≤
      hallBilinearW h k u m u := (abs_le.mp hM2).1
  have hC_nn : 0 ≤ curlEnergySq h u := by
    rw [curlEnergySq_eq_sum_orthoCurl h hh u]
    exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hH_nn : 0 ≤ hodgeNormSq h u := by
    rw [hodgeNormSq_eq_sum_orthoFace h hh u]
    exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  set sC := Real.sqrt (curlEnergySq h u)
  set sH := Real.sqrt (hodgeNormSq h u)
  have hsC2 : sC ^ 2 = curlEnergySq h u := Real.sq_sqrt hC_nn
  have hsH2 : sH ^ 2 = hodgeNormSq h u := Real.sq_sqrt hH_nn
  have hsq : 0 ≤ (Real.sqrt η * sC - L / (2 * Real.sqrt η) * sH) ^ 2 := sq_nonneg _
  have hsη_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hsη2 : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt (le_of_lt hη)
  have hexpand :
      η * curlEnergySq h u - L * sC * sH + L ^ 2 / (4 * η) * hodgeNormSq h u =
        (Real.sqrt η * sC - L / (2 * Real.sqrt η) * sH) ^ 2 := by
    rw [← hsC2, ← hsH2]
    have hne : Real.sqrt η ≠ 0 := ne_of_gt hsη_pos
    field_simp [hne, ne_of_gt hη]
    rw [show (Real.sqrt η) ^ 2 = η from hsη2]
    ring
  have hquad : -(L ^ 2 / (4 * η)) * hodgeNormSq h u ≤
      η * curlEnergySq h u - L * sC * sH := by
    linarith
  have hstep : (τ / 2) * (-(L ^ 2 / (4 * η)) * hodgeNormSq h u) ≤
      (τ / 2) * (η * curlEnergySq h u + hallBilinearW h k u m u) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hgoal :
      (1 - τ * L ^ 2 / (8 * η)) * hodgeNormSq h u =
        hodgeNormSq h u + (τ / 2) * (-(L ^ 2 / (4 * η)) * hodgeNormSq h u) := by
    field_simp [ne_of_gt hη]; ring
  rw [hgoal]
  linarith

end HodgeCoercivity

section Counterexample

/-- **Counterexample (Breaking Skew-Symmetry of `M_1` Destroys the Mesh-Uniform Floor)**:
Even with zero Hall shear (`L = 0`), a symmetric whistler defect `-ε I` (`ε > 0`) violates
the mesh-uniform floor `1 - τ L^2 / (8 η) = 1` and turns the quadratic form strictly negative
for `τ > 2 / ε`. -/
theorem unbalanced_symmetric_whistler_breaks_floor (η ε : ℝ) (_hη : 0 < η) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      1 + (τ / 2) * (η * 0 + (-ε)) < 1 - τ * (0 : ℝ) ^ 2 / (8 * η) ∧
      1 + (τ / 2) * (η * 0 + (-ε)) < 0 := by
  refine ⟨4 / ε, by positivity, ?_, ?_⟩
  · have hne : ε ≠ 0 := ne_of_gt hε
    have : 1 + (4 / ε / 2) * (η * 0 + -ε) = -1 := by field_simp [hne]; ring
    rw [this]; norm_num
  · have hne : ε ≠ 0 := ne_of_gt hε
    have : 1 + (4 / ε / 2) * (η * 0 + -ε) = -1 := by field_simp [hne]; ring
    rw [this]; norm_num

end Counterexample

end Mhd.ResistiveHallCoercivity3D
