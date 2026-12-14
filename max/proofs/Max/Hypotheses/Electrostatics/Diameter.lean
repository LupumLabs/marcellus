import Max.Hypotheses.Electrostatics.Coulomb
import Max.Hypotheses.Electrostatics.DiameterInterpolation

/-! # Finite tests for an entire exceptional axis

On a sphere the squared distances along a diameter depend only on
the projected site heights. Interpolation recovers both the net charge
and the first moment separately at each height.
-/

namespace Max.Hypotheses.Electrostatics.Diameter

open Set

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinates are relative to the sphere center. -/
structure Shell (ι V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  p : ι → V
  e : V
  R : ℝ
  unit : ‖e‖ = 1
  radius : ∀ i, ‖p i‖ = R

namespace Shell

variable (S : Shell ι V)

def height (i : ι) : ℝ := inner ℝ S.e (S.p i)

theorem dist_sq (t : ℝ) (i : ι) :
    dist (t • S.e) (S.p i) ^ 2 = quad S.R (S.height i) t := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, S.unit, S.radius,
    Real.norm_eq_abs, mul_one, sq_abs, real_inner_smul_left]
  unfold quad height
  ring

theorem inverse_cube (t : ℝ) (i : ι) :
    (dist (t • S.e) (S.p i) ^ 3)⁻¹ =
      quad S.R (S.height i) t ^ (-(1 / 2 * (3 : ℕ)) : ℝ) := by
  rw [← S.dist_sq, Real.rpow_neg (sq_nonneg _), Real.rpow_mul_natCast (sq_nonneg _),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq dist_nonneg]

variable [Fintype ι]

def levels : Finset ℝ := Finset.univ.image S.height

def layer (h : ℝ) : Finset ι := Finset.univ.filter fun i => S.height i = h

def Balanced (q : ι → ℝ) : Prop :=
  ∀ h ∈ S.levels, ∑ i ∈ S.layer h, q i = 0 ∧ ∑ i ∈ S.layer h, q i • S.p i = 0

theorem height_mem (i : ι) : S.height i ∈ S.levels :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem level_bound (h : ℝ) (hh : h ∈ S.levels) : |h| ≤ S.R := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
  simpa only [height, S.radius, S.unit, one_mul] using abs_real_inner_le_norm S.e (S.p i)

private theorem grouped (q f : ι → ℝ) (t : ℝ) :
    ∑ h ∈ S.levels, (∑ i ∈ S.layer h, q i * f i) *
      quad S.R h t ^ (-(1 / 2 * (3 : ℕ)) : ℝ) =
    ∑ i, weight S.p q (t • S.e) i * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => S.height_mem i)
    (fun i => weight S.p q (t • S.e) i * f i)]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← (Finset.mem_filter.mp hi).2, ← S.inverse_cube, weight, div_eq_mul_inv, mul_right_comm]

private theorem tested {q : ι → ℝ} (t : ℝ) :
    Relation S.p (weight S.p q (t • S.e)) ↔
      (∑ i, weight S.p q (t • S.e) i = 0) ∧
        ∀ v : V, ∑ i, weight S.p q (t • S.e) i * inner ℝ (S.p i) v = 0 := by
  apply and_congr_right
  intro _
  simp only [← real_inner_smul_left, ← sum_inner]
  exact ⟨fun h v => by rw [h, inner_zero_left], fun h => inner_self_eq_zero.mp (h _)⟩

variable {S} {q : ι → ℝ}

/-- One sample per distinct height suffices. The closed diameter
contains at most one point from each inversion orbit. -/
theorem balanced_of_samples {n : ℕ} (size : S.levels.card = n)
    (z : Fin n → ℝ) (inc : StrictMono z) (inside : ∀ j, z j ∈ Icc (-S.R) S.R)
    (zeros : ∀ j, Exceptional S.p q (z j • S.e)) : S.Balanced q := by
  have pos (j) (h : ℝ) (hh : h ∈ S.levels) : 0 < quad S.R h (z j) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    rw [← S.dist_sq]
    exact pow_pos (dist_pos.mpr ((zeros j).1.1 i)) _
  have tests (j) := (S.tested (q := q) (z j)).mp ((exceptional_iff ..).mp (zeros j)).2
  have recover (f : ι → ℝ) (hf : ∀ j, ∑ i, weight S.p q (z j • S.e) i * f i = 0) :=
    interpolate S.levels S.level_bound (show (-(1 / 2 * (3 : ℕ)) : ℝ) < 0 by norm_num)
      (fun h => ∑ i ∈ S.layer h, q i * f i) size z inc inside pos
      (fun j => (S.grouped q f (z j)).trans (hf j))
  intro h hh
  constructor
  · simpa using recover (fun _ => 1) (by simpa using fun j => (tests j).1) h hh
  · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [sum_inner]
    simp only [real_inner_smul_left]
    exact recover _ (fun j => (tests j).2 _) h hh

/-- Cancellation within each layer propagates even beyond the sphere. -/
theorem Balanced.exceptional (hb : S.Balanced q) (t : ℝ)
    (away : ∀ i, t • S.e ≠ S.p i) : Exceptional S.p q (t • S.e) := by
  refine (exceptional_iff ..).mpr ⟨away, (S.tested t).mpr ⟨?_, ?_⟩⟩
  · have h := S.grouped q (fun _ => 1) t
    simp only [mul_one] at h
    rw [← h]
    exact Finset.sum_eq_zero fun a ha => by rw [(hb a ha).1, zero_mul]
  · intro v
    rw [← S.grouped q (fun i => inner ℝ (S.p i) v) t]
    apply Finset.sum_eq_zero
    intro h hh
    simp only [← real_inner_smul_left, ← sum_inner, (hb h hh).2, inner_zero_left, zero_mul]

end Shell
end
end Max.Hypotheses.Electrostatics.Diameter
