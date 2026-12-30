import Max.Hypotheses.PolyMax.Splitting.AccessIntervals
import Max.Hypotheses.PolyMax.Splitting.Motion

/-! # Access along affine parameter lines

Move sites and strengths affinely. Lift the signed parameter, the physical point and the nonnegative
inverse distances to a polynomial zero set. Compactness supplies a common
window for the lifts. Project to the magnitude of the parameter.
-/

namespace Max.Hypotheses.PolyMax.OneSite

open Electrostatics Filter Topology Set
open MvPolynomial Metric

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

namespace Access

private abbrev Coord (ι : Type*) := Option (Fin 3 ⊕ ι)
private abbrev Poly (ι : Type*) := MvPolynomial (Coord ι) ℝ

private def point (y : Coord ι → ℝ) : Space :=
  WithLp.toLp 2 (fun l => y (some (.inl l)))

private theorem point_continuous : Continuous (point (ι := ι)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun l => continuous_apply (some (.inl l) : Coord ι))

variable (p v : ι → Space)

private def encode (z : ℝ × Space) : Coord ι → ℝ
  | none => z.1
  | some (.inl l) => z.2 l
  | some (.inr i) => (dist z.2 ((p + z.1 • v) i))⁻¹

private def delta (i : ι) (l : Fin 3) : Poly ι :=
  X (some (.inl l)) - (C (p i l) + X none * C (v i l))

private theorem eval_delta (y : Coord ι → ℝ) (i : ι) (l : Fin 3) :
    eval y (delta p v i l) = point y l - (p + y none • v) i l := by
  simp only [delta, map_sub, map_add, map_mul, eval_X, eval_C, Pi.add_apply, Pi.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rfl

variable [Fintype ι] (q w : ι → ℝ)

private def energy : Poly ι :=
  (∑ i, (X (some (.inr i)) ^ 2 * (∑ l, delta p v i l ^ 2) - 1) ^ 2) +
    ∑ l, (∑ i, (C (q i) + X none * C (w i)) * X (some (.inr i)) ^ 3 * delta p v i l) ^ 2

private theorem nonneg (y : Coord ι → ℝ) : 0 ≤ eval y (energy p v q w) := by
  simp only [energy, map_add, map_sum, map_pow]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem zero_iff (y : Coord ι → ℝ) :
    eval y (energy p v q w) = 0 ↔
      (∀ i, (y (some (.inr i)) * dist (point y) ((p + y none • v) i)) ^ 2 = 1) ∧
      ∀ l, ∑ i, (q + y none • w) i * y (some (.inr i)) ^ 3 *
        (point y l - (p + y none • v) i l) = 0 := by
  simp only [energy, map_add, map_sum, map_pow, map_sub, map_mul, map_one, eval_C, eval_X,
    eval_delta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [mul_pow, EuclideanSpace.dist_sq_eq, Real.dist_eq, sub_eq_zero]

private theorem field_coord (y : Coord ι → ℝ)
    (inv : ∀ i, y (some (.inr i)) = (dist (point y) ((p + y none • v) i))⁻¹)
    (l : Fin 3) :
    ∑ i, (q + y none • w) i * y (some (.inr i)) ^ 3 * (point y l - (p + y none • v) i l) =
      field (p + y none • v) (q + y none • w) (point y) l := by
  simp only [field, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, weight, div_eq_mul_inv, ← inv_pow, inv]

variable {p v q w}

private theorem root {s : ℝ} {x : Space} (h : Equilibrium (p + s • v) (q + s • w) x) :
    eval (encode p v (s,x)) (energy p v q w) = 0 := by
  refine (zero_iff ..).mpr ⟨fun i => ?_, fun l => ?_⟩
  · change ((dist x ((p + s • v) i))⁻¹ * dist x ((p + s • v) i)) ^ 2 = 1
    rw [inv_mul_cancel₀ (dist_ne_zero.mpr (h.1 i)), one_pow]
  · rw [field_coord p v q w _ (fun _ => rfl)]
    change field (p + s • v) (q + s • w) x l = 0
    rw [h.2]
    rfl

private theorem decode {y : Coord ι → ℝ}
    (pos : ∀ i, 0 ≤ y (some (.inr i))) (h : eval y (energy p v q w) = 0) :
    Equilibrium (p + y none • v) (q + y none • w) (point y) ∧
      y = encode p v (y none, point y) := by
  obtain ⟨hr,hf⟩ := (zero_iff ..).mp h
  have mul (i : ι) : y (some (.inr i)) * dist (point y) ((p + y none • v) i) = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (pos i) dist_nonneg) zero_le_one).mp
    rw [one_pow]
    exact hr i
  have inv (i : ι) := eq_inv_of_mul_eq_one_left (mul i)
  refine ⟨⟨fun i hi => ?_, PiLp.ext fun l => ?_⟩, ?_⟩
  · have m := mul i
    rw [hi, dist_self, mul_zero] at m
    exact zero_ne_one m
  · rw [← field_coord p v q w _ inv]
    exact hf l
  · funext k
    rcases k with _ | (l | i)
    · rfl
    · rfl
    · exact inv i

omit [Fintype ι] in
private theorem sites_continuous (p v : ι → Space) (i : ι) :
    Continuous (fun s : ℝ => (p + s • v) i) := by
  simp only [Pi.add_apply, Pi.smul_apply]
  fun_prop

omit [Fintype ι] in
private theorem encode_continuous {K : Set Space} {r : ℝ}
    (clear : ∀ s ∈ closedBall (0 : ℝ) r, ∀ i, (p + s • v) i ∉ K) :
    ContinuousOn (encode p v) (closedBall (0 : ℝ) r ×ˢ K) := by
  apply continuousOn_pi.mpr
  rintro (_ | (l | i))
  · exact continuous_fst.continuousOn
  · exact ((PiLp.continuous_apply 2 _ l).comp continuous_snd).continuousOn
  · refine (continuous_snd.dist ((sites_continuous p v i).comp
      continuous_fst)).continuousOn.inv₀ ?_
    exact fun z hz => dist_ne_zero.mpr fun eq => clear z.1 hz.1 i (Set.mem_of_eq_of_mem eq.symm hz.2)

end Access

open Access

/-- An equilibrium in a compact window for arbitrarily small parameter
magnitudes gives an equilibrium for every sufficiently small magnitude.
Either sign is allowed, and the sign and the point may depend on the magnitude. -/
theorem eventual_hit_on_line [Fintype ι] {p v : ι → Space} {q w : ι → ℝ} {K : Set Space}
    (compact : IsCompact K) (away : ∀ y ∈ K, ∀ i, y ≠ p i)
    (inside : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ y ∈ K,
      Equilibrium (p + s • v) (q + s • w) y → K ∈ 𝓝 y)
    (hit : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ K, ∃ s : ℝ,
      |s| = t ∧ Equilibrium (p + s • v) (q + s • w) y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ K, ∃ s : ℝ,
      |s| = t ∧ Equilibrium (p + s • v) (q + s • w) y := by
  have clear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, (p + s • v) i ∉ K := by
    refine eventually_all.mpr fun i => (sites_continuous p v i).continuousAt
      (compact.isClosed.isOpen_compl.mem_nhds ?_)
    simp only [zero_smul, add_zero, mem_compl_iff]
    exact fun h => away _ h i rfl
  obtain ⟨r,hr,good⟩ := nhds_basis_closedBall.eventually_iff.mp
    (clear.and (eventually_nhdsWithin_iff.mp inside))
  have chart := encode_continuous (p := p) (v := v) (K := K) (r := r)
    (fun _ h => (good h).1)
  have bounded := (((isCompact_closedBall _ _).prod compact).image_of_continuousOn chart).isBounded
  obtain ⟨R,bound⟩ := (isBounded_iff_subset_ball 0).mp bounded
  let L : Set (Coord ι → ℝ) := closedBall 0 R ∩
    (point ⁻¹' K ∩ ⋂ i : ι, {y | 0 ≤ y (some (.inr i))})
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right
    ((compact.isClosed.preimage point_continuous).inter (isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply _)))
  have small {s : ℝ} (h : |s| < r) : s ∈ closedBall (0 : ℝ) r := by
    simpa [mem_closedBall, Real.dist_eq] using h.le
  refine eventual_projection (nonneg p v q w) hL
    (f := fun y => |y none|) (continuous_apply _).abs hr ?_ ?_ hit
  · rintro y ⟨_,hy,hpos⟩ eq ht
    obtain ⟨he,ey⟩ := decode (mem_iInter.mp hpos) eq
    have hs := small ht.2
    refine ⟨⟨point y,hy,y none,rfl,he⟩, inter_mem ?_ (inter_mem ?_ (iInter_mem.mpr ?_))⟩
    · exact mem_of_superset (isOpen_ball.mem_nhds
        (bound ⟨(y none,point y),⟨hs,hy⟩,ey.symm⟩)) ball_subset_closedBall
    · exact point_continuous.continuousAt.preimage_mem_nhds
        ((good hs).2 (abs_pos.mp ht.1) _ hy he)
    · intro i
      have pos : 0 < y (some (.inr i)) := by
        conv_rhs => rw [ey]
        exact inv_pos.mpr (dist_pos.mpr (he.1 i))
      exact (continuous_apply _).continuousAt.preimage_mem_nhds
        (mem_of_superset (lt_mem_nhds pos) Ioi_subset_Ici_self)
  · rintro t ht ⟨x,hx,s,rfl,he⟩
    refine ⟨encode p v (s,x), ⟨?_,hx,mem_iInter.mpr ?_⟩, root he,rfl⟩
    · exact ball_subset_closedBall (bound ⟨(s,x),⟨small ht.2,hx⟩,rfl⟩)
    · exact fun i => inv_nonneg.mpr dist_nonneg

/-- Velocity supported on one site. -/
def velocity (j : ι) (e : Space) : ι → Space := by
  classical
  exact Pi.single j e

theorem move_line (p : ι → Space) (j : ι) (e : Space) (s : ℝ) :
    p + s • velocity j e = move p j (s • e) := by
  classical
  funext i
  by_cases hi : i = j
  · subst i
    simp [velocity]
  · simp [velocity,Pi.single_eq_of_ne hi,move_other p _ hi]

/-- An equilibrium in a compact window for arbitrarily small displacement
magnitudes gives an equilibrium for every sufficiently small magnitude.
Either sign is allowed, and the sign and the point may depend on the magnitude. -/
theorem eventual_hit [Fintype ι] {p : ι → Space} {q : ι → ℝ} {j : ι} {e : Space} {K : Set Space}
    (compact : IsCompact K) (away : ∀ y ∈ K, ∀ i, y ≠ p i)
    (inside : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ y ∈ K,
      Equilibrium (move p j (s • e)) q y → K ∈ 𝓝 y)
    (hit : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ K, ∃ s : ℝ,
      |s| = t ∧ Equilibrium (move p j (s • e)) q y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ K, ∃ s : ℝ,
      |s| = t ∧ Equilibrium (move p j (s • e)) q y := by
  simpa only [move_line,smul_zero,add_zero] using
    (eventual_hit_on_line (p := p) (v := velocity j e) (q := q) (w := 0)
      compact away (by simpa only [move_line,smul_zero,add_zero] using inside)
        (by simpa only [move_line,smul_zero,add_zero] using hit))

end
end Max.Hypotheses.PolyMax.OneSite
