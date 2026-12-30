import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Physical
import Max.Hypotheses.PolyMax.ComplexDegree.Scaling
import Max.Hypotheses.PolyMax.Annulus.Dominant
import Mathlib.GroupTheory.Perm.Fin

/-! # A dominant sequence with large cycle values in every ordering -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift Electrostatics

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n}

/-- Integer strengths with one growing coordinate and all other entries one. -/
def spike (o : Fin n) (k : ℕ) (i : Fin n) : ℝ := if i = o then (k:ℝ)^6 else 1

def amplitude (o : Fin n) (k : ℕ) : Fin n → ℂ := fun i => spike o k i

theorem spike_pos {k : ℕ} (hk : 0 < k) (i : Fin n) : 0 < spike o k i := by
  unfold spike; split <;> positivity

theorem spike_full (gp : General p) (o : Fin n) :
    ∀ᶠ k in atTop, Full p (amplitude o k) := by
  have avoid : Tendsto (fun k : ℕ => (k:ℂ)⁻¹) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (inv_injective.comp (Nat.cast_injective (R := ℂ))).tendsto_cofinite
  filter_upwards [eventually_gt_atTop 0,avoid.eventually (pencil_full gp o 1)] with k hk full
  have nz : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have eq : amplitude o k = (k:ℂ)^6 • strengths o 1 (k:ℂ)⁻¹ := by
    funext i
    by_cases e : i = o <;> simp [amplitude,spike,strengths,coeff,e,nz,inv_pow]
  exact eq.symm ▸ full.smul (pow_ne_zero 6 nz)

private theorem large (hp : Function.Injective p) (o : Fin n) (G : ℝ) :
    ∀ᶠ k in atTop, ∃ M : ℝ, Dominant p (spike o k) o M ∧
      ∀ i j, i ≠ j → G+1 < M * dist (p i) (p j) := by
  have sep : ∀ᶠ M : ℝ in atTop, ∀ i j, i ≠ j →
      max 4 (G+1) < M * dist (p i) (p j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun ne =>
      (tendsto_id.atTop_mul_const (dist_pos.mpr (hp.ne ne))).eventually (eventually_gt_atTop _)
  have diam : ∀ᶠ M : ℝ in atTop, ∀ i j, dist (p i) (p j) ≤ M :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨M,big,size,rad,d⟩ := ((eventually_ge_atTop 4).and
    ((eventually_ge_atTop (n:ℝ)).and (sep.and diam))).exists
  have growth : Tendsto (fun k : ℕ => (k:ℝ)^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [growth.eventually (eventually_ge_atTop (M^24)),eventually_gt_atTop 0] with k h hk
  refine ⟨M,⟨big,size,fun i j ne => (le_max_left ..).trans (rad i j ne).le,d,
    (spike_pos hk _).ne',fun i ne => ?_⟩,fun i j ne => (le_max_right ..).trans_lt (rad i j ne)⟩
  simpa [spike,ne] using h

private theorem ratio (hn : 2 ≤ n) (e : Equiv.Perm (Fin n))
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    {i : Fin n} {C : ℝ} (small : ∀ j, i ≠ j → C * 2^n * d i < d j) :
    C < realCycle e d := by
  let f (k : Fin n) := 1 + d (e (finRotate n k)) / d (e k)
  have pos (k) : 1 ≤ f k := le_add_of_nonneg_right (div_pos (hd _) (hd _)).le
  let k := e.symm i
  have val : e k = i := e.apply_symm_apply _
  have moved : finRotate n k ≠ k :=
    Equiv.Perm.mem_support.mp (by rw [support_finRotate_of_le hn]; exact mem_univ _)
  have low : C * 2^n < f k := by
    apply lt_of_lt_of_le _ (le_add_of_nonneg_left zero_le_one)
    rw [lt_div_iff₀ (hd _),val]
    exact small _ (by rw [← val]; exact e.injective.ne moved.symm)
  rw [realCycle,lt_div_iff₀ (by positivity)]
  change C * 2^n < ∏ j, f j
  rw [← mul_prod_erase _ _ (mem_univ k)]
  exact low.trans_le (le_mul_of_one_le_right (zero_le_one.trans (pos _))
    (one_le_prod fun j _ => pos _))

theorem spike_large (hp : Function.Injective p) (hn : 2 ≤ n) (o : Fin n) (C : ℝ) :
    ∀ᶠ k in atTop,
      {x | Equilibrium p (spike o k) x}.encard = ((n-1:ℕ) : ℕ∞) ∧
      ∀ x, Equilibrium p (spike o k) x → ∀ e : Equiv.Perm (Fin n),
        C < (cycle e (radii (physical p x))).re := by
  have pos : 0 < max C 1 * 2^n := by positivity
  filter_upwards [large hp o (max C 1 * 2^n),eventually_gt_atTop 0] with k ⟨M,h,sep⟩ hk
  have nz (i) : spike o k i ≠ 0 := (spike_pos hk i).ne'
  refine ⟨by simpa [nz] using dominant_count h,fun x hx e => ?_⟩
  obtain ⟨i,_,near⟩ := h.localize hx
  have le := (le_div_iff₀ h.pos).mp (Metric.mem_closedBall.mp near)
  rw [radii_physical hx,cycle_real,Complex.ofReal_re]
  refine (le_max_left C 1).trans_lt
    (ratio hn e _ (fun j => norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1 j))) (i := i) ?_)
  intro j ne
  rw [← dist_eq_norm,← dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ h.pos.le
  have tri := mul_le_mul_of_nonneg_left (dist_triangle (p i) x (p j)) h.pos.le
  rw [dist_comm (p i) x] at tri
  linarith only [tri,sep i j ne,le,mul_le_mul_of_nonneg_left le pos.le]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
