import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Stability
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Cube

/-! # Coefficient bounds for a path test chosen on a single fiber -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Finset Lift Sheet

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (system p) D} {i o : Fin n} {e : Equiv.Perm (Fin n)}
  {s v : Finset (Fin n)} {b : Finset (Fin n) → ℝ}

/-- An arbitrary real multiaffine polynomial in the selected edge means. -/
def test (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (b : Finset (Fin n) → ℝ) (z : Point n) : ℂ :=
  ∑ v ∈ s.powerset, (b v : ℂ) * ∏ j ∈ v, edge e (radii z) j

theorem total (gp : General p) (ha : a ∈ locus h) (e : Equiv.Perm (Fin n))
    (cut : s ≠ univ) (b : Finset (Fin n) → ℝ) :
    trace h (test e s b) a = (degree n : ℂ) * b ∅ := by
  unfold trace test
  rw [sum_comm,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset s))]
  · simp [generic_eq gp h ha.1]
  intro v hv ne
  have proper : v ≠ univ := by
    rintro rfl
    exact cut (Subset.antisymm (subset_univ s) (mem_powerset.mp hv))
  rw [← mul_sum,edge_vanish gp ha e (nonempty_iff_ne_empty.mpr ne) proper,mul_zero]

/-- Only real positions are tested. The remaining lifts can have arbitrary phases. -/
def Positive (p : Fin n → Space) (a : Fin n → ℂ) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (b : Finset (Fin n) → ℝ) : Prop :=
  ∀ z, system p a z = 0 → RealPosition z → 0 ≤ (test e s b z).re

private theorem edge_real {z : Point n} (hz : system p a z = 0) (real : RealPosition z)
    (e : Equiv.Perm (Fin n)) (j : Fin n) :
    ((edge e (radii z) j).re : ℂ) = edge e (radii z) j := by
  obtain ⟨u,x,rfl⟩ := lift_of_real hz real
  let d (i : Fin n) := polarity (u i) * ‖x - p i‖
  have eq : radii (signed p u x) = fun i => (d i : ℂ) := by
    rw [signed,radii_sign]
    funext i
    cases h : u i <;> simp [d,h,radii,Path.flip,polarity]
  have val : edge e (radii (signed p u x)) j =
      ↑((d (e j) / d (e (finRotate n j)) + d (e (finRotate n j)) / d (e j)) / 2 : ℝ) :=
    by simp [edge,eq]
  rw [val,Complex.ofReal_re]

theorem real_test {z : Point n} (hz : system p a z = 0) (real : RealPosition z)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (b : Finset (Fin n) → ℝ) :
    (test e s b z).re = ∑ w ∈ s.powerset, b w * ∏ j ∈ w, (edge e (radii z) j).re := by
  have eq : ↑(∑ w ∈ s.powerset, b w * ∏ j ∈ w, (edge e (radii z) j).re : ℝ) =
      test e s b z := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,edge_real hz real,test]
  rw [← eq,Complex.ofReal_re]

def scaled (p : Fin n → Space) (i o : Fin n) (e : Equiv.Perm (Fin n)) (k : ℕ)
    (b : Finset (Fin n) → ℝ) (w : Finset (Fin n)) := b w * ∏ j ∈ w, weight p i o e k j

def sample (p : Fin n → Space) (i o : Fin n) (e : Equiv.Perm (Fin n)) (k : ℕ)
    (z : Point n) (w : Finset (Fin n)) :=
  ∏ j ∈ w, (edge e (radii z) j).re / weight p i o e k j

/-- One real lift near i for a prescribed vertex signing u. -/
structure Vertex (d : Fin n → ℕ) (p : Fin n → Space) (i o : Fin n) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (δ : ℝ) (k : ℕ) (u : Signs n) (z : Point n) : Prop where
  expansion : ∀ b, (test e s b z).re =
    ∑ w ∈ s.powerset, scaled p i o e k b w * sample p i o e k z w
  root : system p (input d o k) z = 0
  real : RealPosition z
  close : ∑ w ∈ s.powerset, |sample p i o e k z w - character e w u| ≤ δ
  unique : ∀ y ∈ Metric.closedBall (p i) (1 / width k),
    Electrostatics.Equilibrium p (charges (ray d o k) u) y → signed p u y = z

variable (d : Fin n → ℕ)

theorem samples (hp : Function.Injective p) (ne : i ≠ o) (hn : 2 ≤ n)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ k in atTop, ∃ Z : Signs n → Point n, ∀ u, Vertex d p i o e s δ k u (Z u) := by
  choose z real lim cover using cube d hp ne hn e
  have close (u) : ∀ᶠ k in atTop,
      ∑ w ∈ s.powerset, |sample p i o e k (z u k) w - character e w u| ≤ δ := by
    have approx (w) : Tendsto (fun k => sample p i o e k (z u k) w) atTop
        (𝓝 (character e w u)) := tendsto_finsetProd w (fun j _ => lim u j)
    have sum : Tendsto (fun k => ∑ w ∈ s.powerset,
        |sample p i o e k (z u k) w - character e w u|)
        atTop (𝓝 (∑ _ ∈ s.powerset, (0:ℝ))) := by
      refine tendsto_finsetSum s.powerset fun w _ => ?_
      simpa only [sub_self,abs_zero] using ((approx w).sub_const (character e w u)).abs
    simp only [sum_const_zero] at sum
    exact sum.eventually (ge_mem_nhds pd)
  filter_upwards [eventually_all.mpr real,eventually_all.mpr close,
    eventually_all.mpr cover,eventually_gt_atTop 0] with k good near all pk
  refine ⟨fun u => z u k,fun u => ⟨fun b => ?_,(good u).1,(good u).2,near u,all u⟩⟩
  rw [real_test (good u).1 (good u).2]
  refine sum_congr rfl fun w _ => ?_
  rw [scaled,sample,prod_div_distrib,mul_assoc]
  have pos : 0 < ∏ j ∈ w, weight p i o e k j :=
    prod_pos (fun j _ => weight_pos hp ne hn pk e j)
  exact (congrArg (b w * ·) (mul_div_cancel₀ _ pos.ne')).symm

/-- Positivity controls each coefficient in every weak-site scaling.
The estimate is simultaneous over the coefficients. -/
theorem local_bound (hp : Function.Injective p) (ne : i ≠ o) (hn : 2 ≤ n)
    (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) :
    ∀ᶠ k in atTop, ∀ b, Positive p (input d o k) e s b →
      ∀ v ⊆ s, |b v| * ∏ j ∈ v, weight p i o e k j ≤ 2 * b ∅ := by
  filter_upwards [samples d hp ne hn e s (show 0 < (1:ℝ)/4 by norm_num),
    eventually_gt_atTop 0] with k ⟨Z,h⟩ pk
  intro b ok v sub
  let r (w : Finset (Fin n)) := ∏ j ∈ w, weight p i o e k j
  have pos (w) : 0 < r w := prod_pos (fun j _ => weight_pos hp ne hn pk e j)
  have near (u) := (h u).close
  have le (u) : 0 ≤ ∑ w ∈ s.powerset, (b w * r w) * sample p i o e k (Z u) w :=
    (ok _ (h u).root (h u).real).trans_eq ((h u).expansion b)
  have bound := stable cut (b := fun w => b w * r w) le near sub
  rwa [abs_mul,abs_of_pos (pos v),show r ∅ = 1 from prod_empty,mul_one] at bound

/-- Each nonconstant coefficient decays at least as fast as k⁻³. -/
theorem rate (hp : Function.Injective p) (o : Fin n) (hn : 2 ≤ n)
    (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (sub : v ⊆ s) (nv : v.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ b, Positive p (input d o k) e s b →
      (k:ℝ)^3 * |b v| ≤ C * b ∅ := by
  obtain ⟨i,ne,c,pos,bound⟩ := growth hp o hn e nv
  refine ⟨2/c,by positivity,?_⟩
  filter_upwards [local_bound d hp ne hn e cut,eventually_gt_atTop 0] with k hk pk
  intro b ok
  have h := (mul_le_mul_of_nonneg_left (bound k pk) (abs_nonneg (b v))).trans (hk b ok v sub)
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  convert h using 1
  ring

/-- Uniform over orderings, cuts and adaptive coefficients.
The constant coefficient normalizes the trace. -/
theorem small (hp : Function.Injective p) (o : Fin n) (hn : 2 ≤ n) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)), s ≠ univ →
      ∀ b, b ∅ = 1 → Positive p (input d o k) e s b →
        ∀ v ⊆ s, v.Nonempty → |b v| < ε := by
  have each (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (cut : s ≠ univ)
      (v : Finset (Fin n)) (sub : v ⊆ s) (nv : v.Nonempty) :
      ∀ᶠ k in atTop, ∀ b, b ∅ = 1 → Positive p (input d o k) e s b → |b v| < ε := by
    obtain ⟨C,_,bound⟩ := rate d hp o hn e cut sub nv
    have pow : Tendsto (fun k : ℕ => (k:ℝ)^3) atTop atTop :=
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
    filter_upwards [bound,(pow.atTop_mul_const pe).eventually (eventually_gt_atTop C)]
      with k hk big
    intro b norm ok
    have le := hk b ok
    rw [norm,mul_one] at le
    exact lt_of_mul_lt_mul_left (le.trans_lt big) (by positivity)
  have uniform : ∀ᶠ k in atTop, ∀ e s, s ≠ univ → ∀ v ⊆ s, v.Nonempty →
      ∀ b, b ∅ = 1 → Positive p (input d o k) e s b → |b v| < ε :=
    eventually_all.mpr fun e => eventually_all.mpr fun s => eventually_all.mpr fun cut =>
      eventually_all.mpr fun v => eventually_all.mpr fun sub => eventually_all.mpr (each e s cut v sub)
  exact uniform.mono fun _ h e s cut b norm ok v sub nv => h e s cut v sub nv b norm ok

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
