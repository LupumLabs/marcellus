import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Flat

/-! # A uniform obstruction to path amplification on actual real lifts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Finset Sheet Lift Electrostatics

variable {n k : ℕ} {p : Fin n → Space} {i o : Fin n}
  {e : Equiv.Perm (Fin n)} {s : Finset (Fin n)} {b : Finset (Fin n) → ℝ}

variable (d : Fin n → ℕ)

private theorem difference {δ : ℝ} {u : Signs n} {z : Point n}
    (hz : Vertex d p i o e s δ k u z)
    (cap : ∀ w ⊆ s, |scaled p i o e k b w| ≤ 2) :
    |(test e s b z).re - value e s (scaled p i o e k b) u| ≤ 2 * δ := by
  rw [hz.expansion,value,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hz.close (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (cap w (mem_powerset.mp hw)) (abs_nonneg _)

private theorem near_site (hp : Function.Injective p) (ne : i ≠ o) (hn : 2 ≤ n)
    (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k in atTop, ∀ b, b ∅ = 1 → Positive p (input d o k) e s b →
      ∀ u, ∀ x ∈ Metric.closedBall (p i) (1 / width k),
      Equilibrium p (charges (ray d o k) u) x → (test e s b (signed p u x)).re ≤ 4 + ε := by
  let δ := ε / 12
  have pd : 0 < δ := by unfold δ; positivity
  filter_upwards [samples d hp ne hn e s pd,local_bound d hp ne hn e cut,remote_bound d hp i o hn e cut pd,
    eventually_gt_atTop 0] with k ⟨Z,hz⟩ bound far pk
  intro b norm ok u x hx root
  have cap (w) (sub : w ⊆ s) : |scaled p i o e k b w| ≤ 2 := by
    have pos : 0 < ∏ j ∈ w, weight p i o e k j := prod_pos fun j _ => weight_pos hp ne hn pk e j
    rw [scaled,abs_mul,abs_of_pos pos]
    simpa only [norm,mul_one] using bound b ok w sub
  have low (v) : -(2*δ) ≤ value e s (scaled p i o e k b) v := by
    have val := ok (Z v) (hz v).root (hz v).real
    linarith only [val,(abs_le.mp (difference d (hz v) cap)).2]
  obtain ⟨first,upper⟩ := erase cut low (e.symm i)
  have proper : s.erase (e.symm i) ≠ univ := fun eq =>
    notMem_erase (e.symm i) s (eq.symm ▸ mem_univ _)
  have second := (erase proper first ((finRotate n).symm (e.symm i))).2 u
  have last := far b norm ok u
  unfold remote at last
  rw [(hz u).unique x hx root]
  have err := (abs_le.mp (difference d (hz u) cap)).2
  have eq : ε = 12 * δ := by unfold δ; ring
  linarith only [err,upper u,second,last,eq]

/-- For fixed sites, take strengths asymptotic to k⁶ at o and one elsewhere. Even after seeing
the full fiber, no normalized multiaffine path test nonnegative at all real positions
can asymptotically amplify any one real-position lift by more than four. -/
theorem ceiling (gp : General p) (o : Fin n) (hn : 2 ≤ n) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k in atTop, Full p (input d o k) ∧
      ∀ (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)), s ≠ univ →
      ∀ b, b ∅ = 1 → Positive p (input d o k) e s b →
      ∀ z, system p (input d o k) z = 0 → RealPosition z → (test e s b z).re ≤ 4 + ε := by
  have all : ∀ᶠ k in atTop, ∀ i, i ≠ o → ∀ e s, s ≠ univ →
      ∀ b, b ∅ = 1 → Positive p (input d o k) e s b →
      ∀ u, ∀ x ∈ Metric.closedBall (p i) (1 / width k),
      Equilibrium p (charges (ray d o k) u) x → (test e s b (signed p u x)).re ≤ 4 + ε :=
    eventually_all.mpr fun _ => eventually_all.mpr fun ne =>
    eventually_all.mpr fun e => eventually_all.mpr fun _ =>
    eventually_all.mpr fun cut => near_site d gp.injective ne hn e cut pe
  filter_upwards [all,ray_full d gp o,eventually_all.mpr (dominant_signs d gp.injective o)]
    with k hk full dom
  refine ⟨full,?_⟩
  intro e s cut b norm ok z root real
  obtain ⟨u,x,rfl⟩ := lift_of_real root real
  have hx := ((signed_iff (q := ray d o k)).mp (full.simple _ root)).1
  obtain ⟨i,ne,near⟩ := (dom u).localize hx
  exact hk i ne e s cut b norm ok u x near hx

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
