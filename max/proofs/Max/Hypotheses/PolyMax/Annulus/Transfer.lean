import Max.Hypotheses.PolyMax.Annulus.Trace

/-! # Transfer from maximizing fibers to arbitrary finite simple lists

Move toward a parameter attaining the largest simple count. The
annulus estimate holds at nearby good centers and continuity of the
selected branches gives the same estimate at the original center. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open ComplexRoots

namespace Lift

variable {n B : ℕ} {p : Fin n → Space} {q : Fin n → ℂ} {J : Type} [Fintype J]
  {x : J → Point n} {L : ℝ}

theorem SupportedWeight.transfer {V : Point n → ℝ} (v : SupportedWeight p V)
    (hn : 0 < n) (h : Bounded (system p) B)
    (pos : 0 ≤ L)
    (bound : ∀ᶠ a in 𝓝 q, ∀ b ∈ h.good, Box n a b →
      (∑ s, h.total V (Path.flip s b)) ≤ 2^n * L)
    (inj : Function.Injective x) (roots : ∀ j, Simple (system p q) (x j)) :
    ∑ j, V (x j) ≤ Real.exp 4 * L := by
  obtain ⟨a,ha⟩ := h.good_nonempty
  let u (t : ℂ) := q + t • (a-q)
  have start : u 0 = q := by simp [u]
  have one : u 1 ∈ h.good := by simpa [u]
  have pol : Pencil (system p ∘ u) := line p q (a-q)
  have good := Bounded.generic (h := h) one pol
  have near : Tendsto u (𝓝 (0:ℂ)) (𝓝 q) := by
    rw [← start]
    exact (show Continuous u by unfold u; fun_prop).continuousAt
  have base (j) : Simple ((system p ∘ u) 0) (x j) := by
    simpa only [Function.comp_apply,start] using roots j
  obtain ⟨g,g0,analytic,sol⟩ := pol.branches inj base
  have limit : Tendsto (fun t => ∑ j, V (g j t)) (𝓝[≠] (0:ℂ))
      (𝓝 (∑ j, V (x j))) := by
    apply tendsto_finsetSum
    intro j _
    rw [← g0 j]
    refine (v.support (analytic j) ?_).continuous.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [sol] with t ht using ⟨_,(ht.2 j).root⟩
  apply le_of_tendsto limit
  filter_upwards [good.filter_mono (nhdsNE_le_cofinite 0),
    sol.filter_mono nhdsWithin_le_nhds,(near.eventually bound).filter_mono nhdsWithin_le_nhds]
    with t ht hg hb
  exact (h.total_le (b := u t) hg.1 hg.2 (W := V) v.nonneg).trans
    ((v.trace h).select_linear ht hn pos hb)

/-- Pointwise sign averages bound the whole trace without choosing
a continuation for each sign. -/
theorem SupportedWeight.sum_le {V : Point n → ℝ} (v : SupportedWeight p V)
    (hn : 0 < n) (h : Bounded (system p) B) (pos : 0 ≤ L)
    (avg : ∀ᶠ a in 𝓝 q, ∀ b, Box n a b → ∀ z, system p b z = 0 →
      ∑ s, V (sign s z) ≤ 2^n * L)
    (inj : Function.Injective x) (roots : ∀ j, Simple (system p q) (x j)) :
    ∑ j, V (x j) ≤ Real.exp 4 * (B * L) := by
  refine v.transfer hn h (by positivity) ?_ inj roots
  filter_upwards [avg] with a ha b hb box
  rw [sum_flip hb]
  calc
    _ ≤ ∑ _z ∈ h.fiber b, (2:ℝ)^n * L :=
      Finset.sum_le_sum fun z hz => ha b box z ((h.mem).mp hz).root
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (h.card b)) pos) (by positivity)

theorem transfer (hn : 0 < n) (h : Bounded (system p) B)
    {W : Point n → ℂ} (an : ∀ a z, system p a z = 0 → AnalyticAt ℂ W z)
    (pos : 0 ≤ L)
    (bound : ∀ᶠ a in 𝓝 q, ∀ b ∈ h.good, Box n a b →
      (∑ s, h.total (fun z => ‖W z‖^2) (Path.flip s b)) ≤ 2^n * L)
    (inj : Function.Injective x) (roots : ∀ j, Simple (system p q) (x j)) :
    ∑ j, ‖W (x j)‖^2 ≤ Real.exp 4 * L :=
  (SupportedWeight.norm_sq an).transfer hn h pos bound inj roots

end Lift

end
end Max.Hypotheses.PolyMax.Annulus
