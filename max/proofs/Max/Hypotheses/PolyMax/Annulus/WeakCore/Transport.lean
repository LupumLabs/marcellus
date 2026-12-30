import Max.Hypotheses.PolyMax.Annulus.Family
import Max.Hypotheses.PolyMax.ComplexRoots.Selection

/-! # Transporting finite root selections to a deletion endpoint -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift

variable {n D : ℕ} {p : Fin n → Space} {a b c : Fin n → ℂ} {ε : ℝ}
  {P : Point n → Prop} {J : Type} [Fintype J]

def Inside (c : Fin n → ℂ) (ε : ℝ) (a : Fin n → ℂ) := ∀ i, ‖a i - c i‖ < ε

theorem Inside.near (h : Inside c ε a) : ∀ᶠ w in 𝓝 a, Inside c ε w := by
  apply eventually_all.mpr
  intro i
  have ct : Continuous (fun w : Fin n → ℂ => ‖w i - c i‖) := by fun_prop
  exact ct.continuousAt.eventually (gt_mem_nhds (h i))

theorem Inside.segment (x : Inside c ε a) (y : Inside c ε b)
    {t : ℂ} (small : ‖t‖ < 2) (i : Fin n) : ‖(a + t • (b-a)) i - c i‖ ≤ 5*ε := by
  have gap : ‖b i - a i‖ ≤ ε + ε := by
    rw [← sub_add_sub_cancel (b i) (c i) (a i)]
    exact (norm_add_le ..).trans (add_le_add (y i).le (by rw [norm_sub_rev]; exact (x i).le))
  change ‖a i + t * (b i - a i) - c i‖ ≤ _
  rw [add_sub_right_comm]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  exact (add_le_add (x i).le (mul_le_mul small.le gap (norm_nonneg _) zero_le_two)).trans_eq
    (by ring)

private theorem line_limit (a d : Fin n → ℂ) :
    Tendsto (fun t : ℂ => a + t • d) (𝓝[≠] 0) (𝓝 a) := by
  have cont : Continuous (fun t : ℂ => a + t • d) := by fun_prop
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  simpa using cont.continuousAt (x := 0) |>.tendsto

private theorem carries_max (h : Bounded (system p) D) (start : Inside c ε a)
    (sel : Carries J (system p a) P)
    (stable : ∀ w, Simple (system p a) w → P w → ∀ᶠ y in 𝓝 w, P y) :
    ∃ d ∈ h.good, Inside c ε d ∧ Carries J (system p d) P := by
  obtain ⟨d,hd⟩ := h.good_nonempty
  let u := fun t : ℂ => a + t • (d-a)
  have one : u 1 ∈ h.good := by simpa [u]
  have good := Bounded.generic (h := h) one (line p a (d-a))
  have near : Tendsto u (𝓝[≠] 0) (𝓝 a) := line_limit _ _
  obtain ⟨t,ht,ok,hit⟩ := ((good.filter_mono (nhdsNE_le_cofinite 0)).and
    (near.eventually (start.near.and (sel.near (joint_analytic p) stable)))).exists
  exact ⟨u t,ht,ok,hit⟩

/-- A selection at an arbitrary input persists up to an arbitrary endpoint,
which need not itself have enough simple roots. -/
theorem toward (h : Bounded (system p) D) (start : Inside c ε a) (stop : Inside c ε b)
    (sel : Carries J (system p a) P)
    (stable : ∀ d, (∀ i, ‖d i - c i‖ ≤ 5*ε) → ∀ w, Simple (system p d) w →
      ∀ᶠ y in 𝓝 w, P y ↔ P w) :
    ∃ u : ℂ → Fin n → ℂ, Tendsto u (𝓝[≠] 0) (𝓝 b) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), Inside c ε (u t) ∧ Carries J (system p (u t)) P := by
  have small (i) : ‖a i - c i‖ ≤ 5*ε := by linarith [start i,norm_nonneg (a i - c i)]
  obtain ⟨d,good,where_d,hit⟩ := carries_max h start sel (fun w root test =>
    (stable a small w root).mono fun _ e => e.mpr test)
  let u := fun t : ℂ => b + t • (d-b)
  have one : u 1 ∈ h.good := by simpa [u]
  have peak := Bounded.generic (h := h) one (line p b (d-b))
  have near : Tendsto u (𝓝[≠] 0) (𝓝 b) := line_limit _ _
  refine ⟨u,near,?_⟩
  filter_upwards [peak.filter_mono (nhdsNE_le_cofinite 0),near.eventually stop.near]
    with t ht close
  let v := fun s : ℂ => d + s • (u t - d)
  have left : v 0 = d := by simp [v]
  have right : v 1 = u t := by simp [v]
  refine ⟨close,?_⟩
  rw [← right]
  have initial : Carries J (system p (v 0)) P := by rwa [left]
  exact initial.transport (h := h) (u := v) (line p d (u t - d))
    (by rwa [left]) (by rwa [right]) (fun s hs => stable _ (where_d.segment close hs))

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
