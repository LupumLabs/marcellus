import Max.Hypotheses.PolyMax.Challenge.Fixed.Record
import Max.Hypotheses.PolyMax.NeutralStability

/-! # Relative stability, including the neutral hyperplane -/

namespace Max.Hypotheses.PolyMax.Challenge.Fixed

open Electrostatics Filter Topology Set Path

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem Admissible.near (h : Admissible p q) : ∀ᶠ u in 𝓝 p, Admissible u q := by
  have inj := eventually_injective_family (g := fun i (u : Fin n → Space) => u i)
    (fun i => (continuous_apply i).continuousAt) h.inj
  rcases h.far with mass | dip
  · exact inj.mono fun _ i => ⟨i,h.active,.inl mass⟩
  have ct : Continuous (fun u : Fin n → Space => ∑ i, q i • u i) := by fun_prop
  filter_upwards [inj,ct.continuousAt.eventually_ne dip] with u hi hd
  exact ⟨hi,h.active,.inr hd⟩

theorem Admissible.bound (h : Admissible p q) :
    ∃ R : ℝ, ∀ᶠ u in 𝓝 p, ∀ x, Equilibrium u q x → ‖x‖ ≤ R := by
  by_cases mass : ∑ i, q i = 0
  · obtain ⟨R,_,b⟩ := neutral_exclusion mass (h.far.resolve_left (not_not.mpr mass))
    exact ⟨R,b⟩
  letI : Nonempty (Fin n) := ⟨⟨0,h.size⟩⟩
  obtain ⟨R,_,b⟩ := exterior_exclusion p mass
  exact ⟨R,((continuous_id.prodMk (continuous_const (y := q))).tendsto p).eventually b⟩

theorem Admissible.captured {f : ℝ → Fin n → Space} {t : ℝ}
    (h : Admissible (f t) q) (cont : ContinuousAt f t) :
    Folds.Captured (fun s => (f s,q)) t := by
  obtain ⟨R,b⟩ := h.bound
  obtain ⟨K,cp,stay⟩ := site_capture_of_bound h.inj h.active b
  exact ⟨K,cp,cont.eventually stay⟩

theorem Realizes.near (h : Realizes p q k) : ∀ᶠ u in 𝓝 p, Realizes u q k := by
  obtain ⟨R,b⟩ := h.toAdmissible.bound
  filter_upwards [h.toAdmissible.near,(site_stability_of_bound h.inj h.active b h.reg).2]
    with u ok hu
  refine ⟨ok,hu.2.2,?_⟩
  change (equilibria q u).encard = k
  rw [show equilibria q u = {x | Equilibrium u q x} from Set.ext fun _ => mem_iff,
    ← hu.1.cast_ncard_eq,hu.2.1,h.size_eq]

end
end Max.Hypotheses.PolyMax.Challenge.Fixed
