import Max.Hypotheses.PolyMax.Annulus.Symmetry
import Max.Hypotheses.PolyMax.Annulus.Tensor
import Max.Hypotheses.PolyMax.ComplexRoots.Peak

/-! # Summing over the simple complex fiber

A local labeling at a maximizing parameter suffices. Sign changes act
on the whole fiber and never alter its spatial coordinates. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open ComplexRoots

namespace Lift

variable {n B : ℕ} {p : Fin n → Space} {a : Fin n → ℂ} {h : Bounded (system p) B}

private theorem sign_list (s : Fin n → Bool) (j : h.fiber a) :
    Simple (system p (Path.flip s a)) (sign s j.val) :=
  simple_sign s ((h.mem).mp j.property)

theorem good_flip (ha : a ∈ h.good) (s : Fin n → Bool) : Path.flip s a ∈ h.good :=
  (Bounded.complete ha ((involutive s).injective.comp Subtype.val_injective)
    (sign_list (h := h) s)).1

theorem sum_flip (ha : a ∈ h.good) (V : Point n → ℝ) :
    ∑ s, h.total V (Path.flip s a) = ∑ z ∈ h.fiber a, ∑ s, V (sign s z) := by
  rw [Finset.sum_comm (s := h.fiber a)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Bounded.total_eq ha ((involutive s).injective.comp Subtype.val_injective)
    (sign_list (h := h) s)]
  exact Finset.sum_attach (h.fiber a) (fun z => V (sign s z))

/-- A weight only needs harmonic supports along local solution branches. -/
structure SupportedWeight (p : Fin n → Space) (V : Point n → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ V z
  support : ∀ {g : ℂ → Point n} {t}, AnalyticAt ℂ g t →
    (∀ᶠ u in 𝓝 t, ∃ b, system p b (g u) = 0) → SupportedAt (V ∘ g) t

theorem SupportedWeight.norm_sq {W : Point n → ℂ}
    (an : ∀ a z, system p a z = 0 → AnalyticAt ℂ W z) :
    SupportedWeight p (fun z => ‖W z‖^2) where
  nonneg _ := sq_nonneg _
  support {g t} analytic reg := by
    obtain ⟨b,hb⟩ := reg.self_of_nhds
    exact SupportedAt.norm_sq ((an b _ hb).comp analytic)

theorem SupportedWeight.trace {V : Point n → ℝ} (v : SupportedWeight p V)
    (h : Bounded (system p) B) : Trace h.good (h.total V) where
  nonneg _ _ := Finset.sum_nonneg fun _ _ => v.nonneg _
  flip _ ha s := good_flip ha s
  punctures a ha i := by
    have atOne : slice a i 1 ∈ h.good := by rwa [slice_one]
    exact eventually_cofinite.mp (Bounded.generic atOne (vary p a i))
  support a i t ht := by
    let J := h.fiber (slice a i t)
    have sol (j : J) : Simple (system p (slice a i t)) j.val := (h.mem).mp j.property
    obtain ⟨g,_,analytic,reg⟩ := (vary p a i).branches Subtype.val_injective sol
    have each (j : J) : SupportedAt (V ∘ g j) t := by
      apply v.support (analytic j)
      filter_upwards [reg] with u hu using ⟨_,(hu.2 j).root⟩
    apply (SupportedAt.sum Finset.univ (fun j _ => each j)).congr
    filter_upwards [reg] with u hu
    exact (Bounded.total_eq ht hu.1 hu.2 V).symm

theorem trace (h : Bounded (system p) B) {W : Point n → ℂ}
    (an : ∀ a z, system p a z = 0 → AnalyticAt ℂ W z) :
    Trace h.good (h.total (fun z => ‖W z‖^2)) :=
  (SupportedWeight.norm_sq an).trace h

end Lift

end
end Max.Hypotheses.PolyMax.Annulus
