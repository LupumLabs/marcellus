import Max.Hypotheses.PolyMax.Challenge.Insertion
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Preserving observations during one positive insertion

The old observations are followed individually by regular branches.
We rotate the new site to the last label so all old labels, including
those carrying a distance product, keep their exact positions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPlacement

open Electrostatics Challenge.Insertion Topology Filter

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space}

theorem targets (hp : Function.Injective p) (active : ∃ i, q i ≠ 0) (x : Space) :
    ∃ᶠ y in 𝓝 x, (∀ i, y ≠ p i) ∧ field p q y ≠ 0 := by
  have avoid : ∀ᶠ z in 𝓝[≠] x, ∀ i, z ≠ p i := by
    apply eventually_all.mpr
    intro i
    by_cases h : x = p i
    · rw [← h]
      exact self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
  rw [← frequently_frequently_nhds]
  refine (avoid.frequently.filter_mono nhdsWithin_le_nhds).mono fun z off => ?_
  obtain ⟨k,_,jet,_⟩ := exists_coulomb_jet_ne_zero hp active off
  have nz : ∃ᶠ v in 𝓝 z, field p q v ≠ 0 := by
    intro no
    have eq : field p q =ᶠ[𝓝 z] 0 := no.mono fun _ h => not_not.mp h
    apply jet
    rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply]
  have all : ∀ᶠ y in 𝓝 z, ∀ i, y ≠ p i := eventually_all.mpr fun i => isOpen_ne.mem_nhds (off i)
  exact (nz.and_eventually all).mono fun _ h => h.symm

theorem zero (ne : field p q x ≠ 0) (old : Nondegenerate p q y) :
    Nondegenerate (Fin.cons x p) (Fin.cons 0 q) y := by
  have eq : field (Fin.cons x p) (Fin.cons (0 : ℝ) q) = field p q := by
    funext z
    simp [field_cons,Conditioned.WeakSite.source]
  unfold Nondegenerate Equilibrium
  rw [eq]
  refine ⟨⟨?_,old.1.2⟩,old.2⟩
  simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  exact ⟨fun e => ne (e ▸ old.1.2),old.1.1⟩

theorem permute (e : Equiv.Perm (Fin n)) (h : Nondegenerate p q x) :
    Nondegenerate (p ∘ e) (q ∘ e) x := by
  have eq : field (p ∘ e) (q ∘ e) = field p q := by
    funext y
    exact Equiv.sum_comp e fun i => weight p q y i • (y-p i)
  unfold Nondegenerate Equilibrium
  rw [eq]
  exact ⟨⟨fun i => h.1.1 (e i),h.1.2⟩,h.2⟩

theorem keep {z : Fin m → Space} (live : ∀ j, Nondegenerate p q (z j))
    {P : (Fin m → Space) → Prop} (near : ∀ᶠ w in 𝓝 z, P w) :
    ∀ᶠ a in 𝓝 (p,q), ∃ w : Fin m → Space, P w ∧ ∀ j, Nondegenerate a.1 a.2 (w j) := by
  choose g base cont good using fun j => regular_branch (live j)
  have lim : Tendsto (fun a j => g j a) (𝓝 (p,q)) (𝓝 z) :=
    tendsto_pi_nhds.mpr fun j => (base j) ▸ (cont j).tendsto
  filter_upwards [lim.eventually near,eventually_all.mpr good] with a loc reg
  exact ⟨_,loc,reg⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPlacement
