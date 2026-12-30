import Max.Hypotheses.PolyMax.Challenge.Annulus.WeakCore
import Max.Hypotheses.PolyMax.Annulus.WeakTail

/-! # Counting the whole equilibrium set with a weak tail -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

open Annulus.WeakCore Annulus.WeakTail ComplexDegree Electrostatics

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n}
  {T : Finset (Fin n)} {M : ℝ}

theorem marked_peak (scale : Scale p o M) (active : q o ≠ 0)
    (peak : ∀ i, |q i| ≤ |q o|) : equilibria q p = isolatedLocus p q :=
  (Set.ext (fun _ => mem_iff)).trans (Annulus.Probe.all_isolated scale active peak)

theorem weak_core_all (scale : Scale p o M) (gap : Gap q o T (2*M)) :
    (equilibria q p).encard ≤ (budget n T.card / 2 : ℕ) := by
  rw [marked_peak scale gap.active gap.peak]
  exact Annulus.WeakCore.bound scale gap

theorem weak_core_polynomial_all (scale : Scale p o M) (gap : Gap q o T (2*M))
    (size : 2^T.card ≤ n^d) :
    (equilibria q p).encard ≤ (55296000 * n^(4+d) : ℕ) := by
  rw [marked_peak scale gap.active gap.peak]
  exact Annulus.WeakCore.polynomial scale gap size

/-- With nonzero strengths the main term is precisely the number of tail sites.
The two bounds apply without any regularity hypothesis. -/
theorem weak_tail (scale : Scale p o M) (gap : Gap q o T (base (2*M)))
    (nz : ∀ i, q i ≠ 0) :
    (n-T.card-degree (T.card+10) : ℕ) ≤ (nondegenerateEquilibria q p).encard ∧
    (equilibria q p).encard ≤ (n-T.card+error T.card : ℕ) := by
  have eq : equilibria q p = {x | Equilibrium p q x} := Set.ext (fun _ => mem_iff)
  have reg : nondegenerateEquilibria q p = {x | Nondegenerate p q x} :=
    Set.ext (fun _ => mem_nondegenerate_iff)
  rw [eq,reg,← active_card T nz]
  exact Annulus.WeakTail.count scale gap

namespace Grid

variable {b : Fin n → Fin 3 → ℤ} {H : ℝ}

theorem weak_tail (hn : 4 ≤ n) (gp : GeneralPosition (latticeSite ∘ b))
    (size : (n:ℝ) ≤ H) (coords : ∀ i j, |(b i j : ℝ)| ≤ H)
    (gap : Gap q o T (base (2*H^50))) (nz : ∀ i, q i ≠ 0) :
    (n-T.card-degree (T.card+10) : ℕ) ≤
      (nondegenerateEquilibria q (latticeSite ∘ b)).encard ∧
    (equilibria q (latticeSite ∘ b)).encard ≤ (n-T.card+error T.card : ℕ) :=
  Challenge.weak_tail (weak_core_scale hn gp size coords o) gap nz

end Grid

end
end Max.Hypotheses.PolyMax.Challenge
