import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramLift
import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramIndex
import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSheets
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Barrier

/-! # Both indices of the fully cleared determinant are exponentially large

For every n ≥ 2 distinct physical sites and one or more active strengths,
one finite sample of distinct physical observations forces both positive
and negative indices at least 2^(n−1). This uses exactly the multiplier
∏ᵢ (‖x−pᵢ‖+‖y−pᵢ‖). Subexponential linear constraints cannot remove
either sign on all off-site samples.

The interpolation uses freely chosen observations. Equilibria are a
special locus where the matrix is already diagonal. The proof does not
give any lower bound on their number or on either of their sign counts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Gram

open Signs InertiaIndex GramBalance GramSheets
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Space}
  {q : I → ℝ} {j : I}

def table {d : ℕ} (p : I → Space) (q : I → ℝ) (x : Fin d → Roots.Domain p) :=
  fun a b => Barrier.joint p q (x a) (x b)

theorem witness (inj : Function.Injective p) (active : q j ≠ 0)
    (many : 1 < Fintype.card I) :
    ∃ d ≤ Partial.budget (Fintype.card I) (Fintype.card I) 3,
      ∃ x : Fin d → Roots.Domain p, Function.Injective x ∧
        AtLeast (2^(Fintype.card I - 1)) (table p q x) 1 ∧
        AtLeast (2^(Fintype.card I - 1)) (table p q x) (-1) := by
  obtain ⟨z,c,hc,valid,pos,neg⟩ := GramSheets.signed inj q j
  have data : GramLift.Data p (SignedKernel.regular p) (SignedKernel.value p q) :=
    ⟨SignedKernel.exchange p q,SignedKernel.swap p,SignedKernel.guard inj,
      SignedKernel.formula inj q⟩
  have fit := Separation.change (Barrier.upper p q)
    (fun a b => (SignedKernel.physical_eq p q a b).symm)
  obtain ⟨d,le,x,mono,A,hA⟩ := GramLift.gram data valid fit
  have lift (w : ℝ) (hw : w ≠ 0)
      (h : test p q j w (fun s u => c * SignedKernel.value p q (z s) (z u))) :
      AtLeast (2^(Fintype.card I - 1)) (table p q x) w := by
    let M := fun s u : Face p q j w => SignedKernel.value p q (z s.val) (z u.val)
    let C := fun s : Face p q j w => A s.val
    have pull (s u : Face p q j w) :
        M s u = ∑ a, ∑ b, C s a * C u b * table p q x a b := by
      simpa only [M,C,table,Barrier.joint,SignedKernel.physical_eq] using hA s.val u.val
    rw [← GramBalance.half inj active many hw]
    exact GramIndex.lift (M := M) (K := table p q x) (A := C) (s := w) pull hc h
  exact ⟨d,le,x,mono,lift 1 one_ne_zero pos,lift (-1) (by norm_num) neg⟩

theorem obstruction (inj : Function.Injective p) (active : q j ≠ 0)
    (many : 1 < Fintype.card I) :
    ∃ d : ℕ, ∃ x : Fin d → Roots.Domain p, Function.Injective x ∧
      ∀ k : ℕ, ∀ g : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ),
        ((∀ v, g v = 0 → 0 ≤ form (table p q x) v) ∨
          (∀ v, g v = 0 → form (table p q x) v ≤ 0)) →
        2^(Fintype.card I - 1) ≤ k := by
  obtain ⟨d,_,x,mono,pos,neg⟩ := witness inj active many
  refine ⟨d,x,mono,fun _ g h => ?_⟩
  rcases h with h|h
  · exact features neg g fun v hz => by simpa using h v hz
  exact features pos g fun v hz => by simpa using h v hz

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Gram
