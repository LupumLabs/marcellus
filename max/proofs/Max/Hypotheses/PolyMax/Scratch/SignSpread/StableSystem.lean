import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableChart
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldOrdinary

/-! # Moving a physical fold with the array

We apply the implicit function theorem to the existing augmented
equations with strength increment, spatial position and unit kernel
as unknowns. Invertibility is exactly the ordinary fold predicate.
The equation for the spatial field alone is singular here.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableSystem

open Electrostatics Challenge Folds Set Filter Topology Metric Prepared

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {i : Fin n} {s : ℝ} {z v w : Space}

def equations (i : Fin n) (A : P n) := system (line A.1 A.2 i)

theorem smooth (i : Fin n) (w : Space) (off : ∀ j, z ≠ (line A.1 A.2 i s).1 j) :
    ContDiffAt ℝ 1 (Function.uncurry (equations i)) (A,s,z,w) :=
  smooth_test (f := fun b : P n × State => b.1 + Generic.axis i b.2.1)
    (contDiffAt_fst.add ((Generic.smooth i).contDiffAt.comp _ contDiffAt_snd.fst))
    contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd off

structure Branch (i : Fin n) (A : P n) (s : ℝ) (z v : Space) (g : P n → State) : Prop where
  base : g A = (s,z,v)
  cont : ContinuousAt g A
  fold : ∀ᶠ B in 𝓝 A, Fold (line B.1 B.2 i) (g B).1 (g B).2.1 (g B).2.2
  unique : ∀ᶠ b : P n × State in 𝓝 (A,s,z,v),
    equations i b.1 b.2 = 0 → g b.1 = b.2

theorem branch (crit : Critical (line A.1 A.2 i s) z v)
    (fold : Fold (line A.1 A.2 i) s z v) : ∃ g, Branch i A s z v g := by
  obtain ⟨g,e,c,reg,unique⟩ := JetPersistence.persistence_unique_at
    (F := equations i) (smooth (A := A) (s := s) i v crit.root.1) crit.zero fold
  exact ⟨g,e,c,reg.mono fun _ h => h.2,unique.mono fun _ h => h.mp⟩

theorem axis (crit : Critical (line A.1 A.2 i s) z v)
    (fold : Fold (line A.1 A.2 i) s z v)
    (other : Critical (line A.1 A.2 i s) z w) : w = v ∨ w = -v := by
  obtain ⟨c,e⟩ := FoldOrdinary.axis crit fold w
    (by simpa only [line,Generic.sites] using other.ker)
  have h := other.unit
  rw [e,norm_smul,mul_pow,crit.unit,mul_one,Real.norm_eq_abs,sq_abs] at h
  rcases sq_eq_one_iff.mp h with rfl|rfl <;> simp [e]

theorem neg {B : P n} (crit : Critical B z v) : Critical B z (-v) :=
  ⟨crit.root,by rw [norm_neg,crit.unit],by rw [map_neg,crit.ker,neg_zero]⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableSystem
