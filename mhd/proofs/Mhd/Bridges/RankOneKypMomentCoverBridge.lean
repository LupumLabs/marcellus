import Mhd.Generated.RankOneKypMomentCover
import Mhd.Bridges.RankOneKypScalarArithmetic
import Mhd.Frontiers.RankOneKypMomentDual
import Mhd.Frontiers.RankOneKypMomentSlice

/-! Closed cover geometry and the scalar obligation at each leaf. -/

namespace Mhd.RankOneKypMomentCover

open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open RankOneKypWitnessArithmetic (bind_eq_ok)
open RankOneKypMomentRigidity Continuation Moments

noncomputable section

def Contains (span : Span) (x : ℝ) : Prop :=
  span.lo.val ≤ 192000*x ∧ 192000*x ≤ span.hi.val

def Inside (cell : Cell) (ρ t : ℝ) : Prop := Contains cell.rho ρ ∧ Contains cell.t t

variable {cell l r : Cell} {axis : Axis} {ρ t : ℝ}

private theorem split_span {u : Span} {x : ℝ} (h : Contains u x) (m : U32) :
    Contains {u with hi := m} x ∨ Contains {u with lo := m} x :=
  (le_total (192000*x) (m.val : ℝ)).imp (fun hl => ⟨h.1, hl⟩) (fun hr => ⟨hr, h.2⟩)

theorem split_inside (h : bisect cell axis = ok (some (l, r))) (hi : Inside cell ρ t) :
    Inside l ρ t ∨ Inside r ρ t := by
  unfold bisect at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  split at h
  · cases h
  cases axis <;> cases h
  · exact (split_span hi.1 m).imp (fun a => ⟨a, hi.2⟩) (fun a => ⟨a, hi.2⟩)
  · exact (split_span hi.2 m).imp (fun a => ⟨hi.1, a⟩) (fun a => ⟨hi.1, a⟩)

def Excludes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (box : Cell) : Prop :=
  ∀ ⦃ρ t⦄, Inside box ρ t → ∀ s : Moments E, ¬s.Nine (pivot ceiling ρ) ρ t

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Excludes.join (h : bisect cell axis = ok (some (l,r)))
    (hl : Excludes E l) (hr : Excludes E r) : Excludes E cell := by
  intro ρ t hi
  exact (split_inside h hi).elim (fun a => hl a) (fun a => hr a)

/-- Unnormalized homogeneous Bernstein basis on a closed interval. -/
def basis (a : Span) (x : ℝ) (n i : ℕ) :=
  (192000*x-a.lo.val)^i * (a.hi.val-192000*x)^(n-i)

private theorem basis_nonneg {a : Span} {x : ℝ} (h : Contains a x) (n i : ℕ) :
    0 ≤ basis a x n i :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr h.1) _) (pow_nonneg (sub_nonneg.mpr h.2) _)

def sizeSq (p : Point ℝ) := 1 + (p.X^2 + p.Y^2 + p.Z^2 + p.P^2 + p.B^2 + p.H^2 + p.K^2)

/-- Each coefficient gives a quadratic form on the seven free coordinates
with constant coordinate one. Positive binomial factors may stay in the form. -/
theorem Excludes.bernstein {ι : Type*} [Fintype ι] {w : ι → ℝ} {tests : ι → Dual.Test}
    {ε : ℝ} (hw : ∀ i, 0 ≤ w i) (he : 0 < ε)
    (q : Fin 7 → Fin 3 → Point ℝ → ℝ) (hq : ∀ i j p, 0 ≤ q i j p)
    (hd : ∀ ⦃ρ t⦄, Inside cell ρ t → 0 < 120*ρ*(7-5*ρ))
    (identity : ∀ ⦃ρ t⦄, Inside cell ρ t → ∀ p : Point ℝ,
      (120*ρ*(7-5*ρ))^2 * (-Dual.sum w tests (pointMass p) (pivot ceiling ρ) ρ t - ε * sizeSq p) =
        ∑ i : Fin 7, ∑ j : Fin 3, basis cell.rho ρ 6 i.val * basis cell.t t 2 j.val * q i j p) :
    Excludes E cell := by
  intro ρ t hi s
  apply Dual.exclude (tests := tests) s hw he
  intro p
  apply le_trans (show ε ≤ ε * sizeSq p from le_mul_of_one_le_right he.le
    (le_add_of_nonneg_right (by positivity)))
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (hd hi))
  rw [identity hi p]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (basis_nonneg hi.1 _ _) (basis_nonneg hi.2 _ _)) (hq i j p)

def Covered (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (region : Region) : Prop :=
  ∃ box, root region = ok box ∧ Excludes E box

/-- The named point has a separate short split dual. -/
theorem slice (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Covered E .Slice := by
  unfold Covered root
  refine ⟨_, rfl, ?_⟩
  intro ρ t hi s
  norm_num [Inside, Contains] at hi
  rw [show ρ = 51/50 by linarith [hi], show t = 17/50 by linarith [hi]]
  exact Nine.slice_exclusion s

end
end Mhd.RankOneKypMomentCover
