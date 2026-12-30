import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelFar
import Max.Hypotheses.PolyMax.Sheet.Anchored
import Max.Hypotheses.PolyMax.ComplexDegree.Counting

/-! # One remote site shared by the entire signing cube

Anchor its sign positive, giving exactly one representative from each
antipodal pair in the extended cube. Every finite regular sample on a
prescribed nonzero level contributes to the corresponding isolated count
for all sufficiently small positive t. Original strengths may vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelEmbed

open Electrostatics Level Sheet Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space} {t : ℝ}

def extend (n : ℕ) : Signs n ≃ Anchored (0 : Fin (n+1)) where
  toFun s := ⟨Fin.cons true s,by simp⟩
  invFun b := fun i => b.val i.succ
  left_inv s := by ext; simp
  right_inv b := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases
    · simp [b.property]
    simp

def P (p : Fin n → Space) (c : Space) (t : ℝ) :=
  LevelFar.sites p c t ∘ finSuccEquiv n

def Q (q : Fin n → ℝ) (c : Space) (t : ℝ) :=
  LevelFar.charges q c t ∘ finSuccEquiv n

theorem signed (q : Fin n → ℝ) (c : Space) (t : ℝ) (s : Signs n) :
    charges (Q q c t) (extend n s) = Q (charges q s) c t := by
  funext i
  cases i using Fin.cases
  · simp [charges,Q,extend,polarity,LevelFar.charges]
  simp [charges,Q,extend,LevelFar.charges]

theorem parameters (hp : Function.Injective p) (q : Fin n → ℝ) (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (P p c t) ∧ 0 < Q q c t 0 := by
  have h := LevelFar.parameters hc hp (q := fun _ => 1) (fun _ => one_ne_zero)
  filter_upwards [h] with t ht
  exact ⟨ht.1.comp (finSuccEquiv n).injective,by simpa [Q,LevelFar.charges] using ht.2.2⟩

theorem relabel (r : Nondegenerate (LevelFar.sites p c t) (LevelFar.charges q c t) x) :
    Nondegenerate (P p c t) (Q q c t) x := by
  have eq : field (P p c t) (Q q c t) =
      field (LevelFar.sites p c t) (LevelFar.charges q c t) := by
    funext y
    exact (finSuccEquiv n).sum_comp (fun i =>
      weight (LevelFar.sites p c t) (LevelFar.charges q c t) y i •
        (y - LevelFar.sites p c t i))
  exact ⟨⟨fun i => r.1.1 (finSuccEquiv n i),by rw [eq]; exact r.1.2⟩,by rw [eq]; exact r.2⟩

theorem cost {J : Type} [Fintype J] {z : J → Space} (hc : c ≠ 0) (s : Sample p q c z) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Fintype.card J ≤ (isolatedLocus (P p c t) (Q q c t)).ncard := by
  choose g base cont good using fun j => LevelFar.branch hc (s.reg j)
  have inj := eventually_injective_family cont (by simpa only [base] using s.inj)
  filter_upwards [inj.filter_mono nhdsWithin_le_nhds,eventually_all.mpr good] with t hi hg
  let f (j : J) := g j t
  have sub : Set.range f ⊆ isolatedLocus (P p c t) (Q q c t) := by
    rintro _ ⟨j,rfl⟩
    have h := relabel (hg j).1
    exact ⟨h.1,h.isolated.mono fun _ e r => e r.2⟩
  have size := Set.ncard_le_ncard sub (isolated_equilibria_finite _ _).1
  rwa [Set.ncard_range_of_injective (show Function.Injective f from hi),
    Nat.card_eq_fintype_card] at size

theorem finite (hp : Function.Injective p) (q : Fin n → ℝ) (hc : c ≠ 0) :
    {x | Regular p q c x}.Finite := by
  by_contra infinite
  let C := 2^(n+1) * n * (9*n*(n-1)+16)
  obtain ⟨T,sub,card⟩ := Set.Infinite.exists_subset_card_eq infinite (C+1)
  have s : Sample p q c (Subtype.val : T → Space) :=
    ⟨Subtype.val_injective,fun j => sub j.property⟩
  obtain ⟨t,le,inj,live⟩ := ((cost hc s).and (parameters hp q hc)).exists
  have bound := ComplexDegree.worst inj 0 live.ne'
  rw [Fintype.card_coe,card] at le
  have lim : 16 * (isolatedLocus (P p c t) (Q q c t)).ncard ≤ C := by
    simpa [C,show n+1-2 = n-1 by omega] using bound
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelEmbed
