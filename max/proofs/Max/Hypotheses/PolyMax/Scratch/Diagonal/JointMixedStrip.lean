import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOne
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSupport
import Max.Hypotheses.PolyMax.Challenge.Gluing.Maximum

/-! # What a sparse replay can test about actual connected pairs

A selected list of 2m starts on 2m+2 sites is too short to have
maximal length, independently of the rest of the physical array.
Every bearing loses the entire list at the sparse exclusion.
For any larger sample on the same array, one retained observation
requires an explicit number of extra names in its component.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStrip

open Electrostatics Level Challenge RaySurface RayAngle RayIntegral JointTailCensus
open JointWeakFloor JointTailComponent JointTailRoster JointPolynomialCrowd
open JointMixedKept JointMixedPacking JointWeakDeleteSpine JointWeakDeleteMerge
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m k r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin k → Space} {τ : ℝ} {a : Plane} {x : Space}

omit [NeZero n] in
/-- The off-site version used by the strip implies a lower bound
on exactly the matching functional in the one-donor criterion. -/
theorem before {i j : Fin n} {η : ℝ} {T : Finset Space}
    (h : ∃ u v : Fin k → Space, Function.Injective u ∧ Function.Injective v ∧
      ∀ l, u l ∈ T ∧ v l ∈ T ∧ Equilibrium p q (u l) ∧ Equilibrium p q (v l) ∧
        0 < (fderiv ℝ (field p q) (u l)).det ∧ (fderiv ℝ (field p q) (v l)).det < 0 ∧
        ∃ C ⊆ {w : ℝ × Space | w.1 ∈ Set.Icc (0:ℝ) 1 ∧ w.1 < η ∧
            Equilibrium p (load q (merge q i j) w.1) w.2},
          IsCompact C ∧ IsConnected C ∧ ((0:ℝ),u l) ∈ C ∧ ((0:ℝ),v l) ∈ C) :
    k ≤ JointMixedPacking.count p q i j T := by
  obtain ⟨u,v,fu,fv,pairs⟩ := h
  refine JointMixedPacking.below ⟨u,v,fu,fv,fun l => ?_,fun l =>
    ⟨(pairs l).1,(pairs l).2.1⟩⟩
  obtain ⟨_,_,ex,ey,pos,neg,C,sub,cp,con,x,y⟩ := pairs l
  exact ⟨ex,ey,pos,neg,C,fun _ hv => ⟨(sub hv).1,Or.inl (sub hv).2.2⟩,cp,con,x,y⟩

theorem extra (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ kept s τ r a)
    (T : Finset Space) :
    n^51 < T.card + (((roster z (cell p q (level n) x)).image z) \ T).card := by
  obtain ⟨mem,_,y,⟨hy,arr⟩,_⟩ := JointMixedKept.member s hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
  have big := (large hn hp hq h s hy).1
  have same := JointTailComponent.terminal hp hq h (room hn).2.2 s
    (JointTailCrowd.subset s hy.1) (j := j) arr
  rw [← same] at big
  rw [← Finset.card_image_of_injective _ s.inj] at big
  let S := (roster z (cell p q (level n) (z j))).image z
  have sub : S ⊆ T ∪ (S \ T) := by
    intro u hu
    by_cases inT : u ∈ T
    · exact Finset.mem_union_left _ inT
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu,inT⟩)
  exact big.trans_le ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))

theorem empty (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (size : k ≤ n^51) (r : ℕ) (a : Plane) :
    kept s τ r a = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_,_,y,hy,_⟩ := JointMixedKept.member s hx
  have big := (large hn hp hq h s hy.1).1
  exact big.not_ge ((Finset.card_le_univ _).trans ((Fintype.card_fin k).le.trans size))

theorem strip (hn : 128 ≤ n) (sites : n = 2*m+2)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (h : Floor p q τ)
    {u : Fin (2*m) → Space} (s : Sample p q 0 u) :
    2*m + 1 + 20*((n-1)/4) ≤ maxCount n ∧
      ∀ r a i j, JointMixedPacking.count p q i j (kept s τ r a) = 0 := by
  constructor
  · have lo := maxCount_linear (n := n) (by omega)
    omega
  intro r a i j
  have few : 2*m ≤ n^51 := (show 2*m ≤ n by omega).trans (Nat.le_self_pow (by decide) _)
  rw [empty hn hp hq h s few]
  exact Nat.eq_zero_of_le_zero (Nat.findGreatest_le _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStrip
