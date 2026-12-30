import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGroup

/-! # Simultaneous removal with the four-donor tests

The family is closed under all the earlier root, fold and walk tests.
Charging at most 25 R n^32 incidences per record leaves more than
R n^32 disjoint rows through every remaining four-donor incidence.
The linear-depth observation of the given roots never changes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGroupPrice

open Electrostatics Level Challenge RaySurface JointWeakDeleteGeneric JointMixedStar
open JointMixedNetwork JointMixedColumns JointMixedGroup JointMixedRepeat
open JointMixedScales JointMixedScaleBudget JointMixedKept JointMixedNetworkPrice
open scoped Classical

set_option autoImplicit false
noncomputable section

structure Rich {n : ℕ} [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (k m R : ℕ) (F : Finset (Edge n)) : Prop where
  family : JointMixedWalk.Family p q j T (senders j) k 18 m F
  abundant : Abundant p q j T F (R*n^32)

/-- Retain the four-donor and walk tests after any previous deletion. -/
theorem price_on (m R : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ (T : Finset Space) (k : ℕ), ∀ G ⊆ pairs p q j T (senders j),
        ∃ F ⊆ G, Rich p q j T k m R F ∧
        G.card ≤ F.card + (k*T.card + B*n^56) := by
  letI : ∀ r, Fintype (JointMixedWalk.Code m r) := fun r => Fintype.ofFinite _
  obtain ⟨K,test⟩ := JointMixedScalePrice.extend_on
  obtain ⟨C,g⟩ := JointMixedRepeatPrice.budget 18 (JointMixedWalk.Code m)
  obtain ⟨L,cap⟩ := JointMixedColumns.size
  refine ⟨K*(2^3+19*97^3) + C + 25*L*R,?_⟩
  intro n _ p q j ready big T k G inc
  let I := senders j
  let P := JointMixedWalk.rule p q j T m
  let W := JointMixedRepeat.hit p q T P 18
  let A := labels p q T I (JointMixedWalk.Code m) 18
  let Y := names p q T
  let H := Sum.elim W (fits p q j T)
  let f := Sum.elim (fee (B := JointMixedWalk.Code m) n 18) (fun _ : Record n => 25*(R*n^32))
  have mono : ∀ t, ∀ U V : Finset (Edge n), U ⊆ V → ∀ e, H t U e → H t V e := by
    rintro (t|t)
    · rintro U V sub e ⟨hz,eq,x,hx,lo,reg,ok⟩
      exact ⟨hz,eq,x,hx,lo,reg,JointMixedWalk.mono p q j T m _ _ _ _ _ _ _ _ sub ok⟩
    exact JointMixedColumns.mono p q j T t
  have cover : ∀ t, ∀ e ∈ pairs p q j T I, H t (pairs p q j T I) e → t ∈ A.disjSum Y := by
    rintro (t|t) e he h
    · exact Finset.inl_mem_disjSum.mpr (JointMixedRepeat.cover P 18 _ _ he h)
    exact Finset.inr_mem_disjSum.mpr (show fits p q j T t _ _ from h).1
  obtain ⟨F,sub,s,d,le⟩ := test ready big (Finset.Subset.refl I) T k (tests n 18)
    H f _ mono cover G inc
  have rich : JointMixedPatterns.Dense (fits p q j T) (fun _ => 25*(R*n^32)) F :=
    fun t => d (.inr t)
  have base : JointMixedPatterns.Dense W (fee n 18) F := fun t => d (.inl t)
  refine ⟨F,sub,⟨JointMixedRepeatRoots.extract ready s base,abundant ready big s rich⟩,
    le.trans (Nat.add_le_add_left ?_ _)⟩
  rw [Finset.sum_disjSum]
  change k*T.card + I.card * (K*n) * cost (tests n 18) +
    ((∑ b ∈ A, fee n 18 b) + (∑ _b ∈ Y, 25*(R*n^32))) ≤ _
  have act : ∃ i, q i ≠ 0 := ⟨0,ready.prepared.active 0⟩
  have sz : I.card ≤ n := (JointMixedStar.count j).trans_le (Nat.sub_le ..)
  have one := Nat.mul_le_mul (Nat.mul_le_mul_right (K*n) sz) (JointMixedScaleBudget.budget n 18)
  have two := (g (p := p) T I act).trans (Nat.mul_le_mul_right _ sz)
  have three := Nat.mul_le_mul_right (25*(R*n^32)) (cap (p := p) act T)
  rw [Finset.sum_const,smul_eq_mul]
  apply (Nat.add_le_add (Nat.add_le_add_left one (k*T.card)) (Nat.add_le_add two three)).trans_eq
  rw [show order 18 = 54 by decide]
  ring

theorem price (m R : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ (T : Finset Space) (k : ℕ), ∃ F, Rich p q j T k m R F ∧
        (pairs p q j T (senders j)).card ≤ F.card + (k*T.card + B*n^56) := by
  obtain ⟨B,thin⟩ := price_on m R
  refine ⟨B,?_⟩
  intro n _ p q j r big T k
  obtain ⟨F,_,ok⟩ := thin r big T k _ (Finset.Subset.refl _)
  exact ⟨F,ok⟩

theorem star (m R : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {j : Fin n}, Ready p q → Hub q j →
      ∀ (s : Sample p q 0 z) (τ : ℝ) (a : Plane) (k : ℕ),
      ∃ F, Rich p q j (kept s τ 8 a) k m R F ∧
        JointMixedMatch.total s τ j 8 a ≤ F.card + (k*maxCount n + B*n^56) := by
  obtain ⟨B,h⟩ := price m R
  refine ⟨B,?_⟩
  intro n _ p q z j r big s τ a k
  obtain ⟨F,hF,le⟩ := h r big (kept s τ 8 a) k
  rw [population r big]
  exact ⟨F,hF,le.trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left k (kept_le s τ a)) _) _)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGroupPrice
