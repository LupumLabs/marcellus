import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSlab
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSelect

/-! # Concentration from screened comparisons on a fixed pool

The probe can differ at every retained root. Charge the whole
pool only on the uncovered starts, count each covered start once,
and select a single sender before spending its own final pairs.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseScreened

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedLinear JointOrderSpread JointOrderScale
open JointOrderStar JointBridgeSection JointDoseSecant JointDoseForce Set
open JointDoseSign JointDoseBalance Finset
open JointMixedNetwork JointOrderReuse JointDoseColumn JointDoseAverage
open JointDoseOutside JointDoseInventory JointDoseMargin
open JointDoseScreen
open JointDoseSlab JointDoseSelect Challenge
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H L N : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V : Finset ↥(senders j)}

def Covers (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (S : Finset ↥(senders j)) (L : ℕ) (u : Space) :=
  ∃ x y, (u = x ∨ u = y) ∧ ∃ i k w, ∃ V ⊆ S,
    Probe p q j T F m i x y k w V ∧ (∀ l ∈ V, l.val ≠ i) ∧
      ∃ H, (S \ V).card + H ≤ L ∧ Screen p q i j k x w.2 H

theorem from_slab {δ a b : ℝ} {u : Space}
    (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w V)
    (skip : ∀ l ∈ V, l.val ≠ i) (inc : V ⊆ S)
    (atEnd : u = x ∨ u = y) (geom : Slab p q i j k x w.2 δ a b)
    (cost : ((S \ V).card + 1 ≤ L ∧ δ + a*b ≤ 1) ∨
        ((S \ V).card ≤ L ∧ 250001 * (δ + a*b) ≤ 250000)) :
    Covers p q j T F m S L u := by
  refine ⟨x,y,atEnd,i,k,w,V,inc,h,skip,?_⟩
  rcases cost with h'|h'
  · exact ⟨1,h'.1,level r big sub good h geom h'.2⟩
  exact ⟨0,h'.1,margin r big sub good h geom h'.2⟩

theorem pointwise {u : Space} (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hit : Covers p q j T F m S L u) :
    Price p q j T F m S u L := by
  obtain ⟨x,y,e,i,k,w,V,inc,h,skip,H,fee,ok⟩ := hit
  exact Or.inr ⟨x,y,e,i,h.anchor,k,w,h.point,V,inc,H,fee,h.agrees,
    pays r big sub good h skip ok⟩

theorem fixed {Z : Finset Space} (r : Ready p q) (big : Hub q j)
    (sub : F ⊆ pool p q j T) (good : Good p q j T m F)
    (fund : ∀ x ∈ T, x ∉ Z → Covers p q j T F m S L x) :
    ∃ c : Space → ℕ, (∀ x ∈ T, Price p q j T F m S x (c x)) ∧
      ∑ x ∈ T, c x = (T \ Z).card*L + (T ∩ Z).card*S.card := by
  refine ⟨fun x => if x ∈ Z then S.card else L,fun x hx => ?_,?_⟩
  · dsimp
    split
    · exact Or.inl le_rfl
    exact pointwise r big sub good (fund x hx ‹_›)
  have dj : Disjoint (T \ Z) (T ∩ Z) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  conv_lhs => rw [← sdiff_union_inter T Z,sum_union dj]
  congr 1
  · exact (sum_congr rfl fun x hx => if_neg (mem_sdiff.mp hx).2).trans (by simp)
  exact (sum_congr rfl fun x hx => if_pos (mem_inter.mp hx).2).trans (by simp)

theorem select {Z : Finset Space} (r : Ready p q) (big : Hub q j)
    (sub : F ⊆ pool p q j T) (good : Good p q j T m F) (ne : S.Nonempty)
    (fund : ∀ x ∈ T, x ∉ Z → Covers p q j T F m S L x)
    (b : ↥(senders j) → ℕ)
    (budget : n*((T \ Z).card*L + (T ∩ Z).card*S.card) ≤
      S.card*N + n*(2*∑ l ∈ S, b l)) :
    ∃ l ∈ S, n*(T.card - (saved p q j T F m l.val).card - 2*b l) ≤ N := by
  obtain ⟨c,all,e⟩ := fixed r big sub good fund
  exact JointDoseAverage.select r big sub good ne b c all (e.symm ▸ budget)

theorem concentrate {Z : Finset Space} {A : ℕ} (r : Ready p q) (big : Hub q j)
    (sub : F ⊆ pool p q j T) (good : Good p q j T m F)
    (many : n ≤ A*S.card) (fund : ∀ x ∈ T, x ∉ Z → Covers p q j T F m S L x) :
    ∃ l ∈ S, n*(T.card - (saved p q j T F m l.val).card) ≤
      A*L*T.card + n*Z.card := by
  have ne : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((NeZero.pos n).trans_le many))
  have bound : n*((T \ Z).card*L + (T ∩ Z).card*S.card) ≤
      S.card*(A*L*T.card + n*Z.card) := by
    rw [mul_add]
    calc
      _ ≤ A*S.card*(T.card*L) + n*(Z.card*S.card) := by
        gcongr
        · exact sdiff_subset
        exact inter_subset_right
      _ = _ := by ring
  simpa using select r big sub good ne fund (fun _ => 0) (le_add_right bound)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseScreened
