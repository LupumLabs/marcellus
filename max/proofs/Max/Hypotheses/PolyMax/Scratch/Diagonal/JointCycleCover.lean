import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleSize

/-! # All but polynomially many physical components admit simultaneous returns

Edges are actual connected components of a single directed transfer.
Only the jumps from the end of one edge to the beginning of the next
use the approximate endpoint cells. Every jump stays on its own end
slice. Each edge occurs exactly once in the returned family.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleCover

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointMixedMinority
open JointCycleEnds JointCyclePairing JointCycleFlux JointCycleComponent JointCycleSize Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m L : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
  {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j} {M : Matching r d}
  {G : Finset (Plus p q i j)}

def Closed (M : Matching r d) (L : ℕ) (G : Finset (Plus p q i j)) :=
  ∃ next : ↥G ≃ ↥G, ∀ a, start L (next a).val = stop M L a.val

def returned (r : Ready p q) (d : Directed q i j) (T : Finset Space)
    (G : Finset (Plus p q i j)) :=
  mixed p q i j T ∩ G.image (edge r d)

theorem no_pole (h : Closed M L G) {a} (ha : a ∈ G) :
    a.val ≠ Sum.inr (Sum.inr ()) ∧ (M.partner a).val ≠ Sum.inr (Sum.inr ()) := by
  obtain ⟨next,link⟩ := h
  have eq (x y : Ends p q i j) (l : label L x = label L y) :
      x = .inr (.inr ()) ↔ y = .inr (.inr ()) := by
    rcases x with a|b|u <;> rcases y with c|e|v <;> simp [label] at l ⊢
  constructor
  · intro left
    obtain ⟨b,hb⟩ := next.surjective ⟨a,ha⟩
    have along := link b
    rw [hb] at along
    have right := (eq a.val (M.partner b).val along).mp left
    exact (M.partner b).property.not_ge ((left.trans right.symm) ▸ a.property.le)
  intro right
  have left := (eq (next ⟨a,ha⟩).val.val (M.partner a).val (link ⟨a,ha⟩)).mpr right
  exact (M.partner a).property.not_ge ((left.trans right.symm) ▸ (next ⟨a,ha⟩).val.property.le)

omit [NeZero m] in
theorem fee (r : Ready p q) (d : Directed q i j) (T : Finset Space)
    (G : Finset (Plus p q i j)) :
    (mixed p q i j T).card ≤ (returned r d T G).card + (univ \ G).card := by
  have sub : mixed p q i j T ⊆ returned r d T G ∪ (univ \ G).image (edge r d) := by
    intro C hc
    obtain ⟨a,rfl⟩ := covered r d hc
    by_cases h : a ∈ G
    · exact mem_union_left _ (mem_inter.mpr ⟨hc,mem_image_of_mem _ h⟩)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem cycles :
    ∃ K : ℕ, ∀ {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
      {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j} (M : Matching r d) (L : ℕ),
      ∃ G, Closed M L G ∧ (univ \ G).card ≤ K*(m+1)^8*(L+1)^6 := by
  obtain ⟨A,cap⟩ := vertices
  refine ⟨A*(2*rate+1),?_⟩
  intro m _ p q i j r d M L
  obtain ⟨G,_,bal,cost⟩ := JointCyclePacking.pack (JointCycleFlux.budget M L)
  exact ⟨G,bal.permutation,(cost.trans (Nat.mul_le_mul (cap M L) (both m L))).trans_eq (by
    generalize m+1 = n, L+1 = k, 2*rate+1 = v
    ring)⟩

theorem precision (H a : ℕ) :
    ∃ K : ℕ, ∀ {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
      {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j} (M : Matching r d),
      ∃ G, Closed M (H*(m+1)^a) G ∧ (univ \ G).card ≤ K*(m+1)^(8+6*a) ∧
        ∀ T, JointMixedPacking.count p q i j T ≤ (returned r d T G).card + K*(m+1)^(8+6*a) := by
  obtain ⟨K,h⟩ := cycles
  refine ⟨K*(H+1)^6,?_⟩
  intro m _ p q i j r d M
  obtain ⟨G,perm,small⟩ := h M (H*(m+1)^a)
  have cost : (univ \ G).card ≤ K*(H+1)^6*(m+1)^(8+6*a) := by
    have one := Nat.one_le_pow a (m+1) (by omega)
    have le : H*(m+1)^a + 1 ≤ (H+1)*(m+1)^a := by rw [add_mul,one_mul]; omega
    exact (small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))).trans_eq (by
      generalize m+1 = n, H+1 = h
      ring)
  refine ⟨G,perm,cost,fun T => ?_⟩
  rw [cardinality r d]
  exact (fee r d T G).trans (Nat.add_le_add_left cost _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleCover
