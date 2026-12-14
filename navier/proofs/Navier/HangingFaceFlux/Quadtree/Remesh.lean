import Navier.HangingFaceFlux.Quadtree.Flux

/-! Refinement and coarsening as unchecked edits of leaf lists, the exact 2:1 balance
preconditions (H5), and amounts under remeshing and explicit transport (H10). The H5 theorems
certify edge balance of the edited list. They do not certify that it tiles. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)
open Cell

/-- Unchecked list edit: drop every copy of `K` and append its four children. It refines a mesh
only when `K` is a leaf below the resolution. For an absent `K` the children are added on top
of `L`. -/
def refine (L : List Cell) (K : Cell) : List Cell := L.filter (fun c => c ≠ K) ++ K.children

/-- Unchecked list edit: always prepend `P` and drop every direct child of `P` present in `L`. It
coarsens a mesh only when all four children are leaves. With an incomplete sibling group the
present children are still removed and `P` can overlap the cells that remain. -/
def coarsen (L : List Cell) (P : Cell) : List Cell := P :: L.filter (fun c => c ∉ P.children)

theorem mem_refine {L : List Cell} {K X : Cell} :
    X ∈ refine L K ↔ (X ∈ L ∧ X ≠ K) ∨ X ∈ K.children := by
  simp [refine]

theorem mem_coarsen {L : List Cell} {P X : Cell} :
    X ∈ coarsen L P ↔ X = P ∨ (X ∈ L ∧ X ∉ P.children) := by
  simp [coarsen]

/-- H5, refinement. For a balanced leaf list with disjoint interiors (`Separated`) and a leaf
`K` below the resolution `D`, refining `K` keeps edge 2:1 balance iff no neighbour of `K` is
coarser. Tiling is not assumed. -/
theorem refine_balanced_iff {D : ℕ} {L : List Cell} {K : Cell} (hK : K.l < D)
    (hbal : Balanced D L) (hsep : Separated D L) (hmem : K ∈ L) :
    Balanced D (refine L K) ↔ ∀ M ∈ L, Adj D K M → K.l ≤ M.l := by
  constructor
  · intro h M hM hadj
    by_contra hlt
    have hMK : M ≠ K := fun e => not_adj_self D K (e ▸ hadj)
    obtain ⟨a, b, hc⟩ := exists_child_adj hK hadj
    have hcm : K.child a b ∈ refine L K :=
      mem_refine.2 (Or.inr (mem_children.2 ⟨a, b, rfl⟩))
    have := h _ hcm M (mem_refine.2 (Or.inl ⟨hM, hMK⟩)) hc
    simp only [child] at this
    omega
  · intro pre X hX Y hY hXY
    rcases mem_refine.1 hX with ⟨hXL, hXK⟩ | hXc <;> rcases mem_refine.1 hY with ⟨hYL, hYK⟩ | hYc
    · exact hbal X hXL Y hYL hXY
    · obtain ⟨a, b, rfl⟩ := mem_children.1 hYc
      have hno : ¬ Overlap D K X := hsep K hmem X hXL (Ne.symm hXK)
      have hKX := adj_of_child_adj hK (adj_symm.1 hXY) hno
      have := hbal X hXL K hmem (adj_symm.1 hKX)
      simp only [child]
      omega
    · obtain ⟨a, b, rfl⟩ := mem_children.1 hXc
      have hno : ¬ Overlap D K Y := hsep K hmem Y hYL (Ne.symm hYK)
      have := pre Y hYL (adj_of_child_adj hK hXY hno)
      simp only [child]
      omega
    · obtain ⟨a, b, rfl⟩ := mem_children.1 hXc
      obtain ⟨a', b', rfl⟩ := mem_children.1 hYc
      simp only [child]
      omega

/-- H5, coarsening. For a balanced leaf list containing all four children of `P` below the
resolution `D`, coarsening them into `P` keeps balance iff no leaf next to `P` is finer than the
children. Neither tiling nor disjointness is assumed. -/
theorem coarsen_balanced_iff {D : ℕ} {L : List Cell} {P : Cell} (hP : P.l < D)
    (hbal : Balanced D L) (hkids : ∀ c ∈ P.children, c ∈ L) :
    Balanced D (coarsen L P) ↔ ∀ M ∈ L, M ∉ P.children → Adj D P M → M.l ≤ P.l + 1 := by
  constructor
  · intro h M hM hMc hadj
    exact h M (mem_coarsen.2 (Or.inr ⟨hM, hMc⟩)) P (mem_coarsen.2 (Or.inl rfl)) (adj_symm.1 hadj)
  · intro pre X hX Y hY hXY
    rcases mem_coarsen.1 hX with rfl | ⟨hXL, hXc⟩ <;> rcases mem_coarsen.1 hY with rfl | ⟨hYL, hYc⟩
    · exact absurd hXY (not_adj_self D _)
    · obtain ⟨a, b, hc⟩ := exists_child_adj hP hXY
      have := hbal _ (hkids _ (mem_children.2 ⟨a, b, rfl⟩)) Y hYL hc
      simp only [child] at this
      omega
    · exact pre X hXL hXc (adj_symm.1 hXY)
    · exact hbal X hXL Y hYL hXY

/-! ## Amounts under remeshing and transport -/

abbrev Amounts := Cell → ℚ

/-- One explicit transport step of length `dt`: each cell loses its outward flux. -/
def transport (u : Field) (dt : ℚ) (a : Amounts) : Amounts := fun K => a K - dt * rate u K

/-- Equal split of a parent amount over its children, as `start_rt0_episode`. -/
def refineAmounts (P : Cell) (a : Amounts) : Amounts :=
  fun c => if c ∈ P.children then a P / 4 else a c

/-- The parent amount is the sum of the child amounts. -/
def coarsenAmounts (P : Cell) (a : Amounts) : Amounts :=
  fun c => if c = P then (P.children.map a).sum else a c

theorem parent_not_mem_children (P : Cell) : P ∉ P.children := by
  intro h
  obtain ⟨a, b, e⟩ := mem_children.1 h
  have := congrArg Cell.l e
  simp only [child] at this
  omega

/-- H10, coarsening side, at the parent only. After an equal split of the parent amount and one
fine transport step, the coarsened parent amount equals one coarse transport step, provided the
four child outward fluxes sum to the parent outward flux. -/
theorem coarsen_transport_commute (uf uc : Field) (dt : ℚ) (a : Amounts) (P : Cell)
    (hrate : (P.children.map (rate uf)).sum = rate uc P) :
    coarsenAmounts P (transport uf dt (refineAmounts P a)) P = transport uc dt a P := by
  unfold coarsenAmounts
  rw [if_pos rfl]
  simp only [children, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hrate ⊢
  simp only [transport, refineAmounts, children, List.mem_cons, true_or, or_true, if_true,
    List.not_mem_nil]
  linear_combination (-dt) * hrate

/-- H10, refinement side, at the four children only and for a nonzero step. The equal split
commutes with one transport step iff every child carries a quarter of the parent's outward flux.
At step zero both orders agree for any rates. -/
theorem refine_transport_iff (uf uc : Field) {dt : ℚ} (hdt : dt ≠ 0) (a : Amounts) (P : Cell) :
    (∀ c ∈ P.children, transport uf dt (refineAmounts P a) c =
        refineAmounts P (transport uc dt a) c) ↔
      ∀ c ∈ P.children, rate uf c = rate uc P / 4 := by
  apply forall₂_congr
  intro c hc
  unfold transport refineAmounts
  simp only [if_pos hc]
  constructor
  · intro h
    have : dt * (rate uf c - rate uc P / 4) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hdt
    · linarith
  · intro h
    rw [h]
    ring

end Navier.HangingFaceFlux.Quadtree
