import Navier.HangingFaceFlux.Quadtree.Conservation

/-! Trace pairings for the dual gap of `DualGap`, for any incidence whose adjacency and overlaps
are symmetric under exchanging the two sides. A trace per cell side gives an integrated trace per
side (`traceFlux`). Paired with the outward normals of a field that is zero on every side
meeting no member of `S`, it vanishes in two cases:

* the trace is `LevelTied` and the field is equal across every adjacency
  (`trace_pairing_eq_zero_of_levelTied`), with no length identity;
* the trace is equal across every adjacency, the field is `FluxTied` and `LevelTied`, and the
  overlap lengths satisfy `Incidence.Covers` (`trace_pairing_eq_zero_of_tied`).

Both are sums over ordered adjacent pairs whose terms change sign when the two sides are
exchanged (`sum_eq_zero_of_antisymm`). -/

namespace Navier.HangingFaceFlux.Quadtree.DualGap

open RepairContract.OldOptimum (Side)

/-- Integrated trace on side `s` of `K`. On a side meeting no member of `S` it is `side K` times
the cell's own trace, the multiplier of the prescribed normal. Otherwise it is the sum over the
members met of overlap length times the trace carried by the subface (`carried`): that of the
finer cell, or of `K` at equal level. -/
def traceFlux (I : Incidence) (S : Finset Cell) (t : Field) (K : Cell) (s : Side) : ℚ :=
  if I.Boundary S K s then side K * t K s
  else ∑ M ∈ S, if I.adj K s M then I.ovl K s M * carried t K s M else 0

/-- A sum over ordered pairs vanishes when exchanging the two sides negates the term. -/
theorem sum_eq_zero_of_antisymm (S : Finset Cell) (F : Cell → Side → Cell → ℚ)
    (h : ∀ K ∈ S, ∀ M ∈ S, ∀ s, F M (opposite s) K = -F K s M) :
    ∑ K ∈ S, ∑ s : Side, ∑ M ∈ S, F K s M = 0 := by
  have swap : ∀ G : Cell → Cell → ℚ, ∑ K ∈ S, ∑ M ∈ S, G K M = ∑ M ∈ S, ∑ K ∈ S, G K M :=
    fun G => Finset.sum_comm
  have e1 : ∑ K ∈ S, ∑ s : Side, ∑ M ∈ S, F K s M = ∑ K ∈ S, ∑ M ∈ S, ∑ s : Side, F K s M :=
    Finset.sum_congr rfl fun K _ => Finset.sum_comm
  have e2 : ∑ K ∈ S, ∑ M ∈ S, ∑ s : Side, F K s M =
      -∑ K ∈ S, ∑ M ∈ S, ∑ s : Side, F M s K := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [← Finset.sum_neg_distrib]
    calc ∑ s : Side, F K s M = ∑ s : Side, -F M (opposite s) K :=
          Finset.sum_congr rfl fun s _ => by rw [h K hK M hM s, neg_neg]
      _ = ∑ s : Side, -F M s K :=
          Fintype.sum_equiv (Function.Involutive.toPerm opposite opposite_opposite) _ _
            fun _ => rfl
  rw [e1]
  rw [swap (fun K M => ∑ s : Side, F M s K)] at e2
  linarith

theorem not_adj_opposite (I : Incidence) {K M : Cell} {s : Side} (ha : ¬ I.adj K s M) :
    ¬ I.adj M (opposite s) K :=
  fun h => ha (by simpa using (I.symm M (opposite s) K).1 h)

/-- Strong-class trace pairing. If the trace is `LevelTied`, the field is equal across every
adjacency and zero on every side meeting no member of `S`, the integrated traces paired with its
outward normals sum to zero. No length identity is used. -/
theorem trace_pairing_eq_zero_of_levelTied (I : Incidence) {S : Finset Cell} {t d : Field}
    (ht : I.LevelTied S t)
    (hd : ∀ K ∈ S, ∀ M ∈ S, ∀ s, I.adj K s M → d K s = d M (opposite s))
    (hb : ∀ K ∈ S, ∀ s, I.Boundary S K s → d K s = 0) :
    ∑ K ∈ S, ∑ s : Side, sgn s * traceFlux I S t K s * d K s = 0 := by
  let F : Cell → Side → Cell → ℚ := fun K s M =>
    if I.adj K s M then sgn s * (I.ovl K s M * carried t K s M) * d K s else 0
  have split : ∀ K ∈ S, ∀ s, sgn s * traceFlux I S t K s * d K s = ∑ M ∈ S, F K s M := by
    intro K hK s
    unfold traceFlux
    by_cases hB : I.Boundary S K s
    · rw [if_pos hB, hb K hK s hB, mul_zero]
      exact (Finset.sum_eq_zero fun M hM => if_neg (hB M hM)).symm
    · rw [if_neg hB, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun M _ => ?_
      simp only [F]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun s _ => split K hK s]
  refine sum_eq_zero_of_antisymm S F fun K hK M hM s => ?_
  simp only [F]
  by_cases ha : I.adj K s M
  · have hb' : I.adj M (opposite s) K := (I.symm K s M).1 ha
    rw [if_pos hb', if_pos ha, sgn_opposite, ← I.ovl_symm K s M, ← carried_symm I ht hK hM ha,
      ← hd K hK M hM s ha]
    ring
  · rw [if_neg (not_adj_opposite I ha), if_neg ha, neg_zero]

theorem carried_of_tied (I : Incidence) {S : Finset Cell} {t : Field}
    (ht : ∀ K ∈ S, ∀ M ∈ S, ∀ s, I.adj K s M → t K s = t M (opposite s)) {K M : Cell}
    (hK : K ∈ S) (hM : M ∈ S) {s : Side} (ha : I.adj K s M) : carried t K s M = t K s := by
  unfold carried
  split_ifs
  · rfl
  · exact (ht K hK M hM s ha).symm

/-- Hanging-sum trace pairing. If the trace is equal across every adjacency, the field is
`FluxTied` and `LevelTied` and zero on every side meeting no member of `S`, and the overlap
lengths satisfy `Incidence.Covers`, the integrated traces paired with its outward normals sum to
zero. -/
theorem trace_pairing_eq_zero_of_tied (I : Incidence) {S : Finset Cell} {t d : Field}
    (hcov : I.Covers S) (ht : ∀ K ∈ S, ∀ M ∈ S, ∀ s, I.adj K s M → t K s = t M (opposite s))
    (hf : I.FluxTied S d) (hl : I.LevelTied S d)
    (hb : ∀ K ∈ S, ∀ s, I.Boundary S K s → d K s = 0) :
    ∑ K ∈ S, ∑ s : Side, sgn s * traceFlux I S t K s * d K s = 0 := by
  have hlt : I.LevelTied S t := fun K hK M hM s ha _ => ht K hK M hM s ha
  let F : Cell → Side → Cell → ℚ := fun K s M =>
    if I.adj K s M then sgn s * (I.ovl K s M * (carried t K s M * carried d K s M)) else 0
  have split : ∀ K ∈ S, ∀ s, sgn s * traceFlux I S t K s * d K s = ∑ M ∈ S, F K s M := by
    intro K hK s
    unfold traceFlux
    by_cases hB : I.Boundary S K s
    · rw [if_pos hB, hb K hK s hB, mul_zero]
      exact (Finset.sum_eq_zero fun M hM => if_neg (hB M hM)).symm
    · rw [if_neg hB]
      have e1 : (∑ M ∈ S, if I.adj K s M then I.ovl K s M * carried t K s M else 0) =
          t K s * side K := by
        rw [hcov K hK s hB, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M hM => ?_
        split_ifs with ha
        · rw [carried_of_tied I ht hK hM ha]; ring
        · ring
      rw [e1]
      calc sgn s * (t K s * side K) * d K s = sgn s * t K s * (side K * d K s) := by ring
        _ = ∑ M ∈ S, F K s M := by
          rw [hf K hK s hB, Finset.mul_sum]
          refine Finset.sum_congr rfl fun M hM => ?_
          simp only [F]
          split_ifs with ha
          · rw [carried_of_tied I ht hK hM ha]; ring
          · ring
  rw [Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun s _ => split K hK s]
  refine sum_eq_zero_of_antisymm S F fun K hK M hM s => ?_
  simp only [F]
  by_cases ha : I.adj K s M
  · have hb' : I.adj M (opposite s) K := (I.symm K s M).1 ha
    rw [if_pos hb', if_pos ha, sgn_opposite, ← I.ovl_symm K s M, ← carried_symm I hlt hK hM ha,
      ← carried_symm I hl hK hM ha]
    ring
  · rw [if_neg (not_adj_opposite I ha), if_neg ha, neg_zero]

end Navier.HangingFaceFlux.Quadtree.DualGap
