import Navier.HangingFaceFlux.Quadtree.Flux

/-! Global conservation by pairing atomic subfaces (H1). The incidence is abstract: an
adjacency relation with overlap lengths that is symmetric under exchanging the two sides.
Each atomic subface transmits the value of its finer cell. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)

/-- Outward sign of a side. -/
def sgn : Side → ℚ
  | .west => -1 | .east => 1 | .south => -1 | .north => 1

theorem sgn_opposite (s : Side) : sgn (opposite s) = -sgn s := by cases s <;> rfl

theorem univ_side : (Finset.univ : Finset Side) = {.west, .east, .south, .north} := by decide

theorem rate_eq_sum (u : Field) (K : Cell) :
    rate u K = ∑ s : Side, sgn s * side K * u K s := by
  rw [univ_side]
  simp [rate, net, sgn]
  ring

/-- An atomic incidence: `adj K s M` when `K`'s side `s` meets `M`, with overlap length. -/
structure Incidence where
  adj : Cell → Side → Cell → Prop
  dec : ∀ K s M, Decidable (adj K s M)
  ovl : Cell → Side → Cell → ℚ
  symm : ∀ K s M, adj K s M ↔ adj M (opposite s) K
  ovl_symm : ∀ K s M, ovl K s M = ovl M (opposite s) K

attribute [instance] Incidence.dec

variable (I : Incidence)

/-- Value carried by an atomic subface: the normal of the finer cell. -/
def carried (u : Field) (K : Cell) (s : Side) (M : Cell) : ℚ :=
  if M.l ≤ K.l then u K s else u M (opposite s)

/-- A side of `K` meeting no member of `S`. -/
def Incidence.Boundary (S : Finset Cell) (K : Cell) (s : Side) : Prop := ∀ M ∈ S, ¬ I.adj K s M

instance (S : Finset Cell) (K : Cell) (s : Side) : Decidable (I.Boundary S K s) := by
  unfold Incidence.Boundary; infer_instance

/-- On every side of a member of `S` that meets a member of `S`, `side K * u K s` equals the sum
over the members met of overlap length times carried value. This is an equation of fluxes only:
the zero field satisfies it for every incidence. For `squareIncidence` on a hanging coarse side
whose overlaps are the two fine halves it is the weak tie. -/
def Incidence.FluxTied (S : Finset Cell) (u : Field) : Prop :=
  ∀ K ∈ S, ∀ s, ¬ I.Boundary S K s →
    side K * u K s = ∑ M ∈ S, if I.adj K s M then I.ovl K s M * carried u K s M else 0

/-- Equal-level neighbours share their normal. -/
def Incidence.LevelTied (S : Finset Cell) (u : Field) : Prop :=
  ∀ K ∈ S, ∀ M ∈ S, ∀ s, I.adj K s M → M.l = K.l → u K s = u M (opposite s)

instance (S : Finset Cell) (u : Field) : Decidable (I.FluxTied S u) := by
  unfold Incidence.FluxTied; infer_instance

instance (S : Finset Cell) (u : Field) : Decidable (I.LevelTied S u) := by
  unfold Incidence.LevelTied; infer_instance

theorem carried_symm {S : Finset Cell} {u : Field} (h : I.LevelTied S u) {K M : Cell}
    (hK : K ∈ S) (hM : M ∈ S) {s : Side} (ha : I.adj K s M) :
    carried u K s M = carried u M (opposite s) K := by
  unfold carried
  by_cases h1 : M.l ≤ K.l <;> by_cases h2 : K.l ≤ M.l
  · rw [if_pos h1, if_pos h2]
    exact h K hK M hM s ha (by omega)
  · rw [if_pos h1, if_neg h2, opposite_opposite]
  · rw [if_neg h1, if_pos h2]
  · omega

/-- H1, for any incidence with the stated symmetry. Under `FluxTied` and `LevelTied` the cell
outward fluxes sum to the outflow through the sides meeting no member of `S`. Both hypotheses are
equations of fluxes; `fluxTied_of_strong` derives them for strongly tied fields from the length
identity `Incidence.Covers`. -/
theorem amount_rates_sum_eq_boundary {S : Finset Cell} {u : Field} (hf : I.FluxTied S u)
    (hl : I.LevelTied S u) :
    ∑ K ∈ S, rate u K =
      ∑ K ∈ S, ∑ s : Side, if I.Boundary S K s then sgn s * side K * u K s else 0 := by
  classical
  let T : ℚ := ∑ K ∈ S, ∑ s : Side, ∑ M ∈ S,
    if I.adj K s M then sgn s * (I.ovl K s M * carried u K s M) else 0
  have split_side : ∀ K ∈ S, ∀ s, sgn s * side K * u K s =
      (if I.Boundary S K s then sgn s * side K * u K s else 0) +
        ∑ M ∈ S, if I.adj K s M then sgn s * (I.ovl K s M * carried u K s M) else 0 := by
    intro K hK s
    by_cases hb : I.Boundary S K s
    · rw [if_pos hb, Finset.sum_eq_zero (fun M hM => if_neg (hb M hM)), add_zero]
    · rw [if_neg hb, zero_add, mul_assoc, hf K hK s hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      split_ifs <;> ring
  have total : ∑ K ∈ S, rate u K =
      (∑ K ∈ S, ∑ s : Side, if I.Boundary S K s then sgn s * side K * u K s else 0) + T := by
    simp only [T]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [rate_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => split_side K hK s
  have anti : T = -T := by
    let F : Cell → Side → Cell → ℚ := fun K s M =>
      if I.adj K s M then sgn s * (I.ovl K s M * carried u K s M) else 0
    have hT : T = ∑ K ∈ S, ∑ s : Side, ∑ M ∈ S, F K s M := rfl
    have step : ∀ M ∈ S, ∑ s : Side, ∑ K ∈ S, F K s M = -∑ t : Side, ∑ K ∈ S, F M t K := by
      intro M hM
      rw [← Fintype.sum_equiv (Function.Involutive.toPerm opposite opposite_opposite)
        (fun t => ∑ K ∈ S, F K (opposite t) M) (fun s => ∑ K ∈ S, F K s M) (fun _ => rfl),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun K hK => ?_
      simp only [F]
      by_cases ha : I.adj K (opposite t) M
      · have hb : I.adj M t K := by simpa using (I.symm K (opposite t) M).1 ha
        rw [if_pos ha, if_pos hb, sgn_opposite, I.ovl_symm K (opposite t) M, opposite_opposite,
          carried_symm I hl hK hM ha, opposite_opposite]
        ring
      · have hb : ¬ I.adj M t K := fun hb => ha (by simpa using (I.symm M t K).1 hb)
        rw [if_neg ha, if_neg hb, neg_zero]
    calc T = ∑ K ∈ S, ∑ M ∈ S, ∑ s : Side, F K s M := by
          rw [hT]; exact Finset.sum_congr rfl fun K _ => Finset.sum_comm
      _ = ∑ M ∈ S, ∑ K ∈ S, ∑ s : Side, F K s M := Finset.sum_comm
      _ = ∑ M ∈ S, ∑ s : Side, ∑ K ∈ S, F K s M :=
          Finset.sum_congr rfl fun M _ => Finset.sum_comm
      _ = ∑ M ∈ S, -∑ t : Side, ∑ K ∈ S, F M t K := Finset.sum_congr rfl step
      _ = -T := by rw [Finset.sum_neg_distrib, hT]
  have hT : T = 0 := by linarith
  rw [total, hT, add_zero]

/-- On every side of a member of `S` that meets a member of `S`, the overlap lengths sum to the
side length. A length identity, not a covering: overlaps may repeat
(`covers_is_length_sum_not_union`). For `squareIncidence D` on `L.toFinset`, under `Separated D L`
and every level at most `D`, it is equivalent to `CoversGeometric`
(`covers_iff_geometric_of_separated`), and `Tiles D L` implies it (`covers_of_tiles`). -/
def Incidence.Covers (S : Finset Cell) : Prop :=
  ∀ K ∈ S, ∀ s, ¬ I.Boundary S K s → side K = ∑ M ∈ S, if I.adj K s M then I.ovl K s M else 0

instance (S : Finset Cell) : Decidable (I.Covers S) := by unfold Incidence.Covers; infer_instance

/-- A field equal across every adjacency satisfies both hypotheses of
`amount_rates_sum_eq_boundary` once the length identity `Incidence.Covers` holds. -/
theorem fluxTied_of_strong {S : Finset Cell} {u : Field} (hcov : I.Covers S)
    (hs : ∀ K ∈ S, ∀ M ∈ S, ∀ s, I.adj K s M → u K s = u M (opposite s)) :
    I.FluxTied S u ∧ I.LevelTied S u := by
  refine ⟨fun K hK s hb => ?_, fun K hK M hM s ha _ => hs K hK M hM s ha⟩
  rw [hcov K hK s hb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M hM => ?_
  by_cases ha : I.adj K s M
  · rw [if_pos ha, if_pos ha]
    unfold carried
    split_ifs
    · rfl
    · rw [← hs K hK M hM s ha]
  · rw [if_neg ha, if_neg ha, zero_mul]

/-- H1 on the torus, for any incidence with the stated symmetry and no boundary side: under
`FluxTied` and `LevelTied` the outward fluxes sum to zero. -/
theorem torus_amount_rates_sum_zero {S : Finset Cell} {u : Field} (hf : I.FluxTied S u)
    (hl : I.LevelTied S u) (hb : ∀ K ∈ S, ∀ s, ¬ I.Boundary S K s) :
    ∑ K ∈ S, rate u K = 0 := by
  rw [amount_rates_sum_eq_boundary I hf hl]
  exact Finset.sum_eq_zero fun K hK => Finset.sum_eq_zero fun s _ => if_neg (hb K hK s)

/-! ## The unit-square incidence -/

/-- Tangential overlap of `K`'s side `s` with `M`, in units of `2 ^ (-D)`. -/
def overlapUnits (D : ℕ) (K : Cell) (s : Side) (M : Cell) : ℕ :=
  match s with
  | .west | .east => min (K.y0 D + K.w D) (M.y0 D + M.w D) - max (K.y0 D) (M.y0 D)
  | .south | .north => min (K.x0 D + K.w D) (M.x0 D + M.w D) - max (K.x0 D) (M.x0 D)

/-- Edge adjacency of `Mesh.lean` with overlap lengths. They are the physical lengths only when
every participating cell has level at most `D`: beyond `D` the width `Cell.w` saturates. -/
def squareIncidence (D : ℕ) : Incidence where
  adj K s M := Cell.SideAdj D K s M
  dec _ _ _ := inferInstance
  ovl K s M := (overlapUnits D K s M : ℚ) / 2 ^ D
  symm _ _ _ := Cell.sideAdj_opposite
  ovl_symm K s M := by cases s <;> simp [overlapUnits, opposite, min_comm, max_comm]

/-- With `Separated`, distinct cells meeting the same side of `K` meet it in disjoint intervals. -/
theorem side_overlaps_disjoint_of_separated {D : ℕ} {L : List Cell} (hsep : Separated D L)
    {K M M' : Cell} {s : Side} (hM : M ∈ L) (hM' : M' ∈ L) (hne : M ≠ M')
    (h : Cell.SideAdj D K s M) (h' : Cell.SideAdj D K s M') :
    match s with
    | .west | .east => M.y0 D + M.w D ≤ M'.y0 D ∨ M'.y0 D + M'.w D ≤ M.y0 D
    | .south | .north => M.x0 D + M.w D ≤ M'.x0 D ∨ M'.x0 D + M'.w D ≤ M.x0 D := by
  have ho := hsep M hM M' hM' hne
  have hw := M.w_pos D
  have hw' := M'.w_pos D
  unfold Cell.Overlap at ho
  cases s <;> simp only [Cell.SideAdj] at h h' ⊢ <;> omega

end Navier.HangingFaceFlux.Quadtree
