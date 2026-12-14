import Navier.HangingFaceFlux.NineCell.Composition

/-! The face incidence of octree leaves and the trace pairings of `DualGap`, lifted from the planar
`Quadtree.Incidence` and `Quadtree.DualGapPairing`. Faces are `Fin 6`: face `f` lies on axis
`axis f` at end `bit f`, with the numbering of `faceIx`, and `partner f` is the opposite face. An
`Incidence` is an adjacency of faces with overlap weights, symmetric under exchanging the two
sides; `cubeIncidence D` is `OnFace` with the overlap areas computed in the integer coordinates at
resolution `D`, meant for cubes of level at most `D` as `Tiles D L` provides. Above `D` they are
not the geometric adjacency and areas: the width `Cube.w` is `1`, and `ovl_saturates` gives two
level-two cubes at `D = 1` the weight `1/4` for a shared face of area `1/16`. The theorems of this
module and of `DualGap` hold for every `D`. A trace per cube face gives an integrated trace per
face (`traceFlux`). Paired with the outward normals of a field that is zero on every face meeting
no member of `S`, it vanishes in two cases:

* the trace is `LevelTied` and the field is equal across every adjacency
  (`trace_pairing_eq_zero_of_levelTied`), with no area identity;
* the trace is equal across every adjacency, the field is `FluxTied` and `LevelTied`, and the
  overlap weights satisfy `Incidence.Covers` (`trace_pairing_eq_zero_of_tied`). -/

namespace Navier.HangingFaceFlux.NineCell.Octree.DualGap

open Cube

/-! ## Faces -/

/-- Axis of face `f`. -/
def axis : Fin 6 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2

/-- End of face `f` on its axis: `0` low, `1` high. -/
def bit : Fin 6 → Fin 2
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1

/-- Outward sign of face `f`. -/
def sgn : Fin 6 → ℚ
  | 0 => -1 | 1 => 1 | 2 => -1 | 3 => 1 | 4 => -1 | 5 => 1

theorem faceIx_axis_bit (f : Fin 6) : faceIx (axis f) (bit f) = f := by fin_cases f <;> rfl

theorem faceIx_axis_flip (f : Fin 6) : faceIx (axis f) (1 - bit f) = partner f := by
  fin_cases f <;> rfl

theorem axis_faceIx (t : Fin 3) (e : Fin 2) : axis (faceIx t e) = t := by
  fin_cases t <;> fin_cases e <;> rfl

theorem bit_faceIx (t : Fin 3) (e : Fin 2) : bit (faceIx t e) = e := by
  fin_cases t <;> fin_cases e <;> rfl

@[simp] theorem partner_partner (f : Fin 6) : partner (partner f) = f := by fin_cases f <;> rfl

theorem axis_partner (f : Fin 6) : axis (partner f) = axis f := by fin_cases f <;> rfl

theorem bit_partner (f : Fin 6) : bit (partner f) = 1 - bit f := by fin_cases f <;> rfl

theorem sgn_partner (f : Fin 6) : sgn (partner f) = -sgn f := by fin_cases f <;> decide

/-! ## Incidence -/

/-- An atomic face incidence: `adj K f M` when face `f` of `K` meets `M`, with overlap weight. -/
structure Incidence where
  adj : Cube → Fin 6 → Cube → Prop
  dec : ∀ K f M, Decidable (adj K f M)
  ovl : Cube → Fin 6 → Cube → ℚ
  symm : ∀ K f M, adj K f M ↔ adj M (partner f) K
  ovl_symm : ∀ K f M, ovl K f M = ovl M (partner f) K

attribute [instance] Incidence.dec

variable (I : Incidence)

/-- Value carried by an atomic subface: the normal of `M` when `M` is finer than `K`, and that of
`K` otherwise. -/
def carried (u : Flux) (K : Cube) (f : Fin 6) (M : Cube) : ℚ :=
  if M.l ≤ K.l then u K f else u M (partner f)

/-- A face of `K` meeting no member of `S`. -/
def Incidence.Boundary (S : Finset Cube) (K : Cube) (f : Fin 6) : Prop := ∀ M ∈ S, ¬ I.adj K f M

instance (S : Finset Cube) (K : Cube) (f : Fin 6) : Decidable (I.Boundary S K f) := by
  unfold Incidence.Boundary; infer_instance

/-- On every face of a member of `S` that meets a member of `S`, `side K ^ 2 * u K f` equals the
sum over the members met of overlap weight times carried value. On a face whose overlaps are four
quarters of finer cubes it reads: the coarse normal is the mean of the four fine normals. -/
def Incidence.FluxTied (S : Finset Cube) (u : Flux) : Prop :=
  ∀ K ∈ S, ∀ f, ¬ I.Boundary S K f →
    side K ^ 2 * u K f = ∑ M ∈ S, if I.adj K f M then I.ovl K f M * carried u K f M else 0

/-- Equal-level neighbours share their normal. -/
def Incidence.LevelTied (S : Finset Cube) (u : Flux) : Prop :=
  ∀ K ∈ S, ∀ M ∈ S, ∀ f, I.adj K f M → M.l = K.l → u K f = u M (partner f)

instance (S : Finset Cube) (u : Flux) : Decidable (I.FluxTied S u) := by
  unfold Incidence.FluxTied; infer_instance

instance (S : Finset Cube) (u : Flux) : Decidable (I.LevelTied S u) := by
  unfold Incidence.LevelTied; infer_instance

/-- On every face of a member of `S` that meets a member of `S`, the overlap weights sum to the face
area `side K ^ 2`. An area identity: it does not require the overlaps to be disjoint. -/
def Incidence.Covers (S : Finset Cube) : Prop :=
  ∀ K ∈ S, ∀ f, ¬ I.Boundary S K f → side K ^ 2 = ∑ M ∈ S, if I.adj K f M then I.ovl K f M else 0

instance (S : Finset Cube) : Decidable (I.Covers S) := by unfold Incidence.Covers; infer_instance

theorem carried_symm {S : Finset Cube} {u : Flux} (h : I.LevelTied S u) {K M : Cube}
    (hK : K ∈ S) (hM : M ∈ S) {f : Fin 6} (ha : I.adj K f M) :
    carried u K f M = carried u M (partner f) K := by
  unfold carried
  by_cases h1 : M.l ≤ K.l <;> by_cases h2 : K.l ≤ M.l
  · rw [if_pos h1, if_pos h2]
    exact h K hK M hM f ha (by omega)
  · rw [if_pos h1, if_neg h2, partner_partner]
  · rw [if_neg h1, if_pos h2]
  · omega

/-- A field equal across every adjacency is `FluxTied` and `LevelTied` once the area identity
`Incidence.Covers` holds. -/
theorem fluxTied_of_strong {S : Finset Cube} {u : Flux} (hcov : I.Covers S)
    (hs : ∀ K ∈ S, ∀ M ∈ S, ∀ f, I.adj K f M → u K f = u M (partner f)) :
    I.FluxTied S u ∧ I.LevelTied S u := by
  refine ⟨fun K hK f hb => ?_, fun K hK M hM f ha _ => hs K hK M hM f ha⟩
  rw [hcov K hK f hb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M hM => ?_
  by_cases ha : I.adj K f M
  · rw [if_pos ha, if_pos ha]
    unfold carried
    split_ifs
    · rfl
    · rw [← hs K hK M hM f ha]
  · rw [if_neg ha, if_neg ha, zero_mul]

/-! ## The octree incidence -/

/-- `OnFace` read through `axis` and `bit`: for cubes of level at most `D`, face `f` of `K` meets
`M` in a set of positive area, `M` on the outer side. -/
def FaceAdj (D : ℕ) (K : Cube) (f : Fin 6) (M : Cube) : Prop := OnFace D K (axis f) (bit f) M

instance (D : ℕ) (K : Cube) (f : Fin 6) (M : Cube) : Decidable (FaceAdj D K f M) := by
  unfold FaceAdj; infer_instance

theorem axisOpen_comm (D : ℕ) (K M : Cube) (s : Fin 3) :
    AxisOpen D K M s ↔ AxisOpen D M K s := by
  unfold AxisOpen IvOpen
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, h4, h3⟩

theorem onFace_swap (D : ℕ) (K M : Cube) (t : Fin 3) (e : Fin 2) :
    OnFace D K t e M ↔ OnFace D M t (1 - e) K := by
  have hif : (if e = 1 then K.pos D t + K.w D = M.pos D t else M.pos D t + M.w D = K.pos D t) ↔
      (if 1 - e = 1 then M.pos D t + M.w D = K.pos D t else K.pos D t + K.w D = M.pos D t) := by
    fin_cases e <;> simp
  unfold OnFace
  rw [hif, axisOpen_comm D K M 0, axisOpen_comm D K M 1, axisOpen_comm D K M 2]

theorem faceAdj_symm (D : ℕ) (K : Cube) (f : Fin 6) (M : Cube) :
    FaceAdj D K f M ↔ FaceAdj D M (partner f) K := by
  unfold FaceAdj
  rw [axis_partner, bit_partner]
  exact onFace_swap D K M (axis f) (bit f)

/-- Overlap of the projections of `K` and `M` on axis `s`, in units of `2 ^ (-D)` for cubes of
level at most `D`; natural subtraction makes it `0` when they do not overlap. -/
def run (D : ℕ) (K M : Cube) (s : Fin 3) : ℕ :=
  min (K.pos D s + K.w D) (M.pos D s + M.w D) - max (K.pos D s) (M.pos D s)

theorem run_comm (D : ℕ) (K M : Cube) (s : Fin 3) : run D K M s = run D M K s := by
  unfold run; rw [min_comm, max_comm]

/-- The first axis other than `t`. -/
def tan1 : Fin 3 → Fin 3
  | 0 => 1 | 1 => 0 | 2 => 0

/-- The second axis other than `t`. -/
def tan2 : Fin 3 → Fin 3
  | 0 => 2 | 1 => 2 | 2 => 1

/-- Product of the projection overlaps of `K` and `M` on the two axes other than `axis f`, in
units of `4 ^ (-D)`. It ignores the normal axis: it is the area shared by face `f` of `K` with
`M` only when `FaceAdj D K f M` holds and both levels are at most `D` (`ovl_unguarded`). Every use
in `traceFlux`, `Incidence.FluxTied` and `Incidence.Covers` is guarded by the adjacency. -/
def ovlUnits (D : ℕ) (K : Cube) (f : Fin 6) (M : Cube) : ℕ :=
  run D K M (tan1 (axis f)) * run D K M (tan2 (axis f))

/-- Face adjacency of octree leaves with the overlap weights `ovlUnits`. A weight is the shared
face area only when the cubes are adjacent across that face and both levels are at most `D`;
for a cube of level above `D` the width `Cube.w` is `1` (`Cube.w_of_le`, `ovl_saturates`). -/
def cubeIncidence (D : ℕ) : Incidence where
  adj := FaceAdj D
  dec _ _ _ := inferInstance
  ovl K f M := (ovlUnits D K f M : ℚ) / 4 ^ D
  symm := faceAdj_symm D
  ovl_symm K f M := by simp only [ovlUnits, axis_partner, run_comm D K M]

/-- Control for the resolution: at `D = 1` the level-two cubes `(2,0,0,0)` and `(2,1,0,0)` are
adjacent across the face `1` of the first with weight `1/4`, while `side ⟨2, 0, 0, 0⟩ ^ 2` is
`1/16`. -/
theorem ovl_saturates :
    (cubeIncidence 1).adj ⟨2, 0, 0, 0⟩ 1 ⟨2, 1, 0, 0⟩ ∧
      (cubeIncidence 1).ovl ⟨2, 0, 0, 0⟩ 1 ⟨2, 1, 0, 0⟩ = 1 / 4 ∧
      side ⟨2, 0, 0, 0⟩ ^ 2 = 1 / 16 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Control for the guard: at `D = 2` the cubes `(2,0,0,0)` and `(2,2,0,0)` are not adjacent
across face `1` of the first, separated along `x`, yet their weight is `1/16`. -/
theorem ovl_unguarded :
    ¬ (cubeIncidence 2).adj ⟨2, 0, 0, 0⟩ 1 ⟨2, 2, 0, 0⟩ ∧
      (cubeIncidence 2).ovl ⟨2, 0, 0, 0⟩ 1 ⟨2, 2, 0, 0⟩ = 1 / 16 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- `Strong` of `Composition` read through `FaceAdj`. -/
theorem strong_iff {D : ℕ} {L : List Cube} {u : Flux} :
    Strong D L u ↔ ∀ K ∈ L, ∀ M ∈ L, ∀ f, FaceAdj D K f M → u K f = u M (partner f) := by
  constructor
  · intro h K hK M hM f ha
    have := h K hK M hM (axis f) (bit f) ha
    rwa [faceIx_axis_bit, faceIx_axis_flip] at this
  · intro h K hK M hM t e ho
    have ha : FaceAdj D K (faceIx t e) M := by
      unfold FaceAdj; rwa [axis_faceIx, bit_faceIx]
    have := h K hK M hM _ ha
    rwa [← faceIx_axis_flip (faceIx t e), axis_faceIx, bit_faceIx] at this

/-! ## Rates -/

/-- Net normal sum over the three axes. -/
def net (u : Flux) (K : Cube) : ℚ := ∑ t : Fin 3, (u K (faceIx t 1) - u K (faceIx t 0))

/-- Integrated divergence, the outward flux through the six faces. -/
def rate (u : Flux) (K : Cube) : ℚ := side K ^ 2 * net u K

theorem rate_eq_sum (u : Flux) (K : Cube) : rate u K = ∑ f, sgn f * side K ^ 2 * u K f := by
  have f00 : faceIx 0 0 = 0 := rfl
  have f01 : faceIx 0 1 = 1 := rfl
  have f10 : faceIx 1 0 = 2 := rfl
  have f11 : faceIx 1 1 = 3 := rfl
  have f20 : faceIx 2 0 = 4 := rfl
  have f21 : faceIx 2 1 = 5 := rfl
  simp only [rate, net, Fin.sum_univ_three, Fin.sum_univ_six, f00, f01, f10, f11, f20, f21, sgn]
  ring

/-! ## Trace pairings -/

/-- Integrated trace on face `f` of `K`: on a face meeting no member of `S`, the face area times
the cube's own trace; otherwise the sum over the members met of the overlap weight `I.ovl` times
the trace carried by the subface (`carried`). -/
def traceFlux (S : Finset Cube) (t : Flux) (K : Cube) (f : Fin 6) : ℚ :=
  if I.Boundary S K f then side K ^ 2 * t K f
  else ∑ M ∈ S, if I.adj K f M then I.ovl K f M * carried t K f M else 0

/-- A sum over ordered pairs vanishes when exchanging the two sides negates the term. -/
theorem sum_eq_zero_of_antisymm (S : Finset Cube) (F : Cube → Fin 6 → Cube → ℚ)
    (h : ∀ K ∈ S, ∀ M ∈ S, ∀ f, F M (partner f) K = -F K f M) :
    ∑ K ∈ S, ∑ f, ∑ M ∈ S, F K f M = 0 := by
  have swap : ∀ G : Cube → Cube → ℚ, ∑ K ∈ S, ∑ M ∈ S, G K M = ∑ M ∈ S, ∑ K ∈ S, G K M :=
    fun G => Finset.sum_comm
  have e1 : ∑ K ∈ S, ∑ f, ∑ M ∈ S, F K f M = ∑ K ∈ S, ∑ M ∈ S, ∑ f, F K f M :=
    Finset.sum_congr rfl fun K _ => Finset.sum_comm
  have e2 : ∑ K ∈ S, ∑ M ∈ S, ∑ f, F K f M = -∑ K ∈ S, ∑ M ∈ S, ∑ f, F M f K := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [← Finset.sum_neg_distrib]
    calc ∑ f, F K f M = ∑ f, -F M (partner f) K :=
          Finset.sum_congr rfl fun f _ => by rw [h K hK M hM f, neg_neg]
      _ = ∑ f, -F M f K :=
          Fintype.sum_equiv (Function.Involutive.toPerm partner partner_partner) _ _
            fun _ => rfl
  rw [e1]
  rw [swap (fun K M => ∑ f, F M f K)] at e2
  linarith

theorem not_adj_partner {K M : Cube} {f : Fin 6} (ha : ¬ I.adj K f M) :
    ¬ I.adj M (partner f) K :=
  fun h => ha (by simpa using (I.symm M (partner f) K).1 h)

/-- Strong-class trace pairing. If the trace is `LevelTied`, the field is equal across every
adjacency and zero on every face meeting no member of `S`, the integrated traces paired with its
outward normals sum to zero. No area identity is used. -/
theorem trace_pairing_eq_zero_of_levelTied {S : Finset Cube} {t d : Flux}
    (ht : I.LevelTied S t)
    (hd : ∀ K ∈ S, ∀ M ∈ S, ∀ f, I.adj K f M → d K f = d M (partner f))
    (hb : ∀ K ∈ S, ∀ f, I.Boundary S K f → d K f = 0) :
    ∑ K ∈ S, ∑ f, sgn f * traceFlux I S t K f * d K f = 0 := by
  let F : Cube → Fin 6 → Cube → ℚ := fun K f M =>
    if I.adj K f M then sgn f * (I.ovl K f M * carried t K f M) * d K f else 0
  have split : ∀ K ∈ S, ∀ f, sgn f * traceFlux I S t K f * d K f = ∑ M ∈ S, F K f M := by
    intro K hK f
    unfold traceFlux
    by_cases hB : I.Boundary S K f
    · rw [if_pos hB, hb K hK f hB, mul_zero]
      exact (Finset.sum_eq_zero fun M hM => if_neg (hB M hM)).symm
    · rw [if_neg hB, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun M _ => ?_
      simp only [F]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun f _ => split K hK f]
  refine sum_eq_zero_of_antisymm S F fun K hK M hM f => ?_
  simp only [F]
  by_cases ha : I.adj K f M
  · have hb' : I.adj M (partner f) K := (I.symm K f M).1 ha
    rw [if_pos hb', if_pos ha, sgn_partner, ← I.ovl_symm K f M, ← carried_symm I ht hK hM ha,
      ← hd K hK M hM f ha]
    ring
  · rw [if_neg (not_adj_partner I ha), if_neg ha, neg_zero]

theorem carried_of_tied {S : Finset Cube} {t : Flux}
    (ht : ∀ K ∈ S, ∀ M ∈ S, ∀ f, I.adj K f M → t K f = t M (partner f)) {K M : Cube}
    (hK : K ∈ S) (hM : M ∈ S) {f : Fin 6} (ha : I.adj K f M) : carried t K f M = t K f := by
  unfold carried
  split_ifs
  · rfl
  · exact (ht K hK M hM f ha).symm

/-- Hanging-sum trace pairing. If the trace is equal across every adjacency, the field is
`FluxTied` and `LevelTied` and zero on every face meeting no member of `S`, and the overlap weights
satisfy `Incidence.Covers`, the integrated traces paired with its outward normals sum to zero. -/
theorem trace_pairing_eq_zero_of_tied {S : Finset Cube} {t d : Flux}
    (hcov : I.Covers S) (ht : ∀ K ∈ S, ∀ M ∈ S, ∀ f, I.adj K f M → t K f = t M (partner f))
    (hf : I.FluxTied S d) (hl : I.LevelTied S d)
    (hb : ∀ K ∈ S, ∀ f, I.Boundary S K f → d K f = 0) :
    ∑ K ∈ S, ∑ f, sgn f * traceFlux I S t K f * d K f = 0 := by
  have hlt : I.LevelTied S t := fun K hK M hM f ha _ => ht K hK M hM f ha
  let F : Cube → Fin 6 → Cube → ℚ := fun K f M =>
    if I.adj K f M then sgn f * (I.ovl K f M * (carried t K f M * carried d K f M)) else 0
  have split : ∀ K ∈ S, ∀ f, sgn f * traceFlux I S t K f * d K f = ∑ M ∈ S, F K f M := by
    intro K hK f
    unfold traceFlux
    by_cases hB : I.Boundary S K f
    · rw [if_pos hB, hb K hK f hB, mul_zero]
      exact (Finset.sum_eq_zero fun M hM => if_neg (hB M hM)).symm
    · rw [if_neg hB]
      have e1 : (∑ M ∈ S, if I.adj K f M then I.ovl K f M * carried t K f M else 0) =
          t K f * side K ^ 2 := by
        rw [hcov K hK f hB, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M hM => ?_
        split_ifs with ha
        · rw [carried_of_tied I ht hK hM ha]; ring
        · ring
      rw [e1]
      calc sgn f * (t K f * side K ^ 2) * d K f = sgn f * t K f * (side K ^ 2 * d K f) := by ring
        _ = ∑ M ∈ S, F K f M := by
          rw [hf K hK f hB, Finset.mul_sum]
          refine Finset.sum_congr rfl fun M hM => ?_
          simp only [F]
          split_ifs with ha
          · rw [carried_of_tied I ht hK hM ha]; ring
          · ring
  rw [Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun f _ => split K hK f]
  refine sum_eq_zero_of_antisymm S F fun K hK M hM f => ?_
  simp only [F]
  by_cases ha : I.adj K f M
  · have hb' : I.adj M (partner f) K := (I.symm K f M).1 ha
    rw [if_pos hb', if_pos ha, sgn_partner, ← I.ovl_symm K f M, ← carried_symm I hlt hK hM ha,
      ← carried_symm I hl hK hM ha]
    ring
  · rw [if_neg (not_adj_partner I ha), if_neg ha, neg_zero]

end Navier.HangingFaceFlux.NineCell.Octree.DualGap
