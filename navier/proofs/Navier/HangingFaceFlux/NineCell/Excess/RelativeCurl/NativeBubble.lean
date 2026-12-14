import Navier.HangingFaceFlux.NineCell.Excess.RelativeCurl.Bubble

/-! The centered edge hats generate the relative homogeneous `Octree.Flux` on a parent patch. -/

namespace Navier.HangingFaceFlux.NineCell.Octree.Excess.RelativeCurl

open RepairGeometry (childAt childAt_idx mem_children_iff)

private theorem child_mem (B : Cube) (b : ChildBits) : childAt B b ∈ B.children :=
  mem_children_iff.mpr ⟨b, rfl⟩

private theorem child_width (B : Cube) (b : ChildBits) : (childAt B b).w (B.l + 1) = 1 :=
  Cube.w_of_le (by rfl)

private theorem child_pos (B : Cube) (b : ChildBits) (t : Fin 3) :
    (childAt B b).pos (B.l + 1) t = 2 * B.idx t + (b t : ℕ) := by
  rw [Cube.pos, child_width, mul_one, childAt_idx]

/-- Siblings meet across precisely the internal faces, with the same two tangential bits. -/
theorem onFace_children_iff (B : Cube) (b c : ChildBits) (t : Fin 3) (e : Fin 2) :
    OnFace (B.l + 1) (childAt B b) t e (childAt B c) ↔
      e = 1 - b t ∧ c t = 1 - b t ∧ ∀ s, s ≠ t → c s = b s := by
  have hopen (s : Fin 3) : AxisOpen (B.l + 1) (childAt B b) (childAt B c) s ↔ c s = b s := by
    simp only [AxisOpen, IvOpen, child_width, child_pos]
    constructor
    · intro h
      apply Fin.ext
      omega
    · rintro h
      rw [h]
      omega
  have hn :
      (if e = 1 then (childAt B b).pos (B.l + 1) t + (childAt B b).w (B.l + 1) =
          (childAt B c).pos (B.l + 1) t
        else (childAt B c).pos (B.l + 1) t + (childAt B c).w (B.l + 1) =
          (childAt B b).pos (B.l + 1) t) ↔ e = 1 - b t ∧ c t = 1 - b t := by
    simp only [child_width, child_pos]
    generalize b t = i
    generalize c t = j
    fin_cases e <;> fin_cases i <;> fin_cases j <;> simp <;> omega
  rw [OnFace, hn, hopen 0, hopen 1, hopen 2]
  constructor
  · rintro ⟨⟨he, hc⟩, h0, h1, h2⟩
    refine ⟨he, hc, fun s hs => ?_⟩
    fin_cases s
    · exact h0.resolve_left (Ne.symm hs)
    · exact h1.resolve_left (Ne.symm hs)
    · exact h2.resolve_left (Ne.symm hs)
  · rintro ⟨he, hc, h⟩
    exact ⟨⟨he, hc⟩, or_iff_not_imp_left.mpr (fun hs => h 0 (Ne.symm hs)),
      or_iff_not_imp_left.mpr (fun hs => h 1 (Ne.symm hs)),
      or_iff_not_imp_left.mpr (fun hs => h 2 (Ne.symm hs))⟩

private def faceChild (t : Fin 3) (n x y : Fin 2) : ChildBits :=
  fun s => if s = t then n else if s = p t then x else y

private theorem faceChild_bits (b : ChildBits) (t : Fin 3) (n : Fin 2) :
    faceChild t n (b (p t)) (b (q t)) = Function.update b t n := by
  funext s
  rcases axis_cases s t with rfl | rfl | rfl
  · simp [faceChild]
  · simp [faceChild, Function.update_of_ne]
  · simp [faceChild, Function.update_of_ne, Ne.symm (p_ne_q t)]

/-- Recover the actual positive face coordinate from an integrated interior normal. -/
def interiorNormal (h : ℚ) (v : InteriorFlux) (b : ChildBits) (t : Fin 3) (e : Fin 2) : ℚ :=
  if e = 1 - b t then v t (b (p t)) (b (q t)) / h ^ 2 else 0

private theorem interiorNormal_difference (h : ℚ) (v : InteriorFlux) (b : ChildBits) (t : Fin 3) :
    interiorNormal h v b t 1 - interiorNormal h v b t 0 =
      (midpointSign (b t) * v t (b (p t)) (b (q t))) / h ^ 2 := by
  unfold interiorNormal midpointSign
  generalize b t = j
  fin_cases j <;> norm_num [neg_div]

private theorem nonzero_area (B : Cube) : (side B / 2) ^ 2 ≠ 0 := by
  unfold side
  positivity

private theorem source_iff (B : Cube) (u : Flux) (v : InteriorFlux)
    (hc : ∀ b t e, u (childAt B b) (faceIx t e) = interiorNormal (side B / 2) v b t e) :
    Sourceless B.children u ↔ InteriorConservative v := by
  constructor
  · intro hs b
    have h := hs (childAt B b) (child_mem B b)
    simpa only [hc, interiorNormal_difference, ← Finset.sum_div, div_eq_zero_iff,
      or_iff_left (nonzero_area B)] using h
  · intro hv K hK
    obtain ⟨b, rfl⟩ := mem_children_iff.mp hK
    simp only [hc, interiorNormal_difference, ← Finset.sum_div, hv b, zero_div]

private theorem integrated_coordinates (B : Cube) (u : Flux)
    (ht : Strong (B.l + 1) B.children u) (hz : BoundaryZero (B.l + 1) B.children u) :
    ∃ v : InteriorFlux,
      ∀ b t e, u (childAt B b) (faceIx t e) = interiorNormal (side B / 2) v b t e := by
  let v (t : Fin 3) (x y : Fin 2) := (side B / 2) ^ 2 * u (childAt B (faceChild t 0 x y)) (faceIx t 1)
  refine ⟨v, fun b t e => ?_⟩
  let lo := faceChild t 0 (b (p t)) (b (q t))
  have hlo : lo = Function.update b t 0 := faceChild_bits b t 0
  by_cases he : e = 1 - b t
  · have heq : u (childAt B b) (faceIx t e) = u (childAt B lo) (faceIx t 1) := by
      have hbit : b t = 0 ∨ b t = 1 := by generalize b t = j; fin_cases j <;> decide
      rcases hbit with hb | hb
      · have hsame : lo = b := by rw [hlo, ← hb, Function.update_eq_self]
        rw [hsame, he, hb]
        rfl
      · have hadj : OnFace (B.l + 1) (childAt B lo) t 1 (childAt B b) := by
          apply (onFace_children_iff B lo b t 1).mpr
          rw [hlo]
          refine ⟨by simp, by simpa using hb, fun s hs => (Function.update_of_ne hs 0 b).symm⟩
        simpa [he, hb] using
          (ht (childAt B lo) (child_mem B lo) (childAt B b) (child_mem B b) t 1 hadj).symm
    rw [interiorNormal, if_pos he, heq]
    apply (eq_div_iff (nonzero_area B)).2
    exact mul_comm _ _
  · rw [interiorNormal, if_neg he]
    apply hz (childAt B b) (child_mem B b) t e
    intro M hM hface
    obtain ⟨c, rfl⟩ := mem_children_iff.mp hM
    exact he ((onFace_children_iff B b c t e).mp hface).1

private theorem centered_curlNormal (B : Cube) (a : CenteredLines) (b : ChildBits) (t : Fin 3)
    (e : Fin 2) : curlNormal (side (childAt B b)) (centeredLines a b) t e =
      interiorNormal (side B / 2) (bubbleIncidence a) b t e := by
  by_cases he : e = 1 - b t <;> simp [curlNormal, centered_circulation, interiorNormal, he]

/-- On the eight children of any dyadic parent, a rational `Flux` is strongly tied,
divergence-free and relative to the parent boundary exactly when it is the curl of the six
centered interior edge hats. The coordinates are stated on the child patch. -/
theorem nativeBubble_iff (B : Cube) (u : Flux) :
    (Strong (B.l + 1) B.children u ∧ Sourceless B.children u ∧ BoundaryZero (B.l + 1) B.children u) ↔
      ∃ a : CenteredLines, ∀ b t e,
        u (childAt B b) (faceIx t e) = curlNormal (side (childAt B b)) (centeredLines a b) t e := by
  constructor
  · rintro ⟨ht, hs, hz⟩
    obtain ⟨v, hc⟩ := integrated_coordinates B u ht hz
    have hv := (source_iff B u v hc).mp hs
    refine ⟨bubbleLift v, fun b t e => ?_⟩
    rw [centered_curlNormal, bubbleIncidence_lift hv, hc]
  · rintro ⟨a, ha⟩
    have hc (b : ChildBits) (t : Fin 3) (e : Fin 2) :
        u (childAt B b) (faceIx t e) = interiorNormal (side B / 2) (bubbleIncidence a) b t e := by
      rw [ha, centered_curlNormal]
    refine ⟨?_, (source_iff B u _ hc).mpr (bubbleIncidence_conservative a), ?_⟩
    · intro K hK M hM t e hadj
      obtain ⟨b, rfl⟩ := mem_children_iff.mp hK
      obtain ⟨c, rfl⟩ := mem_children_iff.mp hM
      obtain ⟨he, hct, htan⟩ := (onFace_children_iff B b c t e).mp hadj
      have he' : 1 - e = 1 - c t := congrArg (1 - ·) (he.trans hct.symm)
      rw [hc, hc, interiorNormal, if_pos he, interiorNormal, if_pos he',
        htan (p t) (p_ne_axis t), htan (q t) (q_ne_axis t)]
    · intro K hK t e hnone
      obtain ⟨b, rfl⟩ := mem_children_iff.mp hK
      have he : e ≠ 1 - b t := by
        intro he
        let c := Function.update b t e
        apply hnone (childAt B c) (child_mem B c)
        apply (onFace_children_iff B b c t e).mpr
        exact ⟨he, by simpa [c] using he, fun s hs => Function.update_of_ne hs e b⟩
      rw [hc, interiorNormal, if_neg he]

end Navier.HangingFaceFlux.NineCell.Octree.Excess.RelativeCurl
