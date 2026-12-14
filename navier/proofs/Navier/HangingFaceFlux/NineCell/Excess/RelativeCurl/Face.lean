import Navier.HangingFaceFlux.NineCell.Excess.RelativeCurl.Reference

/-! The four-quarter face correction from positively oriented radial edge integrals. -/

namespace Navier.HangingFaceFlux.NineCell.Octree.Excess.RelativeCurl

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

@[local simp] private theorem fin4_two (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl

@[local simp] private theorem fin4_three (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

/-- Quarter-face order `00,10,01,11` in the two positively oriented tangential axes. -/
def quarterIx (a b : Fin 2) : Fin 4 := ⟨(a : ℕ) + 2 * (b : ℕ), by omega⟩

/-- The first two edges follow `p` and the last two follow `q`, in increasing half order. -/
def radialP (a : Fin 2) : Fin 4 := ⟨a, by omega⟩

def radialQ (a : Fin 2) : Fin 4 := ⟨2 + (a : ℕ), by omega⟩

/-- The four incidence columns from the radial integrals to quarter-face circulations. -/
def radialColumn (j : Fin 4) : Fin 4 → ℚ :=
  ![![-1, 0, 1, 0], ![0, -1, 0, 1], ![1, -1, 0, 0], ![0, 0, 1, -1]] j

def radialCirculation (β : Fin 4 → ℚ) (i : Fin 4) : ℚ :=
  ∑ j, β j * radialColumn j i

/-- The line coordinates of the four radial hats on the children on one side of the interface.
An edge along `p t` is centered transversely in `q t` and lies on the selected parent face.
An edge along `q t` is centered transversely in `p t` on that same face. -/
def radialLines (t : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ) (b : ChildBits) : CellLines :=
  fun s i j =>
    if b t ≠ e then 0
    else if s = p t ∧ i = 1 - b (q t) ∧ j = e then β (radialP (b (p t)))
    else if s = q t ∧ i = e ∧ j = 1 - b (p t) then β (radialQ (b (q t)))
    else 0

theorem radial_traceLine_onFace (t : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ)
    (b : ChildBits) (hb : b t = e) (d k : Fin 2) :
    traceLine (radialLines t e β b) t e d k =
      if d = 0 then (if k = 1 - b (q t) then β (radialP (b (p t))) else 0)
      else (if k = 1 - b (p t) then β (radialQ (b (q t))) else 0) := by
  fin_cases d <;> simp [traceLine, radialLines, hb, Ne.symm (p_ne_q t)]

/-- The two equal-size child cubes on opposite sides give the same interface trace. -/
theorem radial_tangentialTrace_interface (h : ℚ) (t : Fin 3) (e f : Fin 2) (β : Fin 4 → ℚ)
    (b c : ChildBits) (hb : b t = e) (hc : c t = f)
    (hp : b (p t) = c (p t)) (hq : b (q t) = c (q t)) (d : Fin 2) (x : ℚ) :
    tangentialTrace h (radialLines t e β b) t e d x =
      tangentialTrace h (radialLines t f β c) t f d x := by
  simp only [tangentialTrace, radial_traceLine_onFace t e β b hb,
    radial_traceLine_onFace t f β c hc, hp, hq]

/-- The edge endpoint values determine a common trace on the interior faces of either split
parent. `htan` is equality of the two tangential child bits. -/
theorem radial_traceLine_internal (t s : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ)
    (b c : ChildBits) (htan : ∀ r, r ≠ s → b r = c r) (d k : Fin 2) :
    traceLine (radialLines t e β b) s (1 - b s) d k =
      traceLine (radialLines t e β c) s (1 - c s) d k := by
  rcases axis_cases s t with rfl | rfl | rfl
  · have hz (a : ChildBits) : traceLine (radialLines s e β a) s (1 - a s) d k = 0 := by
      by_cases ha : a s = e
      · fin_cases d <;> simp [traceLine, radialLines, ha, Ne.symm (p_ne_q s)]
      · simp [traceLine, radialLines, ha]
    rw [hz, hz]
  · have hn := htan t (Ne.symm (p_ne_axis t))
    have hq := htan (q t) (Ne.symm (p_ne_q t))
    fin_cases d <;> simp [traceLine, radialLines, hn, hq, Ne.symm (p_ne_axis t),
      Ne.symm (q_ne_axis t), Ne.symm (p_ne_q t)]
  · have hn := htan t (Ne.symm (q_ne_axis t))
    have hp := htan (p t) (p_ne_q t)
    fin_cases d <;> simp [traceLine, radialLines, hn, hp, Ne.symm (p_ne_axis t),
      Ne.symm (q_ne_axis t)]

/-- On the selected interface, the actual radial edge circulations give the four columns. -/
theorem radial_circulation_onFace (t : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ)
    (b : ChildBits) (hb : b t = e) :
    circulation (radialLines t e β b) t e = radialCirculation β (quarterIx (b (p t)) (b (q t))) := by
  simp only [circulation, radial_traceLine_onFace t e β b hb]
  generalize b (p t) = a
  generalize b (q t) = c
  fin_cases a <;> fin_cases c <;>
    norm_num [quarterIx, radialP, radialQ, radialCirculation, radialColumn, Fin.sum_univ_four] <;> ring

/-- The radial hats have zero tangential endpoints on every other parent face. -/
theorem radial_traceLine_otherFace (t s : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ)
    (b : ChildBits) (h : s ≠ t ∨ b s ≠ e) (d k : Fin 2) :
    traceLine (radialLines t e β b) s (b s) d k = 0 := by
  by_cases hb : b t = e
  · have hflip (j : Fin 2) : j ≠ 1 - j := Ne.symm (flip_ne j)
    rcases axis_cases s t with rfl | rfl | rfl
    · exact False.elim ((h.resolve_left (not_not_intro rfl)) hb)
    · fin_cases d <;> simp [traceLine, radialLines, hb, hflip, Ne.symm (p_ne_axis t),
        Ne.symm (q_ne_axis t), Ne.symm (p_ne_q t)]
    · fin_cases d <;> simp [traceLine, radialLines, hb, hflip, Ne.symm (p_ne_axis t),
        Ne.symm (q_ne_axis t)]
  · simp [traceLine, radialLines, hb]

theorem radial_tangentialTrace_otherFace (h : ℚ) (t s : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ)
    (b : ChildBits) (hs : s ≠ t ∨ b s ≠ e) (d : Fin 2) (x : ℚ) :
    tangentialTrace h (radialLines t e β b) s (b s) d x = 0 := by
  simp [tangentialTrace, radial_traceLine_otherFace t s e β b hs]

theorem radial_circulation_otherFace (t s : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ)
    (b : ChildBits) (hs : s ≠ t ∨ b s ≠ e) :
    circulation (radialLines t e β b) s (b s) = 0 := by
  simp [circulation, radial_traceLine_otherFace t s e β b hs]

/-- The face normals from line integrals when the side of either parent is `H`. -/
def radialFlux (H : ℚ) (β : Fin 4 → ℚ) (i : Fin 4) : ℚ :=
  radialCirculation β i / (H / 2) ^ 2

/-- The rational three-edge solution for a zero-mean quarter-face deviation. -/
def radialLift (H : ℚ) (δ : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![H ^ 2 / 4 * δ 2, H ^ 2 / 4 * δ 3, -(H ^ 2 / 4) * (δ 1 + δ 3), 0]

theorem radialFlux_lift {H : ℚ} (hH : H ≠ 0) {δ : Fin 4 → ℚ} (hδ : ∑ i, δ i = 0) :
    radialFlux H (radialLift H δ) = δ := by
  funext i
  have ha : (H / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hH (by norm_num))
  unfold radialFlux
  apply (div_eq_iff ha).2
  simp only [Fin.sum_univ_four] at hδ
  have h₀ : δ 0 = -(δ 1 + δ 2 + δ 3) := by linarith
  fin_cases i <;>
    norm_num [radialCirculation, radialColumn, radialLift, Fin.sum_univ_four, h₀] <;> ring

theorem radialFlux_sum (H : ℚ) (β : Fin 4 → ℚ) : ∑ i, radialFlux H β i = 0 := by
  simp only [radialFlux, ← Finset.sum_div]
  have h : ∑ i, radialCirculation β i = 0 := by
    norm_num [radialCirculation, radialColumn, Fin.sum_univ_four]
    ring
  rw [h, zero_div]

theorem radialFlux_range {H : ℚ} (hH : H ≠ 0) (δ : Fin 4 → ℚ) :
    (∃ β, radialFlux H β = δ) ↔ ∑ i, δ i = 0 := by
  constructor
  · rintro ⟨β, rfl⟩
    exact radialFlux_sum H β
  · intro hδ
    exact ⟨radialLift H δ, radialFlux_lift hH hδ⟩

/-- The lift realizes the prescribed mean-zero deviations in the existing dyadic face units. -/
theorem radial_lift_onChild (B : Cube) (t : Fin 3) (e : Fin 2) {δ : Fin 4 → ℚ}
    (hδ : ∑ i, δ i = 0) (b : ChildBits) (hb : b t = e) :
    curlNormal (side (RepairGeometry.childAt B b)) (radialLines t e (radialLift (side B) δ) b) t e =
      δ (quarterIx (b (p t)) (b (q t))) := by
  rw [curlNormal, radial_circulation_onFace t e _ b hb, side_childAt, ← radialFlux]
  rw [radialFlux_lift (by unfold side; positivity) hδ]

end Navier.HangingFaceFlux.NineCell.Octree.Excess.RelativeCurl
