import Navier.PairedSecant.PairedHistory
import Navier.PairedSquareBudget.TransportedSquare

/-! The registered meshes convert primal mixing into an elapsed density-square budget. -/

namespace Navier.PairedSquareBudget.PairedSquare

open Matrix
open Navier.PairedSecant
open PairedHistory Window FluxSecant Transport TransportedSquare
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The stricter density tube used to give a quantitative lower bound on mixing. -/
def DensityTube (face : Face) (z : Stencil) : Prop :=
  |leftDensity face z - 1| ≤ 24 / 25 ∧ |rightDensity face z - 1| ≤ 24 / 25

theorem DensityTube.inTube {face : Face} {z : Stencil} (tube : DensityTube face z) :
    InTube face z :=
  ⟨tube.1.trans (by norm_num), tube.2.trans (by norm_num)⟩

private theorem drift_bound (face : Face) {u v : ℝ}
    (hu : |u - 1| ≤ 24 / 25) (hv : |v - 1| ≤ 24 / 25) :
    |shape face.position * (((u - 1) + (v - 1)) / 2)| ≤ 3 / 25 := by
  have hmean : |((u - 1) + (v - 1)) / 2| ≤ (24 / 25 : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_add_le (u - 1) (v - 1), hu, hv]
  rw [abs_mul, abs_of_nonneg (shape_nonneg face)]
  exact (mul_le_mul (shape_le face.position) hmean (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem secant_weight_bounds (face : Face) {nonlinearity s h : ℝ} {rounded ideal : Stencil}
    (h_pos : 0 < h) (lam_nonneg : 0 ≤ nonlinearity) (lam_le : nonlinearity ≤ 1 / 20)
    (s_nonneg : 0 ≤ s) (s_le : s ≤ h)
    (reciprocal : 1 / face.leftWidth + 1 / face.rightWidth ≤ 5 / (2 * h))
    (rounded_tube : DensityTube face rounded) (ideal_tube : DensityTube face ideal) :
    let α := leftWeight face nonlinearity s rounded ideal
    let β := rightWeight face nonlinearity s rounded ideal
    s / face.leftWidth * nonlinearity * (13 / 100) ≤ α ∧
    s / face.rightWidth * nonlinearity * (13 / 100) ≤ β ∧ 763 / 800 ≤ 1 - α - β := by
  let α := leftWeight face nonlinearity s rounded ideal
  let β := rightWeight face nonlinearity s rounded ideal
  let leftDrift := shape face.position *
    (((leftDensity face rounded - 1) + (leftDensity face ideal - 1)) / 2)
  let rightDrift := shape face.position *
    (((rightDensity face rounded - 1) + (rightDensity face ideal - 1)) / 2)
  have lm := abs_le.mp (show |leftDrift| ≤ 3 / 25 from
    drift_bound face rounded_tube.1 ideal_tube.1)
  have rm := abs_le.mp (show |rightDrift| ≤ 3 / 25 from
    drift_bound face rounded_tube.2 ideal_tube.2)
  have lp := mul_nonneg (div_nonneg s_nonneg face.leftWidth_pos.le) lam_nonneg
  have rp := mul_nonneg (div_nonneg s_nonneg face.rightWidth_pos.le) lam_nonneg
  have la : s / face.leftWidth * nonlinearity * (13 / 100) ≤ α := by
    apply mul_le_mul_of_nonneg_left _ lp
    change (13 / 100 : ℝ) ≤ 1 / 4 + leftDrift
    linarith only [lm.1]
  have lb : α ≤ s / face.leftWidth * nonlinearity * (37 / 100) := by
    apply mul_le_mul_of_nonneg_left _ lp
    change (1 / 4 : ℝ) + leftDrift ≤ 37 / 100
    linarith only [lm.2]
  have ra : s / face.rightWidth * nonlinearity * (13 / 100) ≤ β := by
    apply mul_le_mul_of_nonneg_left _ rp
    change (13 / 100 : ℝ) ≤ 1 / 4 - rightDrift
    linarith only [rm.2]
  have rb : β ≤ s / face.rightWidth * nonlinearity * (37 / 100) := by
    apply mul_le_mul_of_nonneg_left _ rp
    change (1 / 4 : ℝ) - rightDrift ≤ 37 / 100
    linarith only [rm.1]
  have total : α + β ≤ 37 / 800 := by
    calc
      _ ≤ s / face.leftWidth * nonlinearity * (37 / 100) +
          s / face.rightWidth * nonlinearity * (37 / 100) := add_le_add lb rb
      _ = (s * nonlinearity * (37 / 100)) * (1 / face.leftWidth + 1 / face.rightWidth) := by ring
      _ ≤ (s * nonlinearity * (37 / 100)) * (5 / (2 * h)) :=
        mul_le_mul_of_nonneg_left reciprocal (by positivity)
      _ ≤ (h * (1 / 20) * (37 / 100)) * (5 / (2 * h)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul s_le lam_le lam_nonneg h_pos.le) (by norm_num))
          (by positivity)
      _ = _ := by field_simp; ring
  exact ⟨la, ra, by linarith only [total]⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem secant_action_at_face (mesh : ι → Option (InteriorFace ι))
    (nonlinearity s : ℝ) (rounded ideal W : ι → ℝ) {i : ι} {face : InteriorFace ι}
    (registered : mesh i = some face) :
    let rz := face.stencil rounded i
    let iz := face.stencil ideal i
    (secantMatrix mesh nonlinearity s rounded ideal *ᵥ W) i =
      rowValue (leftWeight face.geometry nonlinearity s rz iz) (rightWeight face.geometry nonlinearity s rz iz)
        (face.stencil W i) := by
  let α := leftWeight face.geometry nonlinearity s (face.stencil rounded i) (face.stencil ideal i)
  let β := rightWeight face.geometry nonlinearity s (face.stencil rounded i) (face.stencil ideal i)
  change (∑ j, secantMatrix mesh nonlinearity s rounded ideal i j * W j) =
    α * W face.left + (1 - α - β) * W i + β * W face.right
  simp only [secantMatrix, registered]
  change (∑ j, ((if j = face.left then α else 0) + (if j = i then (1 - α - β) else 0) +
    (if j = face.right then β else 0)) * W j) = _
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

theorem secant_variance_three_squares (mesh : ι → Option (InteriorFace ι))
    (nonlinearity s : ℝ) (rounded ideal W : ι → ℝ) {i : ι} {face : InteriorFace ι}
    (registered : mesh i = some face) :
    let rz := face.stencil rounded i
    let iz := face.stencil ideal i
    let α := leftWeight face.geometry nonlinearity s rz iz
    let β := rightWeight face.geometry nonlinearity s rz iz
    let p := 1 - α - β
    rowVariance (secantMatrix mesh nonlinearity s rounded ideal) W i =
      p * α * (W i - W face.left) ^ 2 + p * β * (W face.right - W i) ^ 2 +
      α * β * (W face.right - W face.left) ^ 2 := by
  change (secantMatrix mesh nonlinearity s rounded ideal *ᵥ square W) i -
    ((secantMatrix mesh nonlinearity s rounded ideal *ᵥ W) i) ^ 2 = _
  rw [secant_action_at_face mesh nonlinearity s rounded ideal (square W) registered,
    secant_action_at_face mesh nonlinearity s rounded ideal W registered]
  simp only [square, rowValue, InteriorFace.stencil]
  ring

/-- Width-weighted square of the two incoming paired density differences. -/
def faceDensitySquare (h : ℝ) (face : InteriorFace ι) (rounded ideal : ι → ℝ) (i : ι) : ℝ :=
  let rz := face.stencil rounded i
  let iz := face.stencil ideal i
  (face.geometry.leftWidth / h) * (leftDensity face.geometry rz - leftDensity face.geometry iz) ^ 2 +
  (face.geometry.rightWidth / h) * (rightDensity face.geometry rz - rightDensity face.geometry iz) ^ 2

theorem secant_density_coercivity (mesh : ι → Option (InteriorFace ι))
    {nonlinearity s h : ℝ} (rounded ideal : ι → ℝ) {i : ι} {face : InteriorFace ι}
    (registered : mesh i = some face) (h_pos : 0 < h)
    (lam_nonneg : 0 ≤ nonlinearity) (lam_le : nonlinearity ≤ 1 / 20)
    (s_nonneg : 0 ≤ s) (s_le : s ≤ h)
    (reciprocal : 1 / face.geometry.leftWidth + 1 / face.geometry.rightWidth ≤ 5 / (2 * h))
    (rounded_tube : DensityTube face.geometry (face.stencil rounded i))
    (ideal_tube : DensityTube face.geometry (face.stencil ideal i)) :
    (9919 / 80000) * nonlinearity / h * (s * faceDensitySquare h face rounded ideal i) ≤
      rowVariance (secantMatrix mesh nonlinearity s rounded ideal) (normalized h rounded ideal) i := by
  let g := face.geometry
  let W := normalized h rounded ideal
  let α := leftWeight g nonlinearity s (face.stencil rounded i) (face.stencil ideal i)
  let β := rightWeight g nonlinearity s (face.stencil rounded i) (face.stencil ideal i)
  have ⟨left, right, center⟩ :=
    secant_weight_bounds g h_pos lam_nonneg lam_le s_nonneg s_le reciprocal rounded_tube ideal_tube
  change s / g.leftWidth * nonlinearity * (13 / 100) ≤ α at left
  change s / g.rightWidth * nonlinearity * (13 / 100) ≤ β at right
  change (763 / 800 : ℝ) ≤ 1 - α - β at center
  have left_pos := g.leftWidth_pos
  have right_pos := g.rightWidth_pos
  have lp : 0 ≤ s / g.leftWidth * nonlinearity * (13 / 100) := by positivity
  have rp : 0 ≤ s / g.rightWidth * nonlinearity * (13 / 100) := by positivity
  have cp : 0 ≤ 1 - α - β := by linarith only [center]
  have lc : (9919 / 80000) * nonlinearity * s / g.leftWidth ≤ (1 - α - β) * α := by
    calc
      _ = (763 / 800 : ℝ) * (s / g.leftWidth * nonlinearity * (13 / 100)) := by ring
      _ ≤ _ := mul_le_mul center left lp cp
  have rc : (9919 / 80000) * nonlinearity * s / g.rightWidth ≤ (1 - α - β) * β := by
    calc
      _ = (763 / 800 : ℝ) * (s / g.rightWidth * nonlinearity * (13 / 100)) := by ring
      _ ≤ _ := mul_le_mul center right rp cp
  have ll := g.leftWidth_pos.ne'
  have rr := g.rightWidth_pos.ne'
  rw [secant_variance_three_squares mesh nonlinearity s rounded ideal W registered]
  change _ ≤ (1 - α - β) * α * (W i - W face.left) ^ 2 +
    (1 - α - β) * β * (W face.right - W i) ^ 2 + α * β * (W face.right - W face.left) ^ 2
  calc
    _ = ((9919 / 80000) * nonlinearity * s / g.leftWidth) * (W i - W face.left) ^ 2 +
        ((9919 / 80000) * nonlinearity * s / g.rightWidth) * (W face.right - W i) ^ 2 := by
      simp only [W, g, faceDensitySquare, normalized, leftDensity, rightDensity, InteriorFace.stencil]
      field_simp [h_pos.ne', ll, rr]
      ring
    _ ≤ _ + _ := add_le_add (mul_le_mul_of_nonneg_right lc (sq_nonneg _))
      (mul_le_mul_of_nonneg_right rc (sq_nonneg _))
    _ ≤ _ := le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (lp.trans left) (rp.trans right)) (sq_nonneg _))

theorem first_reverse_variance {cells : ℕ} (count : 1 < cells) (W : Node cells → ℝ) :
    rowVariance (remapMatrix .shifted .uniform) W ⟨1, by omega⟩ =
      (3 / 16) * (W ⟨1, by omega⟩ - W 0) ^ 2 := by
  change ((remapMatrix .shifted .uniform *ᵥ square W) ⟨1, by omega⟩) -
    ((remapMatrix .shifted .uniform *ᵥ W) ⟨1, by omega⟩) ^ 2 = _
  rw [remapMatrix_mulVec, remapMatrix_mulVec, first_reverse_overlap count (square W),
    first_reverse_overlap count W]
  simp only [square]
  ring

/-- The exceptional cells have width (4h/3) on the left and (2h/3) on the right.
The reciprocal sum is largest at the last shifted interior face. -/
theorem registered_face_widths {cells : ℕ} (count : 8 ≤ cells) (mesh : Mesh) {i : Node cells}
    {face : InteriorFace (Node cells)} (registered : mesh.faces i = some face) :
    let h : ℝ := 1 / (cells : ℝ)
    2 * h / 3 ≤ face.geometry.leftWidth ∧ 2 * h / 3 ≤ face.geometry.rightWidth ∧
      1 / face.geometry.leftWidth + 1 / face.geometry.rightWidth ≤ 5 / (2 * h) := by
  by_cases inside : 0 < i.val ∧ i.val < cells
  · rw [Mesh.faces, dif_pos inside] at registered
    cases registered
    let l : Node cells := ⟨i.val - 1, by omega⟩
    let r : Node cells := ⟨i.val + 1, by omega⟩
    let h : ℝ := 1 / (cells : ℝ)
    have cells_pos : (0 : ℝ) < (cells : ℝ) := by exact_mod_cast (show 0 < cells by omega)
    have hp : 0 < h := by positivity
    have lv : (l.val : ℝ) = (i.val : ℝ) - 1 := by
      dsimp only [l]
      rw [Nat.cast_sub (by omega : 1 ≤ i.val)]
      norm_num
    have rv : (r.val : ℝ) = (i.val : ℝ) + 1 := by simp [r]
    change 2 * h / 3 ≤ mesh.coordinate i - mesh.coordinate l ∧
      2 * h / 3 ≤ mesh.coordinate r - mesh.coordinate i ∧
      1 / (mesh.coordinate i - mesh.coordinate l) + 1 / (mesh.coordinate r - mesh.coordinate i) ≤
        5 / (2 * h)
    cases mesh with
    | uniform =>
      have coord (j : Node cells) : Mesh.uniform.coordinate j = (j.val : ℝ) * h := by
        simp [Mesh.coordinate, Mesh.tick, h]
        field_simp
      rw [coord i, coord l, coord r, lv, rv]
      rw [show (i.val : ℝ) * h - ((i.val : ℝ) - 1) * h = h by ring,
        show ((i.val : ℝ) + 1) * h - (i.val : ℝ) * h = h by ring]
      have inv : 0 ≤ 1 / h := by positivity
      refine ⟨by linarith only [hp], by linarith only [hp], ?_⟩
      calc 1 / h + 1 / h ≤ (5 / 2 : ℝ) * (1 / h) := by linarith only [inv]
           _ = 5 / (2 * h) := by ring
    | shifted =>
      have coord (j : Node cells) :
          Mesh.shifted.coordinate j =
            ((j.val : ℝ) + if 0 < j.val ∧ j.val < cells then 1 / 3 else 0) * h := by
        by_cases jint : 0 < j.val ∧ j.val < cells
        · simp [Mesh.coordinate, Mesh.tick, jint, h]
          field_simp
        · have noOffset : ¬(Mesh.shifted = Mesh.shifted ∧ 0 < j.val ∧ j.val < cells) :=
            fun all => jint all.2
          rw [Mesh.coordinate, Mesh.tick, if_neg noOffset, if_neg jint]
          simp [h]
          field_simp
      rw [coord i, coord l, coord r, if_pos inside, lv, rv]
      have inv : 0 ≤ 1 / h := by positivity
      by_cases first : i.val = 1
      · have lout : ¬ (0 < l.val ∧ l.val < cells) := by dsimp only [l]; omega
        have rin : 0 < r.val ∧ r.val < cells := by dsimp only [r]; omega
        rw [if_neg lout, if_pos rin]
        rw [show ((i.val : ℝ) + 1 / 3) * h - ((i.val : ℝ) - 1 + 0) * h = 4 * h / 3 by ring,
          show (((i.val : ℝ) + 1) + 1 / 3) * h - ((i.val : ℝ) + 1 / 3) * h = h by ring]
        refine ⟨by linarith only [hp], by linarith only [hp], ?_⟩
        calc 1 / (4 * h / 3) + 1 / h = (7 / 4 : ℝ) * (1 / h) := by ring
             _ ≤ (5 / 2 : ℝ) * (1 / h) := by linarith only [inv]
             _ = 5 / (2 * h) := by ring
      · have lin : 0 < l.val ∧ l.val < cells := by dsimp only [l]; omega
        rw [if_pos lin]
        rw [show ((i.val : ℝ) + 1 / 3) * h - ((i.val : ℝ) - 1 + 1 / 3) * h = h by ring]
        by_cases rin : 0 < r.val ∧ r.val < cells
        · rw [if_pos rin]
          rw [show (((i.val : ℝ) + 1) + 1 / 3) * h - ((i.val : ℝ) + 1 / 3) * h = h by ring]
          refine ⟨by linarith only [hp], by linarith only [hp], ?_⟩
          calc 1 / h + 1 / h ≤ (5 / 2 : ℝ) * (1 / h) := by linarith only [inv]
               _ = 5 / (2 * h) := by ring
        · rw [if_neg rin]
          rw [show (((i.val : ℝ) + 1) + 0) * h - ((i.val : ℝ) + 1 / 3) * h = 2 * h / 3 by ring]
          refine ⟨by linarith only [hp], le_rfl, ?_⟩
          apply le_of_eq
          ring
  · rw [Mesh.faces, dif_neg inside] at registered
    contradiction

variable {cells : ℕ}

private def stepAdmitted (h : ℝ) (step : Step cells) (state : Pair cells) : Prop :=
  match step with
  | .evolution s residual =>
    0 ≤ s ∧ s ≤ h ∧ (∀ i, |residual i| ≤ 1 / 2) ∧
      ∀ i face, state.mesh.faces i = some face →
        DensityTube face.geometry (face.stencil state.rounded i) ∧
        DensityTube face.geometry (face.stencil state.exact i)
  | .remap _ => True

/-- The elapsed and tube hypotheses are checked on the states reached by this prefix. -/
def PrefixAdmitted (h nonlinearity quantum : ℝ) : List (Step cells) → Pair cells → Prop
  | [], _ => True
  | step :: later, incoming => stepAdmitted h step incoming ∧
      PrefixAdmitted h nonlinearity quantum later (step.advance nonlinearity quantum incoming)

private theorem stage_admitted (count : 8 ≤ cells) {h nonlinearity : ℝ}
    (spacing : h = 1 / (cells : ℝ)) (lam_nonneg : 0 ≤ nonlinearity) (lam_le : nonlinearity ≤ 1 / 20)
    (step : Step cells) (incoming : Pair cells) (admitted : stepAdmitted h step incoming) :
    StageAdmitted (Node cells) (step.stage nonlinearity incoming) := by
  cases step with
  | remap target => exact ⟨remapMatrix_stochastic incoming.mesh target, trivial⟩
  | evolution s residual =>
    obtain ⟨s_nonneg, s_le, bounded, tube⟩ := admitted
    have stochastic :=
      secantMatrix_stochastic incoming.mesh.faces lam_nonneg lam_le s_nonneg s_le
        (rounded := incoming.rounded) (ideal := incoming.exact) (fun i face found => by
          obtain ⟨left, right, _⟩ := registered_face_widths count incoming.mesh found
          obtain ⟨rounded, ideal⟩ := tube i face found
          exact ⟨spacing.symm ▸ left, spacing.symm ▸ right, rounded.inTube, ideal.inTube⟩)
    refine ⟨stochastic, s_nonneg, fun i => ?_⟩
    change |onInterior incoming.mesh.faces (fun j _ => residual j) i| ≤ 1 / 2
    cases found : incoming.mesh.faces i with
    | none => norm_num [onInterior, found]
    | some face => simpa only [onInterior, found, Option.elim_some] using bounded i

theorem stages_admitted (count : 8 ≤ cells) {h nonlinearity quantum : ℝ}
    (spacing : h = 1 / (cells : ℝ)) (lam_nonneg : 0 ≤ nonlinearity) (lam_le : nonlinearity ≤ 1 / 20)
    (history : List (Step cells)) (incoming : Pair cells)
    (admitted : PrefixAdmitted h nonlinearity quantum history incoming) :
    ∀ stage ∈ stages nonlinearity quantum history incoming, StageAdmitted (Node cells) stage := by
  induction history generalizing incoming with
  | nil => simp [stages]
  | cons step later ih =>
    intro stage member
    rw [stages, List.mem_cons] at member
    obtain ⟨localAdmitted, suffix⟩ := admitted
    rcases member with rfl | member
    · exact stage_admitted count spacing lam_nonneg lam_le step incoming localAdmitted
    · exact ih _ suffix stage member

private def densitySquare (h : ℝ) (incoming : Pair cells) : Node cells → ℝ :=
  onInterior incoming.mesh.faces (fun i face =>
    faceDensitySquare h face incoming.rounded incoming.exact i)

/-- Physical-time integral of the density squares at post-evolution source rows. -/
def sumDensitySquares (h nonlinearity quantum : ℝ) (terminal : Node cells → ℝ) :
    List (Step cells) → Pair cells → ℝ
  | [], _ => 0
  | step :: later, incoming =>
    let next := step.advance nonlinearity quantum incoming
    let contribution := match step with
      | .evolution s _ =>
        s * (adjoint (stages nonlinearity quantum later next) terminal ⬝ᵥ densitySquare h incoming)
      | .remap _ => 0
    contribution + sumDensitySquares h nonlinearity quantum terminal later next

private theorem normalized_advance (nonlinearity quantum : ℝ) {h : ℝ} (h_ne : h ≠ 0)
    (step : Step cells) (incoming : Pair cells) :
    let next := step.advance nonlinearity quantum incoming
    normalized h next.rounded next.exact =
      (step.stage nonlinearity incoming).advance (quantum / h) (normalized h incoming.rounded incoming.exact) := by
  simpa only [run, stages, replay] using normalized_run nonlinearity quantum h_ne [step] incoming

private theorem density_sum_le_variance (count : 8 ≤ cells) {h nonlinearity quantum : ℝ}
    (h_pos : 0 < h) (spacing : h = 1 / (cells : ℝ))
    (lam_nonneg : 0 ≤ nonlinearity) (lam_le : nonlinearity ≤ 1 / 20)
    (history : List (Step cells)) (incoming : Pair cells) (terminal : Node cells → ℝ)
    (positive : ∀ i, 0 ≤ terminal i)
    (admitted : PrefixAdmitted h nonlinearity quantum history incoming) :
    (9919 / 80000) * nonlinearity / h * sumDensitySquares h nonlinearity quantum terminal history incoming ≤
      sumVariance (quantum / h) (stages nonlinearity quantum history incoming)
        (normalized h incoming.rounded incoming.exact) terminal := by
  induction history generalizing incoming with
  | nil => simp [sumDensitySquares, sumVariance, stages]
  | cons step later ih =>
    obtain ⟨localAdmitted, suffix⟩ := admitted
    let next := step.advance nonlinearity quantum incoming
    let back := adjoint (stages nonlinearity quantum later next) terminal
    let W := normalized h incoming.rounded incoming.exact
    let c := (9919 / 80000 : ℝ) * nonlinearity / h
    have admittedSuffix := stages_admitted count spacing lam_nonneg lam_le later next suffix
    have back_nonneg : ∀ i, 0 ≤ back i :=
      adjoint_nonneg _ (fun st member => (admittedSuffix st member).1) positive
    have here := stage_admitted count spacing lam_nonneg lam_le step incoming localAdmitted
    have advance := normalized_advance nonlinearity quantum h_pos.ne' step incoming
    change normalized h next.rounded next.exact = (step.stage nonlinearity incoming).advance (quantum / h) W
      at advance
    have tail := ih next suffix
    simp only [stages, sumVariance]
    rw [← advance]
    cases step with
    | remap target =>
      have remap_nonneg : 0 ≤ back ⬝ᵥ rowVariance (remapMatrix incoming.mesh target) W := by
        exact Finset.sum_nonneg fun i _ => mul_nonneg (back_nonneg i)
          (rowVariance_nonneg _ W (remapMatrix_stochastic incoming.mesh target) i)
      change c * (0 + sumDensitySquares h nonlinearity quantum terminal later next) ≤
        back ⬝ᵥ rowVariance (remapMatrix incoming.mesh target) W + _
      rw [zero_add]
      exact tail.trans (le_add_of_nonneg_left remap_nonneg)
    | evolution s residual =>
      obtain ⟨s_nonneg, s_le, _, tube⟩ := localAdmitted
      let P := secantMatrix incoming.mesh.faces nonlinearity s incoming.rounded incoming.exact
      have localBound (i : Node cells) : c * (s * densitySquare h incoming i) ≤ rowVariance P W i := by
        cases found : incoming.mesh.faces i with
        | none =>
          have variance_nonneg := rowVariance_nonneg P W here.1 i
          simpa only [densitySquare, onInterior, found, Option.elim_none, mul_zero] using variance_nonneg
        | some face =>
          have reciprocal := (registered_face_widths count incoming.mesh found).2.2
          rw [← spacing] at reciprocal
          obtain ⟨rt, it⟩ := tube i face found
          simpa only [densitySquare, onInterior, found, Option.elim_some] using
            secant_density_coercivity incoming.mesh.faces incoming.rounded incoming.exact found
              h_pos lam_nonneg lam_le s_nonneg s_le reciprocal rt it
      have contribution : c * (s * (back ⬝ᵥ densitySquare h incoming)) ≤ back ⬝ᵥ rowVariance P W := by
        calc
          _ = ∑ i, back i * (c * (s * densitySquare h incoming i)) := by
            unfold dotProduct
            rw [← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (localBound i) (back_nonneg i)
      change c * (s * (back ⬝ᵥ densitySquare h incoming) +
        sumDensitySquares h nonlinearity quantum terminal later next) ≤ back ⬝ᵥ rowVariance P W + _
      rw [mul_add]
      exact add_le_add contribution tail

/-- The same prefix determines the rows, elapsed durations, and incoming paired densities. -/
theorem paired_density_square_budget (count : 8 ≤ cells) {h nonlinearity quantum : ℝ}
    (h_pos : 0 < h) (spacing : h = 1 / (cells : ℝ)) (quantum_nonneg : 0 ≤ quantum)
    (lam_nonneg : 0 ≤ nonlinearity) (lam_le : nonlinearity ≤ 1 / 20)
    (history : List (Step cells)) (initial : Pair cells) (common : initial.rounded = initial.exact)
    (terminal : Node cells → ℝ) (positive : ∀ i, 0 ≤ terminal i)
    (admitted : PrefixAdmitted h nonlinearity quantum history initial) :
    let reached := run nonlinearity quantum history initial
    let trace := stages nonlinearity quantum history initial
    (9919 / 80000) * nonlinearity / h * sumDensitySquares h nonlinearity quantum terminal history initial +
      terminal ⬝ᵥ square (normalized h reached.rounded reached.exact) ≤
      (∑ i, terminal i) * (quantum / h) ^ 2 * (elapsed trace) ^ 2 / 4 := by
  dsimp only
  have comparison := density_sum_le_variance count h_pos spacing lam_nonneg lam_le
    history initial terminal positive admitted
  have zero : normalized h initial.rounded initial.exact = 0 := by
    rw [common]
    funext i
    simp [normalized]
  rw [zero] at comparison
  rw [normalized_run_of_common nonlinearity quantum h_pos.ne' history initial common]
  exact (add_le_add comparison le_rfl).trans
    (transported_square_budget _ (div_nonneg quantum_nonneg h_pos.le) _ _ positive
      (stages_admitted count spacing lam_nonneg lam_le history initial admitted))

/-- The benchmark time, quantum and hat-row mass bounds give an explicit (O(h)) constant. -/
theorem benchmark_density_square_budget (count : 8 ≤ cells) {h nonlinearity quantum : ℝ}
    (h_pos : 0 < h) (spacing : h = 1 / (cells : ℝ)) (quantum_nonneg : 0 ≤ quantum)
    (rho_le : quantum / h ≤ 1 / 4) (lam_ge : 1 / 40 ≤ nonlinearity) (lam_le : nonlinearity ≤ 1 / 20)
    (history : List (Step cells)) (initial : Pair cells) (common : initial.rounded = initial.exact)
    (terminal : Node cells → ℝ) (mass_le : rowL1 terminal ≤ 3 / 16)
    (admitted : PrefixAdmitted h nonlinearity quantum history initial)
    (time_le : elapsed (stages nonlinearity quantum history initial) ≤ 5 / 8) :
    sumDensitySquares h nonlinearity quantum (fun i => |terminal i|) history initial ≤
      (234375 / 634816) * h := by
  let μ : Node cells → ℝ := fun i => |terminal i|
  let c := (9919 / 80000 : ℝ) * nonlinearity / h
  let cmin := (9919 / 80000 : ℝ) * (1 / 40) / h
  let maxCost := (3 / 16 : ℝ) * (1 / 4) ^ 2 * (5 / 8) ^ 2 / 4
  let trace := stages nonlinearity quantum history initial
  have nonlinearity_pos : 0 < nonlinearity := by linarith only [lam_ge]
  have rho_nonneg : 0 ≤ quantum / h := div_nonneg quantum_nonneg h_pos.le
  have time_nonneg : 0 ≤ elapsed trace := elapsed_nonneg _
    (stages_admitted count spacing nonlinearity_pos.le lam_le history initial admitted)
  have budget := paired_density_square_budget count h_pos spacing quantum_nonneg
    nonlinearity_pos.le lam_le history initial common μ (fun i => abs_nonneg (terminal i)) admitted
  have reached_nonneg : 0 ≤ μ ⬝ᵥ square
      (normalized h (run nonlinearity quantum history initial).rounded
        (run nonlinearity quantum history initial).exact) := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg (terminal i)) (sq_nonneg _)
  have cost_le : (∑ i, μ i) * (quantum / h) ^ 2 * (elapsed trace) ^ 2 / 4 ≤ maxCost := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul mass_le (pow_le_pow_left₀ rho_nonneg rho_le 2)
        (sq_nonneg _) (by norm_num)) (pow_le_pow_left₀ time_nonneg time_le 2)
        (sq_nonneg _) (by positivity)) (by norm_num)
  have density_le : c * sumDensitySquares h nonlinearity quantum μ history initial ≤ maxCost :=
    (le_add_of_nonneg_right reached_nonneg).trans (budget.trans cost_le)
  have c_nonzero : 0 < c := by positivity
  have cmin_pos : 0 < cmin := by positivity
  have coefficient_le : cmin ≤ c :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lam_ge (by norm_num)) h_pos.le
  calc
    _ ≤ maxCost / c := (le_div_iff₀ c_nonzero).2 (by simpa only [mul_comm] using density_le)
    _ ≤ maxCost / cmin := div_le_div_of_nonneg_left (by positivity) cmin_pos coefficient_le
    _ = _ := by
      dsimp only [maxCost, cmin]
      field_simp
      ring

end
end Navier.PairedSquareBudget.PairedSquare

/-- info: 'Navier.PairedSquareBudget.PairedSquare.secant_density_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSquareBudget.PairedSquare.secant_density_coercivity

/-- info: 'Navier.PairedSquareBudget.PairedSquare.first_reverse_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSquareBudget.PairedSquare.first_reverse_variance

/-- info: 'Navier.PairedSquareBudget.PairedSquare.paired_density_square_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSquareBudget.PairedSquare.paired_density_square_budget

/-- info: 'Navier.PairedSquareBudget.PairedSquare.benchmark_density_square_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSquareBudget.PairedSquare.benchmark_density_square_budget
