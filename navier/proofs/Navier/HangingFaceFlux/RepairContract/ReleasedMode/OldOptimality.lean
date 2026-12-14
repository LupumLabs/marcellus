import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingEnergy
import Navier.HangingFaceFlux.RepairContract.ReleasedMode.Global

/-! Orthogonality of the old RT₀ residual for the target from the harmonic potential xy. -/

open MeasureTheory
namespace Navier.HangingFaceFlux.RepairContract.ReleasedMode

open OldOptimum (Faces)
open FrozenTrace (Square)

noncomputable section

/-- Residual of the constant field sampled at the old owner center `(m,n)`. -/
def oldResidual (m n : ℝ) (z : ℂ) : ℂ := ⟨z.im - n, z.re - m⟩

/-- Both components of the cross-gradient residual are centered at the old owner. -/
def oldPairing (K : Square) (m n : ℝ) (a : Faces) : ℝ :=
  ∫ z in K.cell, FrozenTrace.dot (oldResidual m n z) (a.onSquare K z)

private def interp (a b l h x : ℝ) : ℝ := a + (b - a) * ((x - l) / h)

private theorem interp_integral (a b l h : ℝ) (hh : h ≠ 0) :
    (∫ x in l..l+h, interp a b l h x) = h * (a + b) / 2 := by
  have eq (x : ℝ) : interp a b l h x =
      a - ((b - a) / h) * l + ((b - a) / h) * x := by
    simp only [interp]
    ring
  simp only [eq, integrate_affine]
  field_simp
  ring

private theorem center_integral (l h m : ℝ) :
    (∫ x in l..l+h, x - m) = h * (l + h/2 - m) := by
  have eq (x : ℝ) : x - m = -m + 1*x := by ring
  simp only [eq, integrate_affine]
  ring

theorem oldPairing_eq (K : Square) (m n : ℝ) (a : Faces) :
    oldPairing K m n a = K.side ^ 2 *
      ((K.bottom + K.side/2 - n) * (a.west + a.east) +
        (K.left + K.side/2 - m) * (a.south + a.north)) / 2 := by
  let gx x := interp a.west a.east K.left K.side x
  let gy y := interp a.south a.north K.bottom K.side y
  let f (z : ℂ) := gx z.re * (z.im - n)
  let g (z : ℂ) := (z.re - m) * gy z.im
  have hf : Continuous f := by unfold f gx interp; fun_prop
  have hg : Continuous g := by unfold g gy interp; fun_prop
  have eq (z : ℂ) : FrozenTrace.dot (oldResidual m n z) (a.onSquare K z) = f z + g z := by
    simp [FrozenTrace.dot, oldResidual, Faces.onSquare, Faces.parent, PhysicalRT0.ParentRT0.eval,
      f, g, gx, gy, interp, mul_comm]
  simp only [oldPairing, eq]
  rw [integral_add (K.integrable_cell hf.continuousOn) (K.integrable_cell hg.continuousOn)]
  rw [show (∫ z in K.cell, f z) = _ from K.integral_separated gx (· - n),
    show (∫ z in K.cell, g z) = _ from K.integral_separated (· - m) gy]
  simp only [gx, gy, Square.right, Square.top, interp_integral _ _ _ _ K.side_pos.ne',
    center_integral]
  ring

theorem oldPairing_at_center (K : Square) (a : Faces) :
    oldPairing K (K.left + K.side/2) (K.bottom + K.side/2) a = 0 := by
  simp [oldPairing_eq]

/-- A physical half-size child of the unit owner with lower-left corner `(x,y)`. -/
def ownerChild (x y : ℝ) (i j : Fin 2) : Square :=
  ⟨x + (i.val : ℝ)/2, y + (j.val : ℝ)/2, 1/2, by norm_num⟩

/-- When the exterior still supplies whole-face constants, the residual is orthogonal
to all admitted RT₀ directions on the split owner. -/
theorem split_owner_pairing_zero (x y : ℝ) (a : Fin 2 → Fin 2 → Faces)
    (div : ∀ i j, (a i j).net = 0)
    (west : (a 0 0).west = (a 0 1).west) (east : (a 1 0).east = (a 1 1).east)
    (south : (a 0 0).south = (a 1 0).south) (north : (a 0 1).north = (a 1 1).north) :
    ∑ i, ∑ j, oldPairing (ownerChild x y i j) (x + 1/2) (y + 1/2) (a i j) = 0 := by
  norm_num [oldPairing_eq, ownerChild, Fin.sum_univ_two]
  dsimp [Faces.net] at div
  linarith only [div 0 0, div 0 1, div 1 0, div 1 1,
    west, east, south, north]


namespace Alternate
open FrozenTrace (oldSquare)

private def eastChild (i j : Fin 2) : Leaf false :=
  .inr (⟨east, by decide⟩, (i,j))

private def nearWest : Leaf false := .inl ⟨(1,1), by decide⟩
private def nearEast : Leaf false := .inl ⟨(3,1), by decide⟩
private def nearSouth : Leaf false := .inl ⟨(2,0), by decide⟩
private def nearNorth : Leaf false := .inl ⟨(2,2), by decide⟩

private theorem normalVertical {b : Field false} (hb : Admissible b) {c d : Leaf false}
    (h : (layout c).verticalFace (layout d)) : (b c).east = (b d).west := by
  let t := max (layout c).bottom (layout d).bottom
  have he := hb.vertical c d h t ⟨le_rfl, h.2.le⟩
  rw [eval, eval, ((b c).onSquare_faces (layout c) t).2.1,
    ((b d).onSquare_faces (layout d) t).1] at he
  exact he

private theorem normalHorizontal {b : Field false} (hb : Admissible b) {c d : Leaf false}
    (h : (layout c).horizontalFace (layout d)) : (b c).north = (b d).south := by
  let t := max (layout c).left (layout d).left
  have he := hb.horizontal c d h t ⟨le_rfl, h.2.le⟩
  rw [eval, eval, ((b c).onSquare_faces (layout c) t).2.2.2,
    ((b d).onSquare_faces (layout d) t).2.2.1] at he
  exact he

private theorem leaf_net {b : Field false} (hb : Admissible b) (c : Leaf false) :
    (b c).net = 0 := by
  let K := layout c
  let z : ℂ := ⟨K.left + K.side/2, K.bottom + K.side/2⟩
  have hz : z ∈ K.interior := by
    change (K.left < K.left + K.side/2 ∧ K.left + K.side/2 < K.left + K.side) ∧
      (K.bottom < K.bottom + K.side/2 ∧ K.bottom + K.side/2 < K.bottom + K.side)
    exact ⟨⟨by linarith [K.side_pos], by linarith [K.side_pos]⟩,
      ⟨by linarith [K.side_pos], by linarith [K.side_pos]⟩⟩
  have hf := hb.div_zero c hz
  change planarDivergence ((b c).onSquare K) z = 0 at hf
  rw [Faces.onSquare_divergence] at hf
  exact (div_eq_zero_iff.mp hf).resolve_right K.side_pos.ne'

private theorem east_pairing (b : Field false) (hb : Admissible b) :
    ∑ i, ∑ j, oldPairing (ownerChild 2 1 i j) (2 + 1/2) (1 + 1/2) (b (eastChild i j)) = 0 := by
  have west (j : Fin 2) : (b nearWest).east = (b (eastChild 0 j)).west := by
    apply normalVertical hb
    fin_cases j <;> norm_num [nearWest, eastChild, layout, quarter, oldSquare, east,
      Square.verticalFace, Square.right, Square.top, max_def, min_def]
  have eastSide (j : Fin 2) : (b (eastChild 1 j)).east = (b nearEast).west := by
    apply normalVertical hb
    fin_cases j <;> norm_num [nearEast, eastChild, layout, quarter, oldSquare, east,
      Square.verticalFace, Square.right, Square.top, max_def, min_def]
  have south (i : Fin 2) : (b nearSouth).north = (b (eastChild i 0)).south := by
    apply normalHorizontal hb
    fin_cases i <;> norm_num [nearSouth, eastChild, layout, quarter, oldSquare, east,
      Square.horizontalFace, Square.right, Square.top, max_def, min_def]
  have north (i : Fin 2) : (b (eastChild i 1)).north = (b nearNorth).south := by
    apply normalHorizontal hb
    fin_cases i <;> norm_num [nearNorth, eastChild, layout, quarter, oldSquare, east,
      Square.horizontalFace, Square.right, Square.top, max_def, min_def]
  exact split_owner_pairing_zero 2 1 _ (fun i j => leaf_net hb _) ((west 0).symm.trans (west 1))
    ((eastSide 0).trans (eastSide 1).symm) ((south 0).symm.trans (south 1))
    ((north 0).trans (north 1).symm)

private def pairingOn (b : Field false) (c : Leaf false) : ℝ :=
  oldPairing (layout c) ((owner c).1.val + 1/2) ((owner c).2.val + 1/2) (b c)

private theorem total_pairing_zero (b : Field false) (hb : Admissible b) :
    ∑ c, pairingOn b c = 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have intact (c : Kept false) : pairingOn b (.inl c) = 0 := by
    exact oldPairing_at_center (oldSquare c.val) _
  simp only [intact, Finset.sum_const_zero, zero_add]
  let e : Divided false := ⟨east, by decide⟩
  rw [Finset.sum_eq_single e]
  · rw [Fintype.sum_prod_type]
    simpa [pairingOn, eastChild, e, owner, layout, quarter, ownerChild, east] using east_pairing b hb
  · intro c _ hne
    have hc : c.val = east := by simpa [split] using c.property
    exact (hne (Subtype.ext hc)).elim
  · simp

private theorem cell_energy_split {b : Field false} (hb : Admissible b) (c : Leaf false) :
    (∫ z in (layout c).cell, ‖eval b c z - q z‖^2) =
      (∫ z in (layout c).cell, ‖eval (inherited false) c z - q z‖^2) +
      (∫ z in (layout c).cell, ‖eval b c z - eval (inherited false) c z‖^2) +
      2 * (pairingOn b c - pairingOn (inherited false) c) := by
  let K := layout c
  let r := oldResidual ((owner c).1.val + 1/2) ((owner c).2.val + 1/2)
  let e := eval (inherited false) c
  let f := eval b c
  have he : ContinuousOn e K.closed := (inherited_admitted false).continuousOn c
  have hf : ContinuousOn f K.closed := hb.continuousOn c
  have hq : ContinuousOn q K.closed := by
    rw [funext q_value]
    change ContinuousOn (fun z : ℂ => Complex.equivRealProdCLM.symm (-z.im,-z.re)) _
    fun_prop
  have hr : ContinuousOn r K.closed := by
    change ContinuousOn (fun z : ℂ => Complex.equivRealProdCLM.symm
      (z.im - _, z.re - _)) _
    fun_prop
  have hdot {u : ℂ → ℂ} (hu : ContinuousOn u K.closed) :
      ContinuousOn (fun z => FrozenTrace.dot (r z) (u z)) K.closed :=
    ((Complex.continuous_re.comp_continuousOn hr).mul (Complex.continuous_re.comp_continuousOn hu)).add
      ((Complex.continuous_im.comp_continuousOn hr).mul (Complex.continuous_im.comp_continuousOn hu))
  have identity (z : ℂ) : ‖f z - q z‖^2 =
      ‖e z - q z‖^2 + ‖f z - e z‖^2 +
        2 * (FrozenTrace.dot (r z) (f z) - FrozenTrace.dot (r z) (e z)) := by
    simp [e, f, r, inherited_value, q_value, Complex.sq_norm, Complex.normSq_apply,
      FrozenTrace.dot, oldResidual]
    ring
  have heq := K.integrable_cell ((he.sub hq).norm.pow 2)
  have hdiff := K.integrable_cell ((hf.sub he).norm.pow 2)
  have hsum := heq.add hdiff
  change IntegrableOn (fun z => ‖e z - q z‖^2 + ‖f z - e z‖^2) K.cell at hsum
  have hpair := (K.integrable_cell ((hdot hf).sub (hdot he))).const_mul 2
  change (∫ z in K.cell, ‖f z - q z‖^2) = _
  simp_rw [identity]
  rw [integral_add (f := fun z => ‖e z - q z‖^2 + ‖f z - e z‖^2)
      (g := fun z => 2 * (FrozenTrace.dot (r z) (f z) - FrozenTrace.dot (r z) (e z)))
      hsum hpair, integral_add heq hdiff, integral_const_mul,
    integral_sub (K.integrable_cell (hdot hf)) (K.integrable_cell (hdot he))]
  rfl

/-- The prolonged coarse field is an actual old optimum on the east-only mesh. -/
theorem inherited_old_minimizes (b : Field false) (hb : Admissible b) :
    globalEnergy (inherited false) ≤ globalEnergy b := by
  conv_rhs => unfold globalEnergy; simp only [cell_energy_split hb]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    total_pairing_zero _ hb, total_pairing_zero _ (inherited_admitted false), sub_zero, mul_zero,
    add_zero]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

/-- The already-fine geometry admits a strict improvement over every old optimum. -/
theorem fresh_beats_old (b : Field false) (hb : Admissible b) :
    Admissible (updated (3/16)) ∧ globalEnergy (updated (3/16)) ≤ globalEnergy b - 3/32 := by
  refine ⟨updated_admitted _, ?_⟩
  have h := global_improvement.2.2.2
  rw [← global_energy_eq_integral (updated_admitted _),
    ← global_energy_eq_integral (inherited_admitted false)] at h
  rw [h]
  exact sub_le_sub_right (inherited_old_minimizes b hb) _

end Alternate

end
end Navier.HangingFaceFlux.RepairContract.ReleasedMode
