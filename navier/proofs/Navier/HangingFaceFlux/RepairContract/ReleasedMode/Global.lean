import Navier.HangingFaceFlux.RepairContract.ReleasedMode.Geometry
import Navier.HangingFaceFlux.RepairContract.ReleasedMode
import Navier.HangingFaceFlux.RepairContract.OldOptimum.Ring

/-! The released half-face direction is feasible on the actual alternate mesh. -/

open MeasureTheory Set
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.ReleasedMode.Alternate

open FrozenTrace (Square Child root parent gradient)
open OldOptimum (Faces Side)
open PhysicalRT0 (ParentRT0)

private def supportLeaf (d : Child) : Leaf true :=
  if d.1 = 0 then .inr (⟨parent, by decide⟩,(1,d.2)) else .inr (⟨east, by decide⟩,(0,d.2))

private def hatIndex : Leaf true → Option Child
  | .inl _ => none
  | .inr (c,(i,j)) =>
    if c.val = parent ∧ i = 1 then some (0,j) else
    if c.val = east ∧ i = 0 then some (1,j) else none

private theorem support_index : ∀ d : Child, hatIndex (supportLeaf d) = some d := by
  decide +kernel

private theorem index_support (c : Leaf true) (d : Child) (h : hatIndex c = some d) :
    c = supportLeaf d := by
  cases c with
  | inl _ => simp [hatIndex] at h
  | inr a =>
    rcases a with ⟨c,i,j⟩
    by_cases hp : c.val = parent ∧ i = 1
    · have hd : (0,j) = d := Option.some.inj (by simpa only [hatIndex, if_pos hp] using h)
      rcases hp with ⟨hc,hi⟩
      have he : c = ⟨parent,by decide⟩ := Subtype.ext hc
      simp [supportLeaf, ← hd, hi, he]
    · by_cases he : c.val = east ∧ i = 0
      · have hd : (1,j) = d := Option.some.inj (by simpa only [hatIndex, if_neg hp, if_pos he] using h)
        rcases he with ⟨hc,hi⟩
        have he : c = ⟨east,by decide⟩ := Subtype.ext hc
        simp [supportLeaf, ← hd, hi, he]
      · simp [hatIndex, hp, he] at h

private theorem support_injective : Function.Injective supportLeaf := by
  intro a b h
  exact Option.some.inj ((support_index a).symm.trans ((congrArg hatIndex h).trans (support_index b)))

/-- Twice the inherited coordinate-normal values, all integers. -/
private def inherited2 {marked : Bool} (c : Leaf marked) : Side → ℤ
  | .west | .east => -((2*(owner c).2.val+1 : ℕ) : ℤ)
  | .south | .north => -((2*(owner c).1.val+1 : ℕ) : ℤ)

private def tentSlope (i : Fin 2) : ℤ := if i = 0 then 2 else -2

private def modeTrace (c : Leaf true) (s : Side) : ℤ :=
  match hatIndex c with
  | none => 0
  | some (i,j) => match s with
    | .west => if i = 1 then tentSlope j else 0
    | .east => if i = 0 then tentSlope j else 0
    | .south => if j = 1 then -tentSlope i else 0
    | .north => if j = 0 then -tentSlope i else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inherited_matches (m : Bool) : ∀ a b : Leaf m,
    (VAdj a b → inherited2 a .east = inherited2 b .west) ∧
      (HAdj a b → inherited2 a .north = inherited2 b .south) := by
  cases m <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem mode_matches : ∀ a b : Leaf true,
    (VAdj a b → modeTrace a .east = modeTrace b .west) ∧
      (HAdj a b → modeTrace a .north = modeTrace b .south) := by
  decide +kernel

private theorem mode_balance : ∀ c : Leaf true,
    modeTrace c .east - modeTrace c .west + (modeTrace c .north - modeTrace c .south) = 0 := by
  decide +kernel

noncomputable section

def fromTrace (a : Side → ℝ) : Faces := ⟨a .west,a .east,a .south,a .north⟩

/-- Every member has the rectangular RT₀ representation on its own square. -/
abbrev Field (marked : Bool) := Leaf marked → Faces

def eval {m : Bool} (b : Field m) (c : Leaf m) (z : ℂ) : ℂ := (b c).onSquare (layout c) z

def Admissible {m : Bool} (b : Field m) : Prop := FrozenTrace.Admitted layout (eval b)

private theorem admitted_of_faces {m : Bool} {b : Field m}
    (h0 : ∀ c, (b c).net = 0)
    (hv : ∀ a d, VAdj a d → (b a).east = (b d).west)
    (hh : ∀ a d, HAdj a d → (b a).north = (b d).south) : Admissible b where
  smooth c := by
    refine ⟨univ,isOpen_univ,subset_univ _,ContDiff.contDiffOn ?_⟩
    have hr : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
    unfold eval Faces.onSquare Faces.parent ParentRT0.eval
    change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm (_, _))
    apply Complex.equivRealProdCLM.symm.contDiff.comp
    fun_prop
  div_zero c z _ := by
    change planarDivergence ((b c).onSquare (layout c)) z = 0
    rw [Faces.onSquare_divergence, h0 c, zero_div]
  vertical a d h y _ := by
    rw [eval, eval, ((b a).onSquare_faces (layout a) y).2.1, ((b d).onSquare_faces (layout d) y).1]
    exact hv a d (vAdj_of_face h)
  horizontal a d h x _ := by
    rw [eval, eval, ((b a).onSquare_faces (layout a) x).2.2.2, ((b d).onSquare_faces (layout d) x).2.2.1]
    exact hh a d (hAdj_of_face h)

def inherited (m : Bool) : Field m := fun c => fromTrace fun s => (inherited2 c s : ℝ)/2

def mode : Field true := fun c => fromTrace fun s => (modeTrace c s : ℝ)

def updated (α : ℝ) : Field true := fun c =>
  fromTrace fun s => (inherited2 c s : ℝ)/2 + α*(modeTrace c s : ℝ)

theorem inherited_admitted (m : Bool) : Admissible (inherited m) := by
  apply admitted_of_faces
  · intro c; simp [inherited, fromTrace, Faces.net, inherited2]
  · intro a b h; simp [inherited, fromTrace, (inherited_matches m a b).1 h]
  · intro a b h; simp [inherited, fromTrace, (inherited_matches m a b).2 h]

theorem updated_admitted (α : ℝ) : Admissible (updated α) := by
  apply admitted_of_faces
  · intro c
    have h : (modeTrace c .east : ℝ) - (modeTrace c .west : ℝ) +
        ((modeTrace c .north : ℝ) - (modeTrace c .south : ℝ)) = 0 := by
      exact_mod_cast mode_balance c
    dsimp [updated, fromTrace, Faces.net]
    have he : inherited2 c .east = inherited2 c .west := rfl
    have hn : inherited2 c .north = inherited2 c .south := rfl
    rw [he, hn]
    linear_combination α*h
  · intro a b h
    simp [updated, fromTrace, (inherited_matches true a b).1 h, (mode_matches a b).1 h]
  · intro a b h
    simp [updated, fromTrace, (inherited_matches true a b).2 h, (mode_matches a b).2 h]

theorem inherited_value {m : Bool} (c : Leaf m) (z : ℂ) :
    eval (inherited m) c z = ⟨-(owner c).2.val - 1/2, -(owner c).1.val - 1/2⟩ := by
  apply Complex.ext <;>
    simp [eval, inherited, fromTrace, inherited2, Faces.onSquare, Faces.parent, ParentRT0.eval] <;> ring

theorem updated_value (α : ℝ) (c : Leaf true) (z : ℂ) :
    eval (updated α) c z = eval (inherited true) c z + α • eval mode c z := by
  apply Complex.ext <;>
    simp [eval, updated, inherited, mode, fromTrace, Faces.onSquare, Faces.parent,
      ParentRT0.eval] <;> ring

private theorem mode_off_support (c : Leaf true) (h : hatIndex c = none) (z : ℂ) : eval mode c z = 0 := by
  apply Complex.ext <;>
    simp [eval, mode, fromTrace, modeTrace, h, Faces.onSquare, Faces.parent, ParentRT0.eval]

private theorem support_layout (d : Child) :
    layout (supportLeaf d) = ⟨left (3/2) d.1, left 1 d.2, 1/2, by norm_num⟩ := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> norm_num [supportLeaf, layout, quarter, parent, east, left]

private theorem support_centers (d : Child) :
    ((owner (supportLeaf d)).1.val : ℝ)+1/2 = releasedOldX d.1 ∧
      ((owner (supportLeaf d)).2.val : ℝ)+1/2 = 3/2 := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> norm_num [supportLeaf, owner, parent, east, releasedOldX]

private theorem mode_on_support (d : Child) (z : ℂ) :
    eval mode (supportLeaf d) z =
      ⟨(flux (3/2) 1 d.1 d.2 (z.re,z.im)).1,(flux (3/2) 1 d.1 d.2 (z.re,z.im)).2⟩ := by
  rw [eval, support_layout]
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [mode, fromTrace, modeTrace, support_index, tentSlope, Faces.onSquare, Faces.parent,
      ParentRT0.eval, flux, left, tent_lower, tent_upper, slope] <;> ring

def harmonic (z : ℂ) : ℝ := z.re*z.im
def q (z : ℂ) : ℂ := -gradient harmonic z

theorem q_value (z : ℂ) : q z = ⟨-z.im,-z.re⟩ := by
  have d := (Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z))
  change HasFDerivAt harmonic _ z at d
  apply Complex.ext <;> simp [q, gradient, d.fderiv, add_apply, smul_apply]

theorem harmonic_source (z : ℂ) : planarDivergence q z = 0 := by
  have d := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((Complex.imCLM.hasFDerivAt (x := z)).neg.prodMk (Complex.reCLM.hasFDerivAt (x := z)).neg)
  have eq_q : q = fun p => ⟨-p.im,-p.re⟩ := funext q_value
  change HasFDerivAt (fun p : ℂ => (⟨-p.im,-p.re⟩ : ℂ)) _ z at d
  simp [planarDivergence, eq_q, d.fderiv, neg_apply]

/-- Squared physical mismatch summed over the disjoint actual leaves. -/
def globalEnergy {m : Bool} (b : Field m) : ℝ :=
  ∑ c : Leaf m, ∫ z in (layout c).cell, ‖eval b c z - q z‖^2

def mismatchField {m : Bool} (b : Field m) (z : ℂ) : ℂ :=
  ∑ c : Leaf m, (layout c).cell.indicator (fun w => eval b c w - q w) z

theorem mismatch_on_cell {m : Bool} (b : Field m) {c : Leaf m} {z : ℂ}
    (hz : z ∈ (layout c).cell) : mismatchField b z = eval b c z - q z := by
  classical
  unfold mismatchField
  rw [Finset.sum_eq_single c]
  · exact indicator_of_mem hz _
  · intro d _ hd
    exact indicator_of_notMem (fun h => Set.disjoint_left.1 (disjoint_cells m hd) h hz) _
  · simp

theorem global_energy_eq_integral {m : Bool} {b : Field m} (hb : Admissible b) :
    globalEnergy b = ∫ z in root.interior, ‖mismatchField b z‖^2 := by
  classical
  have meas (c : Leaf m) : MeasurableSet (layout c).cell :=
    (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable
  have same (c : Leaf m) : EqOn (fun z => ‖mismatchField b z‖^2)
      (fun z => ‖eval b c z-q z‖^2) (layout c).cell := by
    intro z hz
    exact congrArg (fun w : ℂ => ‖w‖^2) (mismatch_on_cell b hz)
  have hq : Continuous q := by
    rw [funext q_value]
    change Continuous (fun z : ℂ => Complex.equivRealProdCLM.symm (-z.im,-z.re))
    fun_prop
  have int (c : Leaf m) : IntegrableOn (fun z => ‖mismatchField b z‖^2) (layout c).cell :=
    (integrableOn_congr_fun (same c) (meas c)).mpr
      ((layout c).integrable_cell (((hb.continuousOn c).sub hq.continuousOn).norm.pow 2))
  rw [setIntegral_congr_set root.cell_ae_interior.symm, ← partition m,
    integral_iUnion_fintype meas (disjoint_cells m) int]
  exact Finset.sum_congr rfl fun c _ => (setIntegral_congr_fun (meas c) (same c)).symm

/-- Restriction to the refined leaves preserves the inherited physical field. -/
theorem inherited_energy_eq : globalEnergy (inherited true) = globalEnergy (inherited false) := by
  rw [global_energy_eq_integral (inherited_admitted true), global_energy_eq_integral (inherited_admitted false)]
  apply setIntegral_congr_fun root.measurable_interior
  intro z hz
  have hc : z ∈ root.cell := ⟨Ioo_subset_Ioc_self hz.1, Ioo_subset_Ioc_self hz.2⟩
  have hf := hc
  rw [← partition true] at hf
  rw [← partition false] at hc
  obtain ⟨a,ha⟩ := mem_iUnion.mp hf
  obtain ⟨b,hb⟩ := mem_iUnion.mp hc
  have hab : owner a = owner b := by
    by_contra h
    exact Set.disjoint_left.1 (unit_disjoint h) (cell_subset_owner a ha) (cell_subset_owner b hb)
  dsimp only
  rw [mismatch_on_cell _ ha, mismatch_on_cell _ hb, inherited_value, inherited_value, hab]

private theorem support_integral (d : Child) (f : ℝ × ℝ → ℝ) :
    (∫ z in (layout (supportLeaf d)).cell, f (z.re,z.im)) = cellIntegral (3/2) 1 d.1 d.2 f := by
  rw [support_layout, Square.cell, RectGrid.integral_reProdIm_eq_prod, cellIntegral, cellMeasure,
    Measure.prod_restrict]
  rfl

private theorem support_energy (α : ℝ) (d : Child) :
    (∫ z in (layout (supportLeaf d)).cell, ‖eval (updated α) (supportLeaf d) z-q z‖^2) =
      cellIntegral (3/2) 1 d.1 d.2 (fun p =>
        square (addFlux (residual (releasedOldX d.1) (3/2) p) (flux (3/2) 1 d.1 d.2 p) α)) := by
  rw [← support_integral]
  apply setIntegral_congr_fun
  · exact (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable
  intro z _
  obtain ⟨hx,hy⟩ := support_centers d
  have hx' : -((owner (supportLeaf d)).1.val : ℝ)-1/2 = -releasedOldX d.1 := by linarith
  have hy' : -((owner (supportLeaf d)).2.val : ℝ)-1/2 = -(3/2) := by linarith
  dsimp only
  rw [updated_value, inherited_value, mode_on_support, q_value]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, square, addFlux, residual, hx', hy']
  ring

theorem updated_zero : updated 0 = inherited true := by
  funext c
  simp [updated, inherited]

theorem global_change (α : ℝ) :
    globalEnergy (updated α) - globalEnergy (inherited true) = releasedMismatch α - releasedMismatch 0 := by
  classical
  let supp : Finset (Leaf true) := Finset.univ.map ⟨supportLeaf,support_injective⟩
  let diff := fun c : Leaf true =>
    (∫ z in (layout c).cell, ‖eval (updated α) c z-q z‖^2) -
      ∫ z in (layout c).cell, ‖eval (inherited true) c z-q z‖^2
  have hsum : ∑ c ∈ supp, diff c = ∑ c, diff c := by
    refine Finset.sum_subset (Finset.subset_univ supp) ?_
    intro c _ hc
    have h : hatIndex c = none := by
      cases hg : hatIndex c with
      | none => rfl
      | some d => exact (hc (Finset.mem_map.mpr ⟨d,Finset.mem_univ _,(index_support c d hg).symm⟩)).elim
    have he (z : ℂ) : eval (updated α) c z = eval (inherited true) c z := by
      rw [updated_value, mode_off_support c h, smul_zero, add_zero]
    simp [diff, he]
  unfold globalEnergy
  rw [← Finset.sum_sub_distrib]
  change (∑ c, diff c) = _
  rw [← hsum, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, diff, ← updated_zero, support_energy,
    Finset.sum_sub_distrib, releasedMismatch, mismatch, Fintype.sum_prod_type]

/-- A globally admissible RT₀ competitor improves the inherited physical squared error. -/
theorem global_improvement :
    Admissible (inherited false) ∧ Admissible (inherited true) ∧ Admissible (updated (3/16)) ∧
      (∫ z in root.interior, ‖mismatchField (updated (3/16)) z‖^2) =
        (∫ z in root.interior, ‖mismatchField (inherited false) z‖^2) - 3/32 := by
  refine ⟨inherited_admitted false,inherited_admitted true,updated_admitted _,?_⟩
  rw [← global_energy_eq_integral (updated_admitted _), ← global_energy_eq_integral (inherited_admitted _)]
  have h := global_change (3/16)
  rw [inherited_energy_eq, released_improvement] at h
  linarith

end
end Navier.HangingFaceFlux.RepairContract.ReleasedMode.Alternate
