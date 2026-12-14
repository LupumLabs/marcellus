import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.Geometry
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening

/-! Realization of shared edge values in the physical Lebesgue L² product.
All area weights and cross terms used in the normal equations follow from integration
of the affine RT₀ polynomial on the sixteen half-unit squares. -/

open MeasureTheory
namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0

open OldOptimum (Faces)
open FrozenTrace (Square)

noncomputable section

abbrev Physical := PiLp 2 (fun c : Cell => Lp ℂ 2 (volume.restrict (square c).cell))

private def evaluation (c : Cell) (z : ℂ) : Edges →ₗ[ℝ] ℂ where
  toFun q := (faces q c).onSquare (square c) z
  map_add' q r := by
    apply Complex.ext <;> simp [faces,Faces.onSquare,Faces.parent,PhysicalRT0.ParentRT0.eval] <;> ring
  map_smul' t q := by
    apply Complex.ext <;>
      simp [faces,Faces.onSquare,Faces.parent,PhysicalRT0.ParentRT0.eval,Complex.real_smul] <;> ring

private theorem piece_mem (q : Edges) (c : Cell) :
    MemLp (fun z => evaluation c z q) 2 (volume.restrict (square c).cell) := by
  have hc : Continuous (fun z => evaluation c z q) := by
    change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
    dsimp [evaluation,Faces.onSquare,Faces.parent,PhysicalRT0.ParentRT0.eval]
    fun_prop
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    ((square c).integrable_cell (hc.norm.pow 2).continuousOn)

private def piece (q : Edges) (c : Cell) := (piece_mem q c).toLp _

private theorem piece_ae (q : Edges) (c : Cell) :
    (piece q c : ℂ → ℂ) =ᵐ[volume.restrict (square c).cell] fun z => evaluation c z q :=
  (piece_mem q c).coeFn_toLp

def realize : Edges →ₗ[ℝ] Physical where
  toFun q := WithLp.toLp 2 (piece q)
  map_add' q r := by
    apply PiLp.ext
    intro c
    change piece (q+r) c = piece q c + piece r c
    apply Lp.ext
    filter_upwards [piece_ae (q+r) c, piece_ae q c, piece_ae r c, Lp.coeFn_add (piece q c) (piece r c)]
      with z h hq hr hadd
    rw [h,hadd,Pi.add_apply,hq,hr,map_add]
  map_smul' t q := by
    apply PiLp.ext
    intro c
    change piece (t • q) c = t • piece q c
    apply Lp.ext
    filter_upwards [piece_ae (t • q) c, piece_ae q c, Lp.coeFn_smul t (piece q c)] with z h hq hs
    rw [h,hs,Pi.smul_apply,hq,map_smul]

theorem realize_ae (q : Edges) (c : Cell) :
    (realize q c : ℂ → ℂ) =ᵐ[volume.restrict (square c).cell] (faces q c).onSquare (square c) :=
  piece_ae q c

private theorem cell_norm_sq (q : Edges) (c : Cell) :
    ‖realize q c‖ ^ 2 = (1/4 : ℝ) * (faces q c).meanSq := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have e := (faces q c).integral_sq (square c)
  rw [show (square c).side^2 = 1/4 by norm_num [square]] at e
  rw [← e]
  apply integral_congr_ae
  filter_upwards [realize_ae q c] with z hz
  rw [hz,real_inner_self_eq_norm_sq]

theorem physical_norm_sq (q : Edges) :
    ‖realize q‖ ^ 2 = ∑ c : Cell, (1/4 : ℝ) * (faces q c).meanSq := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun c _ => cell_norm_sq q c

theorem realize_injective : Function.Injective realize := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q h
  have zeroFaces (c : Cell) : faces q c = ⟨0,0,0,0⟩ := by
    have e := cell_norm_sq q c
    rw [h] at e
    simp only [PiLp.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at e
    let f := faces q c
    change 0 = 1/4 * f.meanSq at e
    dsimp [Faces.meanSq] at e
    have z : f.west^2 + f.east^2 + f.south^2 + f.north^2 ≤ 0 := by
      nlinarith only [e,sq_nonneg (f.west+f.east),sq_nonneg (f.south+f.north)]
    change f = _
    apply Faces.ext <;> dsimp only <;>
      nlinarith only [z,sq_nonneg f.west,sq_nonneg f.east,sq_nonneg f.south,sq_nonneg f.north]
  apply Prod.ext
  · funext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · exact congrArg Faces.west (zeroFaces (0,j))
    · exact congrArg Faces.east (zeroFaces (k,j))
  · funext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact congrArg Faces.south (zeroFaces (i,0))
    · exact congrArg Faces.north (zeroFaces (i,k))

/-- Cell average of the physical inner product, in the positive normal orientation. -/
def cellPair (a b : Faces) : ℝ :=
  (2*a.west*b.west + a.west*b.east + a.east*b.west + 2*a.east*b.east +
   2*a.south*b.south + a.south*b.north + a.north*b.south + 2*a.north*b.north)/6

theorem physical_pairing (q r : Edges) :
    inner ℝ (realize q) (realize r) = ∑ c : Cell, (1/4 : ℝ) * cellPair (faces q c) (faces r c) := by
  have normAdd := norm_add_sq_real (realize q) (realize r)
  rw [← map_add,physical_norm_sq,physical_norm_sq,physical_norm_sq] at normAdd
  have e : (∑ c : Cell, (1/4 : ℝ)*(faces (q+r) c).meanSq) =
      (∑ c : Cell, (1/4 : ℝ)*(faces q c).meanSq) + (∑ c : Cell, (1/4 : ℝ)*(faces r c).meanSq) +
      2 * ∑ c : Cell, (1/4 : ℝ)*cellPair (faces q c) (faces r c) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    simp [faces,Faces.meanSq,cellPair]
    ring
  linarith only [normAdd,e]

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0
