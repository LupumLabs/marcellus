import Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum

/-! Physical normalized Lebesgue orthogonality for the complete pair catalog.
The ninth wave is allowed here so its later zero proof cannot hide a product. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveFourier
open Set MeasureTheory FreeSurfaceSurfaceActiveSpectrum FreeSurfaceTriadGreen
open FreeSurfaceTriadMoments (HorizontalRealization horizontalIntegral_eq_patchMean quadratureCoefficients)
open FreeSurfacePoloidalTriadMoments (quadrature_inner)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def catalog : FreeSurfaceHorizontalRealization.Band (Fin 9) where
  frequency m := ⟨wave m,by
    have nonzero : ∀ n : Fin 9,wave n≠0 := by decide
    exact nonzero m⟩
  distinct := by decide
  noOpposite := by decide

def series (c s : Fin 9 → ℝ) (p : ℝ×ℝ) : ℝ :=
  ∑ m,(c m*Real.cos (phase m p.1 p.2)+s m*Real.sin (phase m p.1 p.2))

@[fun_prop] theorem series_continuous (c s : Fin 9 → ℝ) : Continuous (series c s) := by
  unfold series phase
  fun_prop

theorem quadrature_height (c s : ℝ) (m : Fin 9) (x : HorizontalRealization) :
    FreeSurfaceHorizontalRealization.height (wave m) (quadratureCoefficients c s) x=
      c*Real.cos (phase m (x 0) (x 1))+s*Real.sin (phase m (x 0) (x 1)) := by
  rw [FreeSurfaceHorizontalRealization.height_apply]
  simp only [quadratureCoefficients,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    FreeSurfaceHorizontalRealization.angle,phase]
  field_simp

theorem horizontal_bilinear (a b c d : Fin 9 → ℝ) :
    horizontalIntegral (fun p => series a b p*series c d p)=∑ m,(a m*c m+b m*d m)/2 := by
  rw [horizontalIntegral_eq_patchMean (fun p => series a b p*series c d p)
    ((series_continuous a b).mul (series_continuous c d))]
  have representation : (fun x : HorizontalRealization => series a b (x 0,x 1)*series c d (x 0,x 1))=
      fun x => FreeSurfaceHorizontalRealization.bandHeight catalog
        (fun m => quadratureCoefficients (a m) (b m)) x*
        FreeSurfaceHorizontalRealization.bandHeight catalog
        (fun m => quadratureCoefficients (c m) (d m)) x := by
    funext x
    simp only [series,FreeSurfaceHorizontalRealization.bandHeight,catalog,quadrature_height]
  rw [representation,FreeSurfaceHorizontalRealization.bandHeight_inner]
  exact Finset.sum_congr rfl (fun m _ => quadrature_inner _ _ _ _)

theorem horizontal_mean (a b : Fin 9 → ℝ) : horizontalIntegral (series a b)=0 := by
  rw [horizontalIntegral_eq_patchMean _ (series_continuous a b)]
  unfold series
  rw [FreeSurfaceHorizontalRealization.patchMean_sum _ (by intro m; dsimp only [phase]; fun_prop)]
  apply Finset.sum_eq_zero
  intro m _
  have nonzero : wave m≠0 := (catalog.frequency m).nonzero
  have hc : Continuous (fun x : HorizontalRealization => Real.cos (phase m (x 0) (x 1))) := by
    dsimp only [phase]; fun_prop
  have hs : Continuous (fun x : HorizontalRealization => Real.sin (phase m (x 0) (x 1))) := by
    dsimp only [phase]; fun_prop
  change FreeSurfaceHorizontalRealization.patchMean
    ((fun x => a m*Real.cos (phase m (x 0) (x 1)))+
      (fun x => b m*Real.sin (phase m (x 0) (x 1))))=0
  rw [FreeSurfaceHorizontalRealization.patchMean_add (hc.const_mul _) (hs.const_mul _)]
  change FreeSurfaceHorizontalRealization.patchMean ((a m) • (fun x => Real.cos (phase m (x 0) (x 1))))+
    FreeSurfaceHorizontalRealization.patchMean ((b m) • (fun x => Real.sin (phase m (x 0) (x 1))))=0
  simp only [FreeSurfaceHorizontalRealization.patchMean_smul]
  change a m*FreeSurfaceHorizontalRealization.patchMean
    (fun x => Real.cos (FreeSurfaceHorizontalRealization.angle (wave m) x))+
    b m*FreeSurfaceHorizontalRealization.patchMean
    (fun x => Real.sin (FreeSurfaceHorizontalRealization.angle (wave m) x))=0
  rw [FreeSurfaceHorizontalRealization.patchMean_cos,FreeSurfaceHorizontalRealization.patchMean_sin,if_neg nonzero]
  ring

theorem horizontal_mean_bilinear (n : ℝ) (a b c d : Fin 9 → ℝ) :
    horizontalIntegral (fun p => (n+series a b p)*series c d p)=∑ m,(a m*c m+b m*d m)/2 := by
  have expand : (fun p => (n+series a b p)*series c d p)=
      fun p => n*series c d p+series a b p*series c d p := by funext p; ring
  have hn : Integrable (fun p => n*series c d p) horizontalMeasure :=
    (horizontal_continuous_integrable (series_continuous c d)).const_mul n
  have hp : Integrable (fun p => series a b p*series c d p) horizontalMeasure :=
    horizontal_continuous_integrable ((series_continuous a b).mul (series_continuous c d))
  rw [expand,horizontalIntegral,integral_add hn hp,integral_const_mul]
  calc
    _ = n*horizontalIntegral (series c d)+horizontalIntegral (fun p => series a b p*series c d p) := by
      unfold horizontalIntegral
      ring
    _ = _ := by rw [horizontal_mean,horizontal_bilinear]; ring

end
end Navier.Semantics.FreeSurfaceSurfaceActiveFourier
