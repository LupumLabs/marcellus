import Navier.Semantics.FreeSurfaceSurfaceActiveConvection

/-! Closed primary coefficients derived from the complete physical convolution.
This local decomposition keeps subsequent physical moment proofs bounded. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveSpectrum FreeSurfaceSurfaceActiveConvection
open FreeSurfacePoloidalTriadAlgebra (f fp fpp)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def primarySine (a : Coeff) (r : ℝ) (m : Fin 3) : Vector :=
  if m.val=0 then ![(-3*a 2*a 5-4*a 1*a 2)*r^2,(a 2*a 5/2+a 1*a 2)*r^2,0] else
  if m.val=1 then ![(-a 2*a 4+a 2*a 3+2*a 0*a 2)*r^2-a 2*a 3*r^3,
    (3*a 2*a 4/2-3*a 2*a 3/2-2*a 0*a 2)*r^2+2*a 2*a 3*r^3,0] else
    ![(-a 4*a 5+a 3*a 5+a 1*a 4-a 1*a 3-2*a 0*a 1)*r^2+
        (-3*a 3*a 5+2*a 1*a 3)*r^3,
      (-a 4*a 5/2+a 3*a 5/2-a 0*a 5/2-a 0*a 1)*r^2-a 3*a 5*r^3/2,0]

theorem sine_primary (a : Coeff) (r : ℝ) (m : Fin 3) (i : Fin 3) :
    sine a r ⟨m.val,Nat.lt_trans m.isLt (by decide)⟩ i=primarySine a r m i := by
  fin_cases m <;> fin_cases i <;>
    norm_num [primarySine,sine,sineProduct,sineCosine,plus,minus,minusSign,
      velocityC,velocityS,gradientC,gradientS,embed,
      FreeSurfaceSurfaceActiveMoments.velocityCos,FreeSurfaceSurfaceActiveMoments.velocitySin,
      FreeSurfaceSurfaceActiveMoments.depthCos,FreeSurfaceSurfaceActiveMoments.depthSin,
      FreeSurfacePoloidalTriadConvection.wave,Fintype.sum_prod_type,Fin.sum_univ_succ,f,fp,fpp] <;> ring

def primaryCosine (a : Coeff) (r : ℝ) (m : Fin 3) : ℝ :=
  if m.val=0 then -a 2*a 5*r^3 else if m.val=1 then a 2*r*(a 4*r^2-a 3*f r) else
    (2*a 4*a 5-2*a 3*a 5-a 1*a 4+a 1*a 3+a 0*a 5)*r^3+
      (5*a 3*a 5/2-a 1*a 3)*r^4

theorem cosine_primary_vertical (a : Coeff) (r : ℝ) (m : Fin 3) :
    cosine a r ⟨m.val,Nat.lt_trans m.isLt (by decide)⟩ 2=primaryCosine a r m := by
  fin_cases m <;>
    norm_num [primaryCosine,cosine,cosineProduct,cosineCosine,sineSine,plus,minus,
      velocityC,velocityS,gradientC,gradientS,embed,
      FreeSurfaceSurfaceActiveMoments.velocityCos,FreeSurfaceSurfaceActiveMoments.velocitySin,
      FreeSurfaceSurfaceActiveMoments.depthCos,FreeSurfaceSurfaceActiveMoments.depthSin,
      FreeSurfacePoloidalTriadConvection.wave,Fintype.sum_prod_type,Fin.sum_univ_succ,f,fp,fpp,
      Matrix.cons_val_two] <;> ring

end
end Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients
