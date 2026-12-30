import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputeData
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependCheck

/-! # A concrete accepted integer table

Scale all lengths by L and all strengths by L³. These are physical
charges at finite sites. The check includes signs, injectivity, distances,
straddling, zero gradients and both symmetric moments exactly −I.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputeInteger

open DisputeData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def L : ℤ := lengthBase * strengthBase

def factor (i : Fin 10) := L / (data i).den

def table : DependCheck.Data 10 where
  p i := (factor i * (data i).x, factor i * (data i).y)
  q i := numerator i * lengthBase * L ^ 2
  k := 0
  l := 1
  x := (0,0)
  y := (L,0)
  r i := factor i * (data i).r
  s i := factor i * (data i).s

theorem scale_ok : 0 < L ∧ 0 < strengthBase ∧
    ∀ i, 0 < (data i).den ∧ factor i * (data i).den = L := by decide +kernel

/-- The integer check accepts this exact ten-site table. -/
theorem accepted : DependCheck.check table = true := by decide +kernel

theorem not_rejects : ¬DependCheck.Rejects := fun h =>
  Bool.noConfusion (accepted.symm.trans (h table))

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputeInteger
