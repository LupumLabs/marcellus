import Max.Hypotheses.PolyMax.Conditioned.Estimate

/-! # Open balls and concentric shells in a radius chart -/

namespace Max.Hypotheses.PolyMax.Conditioned

open Packing.Charts

set_option autoImplicit false
noncomputable section

inductive Patch where
  | ball (x : Space) (r : ℝ)
  | shell (a b : ℝ)

def Patch.region (u : Patch) (c : Chart Space) : Set Space :=
  match u with
  | .ball x r => Metric.ball x r
  | .shell a b => {y | dist y c.center ∈ Set.Ioo a b}

end
end Max.Hypotheses.PolyMax.Conditioned
