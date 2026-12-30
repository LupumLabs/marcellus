import Max.Hypotheses.PolyMax.Diagonal.RaySignedPlan

/-! # Distance to the nearer endpoint of a transfer -/
namespace Max.Hypotheses.PolyMax.Diagonal.RaySignedPair

set_option autoImplicit false
noncomputable section

def radius (x a b : Space) := min (dist x a) (dist x b)

end
end Max.Hypotheses.PolyMax.Diagonal.RaySignedPair
