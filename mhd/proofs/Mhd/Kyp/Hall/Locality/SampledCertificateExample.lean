import Mhd.Kyp.Hall.Locality.SampledCertificate

/-!
# Four-point cosine certificate

The primal coefficients [1,2,1] give zero on every live sample.
For the constant dual we allow an error of one at both samples, so
the reflected upper mass is exactly six. This checks the inclusive
mass test and the single contribution of the Nyquist sample.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real

theorem degree_four_of_integer_pair : scalarDegree 4 = 2 := by
  let c (i : Fin 3) : ℤ := if i.val = 1 then 2 else 1
  have hp : EnclosesCosine 2 1 (d := 2) c (fun _ => 0) := by
    constructor
    · decide
    intro j hj hu
    rcases show j = 1 ∨ j = 2 by omega with rfl|rfl
    · have h : point (2*2) 1 = π/2 := by norm_num [point]; ring
      norm_num [Fin.sum_univ_succ,c,h,show 2*(π/2) = π by ring]
    have h : point (2*2) 2 = π := by norm_num [point]; ring
    norm_num [Fin.sum_univ_succ,c,h]
  have hq : EnclosesCosine 2 1 (d := 0) (fun _ => 1) (fun _ => |(1:ℤ)| + 1) := by
    apply EnclosesCosine.of_error (v := fun _ => 1) (E := 1) (by decide)
    intro j _ _
    norm_num
  exact (degree_fraction_of_integer_pair (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)
    hp hq (fun _ _ _ => by decide) (by decide)).1

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
