import Navier.Evidence.Audit
import Navier.HomPolyCapture.DualPriceRefinement
import Navier.HomPolyCapture.StreamingAndGateRefinement

/-!
# Premises at six homogeneous polynomial interfaces

Each forward result consumes only acceptance. The paired theorems spell out
what remains to obtain the corresponding mathematical conclusion. This
selection covers the five streaming gates and the two dual-price corollaries.
A conditional conjunct still has its own hypotheses. For instance, the classical
branch needs injectivity and analytic estimates for the actual input family.
-/

namespace Navier.HomPolyCapture.Evidence

open Lean Elab Command Navier.Evidence
open NavierHomPolyCapture hom_poly.kernel
open StreamingAndGateRefinement DualPriceRefinement

set_option autoImplicit false

def outcome : Outcome := ⟨``Aeneas.Std.Result.ok, ``HomStatus.Ok⟩

private def subjects : List Subject := [
  ⟨``check_u512_product_lt_shifted, [
    (.forward, ``check_u512_product_lt_shifted_sound),
    (.meaning, ``aeneas_u512_shifted_product_to_gevrey_picard_fixed_point)]⟩,
  ⟨``check_temporal_block_majorant, [
    (.forward, ``check_temporal_block_majorant_sound),
    (.meaning, ``aeneas_temporal_block_majorant_to_l1_operator_bound)]⟩,
  ⟨``check_weighted_matrix_contraction_2x2, [
    (.forward, ``check_weighted_matrix_contraction_2x2_sound),
    (.meaning, ``aeneas_weighted_matrix_2x2_to_product_banach_fixed_point)]⟩,
  ⟨``check_parametric_continuation_gate, [
    (.forward, ``check_parametric_continuation_gate_sound),
    (.meaning, ``aeneas_parametric_continuation_gate_to_classical_3d_ns_branch)]⟩,
  ⟨``check_sym_matrix_factor_dd_deg0, [
    (.forward, ``check_sym_matrix_factor_dd_deg0_sound),
    (.meaning, ``aeneas_sym_matrix_factor_dd_deg0_to_spd_quadform)]⟩,
  ⟨``check_dual_price_bound, [
    (.forward, ``check_dual_price_bound_sound_end_to_end),
    (.meaning, ``check_dual_price_bound_weak_duality_nat),
    (.meaning, ``check_dual_price_bound_weak_duality_rat)]⟩]

/-- The discovery ledger must see every promoted status checker. -/
def reviewedRoots : List Name := subjects.map (·.root)

/--
info: NavierHomPolyCapture.hom_poly.kernel.check_u512_product_lt_shifted #1844181076
  forward Navier.HomPolyCapture.StreamingAndGateRefinement.check_u512_product_lt_shifted_sound
    #1528897160 requires acceptance
  meaning
    Navier.HomPolyCapture.StreamingAndGateRefinement.aeneas_u512_shifted_product_to_gevrey_picard_fixed_point
    #3072729509 requires 2 acceptances, hone, hnu, hAU, hCA, hrho, hT, h_dom1, h_nu1_pos, h_dom2,
    h_nu3_pos (nested proof binders: 3)
NavierHomPolyCapture.hom_poly.kernel.check_temporal_block_majorant #2348910276
  forward Navier.HomPolyCapture.StreamingAndGateRefinement.check_temporal_block_majorant_sound
    #1391563365 requires acceptance (nested proof binders: 1)
  meaning
    Navier.HomPolyCapture.StreamingAndGateRefinement.aeneas_temporal_block_majorant_to_l1_operator_bound
    #316509201 requires acceptance, hD (nested proof binders: 4)
NavierHomPolyCapture.hom_poly.kernel.check_weighted_matrix_contraction_2x2 #1248216151
  forward
    Navier.HomPolyCapture.StreamingAndGateRefinement.check_weighted_matrix_contraction_2x2_sound
    #3797400097 requires acceptance
  meaning
    Navier.HomPolyCapture.StreamingAndGateRefinement.aeneas_weighted_matrix_2x2_to_product_banach_fixed_point
    #1759981023 requires acceptance, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, hL0, hL1
NavierHomPolyCapture.hom_poly.kernel.check_parametric_continuation_gate #2017467913
  forward Navier.HomPolyCapture.StreamingAndGateRefinement.check_parametric_continuation_gate_sound
    #590426551 requires acceptance
  meaning
    Navier.HomPolyCapture.StreamingAndGateRefinement.aeneas_parametric_continuation_gate_to_classical_3d_ns_branch
    #1562061659 requires acceptance (nested proof binders: 15)
NavierHomPolyCapture.hom_poly.kernel.check_sym_matrix_factor_dd_deg0 #3981977280
  forward Navier.HomPolyCapture.StreamingAndGateRefinement.check_sym_matrix_factor_dd_deg0_sound
    #2812227856 requires acceptance (nested proof binders: 4)
  meaning
    Navier.HomPolyCapture.StreamingAndGateRefinement.aeneas_sym_matrix_factor_dd_deg0_to_spd_quadform
    #4090181240 requires acceptance (nested proof binders: 2)
NavierHomPolyCapture.hom_poly.kernel.check_dual_price_bound #3974889049
  forward Navier.HomPolyCapture.DualPriceRefinement.check_dual_price_bound_sound_end_to_end
    #3338634338 requires acceptance
  meaning Navier.HomPolyCapture.DualPriceRefinement.check_dual_price_bound_weak_duality_nat
    #1752906370 requires acceptance, hbox, hl1
  meaning Navier.HomPolyCapture.DualPriceRefinement.check_dual_price_bound_weak_duality_rat
    #815139091 requires acceptance, hx_nn, hxt_nn, hbox, hl1
-/
#guard_msgs (info, whitespace := lax) in
run_cmd liftTermElabM do logInfo (← audit outcome subjects)

end Navier.HomPolyCapture.Evidence
