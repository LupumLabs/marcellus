import Mhd.Bridges.WideWitnessDomain
import Mhd.Bridges.WideWitnessPencil

/-! The success path of the extracted checker verifies both storage slacks and both endpoints. -/

namespace Mhd.RankOneKypWideWitness

open Aeneas Aeneas.Std Result RankOneKypWitness
open Mhd.Generated.RankOneKypWideWitness.grid_witness.kernel
open Mhd.Generated.RankOneKypWideWitness.wide_witness
open Mhd.Generated.RankOneKypWideWitness.wide_witness.kernel

private theorem upper_frequency_val (A : Arithmetic) {w ρ : Ratio} {v : Frequency}
    (h : upper_frequency w ρ = ok (some v)) :
    A.val v.num = (w.num.val : ℝ) * ρ.num.val ∧
      A.val v.den = (w.den.val : ℝ) * ρ.den.val := by
  simp (disch := rfl) only [upper_frequency, bind_run (α := limbs.Int), bind_some,
    ok.injEq, Option.some.injEq] at h
  rcases h with ⟨_, hWn, _, hRn, _, hn, _, hWd, _, hRd, _, hd, rfl⟩
  exact ⟨by rw [A.mul hn, A.from_i128 hWn, A.from_i128 hRn],
    by rw [A.mul hd, A.from_i128 hWd, A.from_i128 hRd]⟩

private theorem checked_option {α : Type} {act : Result (Option α)}
    {next : Option α → Result (core.result.Result Unit WideWitnessError)}
    (hf : next none = ok (.Err .ArithmeticLimit)) :
    (do let r ← act; next r) = ok (.Ok ()) ↔
      ∃ a, act = ok (some a) ∧ next (some a) = ok (.Ok ()) :=
  bind_option_ok (by rw [hf]; simp)

private theorem checked_branch {E : Type} {b : Prop} [Decidable b] {next : Result (core.result.Result Unit E)}
    {e : E} :
    (if b then next else ok (.Err e)) = ok (.Ok ()) ↔ b ∧ next = ok (.Ok ()) := by
  by_cases hb : b <;> simp [hb]

theorem replay_strict (A : Arithmetic) {w : Witness} (h : verify_witness w = ok (.Ok ())) :
    StrictFeasible (storageValue w) ((w.a_num.val : ℝ) / w.skew_den.val)
      ((w.b_num.val : ℝ) / w.skew_den.val) (ratioValue w.w) (ratioValue w.rho)
      (ratioValue w.t) (ratioValue w.margin) := by
  simp (disch := rfl) only [verify_witness, checked_option,
    bind_run (α := Bool), bind_run (α := WideSymmetric4), bind_run (α := limbs.Int),
    checked_branch, Bool.and_eq_true, and_true] at h
  rcases h with ⟨_, hvalid, rfl, l, hl, u, hu, _, hpl, _, hpu, ⟨rfl, rfl⟩,
    wn, hwn, wd, hwd, mw, hw, _, hpw, rfl, v, hv, mv, hm, _, hpv, rfl⟩
  have d := valid_parameters_domain hvalid
  have hwn' := A.from_i128 hwn
  have hwd' := A.from_i128 hwd
  obtain ⟨hvn, hvd⟩ := upper_frequency_val A hv
  have hv_pos : 0 < A.val v.den := hvd ▸ mul_pos d.w_den d.rho_den
  have lower_pencil := pencil_sound A d (ω := ⟨wn, wd⟩) (hwd' ▸ d.w_den) hw hpw
  have upper_pencil := pencil_sound A d hv_pos hm hpv
  change (RankOneKypTraceGap.pencil _ _ _ (A.val wn / A.val wd) _ - _).PosDef at lower_pencil
  rw [hwn', hwd'] at lower_pencil
  rw [hvn, hvd, ← div_mul_div_comm] at upper_pencil
  refine ⟨(numerator_symm w.u).smul _, ?_, ?_, ?_, ?_, ?_, ?_,
    lower_storage_sound A d hl hpl, upper_storage_sound A d hu hpu, lower_pencil, upper_pencil⟩
  · exact (lt_div_iff₀ d.t_den).mpr (by simpa using d.t_gap)
  · exact (div_lt_iff₀ d.t_den).mpr (by linarith only [d.t_upper])
  · exact div_pos d.w_pos d.w_den
  · exact (lt_div_iff₀ d.rho_den).mpr (by simpa using d.rho_lower)
  · exact (div_lt_iff₀ d.rho_den).mpr (by linarith only [d.rho_upper])
  · exact div_pos d.margin_pos d.margin_den

end Mhd.RankOneKypWideWitness
