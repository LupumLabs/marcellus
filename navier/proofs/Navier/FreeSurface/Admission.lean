import Navier.FreeSurface.Word
import Mathlib.Tactic.FieldSimp

/-! Exact rational and byte predicates for the emitted admission operations. -/

open Aeneas Aeneas.Std Result WP ControlFlow NavierFreeSurfaceSource

namespace Navier.FreeSurface.Admission

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

abbrev Ratios := Array (Array Std.U32 2#usize) 5#usize

def ratioWord (ratios : Ratios) (index coordinate : Nat) : Std.U32 :=
  ratios.val[index]!.val[coordinate]!

def numerator (ratios : Ratios) (index : Nat) : Nat := (ratioWord ratios index 0).val
def denominator (ratios : Ratios) (index : Nat) : Nat := (ratioWord ratios index 1).val

def RatioAdmitted (ratios : Ratios) (index : Nat) : Prop :=
  0 < numerator ratios index ∧ 0 < denominator ratios index ∧
    numerator ratios index < 2 ^ 24 ∧ denominator ratios index < 2 ^ 24 ∧
    199 * denominator ratios index ≤ 200 * numerator ratios index ∧
    200 * numerator ratios index ≤ 201 * denominator ratios index

def RatiosAdmitted (ratios : Ratios) : Prop := ∀ index < 5, RatioAdmitted ratios index

def kappaNumerator (ratios : Ratios) : Nat :=
  numerator ratios 1 * numerator ratios 3 * denominator ratios 4 +
    numerator ratios 4 * denominator ratios 1 * denominator ratios 3

def kappaDenominator (ratios : Ratios) : Nat :=
  denominator ratios 1 * denominator ratios 3 * denominator ratios 4

def ParametersMeaning (ratios : Ratios) (returned : free_surface.Parameters24) : Prop :=
  returned.ratios = ratios ∧ returned.kappa_numerator.val = kappaNumerator ratios ∧
    returned.kappa_denominator.val = kappaDenominator ratios

private theorem array_read {α : Type} [Inhabited α] {N : Std.Usize}
    (values : Array α N) (index : Std.Usize) (inside : index.val < N.val) :
    Array.index_usize values index = ok values.val[index.val]! := by
  obtain ⟨entry, called, same⟩ := spec_imp_exists (Array.index_usize_spec values index (by simpa using inside))
  have within : index.val < values.val.length := by simpa using inside
  simpa only [getElem!_pos values.val index.val within, same] using called

private theorem ratio_read (ratios : Ratios) (index : Std.Usize) (inside : index.val < 5) :
    ∃ row, Array.index_usize ratios index = ok row ∧
      Array.index_usize row 0#usize = ok (ratioWord ratios index.val 0) ∧
      Array.index_usize row 1#usize = ok (ratioWord ratios index.val 1) := by
  refine ⟨ratios.val[index.val]!, array_read ratios index inside, ?_, ?_⟩
  · exact array_read _ 0#usize (by decide)
  · exact array_read _ 1#usize (by decide)

private theorem product3 (a b c : Std.U128)
    (a_small : a.val < 2 ^ 32) (b_small : b.val < 2 ^ 32) (c_small : c.val < 2 ^ 32) :
    ∃ ab abc, a * b = ok ab ∧ ab * c = ok abc ∧
      abc.val = a.val * b.val * c.val ∧ abc.val < 2 ^ 96 := by
  have bound_ab := Nat.mul_le_mul (show a.val ≤ 2 ^ 32 - 1 by omega)
    (show b.val ≤ 2 ^ 32 - 1 by omega)
  obtain ⟨ab, ab_call, ab_value⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := a) (y := b) (by scalar_tac))
  have bound_abc := Nat.mul_le_mul bound_ab (show c.val ≤ 2 ^ 32 - 1 by omega)
  obtain ⟨abc, abc_call, abc_value⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := ab) (y := c) (by rw [ab_value]; scalar_tac))
  refine ⟨ab, abc, ab_call, abc_call, by rw [abc_value, ab_value], ?_⟩
  rw [abc_value, ab_value]
  norm_num at bound_abc ⊢
  omega

private theorem parameters_finish (ratios : Ratios) (index : Std.Usize) (finished : ¬index < 5#usize) :
    ∃ returned, free_surface.profile.Parameters24.new_loop.body ratios index = ok (done (.Ok returned)) ∧
      ParametersMeaning ratios returned := by
  obtain ⟨rho, rho_read, rho0, rho1⟩ := ratio_read ratios 1#usize (by decide)
  obtain ⟨gravity, gravity_read, gravity0, gravity1⟩ := ratio_read ratios 3#usize (by decide)
  obtain ⟨gamma, gamma_read, gamma0, gamma1⟩ := ratio_read ratios 4#usize (by decide)
  let rn := core.convert.num.FromU128U32.from (ratioWord ratios 1 0)
  let rd := core.convert.num.FromU128U32.from (ratioWord ratios 1 1)
  let gn := core.convert.num.FromU128U32.from (ratioWord ratios 3 0)
  let gd := core.convert.num.FromU128U32.from (ratioWord ratios 3 1)
  let sn := core.convert.num.FromU128U32.from (ratioWord ratios 4 0)
  let sd := core.convert.num.FromU128U32.from (ratioWord ratios 4 1)
  have small (word : Std.U32) : (core.convert.num.FromU128U32.from word).val < 2 ^ 32 := by
    rw [core.convert.num.FromU128U32.from_val_eq]
    exact word.bv.isLt
  obtain ⟨rg, first, rg_call, first_call, first_value, first_bound⟩ := product3 rn gn sd (small _) (small _) (small _)
  obtain ⟨sr, second, sr_call, second_call, second_value, second_bound⟩ := product3 sn rd gd (small _) (small _) (small _)
  obtain ⟨rgd, kd, rgd_call, kd_call, kd_value, _⟩ := product3 rd gd sd (small _) (small _) (small _)
  obtain ⟨kn, kn_call, kn_value⟩ := spec_imp_exists
    (Std.U128.add_spec (x := first) (y := second) (by scalar_tac))
  refine ⟨⟨ratios, kn, kd⟩, ?_, rfl, ?_, ?_⟩
  · simp only [free_surface.profile.Parameters24.new_loop.body, if_neg finished,
      rho_read, rho0, rho1, gravity_read, gravity0, gravity1, gamma_read, gamma0, gamma1,
      lift, bind_tc_ok]
    change ((do
      let i6 ← rn * gn
      let i7 ← i6 * sd
      let i8 ← sn * rd
      let i9 ← i8 * gd
      let kn ← i7 + i9
      let i10 ← rd * gd
      let kd ← i10 * sd
      ok (done (core.result.Result.Ok ⟨ratios, kn, kd⟩))) :
      Result (ControlFlow Std.Usize (core.result.Result free_surface.Parameters24 free_surface.Error))) = _
    simp only [rg_call, first_call, sr_call, second_call, kn_call, rgd_call, kd_call, bind_tc_ok]
  · rw [kn_value, first_value, second_value]
    simp only [rn, rd, gn, gd, sn, sd, core.convert.num.FromU128U32.from_val_eq,
      kappaNumerator, numerator, denominator]
  · rw [kd_value]
    simp only [rd, gd, sd, core.convert.num.FromU128U32.from_val_eq,
      kappaDenominator, denominator]

private theorem parameters_step (ratios : Ratios) (index : Std.Usize) (inside : index < 5#usize) :
    ∃ next, next.val = index.val + 1 ∧
      (RatioAdmitted ratios index.val →
        free_surface.profile.Parameters24.new_loop.body ratios index = ok (cont next)) ∧
      (¬RatioAdmitted ratios index.val →
        free_surface.profile.Parameters24.new_loop.body ratios index = ok (done (.Err .Parameter))) := by
  have within : index.val < 5 := by scalar_tac
  obtain ⟨row, row_read, read0, read1⟩ := ratio_read ratios index within
  let n := core.convert.num.FromU64U32.from (ratioWord ratios index.val 0)
  let d := core.convert.num.FromU64U32.from (ratioWord ratios index.val 1)
  have n_value : n.val = numerator ratios index.val := core.convert.num.FromU64U32.from_val_eq _
  have d_value : d.val = denominator ratios index.val := core.convert.num.FromU64U32.from_val_eq _
  have n_small : n.val < 2 ^ 32 := by rw [n_value]; exact (ratioWord ratios index.val 0).bv.isLt
  have d_small : d.val < 2 ^ 32 := by rw [d_value]; exact (ratioWord ratios index.val 1).bv.isLt
  obtain ⟨scaled_n, scaled_n_call, scaled_n_value⟩ := spec_imp_exists
    (Std.U64.mul_spec (x := 200#u64) (y := n) (by scalar_tac))
  obtain ⟨lower, lower_call, lower_value⟩ := spec_imp_exists
    (Std.U64.mul_spec (x := 199#u64) (y := d) (by scalar_tac))
  obtain ⟨upper, upper_call, upper_value⟩ := spec_imp_exists
    (Std.U64.mul_spec (x := 201#u64) (y := d) (by scalar_tac))
  obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  have next_count : next.val = index.val + 1 := by scalar_tac
  have shift24 : (1#u64 <<< 24#i32 : Result Std.U64) = ok 16777216#u64 := rfl
  dsimp only [n, d] at scaled_n_call lower_call upper_call n_value d_value
  dsimp only [n, d] at n_small d_small scaled_n_value lower_value upper_value
  refine ⟨next, next_count, ?_, ?_⟩
  · intro admitted
    rcases admitted with ⟨positive_n, positive_d, small_n, small_d, ratio_lower, ratio_upper⟩
    unfold free_surface.profile.Parameters24.new_loop.body
    simp only [if_pos inside, row_read, read0, read1, lift, bind_tc_ok]
    simp only [shift24, scaled_n_call, lower_call, upper_call, advanced, bind_tc_ok]
    split_ifs
    all_goals first | rfl | (exfalso; scalar_tac)
  · intro rejected
    unfold free_surface.profile.Parameters24.new_loop.body
    simp only [if_pos inside, row_read, read0, read1, lift, bind_tc_ok]
    simp only [shift24, scaled_n_call, lower_call, upper_call, advanced, bind_tc_ok]
    split_ifs <;> try rfl
    exfalso
    apply rejected
    unfold RatioAdmitted
    scalar_tac

def ParametersReply (ratios : Ratios)
    (reply : core.result.Result free_surface.Parameters24 free_surface.Error) : Prop :=
  match reply with
  | .Ok returned => RatiosAdmitted ratios ∧ ParametersMeaning ratios returned
  | .Err error => error = .Parameter ∧ ¬RatiosAdmitted ratios

private theorem parameters_loop_spec (ratios : Ratios) (index : Std.Usize)
    (bound : index.val ≤ 5)
    (prior : ∀ earlier < index.val, RatioAdmitted ratios earlier) :
    free_surface.profile.Parameters24.new_loop ratios index ⦃ reply => ParametersReply ratios reply ⦄ := by
  unfold free_surface.profile.Parameters24.new_loop
  apply loop.spec_decr_nat
    (measure := fun next : Std.Usize => 5 - next.val)
    (inv := fun next => next.val ≤ 5 ∧ ∀ earlier < next.val, RatioAdmitted ratios earlier)
    (post := fun reply => ParametersReply ratios reply)
    (body := fun next => free_surface.profile.Parameters24.new_loop.body ratios next)
    (x := index)
  · intro current invariant
    obtain ⟨current_bound, earlier⟩ := invariant
    by_cases inside : current < 5#usize
    · obtain ⟨next, next_value, accepted, refused⟩ := parameters_step ratios current inside
      by_cases admitted : RatioAdmitted ratios current.val
      · rw [accepted admitted]
        simp only [spec_ok]
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        intro before within
        by_cases strict : before < current.val
        · exact earlier before strict
        · have same : before = current.val := by omega
          simpa only [same] using admitted
      · rw [refused admitted]
        simp only [spec_ok, ParametersReply]
        exact ⟨True.intro, fun all => admitted (all current.val (by scalar_tac))⟩
    · obtain ⟨returned, called, represented⟩ := parameters_finish ratios current inside
      rw [called]
      simp only [spec_ok, ParametersReply]
      refine ⟨?_, represented⟩
      intro before within
      apply earlier before
      scalar_tac
  · exact ⟨bound, prior⟩

theorem parameters_new_exact (ratios : Ratios) :
    ∃ reply, free_surface.profile.Parameters24.new ratios = ok reply ∧ ParametersReply ratios reply := by
  exact spec_imp_exists (parameters_loop_spec ratios 0#usize (by decide) (by
    intro i impossible
    change i < 0 at impossible
    omega))

theorem parameters_of_success (ratios : Ratios) (returned : free_surface.Parameters24)
    (actual : free_surface.profile.Parameters24.new ratios = ok (.Ok returned)) :
    RatiosAdmitted ratios ∧ ParametersMeaning ratios returned := by
  obtain ⟨reply, called, meaning⟩ := parameters_new_exact ratios
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, ParametersReply] using meaning

theorem parameters_total (ratios : Ratios) (admitted : RatiosAdmitted ratios) :
    ∃ returned, free_surface.profile.Parameters24.new ratios = ok (.Ok returned) ∧
      ParametersMeaning ratios returned := by
  obtain ⟨reply, called, meaning⟩ := parameters_new_exact ratios
  cases reply with
  | Ok returned => exact ⟨returned, called, meaning.2⟩
  | Err error => exact False.elim (meaning.2 admitted)

theorem parameters_refuses (ratios : Ratios) (rejected : ¬RatiosAdmitted ratios) :
    free_surface.profile.Parameters24.new ratios = ok (.Err .Parameter) := by
  obtain ⟨reply, called, meaning⟩ := parameters_new_exact ratios
  cases reply with
  | Ok returned => exact False.elim (rejected meaning.1)
  | Err error => simpa only [meaning.1] using called

theorem parameters_success_iff (ratios : Ratios) :
    (∃ returned, free_surface.profile.Parameters24.new ratios = ok (.Ok returned)) ↔ RatiosAdmitted ratios := by
  constructor
  · rintro ⟨returned, actual⟩
    exact (parameters_of_success ratios returned actual).1
  · intro admitted
    obtain ⟨returned, actual, _⟩ := parameters_total ratios admitted
    exact ⟨returned, actual⟩

theorem ratios_of_success (ratios : Ratios) (returned : free_surface.Parameters24)
    (actual : free_surface.profile.Parameters24.new ratios = ok (.Ok returned)) :
    free_surface.profile.Parameters24.ratios returned = ok ratios := by
  have meaning := (parameters_of_success ratios returned actual).2
  simp only [free_surface.profile.Parameters24.ratios, meaning.1]

theorem kappa_of_success (ratios : Ratios) (returned : free_surface.Parameters24)
    (actual : free_surface.profile.Parameters24.new ratios = ok (.Ok returned)) :
    free_surface.profile.Parameters24.kappa_ratio returned =
      ok (returned.kappa_numerator, returned.kappa_denominator) ∧
      returned.kappa_numerator.val = kappaNumerator ratios ∧
      returned.kappa_denominator.val = kappaDenominator ratios := by
  have meaning := (parameters_of_success ratios returned actual).2
  exact ⟨rfl, meaning.2⟩

private theorem triple24_bound {a b c : Nat} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) (hc : c < 2 ^ 24) :
    a * b * c < 2 ^ 72 := by
  have bounded := Nat.mul_le_mul
    (Nat.mul_le_mul (show a ≤ 2 ^ 24 - 1 by omega) (show b ≤ 2 ^ 24 - 1 by omega))
    (show c ≤ 2 ^ 24 - 1 by omega)
  norm_num at bounded ⊢
  omega

theorem kappa_bounds (ratios : Ratios) (admitted : RatiosAdmitted ratios) :
    0 < kappaNumerator ratios ∧ kappaNumerator ratios < 2 ^ 73 ∧
      0 < kappaDenominator ratios ∧ kappaDenominator ratios < 2 ^ 72 := by
  obtain ⟨rn_pos, rd_pos, rn_small, rd_small, _, _⟩ := admitted 1 (by decide)
  obtain ⟨gn_pos, gd_pos, gn_small, gd_small, _, _⟩ := admitted 3 (by decide)
  obtain ⟨sn_pos, sd_pos, sn_small, sd_small, _, _⟩ := admitted 4 (by decide)
  have first_small := triple24_bound rn_small gn_small sd_small
  have second_small := triple24_bound sn_small rd_small gd_small
  have den_small := triple24_bound rd_small gd_small sd_small
  have first_positive := Nat.mul_pos (Nat.mul_pos rn_pos gn_pos) sd_pos
  have den_positive := Nat.mul_pos (Nat.mul_pos rd_pos gd_pos) sd_pos
  unfold kappaNumerator kappaDenominator
  omega

theorem parameters_bounds (ratios : Ratios) (returned : free_surface.Parameters24)
    (actual : free_surface.profile.Parameters24.new ratios = ok (.Ok returned)) :
    0 < returned.kappa_numerator.val ∧ returned.kappa_numerator.val < 2 ^ 73 ∧
      0 < returned.kappa_denominator.val ∧ returned.kappa_denominator.val < 2 ^ 72 := by
  obtain ⟨admitted, _, kn, kd⟩ := parameters_of_success ratios returned actual
  simpa only [kn, kd] using kappa_bounds ratios admitted

def ratioValue (ratios : Ratios) (index : Nat) : ℚ :=
  (numerator ratios index : ℚ) / denominator ratios index

theorem ratio_bounds (ratios : Ratios) (index : Nat) (admitted : RatioAdmitted ratios index) :
    (199 : ℚ) / 200 ≤ ratioValue ratios index ∧ ratioValue ratios index ≤ (201 : ℚ) / 200 := by
  obtain ⟨_, denominator_pos, _, _, lower, upper⟩ := admitted
  have positive : (0 : ℚ) < denominator ratios index := by exact_mod_cast denominator_pos
  have lower_q : (199 : ℚ) * denominator ratios index ≤ 200 * numerator ratios index := by exact_mod_cast lower
  have upper_q : (200 : ℚ) * numerator ratios index ≤ 201 * denominator ratios index := by exact_mod_cast upper
  unfold ratioValue
  constructor
  · apply (le_div_iff₀ positive).mpr
    linarith
  · apply (div_le_iff₀ positive).mpr
    linarith

theorem kappa_rational (ratios : Ratios) (admitted : RatiosAdmitted ratios) :
    (kappaNumerator ratios : ℚ) / kappaDenominator ratios =
      ratioValue ratios 1 * ratioValue ratios 3 + ratioValue ratios 4 := by
  have rd_pos := (admitted 1 (by decide)).2.1
  have gd_pos := (admitted 3 (by decide)).2.1
  have sd_pos := (admitted 4 (by decide)).2.1
  have rd : (denominator ratios 1 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt rd_pos)
  have gd : (denominator ratios 3 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt gd_pos)
  have sd : (denominator ratios 4 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt sd_pos)
  simp only [kappaNumerator, kappaDenominator, ratioValue, Nat.cast_add, Nat.cast_mul]
  field_simp

theorem parameters_kappa_rational (ratios : Ratios) (returned : free_surface.Parameters24)
    (actual : free_surface.profile.Parameters24.new ratios = ok (.Ok returned)) :
    (returned.kappa_numerator.val : ℚ) / returned.kappa_denominator.val =
      ratioValue ratios 1 * ratioValue ratios 3 + ratioValue ratios 4 := by
  obtain ⟨admitted, _, kn, kd⟩ := parameters_of_success ratios returned actual
  simpa only [kn, kd] using kappa_rational ratios admitted

theorem kappa_comparison_bounds (ratios : Ratios) (admitted : RatiosAdmitted ratios) :
    ((199 : ℚ) / 200) ^ 2 + 199 / 200 ≤ (kappaNumerator ratios : ℚ) / kappaDenominator ratios ∧
      (kappaNumerator ratios : ℚ) / kappaDenominator ratios ≤ ((201 : ℚ) / 200) ^ 2 + 201 / 200 := by
  obtain ⟨rho_lower, rho_upper⟩ := ratio_bounds ratios 1 (admitted 1 (by decide))
  obtain ⟨g_lower, g_upper⟩ := ratio_bounds ratios 3 (admitted 3 (by decide))
  obtain ⟨gamma_lower, gamma_upper⟩ := ratio_bounds ratios 4 (admitted 4 (by decide))
  have lower_product := mul_le_mul rho_lower g_lower (by norm_num : (0 : ℚ) ≤ 199 / 200)
    (by linarith : (0 : ℚ) ≤ ratioValue ratios 1)
  have upper_product := mul_le_mul rho_upper g_upper
    (by linarith : (0 : ℚ) ≤ ratioValue ratios 3) (by norm_num : (0 : ℚ) ≤ 201 / 200)
  rw [kappa_rational ratios admitted]
  constructor <;> nlinarith

def byteWord (bytes : Slice Std.U8) (index : Nat) : Std.U8 := bytes.val[index]!

private theorem slice_read (bytes : Slice Std.U8) (index : Std.Usize)
    (inside : index.val < bytes.val.length) :
    Slice.index_usize bytes index = ok (byteWord bytes index.val) := by
  obtain ⟨entry, called, same⟩ := spec_imp_exists (Slice.index_usize_spec bytes index inside)
  simpa only [byteWord, getElem!_pos bytes.val index.val inside, same] using called

def magicWords : Array Std.U8 8#usize :=
  Array.make 8#usize [82#u8, 81#u8, 49#u8, 48#u8, 51#u8, 80#u8, 48#u8, 49#u8]

def HeaderAdmitted (bytes : Slice Std.U8) : Prop :=
  (∀ index < 8, byteWord bytes index = magicWords.val[index]!) ∧ byteWord bytes 10 = 1#u8

def HeaderReply (bytes : Slice Std.U8) (reply : core.result.Result Unit free_surface.Error) : Prop :=
  match reply with
  | .Ok _ => HeaderAdmitted bytes
  | .Err error => error = .Header ∧ ¬HeaderAdmitted bytes

private theorem header_loop_spec (bytes : Slice Std.U8) (size : bytes.val.length = 128)
    (index : Std.Usize) (bound : index.val ≤ 8)
    (prior : ∀ earlier < index.val, byteWord bytes earlier = magicWords.val[earlier]!) :
    free_surface.packet.header_loop bytes magicWords index ⦃ reply => HeaderReply bytes reply ⦄ := by
  unfold free_surface.packet.header_loop
  apply loop.spec_decr_nat
    (measure := fun next : Std.Usize => 8 - next.val)
    (inv := fun next => next.val ≤ 8 ∧
      ∀ earlier < next.val, byteWord bytes earlier = magicWords.val[earlier]!)
    (post := fun reply => HeaderReply bytes reply)
    (body := fun next => free_surface.packet.header_loop.body bytes magicWords next)
    (x := index)
  · intro current invariant
    obtain ⟨current_bound, earlier⟩ := invariant
    unfold free_surface.packet.header_loop.body
    by_cases inside : current < 8#usize
    · have within : current.val < 8 := by scalar_tac
      rw [if_pos inside, slice_read bytes current (by omega),
        array_read magicWords current within, bind_tc_ok, bind_tc_ok]
      by_cases matching : byteWord bytes current.val = magicWords.val[current.val]!
      · have equal_flag : (byteWord bytes current.val != magicWords.val[current.val]!) = false := by simp [matching]
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac))
        have count : next.val = current.val + 1 := by scalar_tac
        simp only [equal_flag, Bool.false_eq_true, ↓reduceIte, advanced, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro before within_next
        by_cases strict : before < current.val
        · exact earlier before strict
        · have same : before = current.val := by omega
          simpa only [same] using matching
      · have different_flag : (byteWord bytes current.val != magicWords.val[current.val]!) = true :=
          bne_iff_ne.mpr matching
        simp only [different_flag, ↓reduceIte, spec_ok, HeaderReply]
        exact ⟨True.intro, fun admitted => matching (admitted.1 current.val within)⟩
    · have read10 : Slice.index_usize bytes 10#usize = ok (byteWord bytes 10) :=
        slice_read bytes 10#usize (by rw [size]; decide)
      rw [if_neg inside, read10, bind_tc_ok]
      by_cases matching : byteWord bytes 10 = 1#u8
      · have equal_flag : (byteWord bytes 10 != 1#u8) = false := by simp [matching]
        simp only [equal_flag, Bool.false_eq_true, ↓reduceIte, spec_ok, HeaderReply, HeaderAdmitted]
        refine ⟨?_, matching⟩
        intro before within
        apply earlier before
        scalar_tac
      · have different_flag : (byteWord bytes 10 != 1#u8) = true := by simp [matching]
        simp only [different_flag, ↓reduceIte, spec_ok, HeaderReply]
        exact ⟨True.intro, fun admitted => matching admitted.2⟩
  · exact ⟨bound, prior⟩

theorem header_exact (bytes : Slice Std.U8) (size : bytes.val.length = 128) :
    ∃ reply, free_surface.packet.header bytes = ok reply ∧ HeaderReply bytes reply := by
  exact spec_imp_exists (header_loop_spec bytes size 0#usize (by decide) (by
    intro i impossible
    change i < 0 at impossible
    omega))

def ReservedAdmitted (bytes : Slice Std.U8) : Prop :=
  ∀ index, 44 ≤ index → index < 128 → byteWord bytes index = 0#u8

def ReservedReply (bytes : Slice Std.U8) (reply : core.result.Result Unit free_surface.Error) : Prop :=
  match reply with
  | .Ok _ => ReservedAdmitted bytes
  | .Err error => error = .Reserved ∧ ¬ReservedAdmitted bytes

private theorem reserved_loop_spec (bytes : Slice Std.U8) (size : bytes.val.length = 128)
    (index : Std.Usize) (bound : 44 ≤ index.val ∧ index.val ≤ 128)
    (prior : ∀ earlier, 44 ≤ earlier → earlier < index.val → byteWord bytes earlier = 0#u8) :
    free_surface.packet.reserved_loop bytes index ⦃ reply => ReservedReply bytes reply ⦄ := by
  unfold free_surface.packet.reserved_loop
  apply loop.spec_decr_nat
    (measure := fun next : Std.Usize => 128 - next.val)
    (inv := fun next => (44 ≤ next.val ∧ next.val ≤ 128) ∧
      ∀ earlier, 44 ≤ earlier → earlier < next.val → byteWord bytes earlier = 0#u8)
    (post := fun reply => ReservedReply bytes reply)
    (body := fun next => free_surface.packet.reserved_loop.body bytes next)
    (x := index)
  · intro current invariant
    obtain ⟨⟨after44, current_bound⟩, earlier⟩ := invariant
    unfold free_surface.packet.reserved_loop.body
    rw [free_surface.PACKET_BYTES]
    by_cases inside : current < 128#usize
    · have within : current.val < 128 := by scalar_tac
      rw [if_pos inside, slice_read bytes current (by omega), bind_tc_ok]
      by_cases zero : byteWord bytes current.val = 0#u8
      · have zero_flag : (byteWord bytes current.val != 0#u8) = false := by simp [zero]
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac))
        have count : next.val = current.val + 1 := by scalar_tac
        simp only [zero_flag, Bool.false_eq_true, ↓reduceIte, advanced, bind_tc_ok, spec_ok]
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro before after_start within_next
        by_cases strict : before < current.val
        · exact earlier before after_start strict
        · have same : before = current.val := by omega
          simpa only [same] using zero
      · have nonzero_flag : (byteWord bytes current.val != 0#u8) = true := by simp [zero]
        simp only [nonzero_flag, ↓reduceIte, spec_ok, ReservedReply]
        exact ⟨True.intro, fun admitted => zero (admitted current.val after44 within)⟩
    · rw [if_neg inside]
      simp only [spec_ok, ReservedReply, ReservedAdmitted]
      intro before after_start within
      apply earlier before after_start
      scalar_tac
  · exact ⟨bound, prior⟩

theorem reserved_exact (bytes : Slice Std.U8) (size : bytes.val.length = 128) :
    ∃ reply, free_surface.packet.reserved bytes = ok reply ∧ ReservedReply bytes reply := by
  exact spec_imp_exists (reserved_loop_spec bytes size 44#usize (by decide) (by
    intro i after_start impossible
    change i < 44 at impossible
    omega))

open scoped BigOperators

def littleEndian (bytes : Slice Std.U8) (offset count : Nat) : Nat :=
  ∑ index ∈ Finset.range count, (byteWord bytes (offset + index)).val * 2 ^ (8 * index)

theorem littleEndian_succ (bytes : Slice Std.U8) (offset count : Nat) :
    littleEndian bytes offset (count + 1) = littleEndian bytes offset count +
      (byteWord bytes (offset + count)).val * 2 ^ (8 * count) := by
  simp only [littleEndian, Finset.sum_range_succ]

theorem littleEndian_bound (bytes : Slice Std.U8) (offset count : Nat) :
    littleEndian bytes offset count < 2 ^ (8 * count) := by
  induction count with
  | zero => simp [littleEndian]
  | succ count ih =>
    rw [littleEndian_succ]
    have byte_bound : (byteWord bytes (offset + count)).val ≤ 255 := by scalar_tac
    have scaled := Nat.mul_le_mul_right (2 ^ (8 * count)) byte_bound
    have power : 2 ^ (8 * (count + 1)) = 256 * 2 ^ (8 * count) := by
      rw [Nat.mul_add, pow_add]
      norm_num
      omega
    rw [power]
    omega

def wordLE (bytes : Slice Std.U8) (offset : Nat) : Std.U64 :=
  UScalar.ofNatCore (littleEndian bytes offset 8) (by
    change littleEndian bytes offset 8 < 2 ^ 64
    exact littleEndian_bound bytes offset 8)

theorem wordLE_value (bytes : Slice Std.U8) (offset : Nat) :
    (wordLE bytes offset).val = littleEndian bytes offset 8 := by
  simp only [wordLE, UScalar.ofNatCore_val_eq]

private theorem word_loop_spec (bytes : Slice Std.U8) (offset : Std.Usize)
    (safe : offset.val + 8 ≤ bytes.val.length) (value : Std.U64) (index : Std.Usize)
    (index_bound : index.val ≤ 8) (initial : value.val = littleEndian bytes offset.val index.val) :
    free_surface.packet.word_loop bytes offset value index ⦃ returned =>
      returned.val = littleEndian bytes offset.val 8 ⦄ := by
  unfold free_surface.packet.word_loop
  apply loop.spec_decr_nat
    (measure := fun (_, next) => 8 - next.val)
    (inv := fun (stored, next) => next.val ≤ 8 ∧ stored.val = littleEndian bytes offset.val next.val)
    (post := fun returned => returned.val = littleEndian bytes offset.val 8)
    (body := fun (stored, next) => free_surface.packet.word_loop.body bytes offset stored next)
    (x := (value, index))
  · rintro ⟨stored, current⟩ ⟨current_bound, represented⟩
    dsimp only
    unfold free_surface.packet.word_loop.body
    by_cases inside : current < 8#usize
    · have within : current.val < 8 := by scalar_tac
      obtain ⟨location, location_call, location_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := offset) (y := current) (by
          have length_bound := Slice.length_ineq bytes
          scalar_tac))
      obtain ⟨bits, bits_call, bits_value⟩ := spec_imp_exists
        (Std.Usize.mul_spec (x := 8#usize) (y := current) (by scalar_tac))
      have bits_count : bits.val = 8 * current.val := by scalar_tac
      obtain ⟨shifted, shifted_call, shifted_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftLeft_spec (core.convert.num.FromU64U8.from (byteWord bytes location.val)) bits
          (by scalar_tac))
      have location_exact : location.val = offset.val + current.val := location_value
      have next_bound : littleEndian bytes offset.val (current.val + 1) < 2 ^ 64 := by
        have bounded := littleEndian_bound bytes offset.val (current.val + 1)
        exact Nat.lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide) (by omega))
      have shifted_nat : shifted.val = (byteWord bytes (offset.val + current.val)).val * 2 ^ (8 * current.val) := by
        have term_small : (byteWord bytes (offset.val + current.val)).val * 2 ^ (8 * current.val) < 2 ^ 64 := by
          rw [littleEndian_succ] at next_bound
          omega
        simpa only [bits_count, Nat.shiftLeft_eq, core.convert.num.FromU64U8.from_val_eq, location_exact, Std.U64.size,
          Std.U64.numBits, show UScalarTy.U64.numBits = 64 from rfl, Nat.mod_eq_of_lt term_small] using shifted_value
      have small_stored : stored.val < 2 ^ (8 * current.val) := by
        rw [represented]
        exact littleEndian_bound bytes offset.val current.val
      have packed : (stored ||| shifted).val = littleEndian bytes offset.val (current.val + 1) := by
        rw [UScalar.val_or, shifted_nat, littleEndian_succ, ← represented, Nat.or_comm]
        have combined := Nat.two_pow_add_eq_or_of_lt small_stored
          (byteWord bytes (offset.val + current.val)).val
        rw [Nat.mul_comm (2 ^ (8 * current.val))] at combined
        rw [← combined]
        omega
      obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = current.val + 1 := by scalar_tac
      rw [if_pos inside, location_call, bind_tc_ok,
        slice_read bytes location (by omega), bind_tc_ok]
      simp only [lift, bind_tc_ok, bits_call, shifted_call, next_call, spec_ok]
      exact ⟨⟨by omega, by simpa only [next_count] using packed⟩, by omega⟩
    · rw [if_neg inside]
      simp only [spec_ok]
      have finished : current.val = 8 := by scalar_tac
      simpa only [finished] using represented
  · exact ⟨index_bound, initial⟩

theorem word_exact (bytes : Slice Std.U8) (offset : Std.Usize)
    (safe : offset.val + 8 ≤ bytes.val.length) :
    free_surface.packet.word bytes offset = ok (wordLE bytes offset.val) := by
  obtain ⟨returned, called, represented⟩ := spec_imp_exists
    (word_loop_spec bytes offset safe 0#u64 0#usize (by decide) (by simp [littleEndian]))
  have same : returned = wordLE bytes offset.val := by
    have expected := wordLE_value bytes offset.val
    scalar_tac
  simpa only [same] using called

def phaseWord (phase : free_surface.Q44Phase) (index : Nat) : Std.U64 := phase.words.val[index]!

def phaseNormSquared (phase : free_surface.Q44Phase) : Nat :=
  (Word.wordValue (phaseWord phase 0)).natAbs ^ 2 + (Word.wordValue (phaseWord phase 1)).natAbs ^ 2

def AmplitudeAdmitted (phase : free_surface.Q44Phase) : Prop := phaseNormSquared phase ≤ (23 * 2 ^ 31) ^ 2

def AmplitudeReply (phase : free_surface.Q44Phase) (reply : core.result.Result Unit free_surface.Error) : Prop :=
  match reply with
  | .Ok _ => AmplitudeAdmitted phase
  | .Err error => error = .Amplitude ∧ ¬AmplitudeAdmitted phase

private theorem square128_fit (value : Std.U128) (fits : value.val * value.val ≤ Std.U128.max) :
    ∃ returned, value * value = ok returned ∧ returned.val = value.val * value.val :=
  spec_imp_exists (Std.U128.mul_spec (x := value) (y := value) fits)

theorem amplitude_exact (phase : free_surface.Q44Phase) :
    ∃ reply, free_surface.packet.amplitude phase = ok reply ∧ AmplitudeReply phase reply := by
  have read0 : Array.index_usize phase.words 0#usize = ok (phaseWord phase 0) := array_read _ _ (by decide)
  have read1 : Array.index_usize phase.words 1#usize = ok (phaseWord phase 1) := array_read _ _ (by decide)
  obtain ⟨first, first_call, first_value, _, first_bound⟩ := Word.decode_exact (phaseWord phase 0)
  obtain ⟨second, second_call, second_value, _, second_bound⟩ := Word.decode_exact (phaseWord phase 1)
  have first_magnitude : first.magnitude.val = (Word.wordValue (phaseWord phase 0)).natAbs := by
    rw [← first_value, Word.signedValue_abs]
  have second_magnitude : second.magnitude.val = (Word.wordValue (phaseWord phase 1)).natAbs := by
    rw [← second_value, Word.signedValue_abs]
  let values := Array.make 2#usize [first, second]
  have norm_value : Word.normSquared values = phaseNormSquared phase := by
    change first.magnitude.val ^ 2 + second.magnitude.val ^ 2 = _
    simp only [first_magnitude, second_magnitude, phaseNormSquared]
  have first_square := Nat.mul_le_mul first_bound first_bound
  have second_square := Nat.mul_le_mul second_bound second_bound
  have norm_small : Word.normSquared values < 2 ^ 128 := by
    change first.magnitude.val ^ 2 + second.magnitude.val ^ 2 < _
    norm_num [pow_two] at first_square second_square ⊢
    omega
  obtain ⟨squared, squared_call, squared_value⟩ := Word.norm_squared_total values norm_small
  rw [norm_value] at squared_value
  have amplitude_call : free_surface.profile.AMPLITUDE = ok 49392123904#u64 := by
    rw [free_surface.profile.AMPLITUDE]
    rfl
  let limit := core.convert.num.FromU128U64.from 49392123904#u64
  have limit_value : limit.val = 23 * 2 ^ 31 := core.convert.num.FromU128U64.from_val_eq _
  obtain ⟨limit_square, limit_call, square_value⟩ := square128_fit limit
    (by rw [limit_value, Std.U128.max_eq]; norm_num)
  have square_limit : limit_square.val = (23 * 2 ^ 31) ^ 2 := by
    rw [square_value, limit_value, pow_two]
  have values0 : Array.index_usize values 0#usize = ok first := rfl
  have values1 : Array.index_usize values 1#usize = ok second := rfl
  dsimp only [values] at values0 values1 squared_call
  dsimp only [limit] at limit_call
  unfold free_surface.packet.amplitude
  simp only [read0, first_call, read1, second_call, bind_tc_ok]
  simp only [values0, values1, amplitude_call, lift, bind_tc_ok, squared_call]
  change ∃ reply, (if first.magnitude > limit then _ else _) = ok reply ∧ _
  by_cases excess0 : first.magnitude > limit
  · refine ⟨.Err .Amplitude, by simp only [if_pos excess0], ?_⟩
    have large : (23 * 2 ^ 31) < first.magnitude.val := by
      simpa only [limit_value] using (UScalar.lt_equiv limit first.magnitude).mp excess0
    simp only [AmplitudeReply, true_and, AmplitudeAdmitted, phaseNormSquared,
      ← first_magnitude, ← second_magnitude]
    nlinarith
  · rw [if_neg excess0]
    change ∃ reply, (if second.magnitude > limit then _ else _) = ok reply ∧ _
    by_cases excess1 : second.magnitude > limit
    · refine ⟨.Err .Amplitude, by simp only [if_pos excess1], ?_⟩
      have large : (23 * 2 ^ 31) < second.magnitude.val := by
        simpa only [limit_value] using (UScalar.lt_equiv limit second.magnitude).mp excess1
      simp only [AmplitudeReply, true_and, AmplitudeAdmitted, phaseNormSquared,
        ← first_magnitude, ← second_magnitude]
      nlinarith
    · rw [if_neg excess1]
      simp only [limit_call, bind_tc_ok]
      by_cases excess : squared > limit_square
      · refine ⟨.Err .Amplitude, by simp only [if_pos excess], ?_⟩
        have large := (UScalar.lt_equiv limit_square squared).mp excess
        simp only [AmplitudeReply, true_and, AmplitudeAdmitted]
        omega
      · refine ⟨.Ok (), by simp only [if_neg excess], ?_⟩
        have fits : squared.val ≤ limit_square.val := by
          have : ¬limit_square.val < squared.val := fun h => excess ((UScalar.lt_equiv _ _).mpr h)
          omega
        simp only [AmplitudeReply, AmplitudeAdmitted]
        omega

def DifferenceMeaning (start finish : free_surface.Q44Phase) (values : Word.Pair) : Prop :=
  ∀ index : Fin 2, Word.signedValue (Word.component values index) =
    Word.wordValue (phaseWord finish index.val) - Word.wordValue (phaseWord start index.val) ∧
      Word.Canonical (Word.component values index)

private theorem difference_loop_spec (start finish : free_surface.Q44Phase)
    (values : Word.Pair) (index : Std.Usize) (bound : index.val ≤ 2)
    (prior : ∀ before : Fin 2, before.val < index.val → Word.signedValue (Word.component values before) =
      Word.wordValue (phaseWord finish before.val) - Word.wordValue (phaseWord start before.val) ∧
        Word.Canonical (Word.component values before)) :
    free_surface.packet.difference_loop start finish values index ⦃ reply =>
      ∃ returned, reply = .Ok returned ∧ DifferenceMeaning start finish returned ⦄ := by
  unfold free_surface.packet.difference_loop
  apply loop.spec_decr_nat
    (measure := fun (_, next) => 2 - next.val)
    (inv := fun (stored, next) => next.val ≤ 2 ∧
      ∀ before : Fin 2, before.val < next.val → Word.signedValue (Word.component stored before) =
        Word.wordValue (phaseWord finish before.val) - Word.wordValue (phaseWord start before.val) ∧
          Word.Canonical (Word.component stored before))
    (post := fun reply => ∃ returned, reply = .Ok returned ∧ DifferenceMeaning start finish returned)
    (body := fun (stored, next) => free_surface.packet.difference_loop.body start finish stored next)
    (x := (values, index))
  · rintro ⟨stored, current⟩ ⟨current_bound, earlier⟩
    dsimp only
    unfold free_surface.packet.difference_loop.body
    by_cases inside : current < 2#usize
    · have within : current.val < 2 := by scalar_tac
      have end_read : Array.index_usize finish.words current = ok (phaseWord finish current.val) :=
        array_read _ _ within
      have start_read : Array.index_usize start.words current = ok (phaseWord start current.val) :=
        array_read _ _ within
      obtain ⟨last, last_call, last_value, _, last_bound⟩ := Word.decode_exact (phaseWord finish current.val)
      obtain ⟨first, first_call, first_value, _, first_bound⟩ := Word.decode_exact (phaseWord start current.val)
      obtain ⟨negative, negative_call, negative_value, _, negative_magnitude⟩ := Word.negate_exact first
      have sum_bound : (Word.signedValue last + Word.signedValue negative).natAbs < 2 ^ 128 := by
        have triangle := Int.natAbs_add_le (Word.signedValue last) (Word.signedValue negative)
        rw [Word.signedValue_abs, Word.signedValue_abs, negative_magnitude] at triangle
        omega
      obtain ⟨delta, delta_call, delta_value, canonical⟩ := Word.add_total last negative sum_bound
      have difference_value : Word.signedValue delta = Word.wordValue (phaseWord finish current.val) -
          Word.wordValue (phaseWord start current.val) := by
        rw [delta_value, negative_value, last_value, first_value]
        ring
      obtain ⟨updated, updated_call, updated_value⟩ := spec_imp_exists
        (Array.update_spec stored current delta (by simpa using within))
      subst updated
      obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac))
      have count : next.val = current.val + 1 := by scalar_tac
      rw [if_pos inside, end_read, bind_tc_ok, last_call, bind_tc_ok, start_read, bind_tc_ok,
        first_call, bind_tc_ok, negative_call, bind_tc_ok, delta_call, bind_tc_ok]
      simp only [updated_call, next_call, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro before within_next
      by_cases same : current.val = before.val
      · have set_value : Word.component (stored.set current delta) before = delta := by
          simp [Word.component, Array.set_val_eq, same]
        rw [set_value, ← same]
        exact ⟨difference_value, canonical⟩
      · have set_value : Word.component (stored.set current delta) before = Word.component stored before := by
          simp [Word.component, Array.set_val_eq, same]
        rw [set_value]
        exact earlier before (by omega)
    · rw [if_neg inside]
      simp only [spec_ok]
      refine ⟨stored, rfl, ?_⟩
      intro before
      apply earlier before
      have within := before.isLt
      scalar_tac
  · exact ⟨bound, prior⟩

theorem difference_exact (start finish : free_surface.Q44Phase) :
    ∃ returned, free_surface.packet.difference start finish = ok (.Ok returned) ∧
      DifferenceMeaning start finish returned := by
  obtain ⟨zero, zero_call, _, _, _⟩ := Word.decode_exact 0#u64
  obtain ⟨reply, called, returned, same, meaning⟩ := spec_imp_exists
    (difference_loop_spec start finish (Array.repeat 2#usize zero) 0#usize (by decide) (by
      intro i impossible
      change i.val < 0 at impossible
      omega))
  refine ⟨returned, ?_, meaning⟩
  simp only [free_surface.packet.difference, zero_call, bind_tc_ok, called, same]

private theorem sequence_pack (bytes : Slice Std.U8) :
    ∃ shifted, (core.convert.num.FromU16U8.from (byteWord bytes 9) <<< 8#i32 : Result Std.U16) = ok shifted ∧
      ((core.convert.num.FromU16U8.from (byteWord bytes 8)) ||| shifted).val = littleEndian bytes 8 2 := by
  obtain ⟨shifted, called, represented, _⟩ := spec_imp_exists
    (Std.U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from (byteWord bytes 9)) 8#i32
      (by decide) (by decide))
  have high_bound : (byteWord bytes 9).val < 256 := (byteWord bytes 9).bv.isLt
  have low_bound : (byteWord bytes 8).val < 2 ^ 8 := (byteWord bytes 8).bv.isLt
  have shifted_value : shifted.val = (byteWord bytes 9).val * 2 ^ 8 := by
    simpa only [core.convert.num.FromU16U8.from_val_eq, show (8#i32).toNat = 8 from rfl,
      Nat.shiftLeft_eq, Std.U16.size, Std.U16.numBits,
      show UScalarTy.U16.numBits = 16 from rfl,
      Nat.mod_eq_of_lt (by omega : (byteWord bytes 9).val * 2 ^ 8 < 2 ^ 16)] using represented
  refine ⟨shifted, called, ?_⟩
  rw [UScalar.val_or, core.convert.num.FromU16U8.from_val_eq, shifted_value, Nat.or_comm]
  have combined := Nat.two_pow_add_eq_or_of_lt low_bound (byteWord bytes 9).val
  rw [Nat.mul_comm (2 ^ 8)] at combined
  rw [← combined]
  norm_num [littleEndian, Finset.sum_range_succ]
  omega

def startPhase (bytes : Slice Std.U8) : free_surface.Q44Phase :=
  ⟨Array.make 2#usize [wordLE bytes 12, wordLE bytes 20]⟩

def endPhase (bytes : Slice Std.U8) : free_surface.Q44Phase :=
  ⟨Array.make 2#usize [wordLE bytes 28, wordLE bytes 36]⟩

def Continuous (bytes : Slice Std.U8) (previous : free_surface.Q44Phase) : Prop :=
  phaseWord (startPhase bytes) 0 = phaseWord previous 0 ∧
    phaseWord (startPhase bytes) 1 = phaseWord previous 1

def differenceNormSquared (start finish : free_surface.Q44Phase) : Nat :=
  (Word.wordValue (phaseWord finish 0) - Word.wordValue (phaseWord start 0)).natAbs ^ 2 +
    (Word.wordValue (phaseWord finish 1) - Word.wordValue (phaseWord start 1)).natAbs ^ 2

def SlewAdmitted (start finish : free_surface.Q44Phase) : Prop :=
  differenceNormSquared start finish ≤ (2 ^ 27) ^ 2

theorem amplitude_components (phase : free_surface.Q44Phase) (admitted : AmplitudeAdmitted phase) :
    (Word.wordValue (phaseWord phase 0)).natAbs ≤ 23 * 2 ^ 31 ∧
      (Word.wordValue (phaseWord phase 1)).natAbs ≤ 23 * 2 ^ 31 := by
  unfold AmplitudeAdmitted phaseNormSquared at admitted
  constructor <;> nlinarith

theorem difference_norm (start finish : free_surface.Q44Phase) (values : Word.Pair)
    (meaning : DifferenceMeaning start finish values) :
    Word.normSquared values = differenceNormSquared start finish := by
  have first := (meaning 0).1
  have second := (meaning 1).1
  simp only [Word.normSquared, differenceNormSquared, ← Word.signedValue_abs]
  rw [first, second]
  simp only [Fin.val_zero, Fin.val_one]

theorem difference_norm_small (start finish : free_surface.Q44Phase)
    (start_ok : AmplitudeAdmitted start) (finish_ok : AmplitudeAdmitted finish) :
    differenceNormSquared start finish < 2 ^ 128 := by
  obtain ⟨s0, s1⟩ := amplitude_components start start_ok
  obtain ⟨e0, e1⟩ := amplitude_components finish finish_ok
  have triangle (a b : ℤ) : (a - b).natAbs ≤ a.natAbs + b.natAbs := by
    simpa only [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le a (-b)
  have d0 : (Word.wordValue (phaseWord finish 0) - Word.wordValue (phaseWord start 0)).natAbs ≤ 2 * (23 * 2 ^ 31) := by
    have bounded := triangle (Word.wordValue (phaseWord finish 0)) (Word.wordValue (phaseWord start 0))
    omega
  have d1 : (Word.wordValue (phaseWord finish 1) - Word.wordValue (phaseWord start 1)).natAbs ≤ 2 * (23 * 2 ^ 31) := by
    have bounded := triangle (Word.wordValue (phaseWord finish 1)) (Word.wordValue (phaseWord start 1))
    omega
  have b0 := Nat.mul_le_mul d0 d0
  have b1 := Nat.mul_le_mul d1 d1
  simp only [differenceNormSquared, pow_two]
  norm_num at b0 b1 ⊢
  omega

def PacketChecks (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase) :
    List (Prop × free_surface.Error) :=
  [(bytes.val.length = 128, .PacketSize), (HeaderAdmitted bytes, .Header),
    (littleEndian bytes 8 2 = sequence.val, .Sequence), ((byteWord bytes 11).val ≤ 1, .EventEncoding),
    (ReservedAdmitted bytes, .Reserved), (Continuous bytes previous, .Continuity),
    (AmplitudeAdmitted (startPhase bytes), .Amplitude), (AmplitudeAdmitted (endPhase bytes), .Amplitude),
    (SlewAdmitted (startPhase bytes) (endPhase bytes), .Slew)]

def ChecksPass : List (Prop × free_surface.Error) → Prop
  | [] => True
  | (test, _) :: rest => test ∧ ChecksPass rest

def FirstFailure : List (Prop × free_surface.Error) → free_surface.Error → Prop
  | [], _ => False
  | (test, code) :: rest, error => (¬test ∧ error = code) ∨ (test ∧ FirstFailure rest error)

def PacketAdmitted (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase) : Prop :=
  ChecksPass (PacketChecks bytes sequence previous)

def PieceMeaning (bytes : Slice Std.U8) (piece : free_surface.packet.Piece) : Prop :=
  piece.force_start = startPhase bytes ∧ piece.force_end = endPhase bytes ∧
    piece.swap = decide (byteWord bytes 11 = 1#u8)

def PacketReply (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase)
    (reply : core.result.Result free_surface.packet.Piece free_surface.Error) : Prop :=
  match reply with
  | .Ok piece => PacketAdmitted bytes sequence previous ∧ PieceMeaning bytes piece
  | .Err error => FirstFailure (PacketChecks bytes sequence previous) error

theorem admit_exact (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase) :
    ∃ reply, free_surface.packet.admit bytes sequence previous = ok reply ∧ PacketReply bytes sequence previous reply := by
  unfold free_surface.packet.admit
  rw [free_surface.PACKET_BYTES]
  by_cases size : bytes.val.length = 128
  · have native_size : Slice.len bytes = 128#usize := UScalar.eq_of_val_eq (by simpa using size)
    simp only [native_size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨header, header_call, header_meaning⟩ := header_exact bytes size
    cases header with
    | Err error =>
      obtain ⟨rfl, rejected⟩ := header_meaning
      refine ⟨.Err .Header, ?_, ?_⟩
      · simp only [header_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
      · simp [PacketReply, PacketChecks, FirstFailure, size, rejected]
    | Ok _ignored =>
      change HeaderAdmitted bytes at header_meaning
      simp! only [header_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      have read8 : Slice.index_usize bytes 8#usize = ok (byteWord bytes 8) := slice_read _ _ (by rw [size]; decide)
      have read9 : Slice.index_usize bytes 9#usize = ok (byteWord bytes 9) := slice_read _ _ (by rw [size]; decide)
      have read11 : Slice.index_usize bytes 11#usize = ok (byteWord bytes 11) := slice_read _ _ (by rw [size]; decide)
      obtain ⟨shifted, shifted_call, packed⟩ := sequence_pack bytes
      simp only [read8, read9, lift, bind_tc_ok, shifted_call]
      let parsed := (core.convert.num.FromU16U8.from (byteWord bytes 8)) ||| shifted
      change ∃ reply, (if parsed != sequence then _ else _) = ok reply ∧ _
      by_cases sequence_good : littleEndian bytes 8 2 = sequence.val
      · have equal : parsed = sequence := UScalar.eq_of_val_eq (packed.trans sequence_good)
        simp only [equal, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, read11, bind_tc_ok]
        by_cases event_good : (byteWord bytes 11).val ≤ 1
        · have no_excess : ¬byteWord bytes 11 > 1#u8 := fun h =>
            Nat.not_lt.mpr event_good ((UScalar.lt_equiv _ _).mp h)
          rw [if_neg no_excess]
          obtain ⟨reserved, reserved_call, reserved_meaning⟩ := reserved_exact bytes size
          cases reserved with
          | Err error =>
            obtain ⟨rfl, rejected⟩ := reserved_meaning
            refine ⟨.Err .Reserved, ?_, ?_⟩
            · simp only [reserved_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
            · simp [PacketReply, PacketChecks, FirstFailure, size, header_meaning, sequence_good, event_good, rejected]
          | Ok _ignored =>
            change ReservedAdmitted bytes at reserved_meaning
            simp! only [reserved_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
            have word12 : free_surface.packet.word bytes 12#usize = ok (wordLE bytes 12) := word_exact _ _ (by rw [size]; decide)
            have word20 : free_surface.packet.word bytes 20#usize = ok (wordLE bytes 20) := word_exact _ _ (by rw [size]; decide)
            have word28 : free_surface.packet.word bytes 28#usize = ok (wordLE bytes 28) := word_exact _ _ (by rw [size]; decide)
            have word36 : free_surface.packet.word bytes 36#usize = ok (wordLE bytes 36) := word_exact _ _ (by rw [size]; decide)
            have start_call : free_surface.Q44Phase.from_words (Array.make 2#usize [wordLE bytes 12, wordLE bytes 20]) =
                ok (startPhase bytes) := rfl
            have end_call : free_surface.Q44Phase.from_words (Array.make 2#usize [wordLE bytes 28, wordLE bytes 36]) =
                ok (endPhase bytes) := rfl
            simp only [word12, word20, word28, word36, start_call, end_call, bind_tc_ok]
            have start0 : Array.index_usize (startPhase bytes).words 0#usize = ok (phaseWord (startPhase bytes) 0) := array_read _ _ (by decide)
            have start1 : Array.index_usize (startPhase bytes).words 1#usize = ok (phaseWord (startPhase bytes) 1) := array_read _ _ (by decide)
            have previous0 : Array.index_usize previous.words 0#usize = ok (phaseWord previous 0) := array_read _ _ (by decide)
            have previous1 : Array.index_usize previous.words 1#usize = ok (phaseWord previous 1) := array_read _ _ (by decide)
            rw [start0, bind_tc_ok, previous0, bind_tc_ok]
            by_cases continuous0 : phaseWord (startPhase bytes) 0 = phaseWord previous 0
            · simp only [continuous0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                start1, previous1, bind_tc_ok]
              by_cases continuous1 : phaseWord (startPhase bytes) 1 = phaseWord previous 1
              · have continuity : Continuous bytes previous := ⟨continuous0, continuous1⟩
                simp only [continuous1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨amplitude_start, amplitude_start_call, amplitude_start_meaning⟩ := amplitude_exact (startPhase bytes)
                cases amplitude_start with
                | Err error =>
                  obtain ⟨rfl, rejected⟩ := amplitude_start_meaning
                  refine ⟨.Err .Amplitude, ?_, ?_⟩
                  · simp only [amplitude_start_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                      core.convert.FromSame.from]
                  · simp [PacketReply, PacketChecks, FirstFailure, size, header_meaning, sequence_good,
                      event_good, reserved_meaning, continuity, rejected]
                | Ok _ignored =>
                  change AmplitudeAdmitted (startPhase bytes) at amplitude_start_meaning
                  simp! only [amplitude_start_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
                  obtain ⟨amplitude_end, amplitude_end_call, amplitude_end_meaning⟩ := amplitude_exact (endPhase bytes)
                  cases amplitude_end with
                  | Err error =>
                    obtain ⟨rfl, rejected⟩ := amplitude_end_meaning
                    refine ⟨.Err .Amplitude, ?_, ?_⟩
                    · simp only [amplitude_end_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        core.convert.FromSame.from]
                    · simp [PacketReply, PacketChecks, FirstFailure, size, header_meaning, sequence_good,
                        event_good, reserved_meaning, continuity, amplitude_start_meaning, rejected]
                  | Ok _ignored =>
                    change AmplitudeAdmitted (endPhase bytes) at amplitude_end_meaning
                    simp! only [amplitude_end_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
                    obtain ⟨difference, difference_call, difference_meaning⟩ := difference_exact (startPhase bytes) (endPhase bytes)
                    have norm_meaning := difference_norm (startPhase bytes) (endPhase bytes) difference difference_meaning
                    obtain ⟨squared, squared_call, squared_value⟩ := Word.norm_squared_total difference (by
                      rw [norm_meaning]
                      exact difference_norm_small _ _ amplitude_start_meaning amplitude_end_meaning)
                    rw [norm_meaning] at squared_value
                    have slew_call : free_surface.profile.CELL_SLEW = ok 134217728#u64 := by
                      rw [free_surface.profile.CELL_SLEW]
                      rfl
                    let limit := core.convert.num.FromU128U64.from 134217728#u64
                    have limit_value : limit.val = 2 ^ 27 := core.convert.num.FromU128U64.from_val_eq _
                    obtain ⟨limit_square, limit_call, limit_square_value⟩ := square128_fit limit
                      (by rw [limit_value, Std.U128.max_eq]; norm_num)
                    have square_limit : limit_square.val = (2 ^ 27) ^ 2 := by
                      rw [limit_square_value, limit_value, pow_two]
                    dsimp only [limit] at limit_call
                    simp only [difference_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                      squared_call, slew_call, limit_call]
                    by_cases excess : squared > limit_square
                    · refine ⟨.Err .Slew, by simp only [if_pos excess], ?_⟩
                      have large := (UScalar.lt_equiv limit_square squared).mp excess
                      have rejected : ¬SlewAdmitted (startPhase bytes) (endPhase bytes) := by
                        unfold SlewAdmitted
                        omega
                      simp [PacketReply, PacketChecks, FirstFailure, size, header_meaning, sequence_good,
                        event_good, reserved_meaning, continuity, amplitude_start_meaning, amplitude_end_meaning, rejected]
                    · have admitted_slew : SlewAdmitted (startPhase bytes) (endPhase bytes) := by
                        have : ¬limit_square.val < squared.val := fun h => excess ((UScalar.lt_equiv _ _).mpr h)
                        unfold SlewAdmitted
                        omega
                      refine ⟨.Ok ⟨startPhase bytes, endPhase bytes, decide (byteWord bytes 11 = 1#u8)⟩,
                        by simp only [if_neg excess], ?_, ?_⟩
                      · simp [PacketAdmitted, PacketChecks, ChecksPass, size, header_meaning, sequence_good,
                          event_good, reserved_meaning, continuity, amplitude_start_meaning, amplitude_end_meaning, admitted_slew]
                      · exact ⟨rfl, rfl, rfl⟩
              · have different : (phaseWord (startPhase bytes) 1 != phaseWord previous 1) = true := bne_iff_ne.mpr continuous1
                refine ⟨.Err .Continuity, by simp only [different, ↓reduceIte], ?_⟩
                simp [PacketReply, PacketChecks, FirstFailure, size, header_meaning, sequence_good,
                  event_good, reserved_meaning, Continuous, continuous0, continuous1]
            · have different : (phaseWord (startPhase bytes) 0 != phaseWord previous 0) = true := bne_iff_ne.mpr continuous0
              refine ⟨.Err .Continuity, by simp only [different, ↓reduceIte], ?_⟩
              simp [PacketReply, PacketChecks, FirstFailure, size, header_meaning, sequence_good,
                event_good, reserved_meaning, Continuous, continuous0]
        · have large : (1#u8).val < (byteWord bytes 11).val := by
            change 1 < (byteWord bytes 11).val
            omega
          have excess : byteWord bytes 11 > 1#u8 := (UScalar.lt_equiv _ _).mpr large
          refine ⟨.Err .EventEncoding, by simp only [if_pos excess], ?_⟩
          simp [PacketReply, PacketChecks, FirstFailure, size, header_meaning, sequence_good, event_good]
      · have different : (parsed != sequence) = true := bne_iff_ne.mpr (by
          intro same
          exact sequence_good (packed.symm.trans (UScalar.val_eq_of_eq same)))
        refine ⟨.Err .Sequence, by simp only [different, ↓reduceIte], ?_⟩
        simp [PacketReply, PacketChecks, FirstFailure, size, header_meaning, sequence_good]
  · have native_size : Slice.len bytes ≠ 128#usize := by
      intro same
      apply size
      simpa using UScalar.val_eq_of_eq same
    have different : (Slice.len bytes != 128#usize) = true := bne_iff_ne.mpr native_size
    refine ⟨.Err .PacketSize, by simp only [different, ↓reduceIte], ?_⟩
    simp [PacketReply, PacketChecks, FirstFailure, size]

private theorem failure_not_pass (checks : List (Prop × free_surface.Error))
    (error : free_surface.Error) (failure : FirstFailure checks error) : ¬ChecksPass checks := by
  induction checks with
  | nil => exact False.elim failure
  | cons check rest ih =>
    rcases failure with ⟨rejected, _⟩ | ⟨_, later⟩
    · exact fun passed => rejected passed.1
    · exact fun passed => ih later passed.2

private theorem failure_unique (checks : List (Prop × free_surface.Error)) (left right : free_surface.Error)
    (first : FirstFailure checks left) (second : FirstFailure checks right) : left = right := by
  induction checks with
  | nil => exact False.elim first
  | cons check rest ih =>
    rcases first with ⟨rejected, first_code⟩ | ⟨accepted, first_later⟩
    · rcases second with ⟨_, second_code⟩ | ⟨accepted, _⟩
      · exact first_code.trans second_code.symm
      · exact False.elim (rejected accepted)
    · rcases second with ⟨rejected, _⟩ | ⟨_, second_later⟩
      · exact False.elim (rejected accepted)
      · exact ih first_later second_later

theorem admit_of_success (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase)
    (piece : free_surface.packet.Piece)
    (actual : free_surface.packet.admit bytes sequence previous = ok (.Ok piece)) :
    PacketAdmitted bytes sequence previous ∧ PieceMeaning bytes piece := by
  obtain ⟨reply, called, meaning⟩ := admit_exact bytes sequence previous
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, PacketReply] using meaning

theorem admit_total (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase)
    (admitted : PacketAdmitted bytes sequence previous) :
    ∃ piece, free_surface.packet.admit bytes sequence previous = ok (.Ok piece) ∧ PieceMeaning bytes piece := by
  obtain ⟨reply, called, meaning⟩ := admit_exact bytes sequence previous
  cases reply with
  | Ok piece => exact ⟨piece, called, meaning.2⟩
  | Err error => exact False.elim (failure_not_pass _ error meaning admitted)

theorem admit_success_iff (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase) :
    (∃ piece, free_surface.packet.admit bytes sequence previous = ok (.Ok piece)) ↔ PacketAdmitted bytes sequence previous := by
  constructor
  · rintro ⟨piece, actual⟩
    exact (admit_of_success bytes sequence previous piece actual).1
  · intro admitted
    obtain ⟨piece, actual, _⟩ := admit_total bytes sequence previous admitted
    exact ⟨piece, actual⟩

theorem admit_of_refusal (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase)
    (error : free_surface.Error) (actual : free_surface.packet.admit bytes sequence previous = ok (.Err error)) :
    FirstFailure (PacketChecks bytes sequence previous) error := by
  obtain ⟨reply, called, meaning⟩ := admit_exact bytes sequence previous
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, PacketReply] using meaning

theorem admit_refuses (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase)
    (error : free_surface.Error) (failure : FirstFailure (PacketChecks bytes sequence previous) error) :
    free_surface.packet.admit bytes sequence previous = ok (.Err error) := by
  obtain ⟨reply, called, meaning⟩ := admit_exact bytes sequence previous
  cases reply with
  | Ok piece => exact False.elim (failure_not_pass _ error failure meaning.1)
  | Err actual_error =>
    have same := failure_unique _ actual_error error meaning failure
    simpa only [same] using called

theorem admit_never_arithmetic (bytes : Slice Std.U8) (sequence : Std.U16) (previous : free_surface.Q44Phase) :
    free_surface.packet.admit bytes sequence previous ≠ ok (.Err .Arithmetic) := by
  intro actual
  have failure := admit_of_refusal bytes sequence previous .Arithmetic actual
  simp only [PacketChecks, FirstFailure, reduceCtorEq, and_false, or_false] at failure

theorem parameters_comparison_bounds (ratios : Ratios) (returned : free_surface.Parameters24)
    (actual : free_surface.profile.Parameters24.new ratios = ok (.Ok returned)) :
    ((199 : ℚ) / 200) ^ 2 + 199 / 200 ≤ (returned.kappa_numerator.val : ℚ) / returned.kappa_denominator.val ∧
      (returned.kappa_numerator.val : ℚ) / returned.kappa_denominator.val ≤ ((201 : ℚ) / 200) ^ 2 + 201 / 200 := by
  obtain ⟨admitted, _, kn, kd⟩ := parameters_of_success ratios returned actual
  simpa only [kn, kd] using kappa_comparison_bounds ratios admitted

end Navier.FreeSurface.Admission
