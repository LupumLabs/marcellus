import Navier.CompleteWork.ModeLeaves

/-! Exact source rate and affine endpoint equations. Bounds below cover each
checked intermediate separately. These are arithmetic helper contracts only. -/
namespace Navier.CompleteWork.RateLeaves

open Aeneas Aeneas.Std Result WP
open NavierCompleteWorkSource
open Kernel Representation ModeLeaves
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

private theorem add_words (a b expected : Std.Usize)
    (fits : a.val+b.val≤Usize.max) (value : expected.val=a.val+b.val) :
    a+b=ok expected := by
  obtain ⟨actual,called,meaning⟩ := spec_imp_exists (Usize.add_spec (x:=a) (y:=b) fits)
  have same : actual=expected := UScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called

private theorem rem_words (a b expected : Std.Usize)
    (nonzero : b.val≠0) (value : expected.val=a.val%b.val) :
    a%b=ok expected := by
  obtain ⟨actual,called,meaning⟩ := spec_imp_exists (Usize.rem_spec a (y:=b) nonzero)
  have same : actual=expected := UScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called


private theorem scale_success (a : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (coefficient : Std.I64) (not_minimum : coefficient≠IScalar.min .I64)
    (fits : (a*coefficient.val).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.scale (encodeSigned a) coefficient stage=
      ok (.Ok (encodeSigned (a*coefficient.val))) := by
  rw [Scalar.scale_encoded a ha coefficient not_minimum stage]
  simp only [signedResult,if_pos fits]

private theorem signed_scale_success (a : ℤ) (b : ℕ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b<Navier.FreeSurface.ResidualArithmetic.capacity)
    (fits : (a*(b:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.arithmetic.Signed.scale (encodeSigned a) (encodeNat b)=
      ok (.Ok (encodeSigned (a*(b:ℤ)))) := by
  rw [Scalar.signed_scale_encoded a b ha hb,if_pos fits]

private theorem multiply_success (a b : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (fits : (a*b).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.multiply (encodeSigned a) (encodeSigned b) stage=
      ok (.Ok (encodeSigned (a*b))) := by
  rw [multiply_encoded a b ha hb stage]
  simp only [signedResult,if_pos fits]

private theorem add_success (a b : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (fits : (a+b).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.add (encodeSigned a) (encodeSigned b) stage=
      ok (.Ok (encodeSigned (a+b))) := by
  rw [add_encoded a b ha hb stage]
  simp only [signedResult,if_pos fits]

private def linearFactor : Fin 3 → ℤ := ![-80,-140,-160]
private def mixedFactor : Fin 3 → ℤ := ![-15,15,-9]
private def firstIndex (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3, Nat.mod_lt _ (by decide)⟩
private def secondIndex (i : Fin 3) : Fin 3 := ⟨(i.val+2)%3, Nat.mod_lt _ (by decide)⟩

private theorem linear_factor_bound (i : Fin 3) : (linearFactor i).natAbs≤160 := by
  fin_cases i <;> norm_num [linearFactor]
private theorem mixed_factor_bound (i : Fin 3) : (mixedFactor i).natAbs≤15 := by
  fin_cases i <;> norm_num [mixedFactor]

private theorem rate_split (a : Fin 3 → ℤ) (D : ℕ) (i : Fin 3) :
    a i*(D:ℤ)*linearFactor i +
      (a (firstIndex i)*a (secondIndex i))*mixedFactor i=
      Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D i := by
  fin_cases i
  · change a 0*(D:ℤ)*(-80)+(a 1*a 2)*(-15)= -80*a 0*(D:ℤ)-15*a 1*a 2
    ring
  · change a 1*(D:ℤ)*(-140)+(a 2*a 0)*15= -140*a 1*(D:ℤ)+15*a 2*a 0
    ring
  · change a 2*(D:ℤ)*(-160)+(a 0*a 1)*(-9)= -160*a 2*(D:ℤ)-9*a 0*a 1
    ring

/-- Every bound names an emitted checked stage. The uniform factors 160 and 15
cover all three fixed linear and mixed coefficients, including signs. -/
theorem euler_rate_component_encoded (a : Fin 3 → ℤ) (D : ℕ)
    (ha : ∀ i,(a i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hD : D<Navier.FreeSurface.ResidualArithmetic.capacity)
    (linear : ∀ i,(a i*(D:ℤ)).natAbs*160<Navier.FreeSurface.ResidualArithmetic.capacity)
    (mixed : ∀ i j,(a i*a j).natAbs*15<Navier.FreeSurface.ResidualArithmetic.capacity)
    (rates : ∀ i,(Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D i).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity)
    (index : Fin 3) :
    free_surface.complete_work.euler_rate_component (Arrays.encode 3#usize a)
      (encodeNat D) (wordOfFin 3#usize index)=
      ok (.Ok (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D index))) := by
  have base_fits : ∀ i,(a i*(D:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro i
    have := linear i
    omega
  have linear_fits : ∀ i,(a i*(D:ℤ)*linearFactor i).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro i
    rw [Int.natAbs_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (linear_factor_bound i)) (linear i)
  have pair_fits : ∀ i j,(a i*a j).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro i j
    have := mixed i j
    omega
  have mixed_fits : ∀ i,((a (firstIndex i)*a (secondIndex i))*mixedFactor i).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro i
    rw [Int.natAbs_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (mixed_factor_bound i)) (mixed _ _)
  have az := Arrays.index_encode 3#usize a 0#usize (by decide)
  have ao := Arrays.index_encode 3#usize a 1#usize (by decide)
  have atwo := Arrays.index_encode 3#usize a 2#usize (by decide)
  change Array.index_usize (Arrays.encode 3#usize a) 0#usize=ok (encodeSigned (a 0)) at az
  change Array.index_usize (Arrays.encode 3#usize a) 1#usize=ok (encodeSigned (a 1)) at ao
  change Array.index_usize (Arrays.encode 3#usize a) 2#usize=ok (encodeSigned (a 2)) at atwo
  have scale_calls := fun i => signed_scale_success (a i) D (ha i) hD (base_fits i)
  have linear_calls : ∀ i, free_surface.complete_work.scale
      (encodeSigned (a i*(D:ℤ)))
      (![(-80)#i64,(-140)#i64,(-160)#i64] i) .EulerRate=
      ok (.Ok (encodeSigned (a i*(D:ℤ)*linearFactor i))) := by
    intro i
    fin_cases i
    · change free_surface.complete_work.scale (encodeSigned (a 0*(D:ℤ))) (-80)#i64 .EulerRate=
        ok (.Ok (encodeSigned (a 0*(D:ℤ)*linearFactor 0)))
      have value : ((-80)#i64 : Std.I64).val=linearFactor 0 := by
        change ((-80)#i64 : Std.I64).val=-80
        scalar_tac
      simpa only [value] using scale_success _ (base_fits 0) (-80)#i64 (by scalar_tac)
        (by rw [value]; exact linear_fits 0) .EulerRate
    · change free_surface.complete_work.scale (encodeSigned (a 1*(D:ℤ))) (-140)#i64 .EulerRate=
        ok (.Ok (encodeSigned (a 1*(D:ℤ)*linearFactor 1)))
      have value : ((-140)#i64 : Std.I64).val=linearFactor 1 := by
        change ((-140)#i64 : Std.I64).val=-140
        scalar_tac
      simpa only [value] using scale_success _ (base_fits 1) (-140)#i64 (by scalar_tac)
        (by rw [value]; exact linear_fits 1) .EulerRate
    · change free_surface.complete_work.scale (encodeSigned (a 2*(D:ℤ))) (-160)#i64 .EulerRate=
        ok (.Ok (encodeSigned (a 2*(D:ℤ)*linearFactor 2)))
      have value : ((-160)#i64 : Std.I64).val=linearFactor 2 := by
        change ((-160)#i64 : Std.I64).val=-160
        scalar_tac
      simpa only [value] using scale_success _ (base_fits 2) (-160)#i64 (by scalar_tac)
        (by rw [value]; exact linear_fits 2) .EulerRate
  have pair_calls := fun i j => multiply_success (a i) (a j) (ha i) (ha j) (pair_fits i j) .EulerRate
  have mixed_calls : ∀ i, free_surface.complete_work.scale
      (encodeSigned (a (firstIndex i)*a (secondIndex i)))
      (![(-15)#i64,15#i64,(-9)#i64] i) .EulerRate=
      ok (.Ok (encodeSigned ((a (firstIndex i)*a (secondIndex i))*mixedFactor i))) := by
    intro i
    fin_cases i
    · change free_surface.complete_work.scale (encodeSigned (a 1*a 2)) (-15)#i64 .EulerRate=
        ok (.Ok (encodeSigned ((a 1*a 2)*mixedFactor 0)))
      have value : ((-15)#i64 : Std.I64).val=mixedFactor 0 := by
        change ((-15)#i64 : Std.I64).val=-15
        scalar_tac
      simpa only [value] using scale_success _ (pair_fits 1 2) (-15)#i64 (by scalar_tac)
        (by rw [value]; exact mixed_fits 0) .EulerRate
    · change free_surface.complete_work.scale (encodeSigned (a 2*a 0)) 15#i64 .EulerRate=
        ok (.Ok (encodeSigned ((a 2*a 0)*mixedFactor 1)))
      have value : (15#i64 : Std.I64).val=mixedFactor 1 := by
        change (15#i64 : Std.I64).val=15
        scalar_tac
      simpa only [value] using scale_success _ (pair_fits 2 0) 15#i64 (by scalar_tac)
        (by rw [value]; exact mixed_fits 1) .EulerRate
    · change free_surface.complete_work.scale (encodeSigned (a 0*a 1)) (-9)#i64 .EulerRate=
        ok (.Ok (encodeSigned ((a 0*a 1)*mixedFactor 2)))
      have value : ((-9)#i64 : Std.I64).val=mixedFactor 2 := by
        change ((-9)#i64 : Std.I64).val=-9
        scalar_tac
      simpa only [value] using scale_success _ (pair_fits 0 1) (-9)#i64 (by scalar_tac)
        (by rw [value]; exact mixed_fits 2) .EulerRate
  have sum_calls := fun i => add_success (a i*(D:ℤ)*linearFactor i)
    ((a (firstIndex i)*a (secondIndex i))*mixedFactor i)
    (linear_fits i) (mixed_fits i) (by rw [rate_split]; exact rates i) .EulerRate
  fin_cases index
  · change free_surface.complete_work.euler_rate_component (Arrays.encode 3#usize a)
      (encodeNat D) 0#usize=ok (.Ok (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D 0)))
    unfold free_surface.complete_work.euler_rate_component
    rw (config := {transparency := .default}) [az,bind_tc_ok,scale_calls 0,bind_tc_ok]
    simp only [free_surface.complete_work.checked,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rw (config := {transparency := .default}) [show Array.index_usize
      (Array.make 3#usize [(-80)#i64,(-140)#i64,(-160)#i64]) 0#usize=ok (-80)#i64 from rfl,
      bind_tc_ok,linear_calls 0,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [show 0#usize+1#usize=ok 1#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 1#usize%3#usize=ok 1#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 0#usize+2#usize=ok 2#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 2#usize%3#usize=ok 2#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      ao,bind_tc_ok,atwo,bind_tc_ok,pair_calls 1 2,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [show Array.index_usize
      (Array.make 3#usize [(-15)#i64,15#i64,(-9)#i64]) 0#usize=ok (-15)#i64 from rfl,
      bind_tc_ok,mixed_calls 0,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [sum_calls 0,rate_split]
  · change free_surface.complete_work.euler_rate_component (Arrays.encode 3#usize a)
      (encodeNat D) 1#usize=ok (.Ok (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D 1)))
    unfold free_surface.complete_work.euler_rate_component
    rw (config := {transparency := .default}) [ao,bind_tc_ok,scale_calls 1,bind_tc_ok]
    simp only [free_surface.complete_work.checked,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rw (config := {transparency := .default}) [show Array.index_usize
      (Array.make 3#usize [(-80)#i64,(-140)#i64,(-160)#i64]) 1#usize=ok (-140)#i64 from rfl,
      bind_tc_ok,linear_calls 1,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [show 1#usize+1#usize=ok 2#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 2#usize%3#usize=ok 2#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 1#usize+2#usize=ok 3#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 3#usize%3#usize=ok 0#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      atwo,bind_tc_ok,az,bind_tc_ok,pair_calls 2 0,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [show Array.index_usize
      (Array.make 3#usize [(-15)#i64,15#i64,(-9)#i64]) 1#usize=ok 15#i64 from rfl,
      bind_tc_ok,mixed_calls 1,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [sum_calls 1,rate_split]
  · change free_surface.complete_work.euler_rate_component (Arrays.encode 3#usize a)
      (encodeNat D) 2#usize=ok (.Ok (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D 2)))
    unfold free_surface.complete_work.euler_rate_component
    rw (config := {transparency := .default}) [atwo,bind_tc_ok,scale_calls 2,bind_tc_ok]
    simp only [free_surface.complete_work.checked,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rw (config := {transparency := .default}) [show Array.index_usize
      (Array.make 3#usize [(-80)#i64,(-140)#i64,(-160)#i64]) 2#usize=ok (-160)#i64 from rfl,
      bind_tc_ok,linear_calls 2,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [show 2#usize+1#usize=ok 3#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 3#usize%3#usize=ok 0#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 2#usize+2#usize=ok 4#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 4#usize%3#usize=ok 1#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      az,bind_tc_ok,ao,bind_tc_ok,pair_calls 0 1,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [show Array.index_usize
      (Array.make 3#usize [(-15)#i64,15#i64,(-9)#i64]) 2#usize=ok (-9)#i64 from rfl,
      bind_tc_ok,mixed_calls 2,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [sum_calls 2,rate_split]


theorem euler_rates_encoded (a : Fin 3 → ℤ) (D : ℕ)
    (ha : ∀ i,(a i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hD : D<Navier.FreeSurface.ResidualArithmetic.capacity)
    (linear : ∀ i,(a i*(D:ℤ)).natAbs*160<Navier.FreeSurface.ResidualArithmetic.capacity)
    (mixed : ∀ i j,(a i*a j).natAbs*15<Navier.FreeSurface.ResidualArithmetic.capacity)
    (rates : ∀ i,(Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D i).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.euler_rates (Arrays.encode 3#usize a) (encodeNat D)=
      ok (.Ok (Arrays.encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D))) := by
  have zero := euler_rate_component_encoded a D ha hD linear mixed rates 0
  have one := euler_rate_component_encoded a D ha hD linear mixed rates 1
  have two := euler_rate_component_encoded a D ha hD linear mixed rates 2
  change free_surface.complete_work.euler_rate_component (Arrays.encode 3#usize a) (encodeNat D) 0#usize=_ at zero
  change free_surface.complete_work.euler_rate_component (Arrays.encode 3#usize a) (encodeNat D) 1#usize=_ at one
  change free_surface.complete_work.euler_rate_component (Arrays.encode 3#usize a) (encodeNat D) 2#usize=_ at two
  simp only [free_surface.complete_work.euler_rates,zero,one,two,bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem affine_endpoint_base (a rate : ℤ) (lift : ℕ)
    (duration : free_surface.complete_work.RawRatio)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hr : rate.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hl : lift<Navier.FreeSurface.ResidualArithmetic.capacity)
    (base : (a*(lift:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (increment : (rate*(duration.numerator.val:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (endpoint : (a*(lift:ℤ)+rate*(duration.numerator.val:ℤ)).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.affine_endpoint (encodeSigned a) (encodeSigned rate) (encodeNat lift) duration=
      ok (.Ok (Array.make 2#usize [encodeSigned (a*(lift:ℤ)),encodeSigned (rate*(duration.numerator.val:ℤ))],
        encodeSigned (a*(lift:ℤ)+rate*(duration.numerator.val:ℤ)))) := by
  have base_call := signed_scale_success a lift ha hl base
  have increment_call := Scalar.signed_scale_word_encoded rate hr duration.numerator
  rw [if_pos increment] at increment_call
  have sum_call := add_success (a*(lift:ℤ)) (rate*(duration.numerator.val:ℤ)) base increment endpoint .Endpoint
  have at_zero : Array.index_usize
      (Array.make 2#usize [encodeSigned (a*(lift:ℤ)),encodeSigned (rate*(duration.numerator.val:ℤ))]) 0#usize=
      ok (encodeSigned (a*(lift:ℤ))) := by rfl
  have at_one : Array.index_usize
      (Array.make 2#usize [encodeSigned (a*(lift:ℤ)),encodeSigned (rate*(duration.numerator.val:ℤ))]) 1#usize=
      ok (encodeSigned (rate*(duration.numerator.val:ℤ))) := by rfl
  simp only [free_surface.complete_work.affine_endpoint,base_call,increment_call,
    free_surface.complete_work.checked,at_zero,at_one,sum_call,bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem affine_endpoint_encoded (a : Fin 3 → ℤ) (D : ℕ)
    (duration : free_surface.complete_work.RawRatio) (index : Fin 3)
    (ha : (a index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hr : (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D index).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity)
    (lift : 20*D*duration.denominator.val<Navier.FreeSurface.ResidualArithmetic.capacity)
    (coefficients : ∀ t : Fin 2,
      (Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val
        duration.denominator.val t.castSucc index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (endpoint : (Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val
        duration.denominator.val 0 index+
      Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val
        duration.denominator.val 1 index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.affine_endpoint (encodeSigned (a index))
      (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D index))
      (encodeNat (20*D*duration.denominator.val)) duration=
      ok (.Ok (Arrays.encode 2#usize (fun t =>
        Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val duration.denominator.val t.castSucc index),
        encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val
          duration.denominator.val 0 index+
          Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val
          duration.denominator.val 1 index))) := by
  have constant : a index*((20*D*duration.denominator.val:ℕ):ℤ)=
      Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val duration.denominator.val 0 index := by
    simp only [Navier.Semantics.FreeSurfaceTriadScaling.affineNum,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have slope : Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D index*(duration.numerator.val:ℤ)=
      Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val duration.denominator.val 1 index := by
    simp only [Navier.Semantics.FreeSurfaceTriadScaling.affineNum,show (1:Fin 3)≠0 from by decide,↓reduceIte]
    ring
  have called := affine_endpoint_base (a index) (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D index)
    (20*D*duration.denominator.val) duration ha hr lift
    (by rw [constant]; exact coefficients 0) (by rw [slope]; exact coefficients 1)
    (by rw [constant,slope]; exact endpoint)
  rw [constant,slope] at called
  exact called

theorem affine_endpoints_encoded (a : Fin 3 → ℤ) (D : ℕ)
    (duration : free_surface.complete_work.RawRatio)
    (ha : ∀ i,(a i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hr : ∀ i,(Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D i).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity)
    (hD : D<Navier.FreeSurface.ResidualArithmetic.capacity)
    (common_duration : D*duration.denominator.val<Navier.FreeSurface.ResidualArithmetic.capacity)
    (lift : 20*D*duration.denominator.val<Navier.FreeSurface.ResidualArithmetic.capacity)
    (coefficients : ∀ i (t : Fin 2),
      (Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val
        duration.denominator.val t.castSucc i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (endpoints : ∀ i,(Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val
        duration.denominator.val 0 i+
      Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val
        duration.denominator.val 1 i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.affine_endpoints (Arrays.encode 3#usize a)
      (Arrays.encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D)) (encodeNat D) duration=
      ok (.Ok (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (fun t =>
        Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val duration.denominator.val t.castSucc i)),
        Arrays.encode 3#usize (fun i =>
          Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val duration.denominator.val 0 i+
          Navier.Semantics.FreeSurfaceTriadScaling.affineNum a D duration.numerator.val duration.denominator.val 1 i))) := by
  have product_call := product_encoded D duration.denominator.val hD (Encoded.word_small _) .Endpoint
  simp only [naturalResult,if_pos common_duration] at product_call
  have lift_fits : D*duration.denominator.val*(20#u64 : Std.U64).val<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
    change D*duration.denominator.val*20<Navier.FreeSurface.ResidualArithmetic.capacity
    convert lift using 1
    ring
  have lift_call := times_encoded (D*duration.denominator.val) 20#u64 common_duration .Endpoint
  simp only [naturalResult,if_pos lift_fits] at lift_call
  have lift_identity : D*duration.denominator.val*(20#u64 : Std.U64).val=20*D*duration.denominator.val := by
    change D*duration.denominator.val*20=20*D*duration.denominator.val
    ring
  rw [lift_identity] at lift_call
  have iz := Arrays.index_encode 3#usize a 0#usize (by decide)
  have io := Arrays.index_encode 3#usize a 1#usize (by decide)
  have itwo := Arrays.index_encode 3#usize a 2#usize (by decide)
  have rz := Arrays.index_encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D) 0#usize (by decide)
  have ro := Arrays.index_encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D) 1#usize (by decide)
  have rtwo := Arrays.index_encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D) 2#usize (by decide)
  have zero := affine_endpoint_encoded a D duration 0 (ha 0) (hr 0) lift (coefficients 0) (endpoints 0)
  have one := affine_endpoint_encoded a D duration 1 (ha 1) (hr 1) lift (coefficients 1) (endpoints 1)
  have two := affine_endpoint_encoded a D duration 2 (ha 2) (hr 2) lift (coefficients 2) (endpoints 2)
  change Array.index_usize (Arrays.encode 3#usize a) 0#usize=ok (encodeSigned (a 0)) at iz
  change Array.index_usize (Arrays.encode 3#usize a) 1#usize=ok (encodeSigned (a 1)) at io
  change Array.index_usize (Arrays.encode 3#usize a) 2#usize=ok (encodeSigned (a 2)) at itwo
  change Array.index_usize (Arrays.encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D)) 0#usize=
    ok (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D 0)) at rz
  change Array.index_usize (Arrays.encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D)) 1#usize=
    ok (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D 1)) at ro
  change Array.index_usize (Arrays.encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D)) 2#usize=
    ok (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D 2)) at rtwo
  simp only [free_surface.complete_work.affine_endpoints,natural_encoded,product_call,lift_call,
    iz,io,itwo,rz,ro,rtwo,zero,one,two,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rfl

end
end Navier.CompleteWork.RateLeaves
