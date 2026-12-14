import Navier.PoloidalCompleteWork.Initial
import Navier.PoloidalCompleteWork.Steps

/-! The actual four coupled projected-rate numerators. The proof follows every
emitted checked operation; a successful call supplies its own exact values. -/
namespace Navier.PoloidalCompleteWork.Rates
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def numerators (I : Fin 4 → ℤ) (M : ℕ) : Fin 4 → ℤ :=
  ![-2400*I 0*(M:ℤ)-450*I 1*I 2,
    -4200*I 1*(M:ℤ)+450*I 0*I 2+45*I 3*I 2,
    -4800*I 2*(M:ℤ)-270*I 0*I 1+108*I 3*I 1,
    -17960*I 3*(M:ℤ)-1680*I 1*I 2]

theorem numerators_input (input : Meaning.Input) :
    numerators (scaledInitial input) (commonDenominator input)=rateNumerator input := rfl

theorem euler_spec (initial : Array Signed 4#usize) (common : Natural) :
    free_surface.complete_work.poloidal.euler_rates initial common ⦃ reply =>
      ReplyMeaning (fun out : Array Signed 4#usize => ∀ i : Fin 4,
        Canonical (arrayGet out i) ∧ signedValue (arrayGet out i)=
          numerators (signedArray initial) (natValue common) i) reply ⦄ := by
  have a0 := Input.array_index initial 0#usize (by decide)
  have a1 := Input.array_index initial 1#usize (by decide)
  have a2 := Input.array_index initial 2#usize (by decide)
  have a3 := Input.array_index initial 3#usize (by decide)
  unfold free_surface.complete_work.poloidal.euler_rates
  simp only [a0,a1,a2,a3,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (Kernel.multiply_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro ab hab
  refine Steps.try_spec _ _ _ _ (Kernel.multiply_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro ac hac
  refine Steps.try_spec _ _ _ _ (Kernel.multiply_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro bc hbc
  refine Steps.try_spec _ _ _ _ (Kernel.multiply_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro db hdb
  refine Steps.try_spec _ _ _ _ (Kernel.multiply_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro dc hdc
  dsimp only
  rw [←bind_assoc_eq]
  refine Steps.try_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro am ham
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ (-2400)#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro la hla
  dsimp only
  rw [←bind_assoc_eq]
  refine Steps.try_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro bm hbm
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ (-4200)#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro lb hlb
  dsimp only
  rw [←bind_assoc_eq]
  refine Steps.try_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro cm hcm
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ (-4800)#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro lc hlc
  dsimp only
  rw [←bind_assoc_eq]
  refine Steps.try_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro dm hdm
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ (-17960)#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro ld hld
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ (-450)#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro bcn hbcn
  refine Steps.try_spec _ _ _ _ (Kernel.add_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro ra hra
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ 450#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro acn hacn
  refine Steps.try_spec _ _ _ _ (Kernel.add_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro rb0 hrb0
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ 45#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro dcn hdcn
  refine Steps.try_spec _ _ _ _ (Kernel.add_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro rb hrb
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ (-270)#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro abn habn
  refine Steps.try_spec _ _ _ _ (Kernel.add_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro rc0 hrc0
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ 108#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro dbn hdbn
  refine Steps.try_spec _ _ _ _ (Kernel.add_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro rc hrc
  refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ (-1680)#i64 (by scalar_tac) .EulerRate)
    (by intro e; rfl) ?_
  intro bcd hbcd
  refine Steps.try_spec _ _ _ _ (Kernel.add_spec _ _ .EulerRate) (by intro e; rfl) ?_
  intro rd hrd
  simp only [spec_ok,ReplyMeaning]
  have va : signedValue ra=numerators (signedArray initial) (natValue common) 0 := by
    change signedValue ra= -2400*signedValue (arrayGet initial (0:Fin 4))*(natValue common:ℤ)-
      450*signedValue (arrayGet initial (1:Fin 4))*signedValue (arrayGet initial (2:Fin 4))
    rw [hra.2,hla.2,ham.2,hbcn.2,hbc.2]
    norm_num [arrayGet]
    ring
  have vb : signedValue rb=numerators (signedArray initial) (natValue common) 1 := by
    change signedValue rb= -4200*signedValue (arrayGet initial (1:Fin 4))*(natValue common:ℤ)+
      450*signedValue (arrayGet initial (0:Fin 4))*signedValue (arrayGet initial (2:Fin 4))+
      45*signedValue (arrayGet initial (3:Fin 4))*signedValue (arrayGet initial (2:Fin 4))
    rw [hrb.2,hrb0.2,hlb.2,hbm.2,hacn.2,hac.2,hdcn.2,hdc.2]
    norm_num [arrayGet]
    ring
  have vc : signedValue rc=numerators (signedArray initial) (natValue common) 2 := by
    change signedValue rc= -4800*signedValue (arrayGet initial (2:Fin 4))*(natValue common:ℤ)-
      270*signedValue (arrayGet initial (0:Fin 4))*signedValue (arrayGet initial (1:Fin 4))+
      108*signedValue (arrayGet initial (3:Fin 4))*signedValue (arrayGet initial (1:Fin 4))
    rw [hrc.2,hrc0.2,hlc.2,hcm.2,habn.2,hab.2,hdbn.2,hdb.2]
    norm_num [arrayGet]
    ring
  have vd : signedValue rd=numerators (signedArray initial) (natValue common) 3 := by
    change signedValue rd= -17960*signedValue (arrayGet initial (3:Fin 4))*(natValue common:ℤ)-
      1680*signedValue (arrayGet initial (1:Fin 4))*signedValue (arrayGet initial (2:Fin 4))
    rw [hrd.2,hld.2,hdm.2,hbcd.2,hbc.2]
    norm_num [arrayGet]
    ring
  intro i
  fin_cases i
  · simpa [arrayGet,Array.make] using And.intro hra.1 va
  · simpa [arrayGet,Array.make] using And.intro hrb.1 vb
  · simpa [arrayGet,Array.make] using And.intro hrc.1 vc
  · simpa [arrayGet,Array.make] using And.intro hrd.1 vd

end
end Navier.PoloidalCompleteWork.Rates
