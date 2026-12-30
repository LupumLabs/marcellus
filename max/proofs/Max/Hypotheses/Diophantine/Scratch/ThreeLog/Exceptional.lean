import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Double

/-! # Two logarithms from a short orthogonal vector

With a nonzero final pivot, the auxiliary bases are positive nonidentity
principal units by independence of the original triple. Their product with
the reduced exponents is a nontrivial signed power of the original form.
Monotonicity under this power suffices even when the pivot is divisible by p.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Exceptional

open Pullback Powered Inner
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {p s n B g : ℕ} {γ a c : Triple} {b : OneGrid.Pair} {d : ℤ}

theorem positive (m : Model p s γ) (a : Triple) (i : Fin 3) : 0 < base γ a i :=
  mul_pos (zpow_pos (Double.pos m i) _) (zpow_pos (Double.pos m 2) _)

theorem first (m : Model p s γ) (ha : a 2 ≠ 0) : base γ a 0 ≠ 1 := by
  have h : ![a 2, 0, -a 0] ≠ (0 : Triple) := fun h => ha (congrFun h 0)
  simpa [Form.value, base] using independent m h

theorem second (m : Model p s γ) (ha : a 2 ≠ 0) : base γ a 1 ≠ 1 := by
  have h : ![0, a 2, -a 1] ≠ (0 : Triple) := fun h => ha (congrFun h 1)
  simpa [Form.value, base] using independent m h

theorem principal [Fact p.Prime] (m : Model p s γ) (a : Triple) (i : Fin 3) :
    OneUnit.Principal p s (base γ a i) :=
  OneUnit.mul (OneUnit.power m.depth (OneUnit.integer (m.principal i)) _)
    (OneUnit.power m.depth (OneUnit.integer (m.principal 2)) _)

theorem original [Fact p.Prime] (m : Model p s γ) (c : Triple) :
    OneUnit.Principal p s (Form.value γ c) := by
  have h (i) := OneUnit.power m.depth (OneUnit.integer (m.principal i)) (c i)
  exact OneUnit.mul (OneUnit.mul (h 0) (h 1)) (h 2)

theorem nontrivial (m : Model p s γ) (hc : c ≠ 0) (hd : d ≠ 0) :
    Form.value γ c ^ d ≠ 1 := by
  have h (i) := zpow_pos (Double.pos m i) (c i)
  have pos : 0 < Form.value γ c := mul_pos (mul_pos (h 0) (h 1)) (h 2)
  exact fun e => hd ((zpow_eq_one_iff_right₀ pos.le (independent m hc)).mp e)

theorem nonzero (hc : IsPrimitive3 c) : c ≠ 0 := by
  intro h
  simp [IsPrimitive3, h] at hc

theorem fixed (S : RealLogSpec) (m : Model p s γ) (hn : 20 ≤ n) (hb : 0 < B)
    (ceil : S.L (2 * B) ≤ n) (bound : vecInfNorm c ≤ B) (hc : IsPrimitive3 c)
    (ha : a 2 ≠ 0) (ort : Orthogonal a c) (short : vecInfNorm a < 50000 * n) :
    padicValRat p (Form.value γ c - 1) < (s : ℤ) * 160000000000000000 * n ^ 4 := by
  letI : Fact p.Prime := ⟨m.prime⟩
  obtain ⟨g, b, d, h⟩ := extract hc ha ort
  have ne := nontrivial m (nonzero hc) h.ne
  have identity := formula h ort (lt_trans zero_lt_one (m.large 2)).ne'
  have data : OneBound.Data S p s n B (base γ a 0) (base γ a 1) b :=
    ⟨m.depth, hn, hb, ceil, positive m _ _, positive m _ _, first m ha, second m ha,
      principal m _ _, principal m _ _, Double.transfer S m short, (size h).trans bound,
      h.coprime, identity.trans_ne ne⟩
  have val := OneBound.quartic data
  rw [identity] at val
  exact (OneUnit.monotone m.depth (original m c) (independent m (nonzero hc)) ne).trans_lt val

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Exceptional
