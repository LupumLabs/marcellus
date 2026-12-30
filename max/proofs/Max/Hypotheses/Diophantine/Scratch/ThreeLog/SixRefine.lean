import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixNarrow
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPlane
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPeel

/-! # A three-way interpolation alternative

At the four-base schedule either the compensated determinant exists,
one short relation reduces to three bases, or a two-dimensional exponent
representation gives a direct descent to a pair. In the last case the
signed exponent bound is squared and the height cost is linear in q.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRefine

open SixMatrix SixPrimitive SixSchedule SixPlane

set_option autoImplicit false
noncomputable section

variable {n H B p s : ℕ} {γ : Roots 3} {c : Keys 3}

open SixProjection in
theorem large (hn : 16 ≤ n) (hh : 0 < H) (pivot : c last ≠ 0)
    (free : ¬ Short c ((H * L n ^ 2) ^ 2)) (plane : ¬ Planar c (q n H)) :
    SixGroup.Large (D n H) (cube c (q n H)) (cube c (q n H)) (cube c (q n H)) := by
  refine ⟨SixNarrow.wide pivot (by rw [← sq]; exact SixSizes.square hn hh)
    (fun _ => SixSizes.short hn hh) free, SixPlane.spread pivot plane (SixSizes.cube hn hh),
    ?_, zero_mem _ (qpos hn hh), zero_mem _ (qpos hn hh)⟩
  rw [SixPlane.cardinal pivot plane]
  exact SixSizes.fourth hn hh

theorem alternative (hn : 16 ≤ n) (hh : 0 < H) (pivot : c (Fin.last 3) ≠ 0)
    (pos : ∀ j, 0 < γ j) (ne : γ 0 ≠ 1) :
    Selected (K n H) (L n) (R n H) γ c ∨
      SixPeel.Short c ((H * L n ^ 2) ^ 2) ∨ Planar c (q n H) := by
  refine or_iff_not_imp_right.mpr fun bad => ?_
  obtain ⟨free, plane⟩ := not_or.mp bad
  have inj : Function.Injective (fun i : Fin (L n) => γ 0 ^ i.val) :=
    (pow_right_injective₀ (pos 0) ne).comp Fin.val_injective
  obtain ⟨e, det⟩ := SixRows.minor (K := K n H) inj (fun i => pow_pos (pos 0) _)
    (large hn hh pivot free plane) (SixCube.covers pos c (q n H) (L n))
  have mon : Function.Injective (fun r => SixProjection.index (e r)) := by
    intro a b h
    apply e.injective
    exact funext fun i => Fin.ext (congrFun h i)
  exact SixFour.selected pivot ((Lpos hn).trans_le (Klarge n hh)) (q := q n H)
    ⟨⟨_, mon⟩, fun r i => (e r i).isLt, det⟩

theorem factor {u v : Keys 3} {a b m : ℤ} (pos : ∀ i, 0 < γ i)
    (eq : ∀ i, m * c i = a * u i + b * v i) :
    form ![form γ u, form γ v] ![a, b] = form γ c ^ m := by
  rw [form, Fin.prod_univ_two]
  change form γ u ^ a * form γ v ^ b = _
  rw [form, form, form, ← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_zpow,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (pos i).ne', mul_comm (c i), eq,
    mul_comm (u i), mul_comm (v i)]

theorem planar [Fact p.Prime] (hs : 0 < s) (h : Data p s n H γ c)
    (width : q n H ≤ 2 ^ n) (cost : H * q n H * 4 ≤ B)
    (plane : Planar c (q n H)) :
    ∃ (β : Roots 1) (b : Keys 1), Data p s (2 * n) B β b ∧
      padicValRat p (form γ c - 1) ≤ padicValRat p (form β b - 1) := by
  obtain ⟨u, v, a, b, m, r, t, nz, hu, hv, ha, hb, eq⟩ := plane
  have ne : form γ c ^ m ≠ 1 := fun bad =>
    nz ((zpow_eq_one_iff_right₀ (SixRational.positive h.pos c).le h.nontrivial).mp bad)
  have e := factor h.pos eq
  have height (w : Keys 3) (key : ∀ i, (w i).natAbs ≤ q n H) :
      OneClear.height (form γ w) ≤ 2 ^ B :=
    (SixRational.bound h.height key).trans (Nat.pow_le_pow_right (by decide) cost)
  have size (w : ℤ) (hw : w.natAbs ≤ q n H) (i) : (w * c i).natAbs ≤ 2 ^ (2 * n) := by
    rw [Int.natAbs_mul, two_mul, pow_add]
    exact Nat.mul_le_mul (hw.trans width) (h.key i)
  refine ⟨![form γ u, form γ v], ![a * c r, b * c t], ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [SixRational.positive h.pos u, SixRational.positive h.pos v]
  · intro i
    fin_cases i
    exacts [SixLift.principal hs h.units u, SixLift.principal hs h.units v]
  · intro i
    fin_cases i
    exacts [height u hu, height v hv]
  · intro i
    fin_cases i
    exacts [size a ha r, size b hb t]
  · rwa [e]
  rw [e]
  exact OneUnit.monotone hs (SixLift.principal hs h.units c) h.nontrivial ne

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRefine
