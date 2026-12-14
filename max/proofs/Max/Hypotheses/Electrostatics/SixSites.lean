import Max.Hypotheses.Electrostatics.MirrorCapture
import Max.Hypotheses.Electrostatics.MirrorSupport

/-! # Minimum support under full affine span

Among distinct sites with affine span all of ℝ³ and nonzero real charges,
six suffice and are necessary for an infinite exceptional set. The witness
uses only charges of magnitude one.
-/

namespace Max.Hypotheses.Electrostatics.MirrorCapture

open MaxMirrorSource.mirror MirrorArc
open scoped Topology

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

def layout (a b c : MirrorPair) : Fin 3 ⊕ Fin 3 → Point :=
  sites ![a.x.val, b.x.val, c.x.val] ![a.y.val, b.y.val, c.y.val] ![a.z.val, b.z.val, c.z.val]

/-- No numerical enclosures or externally supplied metric identities are needed. -/
theorem certified {a b c : MirrorPair}
    (ok : verify_mirror_arc a b c = Aeneas.Std.Result.ok (.Ok ())) :
    Function.Injective (layout a b c) ∧ affineSpan ℝ (Set.range (layout a b c)) = ⊤ ∧
    (∀ i, |signs i| = 1) ∧ Set.Infinite {p | Exceptional (layout a b c) signs p} ∧
    ∃ γ : ℝ → Point, γ 1 = 0 ∧ ∀ᶠ t in 𝓝 1,
      AnalyticAt ℝ γ t ∧ deriv γ t ≠ 0 ∧ Exceptional (layout a b c) signs (γ t) := by
  obtain ⟨r, eq, valid⟩ := verify a b c
  obtain ⟨ha, hb, hc, hsum, h₁, h₂, det⟩ := valid.mp (Aeneas.Std.Result.ok.inj (eq.symm.trans ok))
  let x : Fin 3 → ℝ := ![a.x.val, b.x.val, c.x.val]
  let y : Fin 3 → ℝ := ![a.y.val, b.y.val, c.y.val]
  let z : Fin 3 → ℝ := ![a.z.val, b.z.val, c.z.val]
  have pos (i) : 0 < z i := by
    fin_cases i <;> simp [z] <;> assumption
  have balance : z 0 + z 1 = z 2 := by simp [z]; exact_mod_cast hsum
  have sphere (i) : x i ^ 2 + y i ^ 2 + z i ^ 2 = x 0 ^ 2 + y 0 ^ 2 + z 0 ^ 2 := by
    unfold radiusSq at h₁ h₂
    fin_cases i <;> simp [x, y, z]
    · exact_mod_cast h₁
    · exact_mod_cast h₂
  have area : (x 1 - x 0) * (y 2 - y 0) ≠ (x 2 - x 0) * (y 1 - y 0) := by
    simp [x, y]
    exact_mod_cast det
  obtain ⟨inj, span, unit⟩ := support x y z pos area
  obtain ⟨γ, base, branch⟩ := arc x y z pos balance sphere area
  exact ⟨inj, span, unit, infinite x y z pos balance sphere area, γ, base,
    branch.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

open Aeneas.Std

def first : MirrorPair := ⟨2#i32, 2#i32, 1#i32⟩
def second : MirrorPair := ⟨(-2)#i32, 2#i32, 1#i32⟩
def third : MirrorPair := ⟨1#i32, (-2)#i32, 2#i32⟩

theorem example_layout : layout first second third = sites Example.x Example.y Example.z := by
  norm_num [layout, first, second, third, Example.x, Example.y, Example.z,
    show (1#i32).val = 1 from rfl, show (2#i32).val = 2 from rfl, show ((-2)#i32).val = -2 from rfl]

theorem six_unit_charges : verify_mirror_arc first second third = Result.ok (.Ok ()) := by
  obtain ⟨r, run, h⟩ := verify first second third
  rw [run, h.mpr (by unfold Valid radiusSq; decide)]

/-- The witness has unit magnitudes. The lower bound has no magnitude restriction. -/
theorem minimum :
    IsLeast {n : ℕ | ∃ (ι : Type) (_ : Fintype ι) (p : ι → Point) (q : ι → ℝ),
      Fintype.card ι = n ∧ Function.Injective p ∧ (∀ i, q i ≠ 0) ∧
      affineSpan ℝ (Set.range p) = ⊤ ∧ Set.Infinite {u | Exceptional p q u}} 6 := by
  constructor
  · obtain ⟨inj, span, unit, inf, _⟩ := certified six_unit_charges
    refine ⟨Fin 3 ⊕ Fin 3, inferInstance, _, signs, by simp, inj, ?_, span, inf⟩
    intro i h
    simpa [h] using unit i
  · rintro _ ⟨ι, inst, p, q, rfl, hp, hq, span, inf⟩
    exact lower_bound hp hq span inf

end
end Max.Hypotheses.Electrostatics.MirrorCapture
