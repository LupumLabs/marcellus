import Max.Hypotheses.Electrostatics.CircleChartExample
import Max.Hypotheses.Electrostatics.SeventhSite
import Max.Hypotheses.Electrostatics.SixSites

/-! # Geometric consequences of a successful reflected-pair capture

Each line or circle contains only finitely many field zeros. Adding a
distinct seventh site anywhere forces finiteness even after arbitrary
retuning to nonzero charges. Eight sites on a common sphere can again
carry infinitely many exceptional points.
-/

namespace Max.Hypotheses.Electrostatics.MirrorCapture

open MaxMirrorSource.mirror MirrorArc

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

variable {a b c : MirrorPair}

theorem certified_center (ok : verify_mirror_arc a b c = Aeneas.Std.Result.ok (.Ok ())) :
    Center (layout a b c) 0 := by
  obtain ⟨_, eq, valid⟩ := verify a b c
  obtain ⟨_, _, _, _, hb, hc, _⟩ := valid.mp (Aeneas.Std.Result.ok.inj (eq.symm.trans ok))
  have radius (i) : dist (0 : Point) (layout a b c i) ^ 2 = (radiusSq a : ℝ) := by
    unfold radiusSq at hb hc ⊢
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    rcases i with i | i <;> fin_cases i <;>
      simp [layout, sites, Real.dist_eq, sq_abs] <;> first | exact_mod_cast hb | exact_mod_cast hc
  exact fun i j => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((radius i).trans (radius j).symm)

theorem certified_equilibrium_intersection
    (ok : verify_mirror_arc a b c = Aeneas.Std.Result.ok (.Ok ()))
    {S : Set Point} (shape : IsLine S ∨ IsCircle S) :
    Set.Finite {x | x ∈ S ∧ Equilibrium (layout a b c) signs x} := by
  obtain ⟨hp, span, unit, _⟩ := certified ok
  have hq (i) : signs i ≠ 0 := fun h => by simpa [h] using unit i
  by_contra inf
  have cost := Ordinary.eight_le shape hp hq span inf
  simp at cost

theorem certified_intersection (ok : verify_mirror_arc a b c = Aeneas.Std.Result.ok (.Ok ()))
    {S : Set Point} (shape : IsLine S ∨ IsCircle S) :
    Set.Finite {x | x ∈ S ∧ Exceptional (layout a b c) signs x} := by
  exact (certified_equilibrium_intersection ok shape).subset fun _ h => ⟨h.1, h.2.1⟩

theorem certified_seventh_anywhere (ok : verify_mirror_arc a b c = Aeneas.Std.Result.ok (.Ok ()))
    {z : Point} (fresh : z ∉ Set.range (layout a b c))
    {q : Option (Fin 3 ⊕ Fin 3) → ℝ} (hq : ∀ i, q i ≠ 0) :
    Set.Finite {x | Equilibrium (fun i => i.elim z (layout a b c)) q x} := by
  obtain ⟨hp, span, unit, inf, _⟩ := certified ok
  have nz (i) : signs i ≠ 0 := fun h => by simpa [h] using unit i
  exact finite_seventh_extension (by simp) (by simp [Point]) hp nz span
    (fun i j => (unit i).trans (unit j).symm) inf fresh hq

/-- A new site at the common radius destroys infinitude. All seven
charges may be chosen afresh. -/
theorem certified_seventh (ok : verify_mirror_arc a b c = Aeneas.Std.Result.ok (.Ok ()))
    {z : Point} (fresh : z ∉ Set.range (layout a b c))
    (rad : dist 0 z = dist 0 (layout a b c (.inl 0)))
    {q : Option (Fin 3 ⊕ Fin 3) → ℝ} (hq : ∀ i, q i ≠ 0) :
    Set.Finite {x | Exceptional (fun i => i.elim z (layout a b c)) q x} := by
  have _ := rad  -- Retain the original named argument for callers.
  exact (certified_seventh_anywhere ok fresh hq).subset fun _ h => h.1

/-- Possible support sizes with fixed nonzero strengths on a common sphere. -/
def sphericalSizes : Set ℕ :=
  {n | ∃ (ι : Type) (_ : Fintype ι) (p : ι → Point) (q : ι → ℝ),
    Fintype.card ι = n ∧ Function.Injective p ∧ (∀ i, q i ≠ 0) ∧
    affineSpan ℝ (Set.range p) = ⊤ ∧ (∃ z, Center p z) ∧ Set.Infinite {x | Exceptional p q x}}

open CircleSites in
theorem spherical_gap : 6 ∈ sphericalSizes ∧ 7 ∉ sphericalSizes ∧ 8 ∈ sphericalSizes := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hp, span, unit, inf, _⟩ := certified six_unit_charges
    refine ⟨_, inferInstance, _, signs, by simp, hp, ?_, span,
      ⟨0, certified_center six_unit_charges⟩, inf⟩
    exact fun i h => by simpa [h] using unit i
  · rintro ⟨ι, inst, p, q, size, hp, hq, span, ⟨_, hc⟩, inf⟩
    exact inf (seven_cospherical_finite size (by simp [MirrorArc.Point]) hp hq span hc)
  · have hits : {x | x ∈ unitCircle ∧ Exceptional eight charges x}.Infinite :=
      unitCircle_infinite.mono fun _ h => ⟨h, (eight_circle h).1⟩
    have sphere := unitCircle_isCircle.center_of_lt_eleven eight_injective charges_nonzero
      eight_spanning hits (by simp)
    exact ⟨_, inferInstance, eight, charges, by simp, eight_injective, charges_nonzero,
      eight_spanning, sphere, hits.mono fun _ h => h.2⟩

end
end Max.Hypotheses.Electrostatics.MirrorCapture
