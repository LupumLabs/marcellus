import Max.Hypotheses.PolyMax.Bidegree.Stability.Branch

/-! # Stability along a quadratic family of real systems

An arbitrary finite family of simple roots persists near any parameter.
For the full fiber, compact capture also prevents additional real roots.
At parameter zero a nonvanishing polynomial weight can be deformed
toward one while retaining each weighted Jacobian sign.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {α β J : Type} [Fintype α] [Fintype β] [Fintype J]
  {D : α ⊕ β → Degree} {F U W : Point α β → α ⊕ β → ℝ} {x : J → Point α β}

private theorem smooth_family
    (degF : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (degU : ∀ i, (fun z => U z i) ∈ level α β (D i))
    (degW : ∀ i, (fun z => W z i) ∈ level α β (D i)) :
    ContDiff ℝ 1 (Function.uncurry fun r : ℝ => fun z => F z + r • U z + r^2 • W z) := by
  have f : ContDiff ℝ 1 F := contDiff_pi.mpr fun i => smooth (degF i)
  have u : ContDiff ℝ 1 U := contDiff_pi.mpr fun i => smooth (degU i)
  have w : ContDiff ℝ 1 W := contDiff_pi.mpr fun i => smooth (degW i)
  exact ((f.comp contDiff_snd).add (contDiff_fst.smul (u.comp contDiff_snd))).add
    ((contDiff_fst.pow 2).smul (w.comp contDiff_snd))

omit [Fintype α] [Fintype β] in
private theorem separate {g : J → ℝ → Point α β} {p : ℝ}
    (base : ∀ i, g i p = x i) (cont : ∀ i, ContinuousAt (g i) p) (inj : Function.Injective x) :
    ∀ᶠ r in 𝓝 p, Function.Injective fun i => g i r := by
  suffices ∀ᶠ r in 𝓝 p, ∀ i j, g i r = g j r → i = j from
    this.mono fun _ h _ _ => h _ _
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases eq : i = j
  · exact Eventually.of_forall fun _ _ => eq
  have ne : g i p ≠ g j p := by rw [base,base]; exact inj.ne eq
  exact ((cont i).ne_iff_eventually_ne (cont j) |>.mp ne).mono fun _ h e => (h e).elim

/-- Continue any finite collection of simple roots, with no assumption
on the other roots or their behavior at infinity. All continued roots
can be required to satisfy the same open condition on parameter and point. -/
theorem persist_simple
    (degF : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (degU : ∀ i, (fun z => U z i) ∈ level α β (D i))
    (degW : ∀ i, (fun z => W z i) ∈ level α β (D i))
    (r₀ : ℝ) (inj : Function.Injective x)
    (root : ∀ i, F (x i) + r₀ • U (x i) + r₀^2 • W (x i) = 0)
    (simple : ∀ i, Function.Bijective
      (fderiv ℝ (fun z => F z + r₀ • U z + r₀^2 • W z) (x i)))
    {P : ℝ → Point α β → Prop} (near : ∀ i, ∀ᶠ z : ℝ × Point α β in 𝓝 (r₀,x i), P z.1 z.2) :
    ∀ᶠ r in 𝓝 r₀, let L := fun z => F z + r • U z + r^2 • W z
                  ∃ y : J → Point α β, Function.Injective y ∧
                    ∀ i, L (y i) = 0 ∧ Function.Bijective (fderiv ℝ L (y i)) ∧ P r (y i) := by
  classical
  let L := fun (r : ℝ) z => F z + r • U z + r^2 • W z
  have sm : ContDiff ℝ 1 (Function.uncurry L) := smooth_family degF degU degW
  choose g base cont _ good _ using fun i =>
    Stability.branch (L := L) (p := r₀) (x := x i) sm.contDiffAt (root i) (simple i)
  have keep (i) : ∀ᶠ r in 𝓝 r₀, P r (g i r) := by
    have h := near i
    rw [← base i] at h
    exact (continuousAt_id.prodMk_nhds (cont i)).eventually h
  filter_upwards [separate base cont inj, eventually_all.mpr good, eventually_all.mpr keep]
    with r dist reg ok
  exact ⟨fun i => g i r,dist,fun i => ⟨(reg i).1,(reg i).2,ok i⟩⟩

private theorem positive_iff {G : ℝ → ℝ} (hc : ContinuousAt G 0) (nz : G 0 ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), (0 < G r ↔ 0 < G 0) := by
  rcases nz.lt_or_gt with neg|pos
  · exact (hc.eventually_lt continuousAt_const neg).mono fun _ h =>
      iff_of_false (not_lt_of_ge h.le) (not_lt_of_ge neg.le)
  exact (continuousAt_const.eventually_lt hc pos).mono fun _ h => iff_of_true h pos

variable [DecidableEq α] [DecidableEq β]

/-- The full real fiber keeps its indexing and the sign of each weighted
Jacobian, provided all nearby roots stay in one compact set. -/
theorem stable_signs
    (degF : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (degU : ∀ i, (fun z => U z i) ∈ level α β (D i))
    (degW : ∀ i, (fun z => W z i) ∈ level α β (D i))
    (inj : Function.Injective x) (exacts : ∀ z, F z = 0 ↔ z ∈ range x)
    (simple : ∀ i, Function.Bijective (fderiv ℝ F (x i)))
    {H : Form α β} {d : Degree} (degreeH : H ∈ level α β d) (nz : ∀ i, H (x i) ≠ 0)
    {K : Set (Point α β)} (compact : IsCompact K)
    (tight : ∀ᶠ r : ℝ in 𝓝 0, ∀ z, F z + r • U z + r^2 • W z = 0 → z ∈ K) :
    ∀ᶠ r : ℝ in 𝓝 0, let L := fun z => F z + r • U z + r^2 • W z
                    ∃ y : J → Point α β, Function.Injective y ∧
                      (∀ z, L z = 0 ↔ z ∈ range y) ∧
                      ∀ i, ((1-r)*H (y i)+r) * (jacobian L (y i)).det ≠ 0 ∧
                        (0 < ((1-r)*H (y i)+r) * (jacobian L (y i)).det ↔
                        0 < H (x i) * (jacobian F (x i)).det) := by
  let L := fun (r : ℝ) z => F z + r • U z + r^2 • W z
  have sm : ContDiff ℝ 1 (Function.uncurry L) := smooth_family degF degU degW
  have zero : L 0 = F := by funext z; simp [L]
  have root (i) : L 0 (x i) = 0 := by rw [zero]; exact (exacts _).mpr (mem_range_self _)
  have regular (i) : Function.Bijective (fderiv ℝ (L 0) (x i)) := by rw [zero]; exact simple i
  choose g base cont det good local_eq using fun i =>
    Stability.branch (L := L) (p := 0) (x := x i) sm.contDiffAt (root i) (regular i)
  have cover : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ K, L r z = 0 → ∃ i, g i r = z := by
    apply compact.eventually_forall_of_forall_eventually
    intro z _
    by_cases h : F z = 0
    · obtain ⟨i,rfl⟩ := (exacts z).mp h
      exact (local_eq i).mono fun _ he hz => ⟨i,he hz⟩
    have ne : Function.uncurry L (0,z) ≠ 0 := by simpa [Function.uncurry,zero] using h
    exact (sm.continuous.continuousAt.eventually_ne ne).mono fun _ hn e => (hn e).elim
  have signs (i) : ∀ᶠ r in 𝓝 (0 : ℝ),
      ((1-r)*H (g i r)+r)*(jacobian (L r) (g i r)).det ≠ 0 ∧
        (0 < ((1-r)*H (g i r)+r)*(jacobian (L r) (g i r)).det ↔
          0 < H (x i)*(jacobian F (x i)).det) := by
    have hh := (smooth degreeH).continuous.continuousAt.comp (cont i)
    let G (r : ℝ) := ((1-r)*H (g i r)+r)*(jacobian (L r) (g i r)).det
    have c : ContinuousAt G 0 :=
      (((continuousAt_const.sub continuousAt_id).mul hh).add continuousAt_id).mul (det i)
    have here : G 0 = H (x i) * (jacobian F (x i)).det := by simp [G,base,zero]
    rw [← here]
    have nonzero : G 0 ≠ 0 := here ▸ mul_ne_zero (nz i) (det_jacobian_ne_zero (simple i))
    exact (c.eventually_ne nonzero).and (positive_iff (G := G) c nonzero)
  filter_upwards [separate base cont inj, tight, cover, eventually_all.mpr good,
    eventually_all.mpr signs] with r dist bound all reg sign
  refine ⟨fun i => g i r,dist,fun z => ⟨fun hz => all z (bound z hz) hz,?_⟩,sign⟩
  rintro ⟨i,rfl⟩
  exact (reg i).1

end
end Max.Hypotheses.PolyMax.Bidegree
