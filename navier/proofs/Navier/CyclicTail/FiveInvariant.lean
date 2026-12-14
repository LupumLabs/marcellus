import Navier.CyclicTail.DriftSupport
import Navier.CyclicTail.FiveRotation
import Navier.CyclicTail.FiveSector

/-!
# Signed reflection sectors for invariant forms

The nonsymmetric stencil intertwines the compensated signed permutations,
as does its adjoint. Relative reflections must be retained in products of
stencils, since paths can couple a mode to a reflection of itself.
-/

namespace Navier.CyclicTail.Lattice.Five

open scoped InnerProductSpace
open ContinuousLinearMap SquareSymmetry

set_option autoImplicit false
noncomputable section

section Symmetry

variable (r : Fin 3) (e : Sector)

private theorem transformed (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    block (mode r e k) (j + r) (orient (e j) s) (basis r e v) =
      factor e j • basis r e (block k j s v) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨u, rfl⟩ := (basis r e).surjective w
  rw [real_inner_smul_left, LinearIsometryEquiv.inner_map_map, block_inner, block_inner,
    mode_neighbor, basis_project, basis_project, basis_edge]

private theorem scaled (k : Wave) (j : Fin 3) (s : Bool) (a : ℝ) (v : Vec) :
    block k j s (a • v) = a • block k j s v := by
  have proj (l : Wave) : project l (a • v) = a • project l v := by
    apply ext_inner_right ℝ
    intro u
    rw [project_inner, real_inner_smul_left, real_inner_smul_left, project_inner]
  apply ext_inner_right ℝ
  intro u
  simp only [real_inner_smul_left, block_inner, proj, edge]
  split
  · rw [real_inner_smul_right, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [mul_zero]

variable {x y v w : Lattice}

theorem carried_forward (h : carried r e x y) : carried r e (drift x) (drift y) := by
  intro k
  rw [drift_action, drift_action, ← Equiv.sum_comp (Equiv.addRight r), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (orient (e j)), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change block (mode r e k) (j + r) (orient (e j) s)
    (y (neighbor (mode r e k) (j + r) (orient (e j) s))) = _
  rw [mode_neighbor, h, scaled, transformed, smul_smul, phase_neighbor]

theorem carried_add (h : carried r e x y) (g : carried r e v w) :
    carried r e (x + v) (y + w) := by
  intro k
  simp only [lp.coeFn_add, Pi.add_apply, h k, g k, map_add, smul_add]

theorem carried_sub (h : carried r e x y) (g : carried r e v w) :
    carried r e (x - v) (y - w) := by
  intro k
  simp only [lp.coeFn_sub, Pi.sub_apply, h k, g k, map_sub, smul_sub]

theorem carried_backward (h : carried r e x y) :
    carried r e (adjoint drift x) (adjoint drift y) := by
  have iden (u : Lattice) : adjoint drift u = (2 : ℝ) • symDrift u - drift u := by
    simp only [symDrift, smul_apply, add_apply]
    module
  rw [iden, iden]
  exact carried_sub r e (carried_smul r e _ (basis_drift r e _ _ h)) (carried_forward r e h)

theorem carried_amp (h : carried r e x y) :
    carried r e (atAmplitude 20 x) (atAmplitude 20 y) :=
  carried_add r e h (carried_smul r e _ (carried_forward r e h))

theorem carried_adj_amp (h : carried r e x y) :
    carried r e (adjoint (atAmplitude 20) x) (adjoint (atAmplitude 20) y) := by
  simp only [atAmplitude, map_add, map_smul, adjoint_id, id_apply, smul_apply, add_apply]
  exact carried_add r e h (carried_smul r e _ (carried_backward r e h))

theorem carried_inside (R : ℕ) (h : carried r e x y) :
    carried r e (inside R x) (inside R y) := by
  refine carried_sub r e h (v := exterior R x) (w := exterior R y) ?_
  intro k
  rw [exterior_apply, exterior_apply]
  have hv := outside_mode r e R k
  unfold outsideCube at hv
  simp only [hv, h k]
  split <;> simp

end Symmetry

/-- The laws used by the column expansion and the cyclic reduction. -/
structure SignedForm where
  form : Lattice → Lattice → ℝ
  scale : ∀ (a c : ℝ) (u v : Lattice), form (a • u) (c • v) = a * c * form u v
  sum_left : ∀ {ι : Type} (S : Finset ι) (f : ι → Lattice) (v : Lattice),
    form (∑ i ∈ S, f i) v = ∑ i ∈ S, form (f i) v
  sum_right : ∀ {ι : Type} (S : Finset ι) (f : ι → Lattice) (v : Lattice),
    form v (∑ i ∈ S, f i) = ∑ i ∈ S, form v (f i)
  invariant : ∀ (r : Fin 3) (e : Sector) {x y v w : Lattice},
    carried r e x y → carried r e v w → form y w = form x v

namespace SignedForm

variable (B : SignedForm)

private theorem moved_pair (r : Fin 3) (e : Sector) (u v : Key) :
    twist e u * twist e v * B.form (impulse (moved r e u)) (impulse (moved r e v)) =
      B.form (impulse u) (impulse v) := by
  rw [← B.scale]
  exact B.invariant r e (carried_impulse r e u) (carried_impulse r e v)

def kernel (u v : Key) : ℝ := B.form (impulse u) (impulse v)

/-- Signed relative-reflection formula with the unnormalized orbit masses. -/
def entry (σ : Sector) (u v : Key) : ℝ :=
  (mult u.1 : ℝ) * mult v.1 / 8 * ∑ f : Sector, amp σ f v * B.kernel u (reflect f v)

private theorem translated (σ τ e f : Sector) (u v : Key) :
    amp σ e u * amp τ (translate e f) v * B.kernel (reflect e u) (reflect (translate e f) v) =
      char σ e * char τ e * (amp τ f v * B.kernel u (reflect f v)) := by
  have h := B.moved_pair 0 e u (reflect f v)
  change twist e u * twist e (reflect f v) * B.kernel (reflect e u)
    (reflect e (reflect f v)) = B.kernel u (reflect f v) at h
  rw [twist_reflect] at h
  rw [amp_translate, reflect_translate, ← h]
  unfold amp
  ring

theorem column_form (σ τ : Sector) (u v : Key) :
    B.form (column σ u) (column τ v) = if σ = τ then B.entry σ u v else 0 := by
  have h : B.form (column σ u) (column τ v) =
      ((mult u.1 : ℝ) / 8 * ((mult v.1 : ℝ) / 8)) *
      ((if σ = τ then (8 : ℝ) else 0) *
        (∑ f : Sector, amp τ f v * B.kernel u (reflect f v))) := by
    rw [column, column, B.scale, B.sum_left, ← char_orth, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [B.sum_right, ← Equiv.sum_comp (translate e), Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [B.scale]
    exact B.translated σ τ e f u v
  rw [h]
  split
  · subst τ
    unfold entry
    ring
  · ring

private theorem rotate_entry (r : Fin 3) {σ τ : Sector}
    (h : ∀ i, τ (i + r) = σ i) (u v : Key) :
    B.entry τ (rotate r u) (rotate r v) = B.entry σ u v := by
  have ht : turn r σ = τ := by
    funext i
    simpa [turn] using (h (i - r)).symm
  let e : Sector := fun _ => true
  have eq := B.invariant r e (carried_column r e σ u) (carried_column r e σ v)
  rwa [B.scale, char_sq, one_mul, ht, B.column_form, B.column_form, if_pos rfl, if_pos rfl] at eq

/-- A finite quadratic-form test for just one representative and one form. -/
def Positive (σ : Sector) : Prop :=
  ∀ (S : Finset Key), (∀ u ∈ S, valid σ u) → ∀ x : Key → ℝ,
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, B.entry σ u v * x u * x v

private theorem all_sectors (h : ∀ σ, representative σ → B.Positive σ) (σ : Sector) :
    B.Positive σ := by
  classical
  obtain ⟨r, τ, hr, he⟩ := has_representative σ
  intro S hs x
  let back := Function.invFun (rotate r)
  have hback : ∀ u, back (rotate r u) = u := Function.leftInverse_invFun (rotate_injective r)
  have hs' : ∀ u ∈ S.image (rotate r), valid τ u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact rotate_valid r he (hs v hv)
  simpa only [Finset.sum_image (rotate_injective r).injOn, B.rotate_entry r he, hback] using
    h τ hr _ hs' (fun u => x (back u))

theorem covered_nonneg (h : ∀ σ, representative σ → B.Positive σ)
    {u : Lattice} (hu : u ∈ Five.covered) : 0 ≤ B.form u u := by
  obtain ⟨x, rfl⟩ := hu
  rw [B.sum_left]
  refine Finset.sum_nonneg fun σ _ => ?_
  rw [B.sum_right, Finset.sum_eq_single σ]
  · refine (B.all_sectors h σ (keys σ) (fun i => (mem_keys σ i).mp) (x σ)).trans_eq ?_
    unfold combine
    rw [B.sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [B.sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [B.scale, B.column_form, if_pos rfl]
    ring
  · intro τ _ hτ
    simp only [combine, B.sum_left, B.sum_right, B.scale, B.column_form, if_neg (Ne.symm hτ),
      mul_zero, Finset.sum_const_zero]
  · simp

/-- A full finite matrix test also controls any subset by extending by zero. -/
theorem positive_of_keys (σ : Sector)
    (h : ∀ x : ↥(keys σ) → ℝ, 0 ≤ ∑ i, ∑ j, B.entry σ i.val j.val * x i * x j) :
    B.Positive σ := by
  classical
  intro S hS x
  let y := fun u => if u ∈ S then x u else 0
  have sub : S ⊆ keys σ := fun u hu => (mem_keys σ u).mpr (hS u hu)
  have bound : 0 ≤ ∑ u ∈ keys σ, ∑ v ∈ keys σ, B.entry σ u v * y u * y v := by
    refine (h fun i => y i.val).trans_eq ?_
    rw [← Finset.sum_coe_sort (keys σ) (fun u => ∑ v ∈ keys σ, B.entry σ u v * y u * y v)]
    exact Finset.sum_congr rfl fun u _ =>
      Finset.sum_coe_sort (keys σ) (fun v => B.entry σ u v * y u * y v)
  refine bound.trans_eq ?_
  rw [← Finset.sum_subset sub (f := fun u => ∑ v ∈ keys σ, B.entry σ u v * y u * y v)
    (fun u _ hu => by simp [y, hu])]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← Finset.sum_subset sub (f := fun v => B.entry σ u v * y u * y v)
    (fun v _ hv => by simp [y, hv])]
  exact Finset.sum_congr rfl fun v hv => by simp [y, hu, hv]

end SignedForm
end
end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.SignedForm.covered_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.SignedForm.covered_nonneg
