import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary.Jet

/-! # A generic path never has a zero Jacobian at a root -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open ContinuousLinearMap MeasureTheory Five

abbrev Label := Fin 3 × Fin 3

def read (k : Label) : Jet →L[ℝ] ℝ :=
  (coord k.2).comp ((proj k.1).comp (snd ℝ Space (Fin 3 → Space)))

def detect (a b : Label) : Jet →L[ℝ] ℝ × ℝ × Space :=
  (read b).prod ((read a).prod (fst ℝ Space (Fin 3 → Space)))

variable {n : ℕ} {p : Sites n} {q : Fin n → ℝ} {x : Space} {L : Input n →L[ℝ] Jet}

private theorem spare_row (test : Probe p q x L) (away : ∀ i, x ≠ p i) (active : ∀ i, q i ≠ 0)
    {i j : Fin n} (ne : p i ≠ p j) (B : Jet →L[ℝ] ℝ) :
    ∃ k u, read k (L u) ≠ 0 ∧ B (L u) = 0 ∧ (L u).1 = 0 := by
  let T : Space × Space →ₗ[ℝ] Input n :=
    (site i).comp (LinearMap.fst ..) - (site j).comp (LinearMap.snd ..)
  let R : Space × Space →ₗ[ℝ] ℝ × Space :=
    ((B.prod (fst ℝ Space (Fin 3 → Space))).comp L).toLinearMap.comp T
  obtain ⟨w,zero,nz⟩ : ∃ w, R w = 0 ∧ w ≠ 0 := by
    by_contra! h
    have inj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    have dim := LinearMap.finrank_le_finrank_of_injective (f := R) inj
    norm_num [Space,Module.finrank_prod] at dim
  have out : B (L (T w)) = 0 := congrArg Prod.fst zero
  have f : (L (T w)).1 = 0 := congrArg Prod.snd zero
  have ex : ∃ k, read k (L (T w)) ≠ 0 := by
    by_contra! fail
    have e : L (T w) = 0 := by
      refine Prod.ext f ?_
      funext r
      ext s
      exact (coord_eq s _).symm.trans (fail (r,s))
    change L (site i w.1 - site j w.2) = 0 at e
    rw [map_sub,sub_eq_zero] at e
    obtain ⟨h,k⟩ := test.separate away active ne e
    exact nz (Prod.ext h k)
  obtain ⟨k,hk⟩ := ex
  exact ⟨k,T w,hk,out,f⟩

theorem Probe.rank (test : Probe p q x L) (away : ∀ i, x ≠ p i) (active : ∀ i, q i ≠ 0)
    {i j : Fin n} (ne : p i ≠ p j) :
    ∃ a b, Function.Surjective ((detect a b).comp L) := by
  obtain ⟨a,u,ha,_,hu⟩ := spare_row test away active ne 0
  obtain ⟨b,w,hb,hw,h⟩ := spare_row test away active ne (read a)
  have onto : Function.Surjective (fun t => (L t).1) := by
    intro y
    obtain ⟨d,eq⟩ := Five.invert (sub_ne_zero.mpr (away i)) ((q i)⁻¹ • y)
    exact ⟨site i d,((test i d).1.trans (by rw [eq,smul_inv_smul₀ (active i)]))⟩
  let M := ((read a).prod (fst ℝ Space (Fin 3 → Space))).comp L
  have all : Function.Surjective M := Five.stack onto ⟨u,ha,hu⟩
  exact ⟨a,b,Five.stack all ⟨w,hb,Prod.ext hw h⟩⟩

theorem ae_nonzero (q : Fin n → ℝ) (active : ∀ i, q i ≠ 0)
    {path : ℝ → Sites n} (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Sites n ∂volume, ∀ t, (∃ i j, (a+path t) i ≠ (a+path t) j) →
      ∀ x, Equilibrium (a+path t) q x → jacobian (a+path t) q x ≠ 0 := by
  let F (r s) := detect r s ∘ jet path q
  let U (r s) := {u : Input n | (∀ i, u.2.2 ≠ (u.1+path u.2.1) i) ∧
    Function.Surjective (fderiv ℝ (F r s) u)}
  have dim : Module.finrank ℝ (ℝ × Space) < Module.finrank ℝ (ℝ × ℝ × Space) := by
    norm_num [Space,Module.finrank_prod]
  have avoid (r s) : ∀ᵐ a : Sites n ∂volume,
      ∀ y, (a,y) ∈ U r s → F r s (a,y) ≠ 0 :=
    Parametric.ae_avoid volume dim (fun u hu =>
      (detect r s).contDiff.contDiffAt.comp u (jet_smooth sm q u hu.1)) (fun _ hu _ => hu.2)
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr (avoid r)] with a ha
  rintro t ⟨i,j,ne⟩ x root bad
  obtain ⟨r,s,onto⟩ := (jet_probe (a := a) (t := t) sm q root.1).rank root.1 active ne
  have reg : Function.Surjective (fderiv ℝ (F r s) (a,t,x)) := by
    unfold F
    rw [fderiv_comp _ (detect r s).differentiableAt
      ((jet_smooth sm q (a,t,x) root.1).differentiableAt one_ne_zero),(detect r s).fderiv]
    exact onto
  apply ha r s (t,x) ⟨root.1,reg⟩
  have zero : jet path q (a,t,x) = 0 := by
    change (field (a+path t) q x,fun k => jacobian (a+path t) q x (unit k)) = 0
    rw [root.2,bad]
    rfl
  exact (congrArg (detect r s) zero).trans (map_zero _)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary
