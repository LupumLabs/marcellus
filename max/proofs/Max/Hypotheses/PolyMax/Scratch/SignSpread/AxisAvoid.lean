import Max.Hypotheses.PolyMax.Scratch.SignSpread.Generic

/-! # Generic exclusion on every line joining the moving site to a fixed site

Along a strength line require the spatial point to lie on a specified
line through that site and another. There are two scalar variables and
three equations. Moving a third active site gives full derivative rank,
including at zero strength of the moving label and at neutrality.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.AxisAvoid

open Electrostatics Challenge Conditioned.WeakSite Generic MeasureTheory

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {i j k : Fin n} {a : Path.P n} {z : ℝ × ℝ}

def point (p : Fin n → Space) (i j : Fin n) (s : ℝ) :=
  p i + s • (p j - p i)

def test (i j : Fin n) (w : Path.P n × (ℝ × ℝ)) :=
  field w.1.1 (w.1 + axis i w.2.2).2 (point w.1.1 i j w.2.1)

theorem smooth (off : ∀ l, point a.1 i j z.1 ≠ a.1 l) :
    ContDiffAt ℝ 1 (test i j) (a,z) := by
  have pos (k : Fin n) : ContDiff ℝ 1 (fun w : Path.P n × (ℝ × ℝ) => w.1.1 k) :=
    (contDiff_apply ℝ Space k).comp contDiff_fst.fst
  have tm : ContDiff ℝ 1 (fun w : Path.P n × (ℝ × ℝ) => w.2.1) := contDiff_snd.fst
  have ct : ContDiff ℝ 1 (fun w : Path.P n × (ℝ × ℝ) => point w.1.1 i j w.2.1) :=
    (pos i).add (tm.smul ((pos j).sub (pos i)))
  have c : ContDiff ℝ 1 (fun w : Path.P n × (ℝ × ℝ) => w.1 + axis i w.2.2) :=
    contDiff_fst.add ((Generic.smooth i).comp contDiff_snd.snd)
  let f (w : Path.P n × (ℝ × ℝ)) := (w.1.1,(w.1 + axis i w.2.2).2)
  let g (w : Path.P n × (ℝ × ℝ)) := point w.1.1 i j w.2.1
  have cf : ContDiff ℝ 1 f := contDiff_fst.fst.prodMk c.snd
  exact Folds.smooth_field (f := f) (g := g) (e := (a,z)) cf.contDiffAt ct.contDiffAt off

theorem rank (off : ∀ l, point a.1 i j z.1 ≠ a.1 l) (ki : k ≠ i) (kj : k ≠ j)
    (active : a.2 k ≠ 0) : Function.Surjective (fderiv ℝ (test i j) (a,z)) := by
  let x := point a.1 i j z.1
  let v := x - a.1 k
  let q := (a + axis i z.2).2
  let g (u : Space) : Path.P n × (ℝ × ℝ) := ((Function.update a.1 k (x-u),a.2),z)
  have base : g v = (a,z) := by simp [g,v]
  have dg : DifferentiableAt ℝ g v := by
    refine DifferentiableAt.prodMk (DifferentiableAt.prodMk (differentiableAt_pi.mpr fun l =>
      ?_) (differentiableAt_const _)) (differentiableAt_const _)
    by_cases eq : l = k
    · simp only [eq,Function.update_self]
      exact (differentiableAt_const _).sub differentiableAt_id
    simp only [Function.update_of_ne eq]
    exact differentiableAt_const _
  let R := ∑ l ∈ Finset.univ.erase k, source (q l) (x - a.1 l)
  have eq : test i j ∘ g = fun u => source (q k) u + R := by
    funext u
    have loc : point (g u).1.1 i j z.1 = x := by
      simp [g,point,x,Function.update_of_ne ki.symm,Function.update_of_ne kj.symm]
    change field (g u).1.1 q (point (g u).1.1 i j z.1) = _
    rw [loc,field,← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp [g,weight,source]
    apply Finset.sum_congr rfl
    intro l hl
    simp [weight,source,g,Function.update_of_ne (Finset.mem_erase.mp hl).1,dist_eq_norm]
  have d : DifferentiableAt ℝ (test i j) (g v) := by
    rw [base]
    exact (smooth off).differentiableAt one_ne_zero
  have nz : v ≠ 0 := sub_ne_zero.mpr (off k)
  have chain := fderiv_comp v d dg
  rw [base,eq,((hasFDerivAt_source _ nz).add_const R).fderiv] at chain
  have live : q k ≠ 0 := (Generic.charge a i k _ ki).trans_ne active
  intro y
  obtain ⟨w,hw⟩ := GenericField.onto live nz y
  exact ⟨fderiv ℝ g v w,(congrArg (fun A : Space →L[ℝ] Space => A w) chain.symm).trans hw⟩

def Clear (a : Path.P n) : Prop :=
  ∀ i j : Fin n, ∀ s u : ℝ, ¬ Equilibrium a.1 (a + axis i u).2 (point a.1 i j s)

theorem generic (hn : 3 ≤ n) :
    ∀ᵐ a : Path.P n ∂volume, (∀ k, a.2 k ≠ 0) → Clear a := by
  letI := Folds.volume_haar n
  have dim : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ Space := by
    norm_num [Space,Module.finrank_prod]
  let U (i j : Fin n) := {w : Path.P n × (ℝ × ℝ) |
    (∀ k, w.1.2 k ≠ 0) ∧ ∀ l, point w.1.1 i j w.2.1 ≠ w.1.1 l}
  have each (i j : Fin n) :
      ∀ᵐ a : Path.P n ∂volume, ∀ z, (a,z) ∈ U i j → test i j (a,z) ≠ 0 := by
    have small : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card :=
      lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp; omega)
    obtain ⟨k,_,no⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at no
    exact Parametric.ae_avoid volume dim (fun _ h => smooth h.2)
      (fun _ h _ => rank h.2 no.1 no.2 (h.1 k))
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (each i)] with a h act i j s u root
  exact h i j (s,u) ⟨act,root.1⟩ root.2

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.AxisAvoid
