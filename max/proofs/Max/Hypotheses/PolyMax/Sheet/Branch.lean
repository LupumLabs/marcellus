import Max.Hypotheses.PolyMax.Sheet.Coordinates
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Max.Hypotheses.PolyMax.Persistence

/-! # Simultaneous perturbation on the real sheets

The perturbation parameter is shared. A physical branch on each sheet
persists on the punctured neighborhood where the polynomial count applies.
-/

namespace Max.Hypotheses.PolyMax.Sheet

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

open Filter Topology

private def power (n : ℕ) (x : Space) : Space :=
  WithLp.toLp 2 fun j => high x j ^ degree n

private def perturbed (p : Fin n → Space) (q : Fin n → ℝ) (s : Signs n)
    (r : ℝ) (x : Space) : Space :=
  field p (charges q s) x - (r / factor p s x) • power n x

private theorem smooth (off : ∀ i, x ≠ p i) (s : Signs n) :
    ContDiffAt ℝ 1 (Function.uncurry (perturbed p q s)) (0,x) := by
  have hv : ContDiffAt ℝ 1 (factor p s) x := by
    unfold factor distance
    exact contDiffAt_prod fun i _ =>
      (contDiffAt_const.mul (contDiffAt_id.dist ℝ contDiffAt_const (off i))).pow 3
  have hp : ContDiffAt ℝ 1 (power n) x := by
    apply contDiffAt_euclidean.mpr
    intro j
    change ContDiffAt ℝ 1 (fun y : Space => high y j ^ degree n) x
    apply ContDiffAt.pow
    unfold high
    split_ifs
    · exact ContDiffAt.sum fun _ _ => (contDiffAt_piLp_apply 2).pow _
    exact contDiffAt_piLp_apply 2
  have hf : ContDiffAt ℝ 1 (field p (charges q s)) x :=
    (analyticAt_field off _).contDiffAt
  have hv' : ContDiffAt ℝ 1 (fun z : ℝ × Space => factor p s z.2) (0,x) :=
    hv.comp (0,x) (f := Prod.snd) contDiffAt_snd
  exact (hf.comp (0,x) (f := Prod.snd) contDiffAt_snd).sub
    ((contDiffAt_fst.div hv' (factor_ne s off)).smul (hp.comp (0,x) (f := Prod.snd) contDiffAt_snd))

private theorem branch {s : Signs n} (h : Nondegenerate p (charges q s) x) :
    ∃ g : ℝ → Space, g 0 = x ∧ ContinuousAt g 0 ∧
      ∀ᶠ r in 𝓝 0, (∀ i, g r ≠ p i) ∧
        ∀ j, MvPolynomial.eval (encode p s (g r)) (force p q j) =
          r * encode p s (g r) (.inl j) ^ degree n := by
  have h0 : perturbed p q s 0 = field p (charges q s) := by
    funext y
    simp [perturbed]
  obtain ⟨g, hg, hc, he⟩ := signed_branch (F := perturbed p q s) (smooth h.1.1 s)
    (by rw [h0]; exact h.1.2) (by rw [h0]; exact h.2)
  have away : ∀ᶠ r in 𝓝 0, ∀ i, g r ≠ p i :=
    eventually_all.mpr fun i => hc.eventually_ne (by rw [hg]; exact h.1.1 i)
  refine ⟨g,hg,hc,?_⟩
  filter_upwards [he,away] with r hr off
  refine ⟨off,fun j => ?_⟩
  rw [force_eq off, sub_eq_zero.mp hr.1,PiLp.smul_apply,smul_eq_mul]
  change factor p s (g r) * (r / factor p s (g r) * high (g r) j ^ degree n) =
    r * high (g r) j ^ degree n
  field_simp [factor_ne s off]

/-- Coincident physical points count separately on different sheets. -/
theorem count_regular {ι : Type*} [Fintype ι] (hn : 0 < n)
    {s : ι → Signs n} {x : ι → Space}
    (inj : Function.Injective fun k => (s k, x k))
    (reg : ∀ k, Nondegenerate p (charges q (s k)) (x k)) :
    Fintype.card ι ≤ 2^n * budget n := by
  choose g base cont eq using fun k => branch (reg k)
  have uniq := eventually_injective_family (a := (0 : ℝ))
    (g := fun k r => (s k,g k r)) (fun k => continuousAt_const.prodMk (cont k))
    (by simpa only [base] using inj)
  obtain ⟨r,⟨hr,distinct⟩,ne⟩ := (((eventually_all.mpr eq).and uniq).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
  refine count (p := p) (q := q) (z := fun k => encode p (s k) (g k r))
    hn ne ?_ (fun k => (hr k).2) (fun _ => first_eq _ _ _) (fun _ => radial_eq _ _ _)
  intro k l he
  obtain ⟨hs,hx⟩ := recover (hr k).1 he
  exact distinct (Prod.ext hs hx)

end
end Max.Hypotheses.PolyMax.Sheet
