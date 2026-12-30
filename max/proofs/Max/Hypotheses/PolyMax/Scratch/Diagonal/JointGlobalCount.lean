import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalIdentity

/-! # A polynomial regular fiber bound independent of site margins -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalCount

open Electrostatics JointGlobalRadius JointGlobalGraph JointGlobalDegree
  JointGlobalForce JointGlobalFactors JointGlobalClear JointGlobalIdentity
  Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x b : Space} {D : ℕ}

theorem coef_diff (off : ∀ i, x ≠ p i) :
    DifferentiableAt ℝ (coef p) (lift p x) := by
  have a := ((JointGlobalSmooth.denominator p x).differentiableAt (by norm_num)).comp
    (lift p x) JointGlobalGraph.read.differentiableAt
  have c := ((JointGlobalSmooth.radius off).differentiableAt (by norm_num)).comp
    (lift p x) JointGlobalGraph.read.differentiableAt
  have e : DifferentiableAt ℝ (fun z : Z => z.2 ()) (lift p x) := by fun_prop
  exact a.mul (e.add c)

theorem regular (off : ∀ i, x ≠ p i) (root : approx p q D x = b)
    (reg : Function.Bijective (fderiv ℝ (approx p q D) x)) :
    Function.Bijective (fderiv ℝ (system p q D b) (lift p x)) := by
  have dr := (JointGlobalSmooth.radius off).differentiableAt (by norm_num)
  have df := (JointGlobalSmooth.force off q D).differentiableAt (by norm_num)
  have ds := (JointGlobalClear.smooth p q D b).differentiable one_ne_zero (lift p x)
  have dv := (Bidegree.smooth (denominator_low p D)).differentiable one_ne_zero (lift p x)
  refine JointGlobalGraph.simple (g := fun y => approx p q D y - b)
    dr ds (coef_diff off) (coef_pos off).ne' ?_
    (dv.comp x (JointGlobalGraph.diff dr)) (denominator_pos off D).ne'
    ((JointGlobalIdentity.near off).mono fun _ hy => along hy q D b)
    (df.sub_const b) (sub_eq_zero.mpr root) ?_
  · have h : ∀ᶠ z in 𝓝 (lift p x), ∀ i, JointGlobalGraph.read z ≠ p i :=
      JointGlobalGraph.read.continuous.continuousAt.eventually (JointGlobalIdentity.near off)
    exact h.mono fun z hz => JointGlobalIdentity.normal q D b z hz
  rwa [fderiv_sub_const]

def budget (n D : ℕ) := 5 * (span n D * size n)^3

theorem count (t : Finset Space)
    (good : ∀ x ∈ t, (∀ i, x ≠ p i) ∧ approx p q D x = b ∧
      Function.Bijective (fderiv ℝ (approx p q D) x)) : t.card ≤ budget n D := by
  rw [← Fintype.card_coe]
  refine JointGlobalDegree.count (F := system p q D b) (z := fun x : t => lift p x.val)
    ((JointGlobalGraph.inj _).comp Subtype.val_injective)
    (radial_row p) (force_low p q D b) ?_ ?_
  · intro x
    obtain ⟨off,h,_⟩ := good x.val x.property
    rw [along off,h,sub_self,smul_zero,map_zero]
  intro x
  obtain ⟨off,h,r⟩ := good x.val x.property
  exact regular off h r

omit [NeZero n] in
theorem price (n D : ℕ) :
    budget n D = 5 * ((n*(2*D+3)+1) * (n*((Nat.log 2 n+2)*2)+2))^3 := rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalCount
