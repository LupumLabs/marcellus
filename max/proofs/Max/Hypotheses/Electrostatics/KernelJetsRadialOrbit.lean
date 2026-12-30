import Max.Hypotheses.Electrostatics.KernelJetsRadialRule
import Max.Hypotheses.Electrostatics.KernelJetsOrbitSigns
import Max.Hypotheses.Electrostatics.KernelJetsOrbitLayer
import Max.Hypotheses.Electrostatics.KernelPlaneShift

/-! # From orbit moments to supported two-shell rules -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

open JetControl Cubic Cubic.Orbit Finset
set_option autoImplicit false
noncomputable section

/-- Squared height, cosine of four times the longitude, and total orbit mass. -/
structure RadialOrbit where
  t : ℝ
  u : ℝ
  w : ℝ

namespace RadialOrbit

def valid (a : RadialOrbit) : Prop :=
  0 ≤ a.t ∧ a.t ≤ 1 ∧ -1 ≤ a.u ∧ a.u ≤ 1 ∧ 0 ≤ a.w

def horizontal (a : RadialOrbit) : ℝ := (1-a.t)^2 * a.u

private theorem realize {a : RadialOrbit} (ha : a.valid) :
    ∃ z : UnitNode Ambient, z.val 2 ^ 2 = a.t ∧ R z.val = a.horizontal ∧
      (a.u = 1 → xy z.val = 0) := by
  obtain ⟨ht,ht',hu,hu',-⟩ := ha
  let b := Real.sqrt ((1+a.u)/2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsq : b^2 = (1+a.u)/2 := Real.sq_sqrt (by linarith)
  obtain ⟨z,hz,hr,hm⟩ := exists_longitude ht ht' (q := (1+b)/2)
    (by linarith) (by nlinarith)
  refine ⟨z,hz,hr.trans ?_,fun h => hm ?_⟩
  · unfold longitude horizontal
    congr 1
    linarith
  · nlinarith

private abbrev Swap := Bool × Signs

private def flip : Swap ≃ Swap where
  toFun k := (k.1, !k.2.1, !k.2.2.1, !k.2.2.2)
  invFun k := (k.1, !k.2.1, !k.2.2.1, !k.2.2.2)
  left_inv k := by simp
  right_inv k := by simp

private theorem node_flip (z : UnitNode Ambient) (k : Swap) :
    (node z (flip k)).val = -(node z k).val := by
  have neg (b : Bool) : Orbit.sign (!b) = -Orbit.sign b := by cases b <;> simp [Orbit.sign]
  ext j
  fin_cases j <;> change Orbit.sign (!_) * _ = -(Orbit.sign _ * _) <;> rw [neg, neg_mul] <;> rfl

private theorem odd_sum {n : ℕ} {f : Ambient → ℝ} (hf : Band.Layer n f)
    (odd : n % 2 = 0) (z : UnitNode Ambient) : ∑ k, f (node z k).val = 0 := by
  have neg (k : Swap) : f (node z (flip k)).val = -f (node z k).val := by
    rw [node_flip, HarmonicLayer.antipode (n := n+1) hf _ (node z k).property,
      show n+1 = 2*(n/2)+1 by omega, pow_succ, pow_mul]
    norm_num
  have eq := flip.sum_comp (fun k => f (node z k).val)
  simp only [neg, sum_neg_distrib] at eq
  linarith

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def moment (x : ι → RadialOrbit) (p : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i, (x i).w * p (x i).t (x i).horizontal

def balance (x : ι → RadialOrbit) (y : κ → RadialOrbit) (r : ℝ) (d : ℕ)
    (p : ℝ → ℝ → ℝ) : Prop :=
  moment x p + r^d * moment y p = 0

private def idx (ι : Type) [Fintype ι] := (Fintype.equivFin (ι × Swap)).symm

private def site (z : ι → UnitNode Ambient) (i : Fin (Fintype.card (ι × Swap))) :=
  node (z (idx ι i).1) (idx ι i).2

private def weight (x : ι → RadialOrbit) (i : Fin (Fintype.card (ι × Swap))) :=
  (x (idx ι i).1).w / 16

private theorem total (x : ι → RadialOrbit) : ∑ i, weight x i = ∑ i, (x i).w := by
  unfold weight
  rw [(idx ι).sum_comp (fun i => (x i.1).w / 16), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [Swap, Signs]
  ring

private theorem eval (x : ι → RadialOrbit) (z : ι → UnitNode Ambient)
    (hz : ∀ i, (z i).val 2 ^ 2 = (x i).t) (hr : ∀ i, R (z i).val = (x i).horizontal)
    {f : Ambient → ℝ} {p : ℝ → ℝ → ℝ}
    (hp : ∀ a : UnitNode Ambient, ∑ k, f (node a k).val = p (a.val 2 ^ 2) (R a.val)) :
    evaluate (site z) (weight x) f = moment x p / 16 := by
  unfold evaluate weight site moment
  rw [(idx ι).sum_comp (fun i => (x i.1).w / 16 * f (node (z i.1) i.2).val),
    Fintype.sum_prod_type, sum_div]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← mul_sum, hp, hz, hr]
  ring

/-- Each orbit is expanded into sixteen equally weighted terms. Repeated points
at a pole or on a meridian need no special normalization. -/
theorem supported_rule {r s : ℝ} (x : ι → RadialOrbit) (y : κ → RadialOrbit)
    (hr : 0 < r ∧ r ≤ 1)
    (hx : ∀ i, (x i).valid) (hy : ∀ i, (y i).valid)
    (outer : ∀ i, (x i).u = 1 ∨ (x i).t ≤ s)
    (inner : ∀ i, (y i).t = 1 ∨ (y i).t ≤ s)
    (mass : (∑ i, (x i).w) + (∑ i, (y i).w) = 1)
    (two : ∀ a : ℝ, balance x y r 2 (fun t _ => a * P₂ t))
    (four : ∀ a b : ℝ, balance x y r 4 (symFour a b))
    (six : ∀ a b : ℝ, balance x y r 6 (symSix a b))
    (eight : ∀ a b c : ℝ, balance x y r 8 (symEight a b c)) :
    SupportedRule r s := by
  choose z hz hR hm using fun i => realize (hx i)
  choose u hu hS _ using fun i => realize (hy i)
  refine ⟨_, _, site z, site u, weight x, weight y,
    ⟨hr, fun i => div_nonneg (hx _).2.2.2.2 (by norm_num),
      fun i => div_nonneg (hy _).2.2.2.2 (by norm_num), ?_, ?_⟩, ?_, ?_⟩
  · rwa [total, total]
  · intro n hn f hf
    have apply_moment (p : ℝ → ℝ → ℝ)
        (hp : ∀ a : UnitNode Ambient, ∑ k, f (node a k).val = p (a.val 2 ^ 2) (R a.val))
        (h : balance x y r (n+1) p) :
        evaluate (site z) (weight x) f + r^(n+1) * evaluate (site u) (weight y) f = 0 := by
      rw [eval x z hz hR hp, eval y u hu hS hp, ← mul_div_assoc, ← add_div,
        show moment x p + r^(n+1) * moment y p = 0 from h, zero_div]
    rcases (show n % 2 = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 by omega) with
      h | rfl | rfl | rfl | rfl
    · exact apply_moment (fun _ _ => 0) (odd_sum hf h) (by simp [balance, moment])
    · obtain ⟨a,ha⟩ := orbit_two hf
      exact apply_moment _ ha (two a)
    · obtain ⟨a,b,hab⟩ := orbit_four hf
      exact apply_moment _ hab (four a b)
    · obtain ⟨a,b,hab⟩ := orbit_six hf
      exact apply_moment _ hab (six a b)
    · obtain ⟨a,b,c,habc⟩ := orbit_eight hf
      exact apply_moment _ habc (eight a b c)
  · intro i _
    unfold site
    rw [node_height, hz]
    rcases outer (idx ι i).1 with h | h
    · have hmer := support (z (idx ι i).1) (idx ι i).2 (s := s) (Or.inl (hm _ h))
      rw [node_height, hz] at hmer
      exact hmer.imp_right Eq.le
    · exact Or.inr h
  · intro i _
    unfold site
    rw [node_height, hu]
    exact inner _

end RadialOrbit
end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
