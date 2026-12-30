import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNull
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRatePlan
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWindowRows

/-! # Select a bias direction after the reversal data and transport list

Any region in the angular square with outer area above the stated
threshold contains a direction with the named assignment. We can
avoid countably many prior bearings and lines without a further fee.
Every retained start stays in the small-field region at every regular
time on this bearing. Every endpoint also passes the signed moment
test for every admissible nearest-site cone. For each retained row
the set of all strict escape bearings in the square has area at most
2^(-L), before any further restriction.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPicking

open Electrostatics RaySurface RayAtlas RayAngle JointScreen JointRows JointUniversal
open RaySignedPlan JointAvoid Set MeasureTheory

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {ι : Type} [Fintype ι] {n l b L : ℕ} [NeZero n] {C D : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {π : ι → Plan n l}
  {T U V : Finset Space} {W : Set Space} {Y B : Set Plane} {a : Plane} {g : Space → Space}

abbrev Large := JointNull.window

theorem whole (pos : 0 < L) : Large L RayBudget.square := by
  have one : volume RayBudget.square = 1 := by
    simpa only [RayBudget.window,lintegral_indicator_one
      (show MeasurableSet RayBudget.square from measurableSet_Ioo.prod measurableSet_Ioo)]
      using RayBudget.unit
  exact ⟨Subset.refl _,by rw [one,mul_one]; exact one_lt_pow₀ (by norm_num) pos.ne'⟩

structure Column (p : Fin n → Space) (q : Fin n → ℝ) (π : ι → Plan n l) (L b : ℕ)
    (D : ℝ) (a : Plane) (U : Finset Space) (g : Space → Space) : Prop where
  actual : Placement p q a U g
  severe : ∀ x ∈ U, Severe p q π L b D (g x)
  inside : a ∈ RayBudget.square
  confined : ∀ x ∈ U, JointRoute.stays p q (JointBitBudget.cut L) a x
  outside : ∀ x ∈ U, g x ∉ JointSeriesZone.zone p q (JointBitBudget.cut L)
  stable : ∀ x ∈ U, JointWindowRows.safe p q (JointBitBudget.cut L) L x

omit [Fintype ι] in
theorem keep (h : Column p q π L b D a U g) (sub : V ⊆ U) :
    Column p q π L b D a V g :=
  ⟨JointRows.restrict h.actual sub,fun x hx => h.severe x (sub hx),h.inside,
    fun x hx => h.confined x (sub hx),fun x hx => h.outside x (sub hx),
    fun x hx => h.stable x (sub hx)⟩

def loss (n L : ℕ) := n + 2*2^(6*L)

theorem fraction (M : ℝ≥0∞) (low : (↑(2^(6*L)+1 : ℕ) : ℝ≥0∞) * M ≤ 2^(5*L)) :
    2^L * M ≤ 1 := by
  have h : (2:ℝ≥0∞)^(6*L) ≤ (↑(2^(6*L)+1 : ℕ) : ℝ≥0∞) := by
    push_cast
    exact le_self_add
  have e := (mul_le_mul_left h M).trans low
  rw [show 6*L=5*L+L by omega,pow_add,mul_assoc] at e
  exact (ENNReal.mul_le_mul_iff_right (by positivity : (2:ℝ≥0∞)^(5*L) ≠ 0)
    (by finiteness)).mp (by rwa [mul_one])

theorem pick (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (π : ι → Plan n l)
    (pay : JointAlong.price n L b (Fintype.card ι) ≤ 2^(5*L))
    (large : Large L Y) (prev : B.Countable) (seen : W.Countable) :
    ∃ a ∈ Y, a ∉ B ∧ Fresh p q a W ∧ ∃ U ⊆ T, ∃ g, T.card ≤ loss n L + U.card ∧
      Column p q π L b D a U g := by
  let G := JointAlong.region p q π L b D
  have small : 2^L * volume {a ∈ RayBudget.square |
      ¬JointPermit.Permit p q G (JointBitBudget.cut L) (2^(6*L)) a} ≤ 1 := by
    apply fraction
    exact (JointAlong.bound hc hd hp hq net π L (2^(6*L))).trans (by exact_mod_cast pay)
  obtain ⟨a,ha,new,ok,fresh⟩ := room large.1 large.2 small (avoid hp hq seen) prev
  obtain ⟨U,sub,g,len,h,miss,quiet,stable⟩ :=
    JointWindowRows.place hq ok reg (JointWindowRows.room pay)
  exact ⟨a,ha,new,fresh,U,sub,g,len,h,
    fun x hx => severe (h.legal _ hx) (fun e => miss x hx (Or.inl e)),large.1 ha,quiet,
    fun x hx e => miss x hx (Or.inr e),stable⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPicking
