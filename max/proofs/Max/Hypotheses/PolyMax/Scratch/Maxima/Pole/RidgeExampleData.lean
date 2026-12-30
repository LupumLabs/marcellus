import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPlane

/-! # Six sites and two exact candidates

Both candidates have ordinate zero. For each site the ratio of its two distances
to the candidates is rational. Specify charges by the inverse-cube weights at
the left candidate. The right weights are then rational as well.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExampleData

open Electrostatics Challenge Ridge RidgeBoxPlane
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Half the separation of the candidates. -/
def δ : ℝ := 1 / 32768

def left : Space := pt (-δ) 0
def right : Space := pt δ 0

/-- First coordinates of the sites. -/
def a : Fin 6 → ℝ :=
  ![2080840801 / 3342368768, 435613200101 / 218434797568, -31163078117 / 28270034944,
    14322166081 / 4384391168, 41216528400149 / 3134526226432, 3732635592013 / 274334121984]

/-- Second coordinates of the sites. -/
def c : Fin 6 → ℝ :=
  ![-65026275 / 52224512, 680645625 / 3413043712, 4957762425 / 7067508736,
    -223783845 / 137012224, -450805779375 / 48976972288, -6480270125 / 714411776]

def p := sites a c

/-- Distance from the left candidate divided by distance from the right. -/
def ratio : Fin 6 → ℝ :=
  ![51001 / 51000, 33001 / 33000, 25374 / 25375, 66901 / 66900, 321001 / 321000, 322001 / 322000]

/-- Three blocks of at most sixty decimal digits. -/
def pack (x y z : ℝ) := (x * 10 ^ 60 + y) * 10 ^ 60 + z

def denom : ℝ :=
  pack 3928153028957646914172178447481131902297232406
      65786615072800940623765019984082732232750757709229089984391
      460481017670293027692128578327570459656253550796032234540400

def numerator : Fin 6 → ℝ :=
  ![-pack 4172276635098972656137002174267076011773331217
      787758151249801591097318120011936209175544883930291575505550
      286814654570266873154077396517148617287109681184663347108986,
    -pack 3039467350144438509747947189587838012788630807
      585834034120884219608869345189907010217015025100165607968549
      205316451356627158722158292708681549669404073237892590425603,
    pack 835893731523045662776948503093449810831717895
      456607055411331627065743985223208074519843107136339027669907
      427608792523980969360154970556561240258132726733261358381664,
    pack 2290845544497574620534913706856777854005921811
      129060677730880691691396515561205168253158938724114879626727
      38153662723806464177510419555308361866870540930084541620980,
    pack 80894228299272610971655519004733312635958201
      707164198152782347204771662157876833378579602350002196983027
      629463925547445911457230954551751658033302932540337535324409,
    pack 75957451965871357429253187418821144791131711
      14973639002890204120510282275470411008227503110771989210045
      936423707461367659189210766234638447141954003422840267667136]

/-- The weights at the left and right candidates. -/
def wl (i : Fin 6) : ℝ := numerator i / denom
def wr (i : Fin 6) : ℝ := wl i * ratio i ^ 3

/-- One fixed set of physical charges. -/
def q (i : Fin 6) : ℝ := wl i * dist left (p i) ^ 3

theorem away_left (i : Fin 6) : left ≠ p i := by
  fin_cases i <;> norm_num [left, p, sites, a, c, δ, pt_eq]

theorem away_right (i : Fin 6) : right ≠ p i := by
  fin_cases i <;> norm_num [right, p, sites, a, c, δ, pt_eq]

theorem ratio_pos (i : Fin 6) : 0 < ratio i := by
  fin_cases i <;> norm_num [ratio]

theorem ratio_eq (i : Fin 6) : dist left (p i) = ratio i * dist right (p i) := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (ratio_pos i).le dist_nonneg)).mp
  rw [mul_pow, left, right, p, sites, dist_sq, dist_sq]
  fin_cases i <;> norm_num [a, c, δ, ratio, sep]

theorem left_weight (i : Fin 6) : weight p q left i = wl i := by
  rw [weight, q, mul_div_cancel_right₀ _ (pow_ne_zero 3 (dist_ne_zero.mpr (away_left i)))]

theorem right_weight (i : Fin 6) : weight p q right i = wr i := by
  rw [weight, q, ratio_eq i, mul_pow, ← mul_assoc, mul_div_cancel_right₀ _
    (pow_ne_zero 3 (dist_ne_zero.mpr (away_right i)))]
  rfl

set_option maxHeartbeats 2000000 in
theorem jets_wl :
    component a wl (-δ) = 0 ∧ component c wl 0 = 0 ∧ diagonal a c wl (-δ) 0 < 0 ∧
      mixed a c wl (-δ) 0 ^ 2 < diagonal a c wl (-δ) 0 * diagonal c a wl 0 (-δ) := by
  norm_num [component, diagonal, mixed, sep, Fin.sum_univ_succ, a, c, δ,
    wl, numerator, denom, pack]

set_option maxHeartbeats 2000000 in
theorem jets_wr :
    component a wr δ = 0 ∧ component c wr 0 = 0 ∧ diagonal a c wr δ 0 < 0 ∧
      mixed a c wr δ 0 ^ 2 < diagonal a c wr δ 0 * diagonal c a wr 0 δ := by
  norm_num [component, diagonal, mixed, sep, Fin.sum_univ_succ, a, c, δ,
    wr, ratio, wl, numerator, denom, pack]

/-- Both points are nondegenerate maxima of the same potential on the plane. -/
theorem both : Maximum p q normal 0 left ∧ Maximum p q normal 0 right := by
  exact ⟨maximum_of_jets away_left left_weight jets_wl.1 jets_wl.2.1
    jets_wl.2.2.1 jets_wl.2.2.2, maximum_of_jets away_right right_weight jets_wr.1
      jets_wr.2.1 jets_wr.2.2.1 jets_wr.2.2.2⟩

theorem distinct : left ≠ right := by norm_num [left, right, pt_eq, δ]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExampleData
