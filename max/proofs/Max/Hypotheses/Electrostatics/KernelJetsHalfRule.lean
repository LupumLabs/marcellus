import Max.Hypotheses.Electrostatics.KernelJetsRadialOrbit

/-! # A nine-orbit rule at radius one half -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Half

open JetControl Cubic RadialOrbit
set_option autoImplicit false
noncomputable section

/- The six outer orbits lie on meridians or the equator. -/
private def outer : Fin 6 → RadialOrbit :=
  ![⟨17/250, 1,
     284024587809120468654911491889785/17979478187576746820067910640726271⟩,
   ⟨86/125, 1,
     1519025588574883244022862037855/2332179674406636842422081923231462⟩,
   ⟨173/250, 1,
     36911826478572013002800025698825/5902181644119121821388517155304829⟩,
   ⟨0, -8/25,
     50870476840913671156101256991022110888891/6482113554463759091699227825312244589843750⟩,
   ⟨0, -13/50,
     2948697248151478083956118311928703922453/1080352259077293181949871304218707431640625⟩,
   ⟨0, -1/5,
     9305888443592693980871195969376366967883/3241056777231879545849613912656122294921875⟩]

private def inner : Fin 3 → RadialOrbit :=
  ![⟨25159/100000, -23/50,
     1495600008153949001276194816000000000/28993077729055968039610029956367060543⟩,
   ⟨25159/100000, -9/25,
     41667508320009966694616662016000000000/53844287211103940644990055633253112437⟩,
   ⟨1, 1,
     45309210858425234499779868731297632/327349322978745513735392035289883435⟩]

private theorem mass : (∑ i, (outer i).w) + (∑ i, (inner i).w) = 1 := by
  norm_num [outer, inner, Fin.sum_univ_succ]

private theorem two (a : ℝ) :
    balance outer inner (1/2) 2 (fun t _ => a * P₂ t) := by
  norm_num [balance, RadialOrbit.moment, outer, inner, Fin.sum_univ_succ, P₂]
  ring

private theorem four (a b : ℝ) :
    balance outer inner (1/2) 4 (symFour a b) := by
  norm_num [balance, RadialOrbit.moment, horizontal, outer, inner, Fin.sum_univ_succ, symFour]
  ring

private theorem six (a b : ℝ) :
    balance outer inner (1/2) 6 (symSix a b) := by
  norm_num [balance, RadialOrbit.moment, horizontal, outer, inner, Fin.sum_univ_succ, symSix]
  ring

private theorem eight (a b c : ℝ) :
    balance outer inner (1/2) 8 (symEight a b c) := by
  norm_num [balance, RadialOrbit.moment, horizontal, outer, inner, Fin.sum_univ_succ, symEight, P₈]
  ring

/-- The same rule works at every larger squared width. -/
theorem rule {s : ℝ} (hs : 25159/100000 ≤ s) : SupportedRule (1/2) s := by
  refine supported_rule outer inner (by norm_num) ?_ ?_ ?_ ?_ mass two four six eight
  · intro i
    fin_cases i <;> norm_num [valid, outer, Matrix.cons_val_succ']
  · intro i
    fin_cases i <;> norm_num [valid, inner, Matrix.cons_val_succ']
  · intro i
    have h : 0 ≤ s := le_trans (by norm_num) hs
    fin_cases i <;> norm_num [outer, Matrix.cons_val_succ', h]
  · intro i
    fin_cases i <;> norm_num [inner, Matrix.cons_val_succ', hs]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Half
