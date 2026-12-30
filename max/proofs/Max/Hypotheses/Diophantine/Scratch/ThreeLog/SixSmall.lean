import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBox

/-! # Congruence certificates for the last three reductions

The first group uses the common bound 6500. The next group uses 25.
The last checks use 10 for the right four exponents and 20 elsewhere.
Each vector contains four modular multipliers. All other data are computed.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSmall

open SixBox

set_option autoImplicit false
set_option maxRecDepth 4096

private def mediumTwo : Fin 4 → ℕ :=
  ![12680725655496456,
    203397605855483,
    10058483940731880,
    792587165728657]

theorem mediumTwo_ok : Restricts 2 57 5 7 11 13 6500 :=
  verify 54 3 2 (by decide) mediumTwo (by decide +kernel)

private def mediumThree : Fin 4 → ℕ :=
  ![38776963004814878,
    6228556684435513,
    19312865288252301,
    15410051356745624]

theorem mediumThree_ok : Restricts 3 36 5 7 11 13 6500 :=
  verify 35 1 2 (by decide) mediumThree (by decide +kernel)

private def mediumFive : Fin 4 → ℕ :=
  ![125374334926667855,
    168863848535533854,
    42625205014879430,
    236387041361483101]

theorem mediumFive_ok : Restricts 5 26 2 3 11 13 6500 :=
  verify 25 1 4 (by decide) mediumFive (by decide +kernel)

private def mediumSeven : Fin 4 → ℕ :=
  ![555456841905560224,
    236708293137185766,
    147631077186325164,
    546461498593326390]

theorem mediumSeven_ok : Restricts 7 22 2 3 11 13 6500 :=
  verify 21 1 6 (by decide) mediumSeven (by decide +kernel)

private def mediumEleven : Fin 4 → ℕ :=
  ![364845701848376198,
    172363745409941627,
    413320041233999313,
    378176735878679668]

theorem mediumEleven_ok : Restricts 11 18 2 3 5 7 6500 :=
  verify 17 1 10 (by decide) mediumEleven (by decide +kernel)

private def mediumThirteen : Fin 4 → ℕ :=
  ![12092148834908085,
    40302921865994084,
    27649032319930759,
    15403218995204973]

theorem mediumThirteen_ok : Restricts 13 16 2 3 5 7 6500 :=
  verify 15 1 12 (by decide) mediumThirteen (by decide +kernel)

private def shortTwo : Fin 4 → ℕ :=
  ![2796714,
    2563933,
    4009074,
    1097296]

theorem shortTwo_ok : Restricts 2 25 5 7 11 13 25 :=
  verify 22 3 2 (by decide) shortTwo (by decide +kernel)

private def shortThree : Fin 4 → ℕ :=
  ![10082682,
    5406700,
    1894545,
    9322408]

theorem shortThree_ok : Restricts 3 16 5 7 11 13 25 :=
  verify 15 1 2 (by decide) shortThree (by decide +kernel)

private def shortFive : Fin 4 → ℕ :=
  ![9052409,
    6934808,
    6003169,
    6510228]

theorem shortFive_ok : Restricts 5 11 2 3 11 13 25 :=
  verify 10 1 4 (by decide) shortFive (by decide +kernel)

private def shortSeven : Fin 4 → ℕ :=
  ![17113225,
    11391811,
    23189990,
    20586704]

theorem shortSeven_ok : Restricts 7 10 2 3 11 13 25 :=
  verify 9 1 6 (by decide) shortSeven (by decide +kernel)

private def shortEleven : Fin 4 → ℕ :=
  ![8918580,
    8607787,
    10503851,
    10443266]

theorem shortEleven_ok : Restricts 11 8 2 3 5 7 25 :=
  verify 7 1 10 (by decide) shortEleven (by decide +kernel)

private def shortThirteen : Fin 4 → ℕ :=
  ![48178103,
    16930346,
    53041634,
    26249265]

theorem shortThirteen_ok : Restricts 13 8 2 3 5 7 25 :=
  verify 7 1 12 (by decide) shortThirteen (by decide +kernel)

private def lastTwo : Fin 4 → ℕ :=
  ![193563,
    151545,
    145697,
    250663]

theorem lastTwo_ok : Restricts 2 21 5 7 11 13 10 :=
  verify 18 3 2 (by decide) lastTwo (by decide +kernel)

private def lastThree : Fin 4 → ℕ :=
  ![29280,
    116210,
    14523,
    161214]

theorem lastThree_ok : Restricts 3 12 5 7 11 13 10 :=
  verify 11 1 2 (by decide) lastThree (by decide +kernel)

private def lastFive : Fin 4 → ℕ :=
  ![1868209,
    609848,
    328971,
    1359886]

theorem lastFive_ok : Restricts 5 10 2 3 11 13 20 :=
  verify 9 1 4 (by decide) lastFive (by decide +kernel)

private def lastSeven : Fin 4 → ℕ :=
  ![4072148,
    371898,
    4510396,
    3370819]

theorem lastSeven_ok : Restricts 7 9 2 3 11 13 20 :=
  verify 8 1 6 (by decide) lastSeven (by decide +kernel)

private def lastEleven : Fin 4 → ℕ :=
  ![8918580,
    8607787,
    10503851,
    10443266]

theorem lastEleven_ok : Restricts 11 8 2 3 5 7 20 :=
  verify 7 1 10 (by decide) lastEleven (by decide +kernel)

private def lastThirteen : Fin 4 → ℕ :=
  ![4271158,
    1837641,
    910307,
    1697885]

theorem lastThirteen_ok : Restricts 13 7 2 3 5 7 20 :=
  verify 6 1 12 (by decide) lastThirteen (by decide +kernel)

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSmall
