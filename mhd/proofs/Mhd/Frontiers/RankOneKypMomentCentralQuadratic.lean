import Mhd.Frontiers.RankOneKypMomentCentralData

/-! The fixed quadratic below is a rational lower bound. For every mixed term,
use the scaled two-square inequality with weights (110,125,65,27,30,28,45,285,14,2).
The displayed squares give the exact elimination of this fixed lower bound. -/

namespace Mhd.RankOneKypMomentRigidity.Continuation.Central

open RankOneKypCollisionBase RankOneKypCostSaturation Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace Params

variable (u : Params) (x y z p b h k s r d : ℝ)

def quad : ℝ :=
  u.q00*x^2 + u.q01*x*y + u.q05*x*h + u.q06*x*k + u.q07*x*s + u.q11*y^2 + u.q12*y*z + u.q13*y*p +
    u.q14*y*b + u.q15*y*h + u.q16*y*k + u.q17*y*s + u.q18*y*r + u.q19*y*d + u.q22*z^2 + u.q23*z*p +
    u.q24*z*b + u.q27*z*s + u.q28*z*r + u.q29*z*d + u.q33*p^2 + u.q34*p*b + u.q37*p*s + u.q38*p*r +
    u.q39*p*d + u.q44*b^2 + u.q47*b*s + u.q48*b*r + u.q55*h^2 + u.q57*h*s + u.q58*h*r + u.q66*k^2 +
    u.q67*k*s + u.q68*k*r + u.q77*s^2 + u.q78*s*r + u.q79*s*d + u.q88*r^2 + u.q89*r*d + u.q99*d^2

private def minorant : ℝ :=
  (77840000 : ℝ)/100000000*x^2 + ((-158470000 + (-131690000))/200000000*x*y - (-131690000 -
    (-158470000))/400000000*(125/110*x^2+110/125*y^2)) + ((26270000 + 41610000)/200000000*x*h -
    (41610000 - 26270000)/400000000*(28/110*x^2+110/28*h^2)) + ((90340000 + 109660000)/200000000*x*k -
    (109660000 - 90340000)/400000000*(45/110*x^2+110/45*k^2)) + ((-5120000 + 2960000)/200000000*x*s -
    (2960000 - (-5120000))/400000000*(285/110*x^2+110/285*s^2)) + (222650000 : ℝ)/100000000*y^2 +
    ((-50270000 + (-25180000))/200000000*y*z - (-25180000 -
    (-50270000))/400000000*(65/125*y^2+125/65*z^2)) + ((-20000 + 10000)/200000000*y*p - (10000 -
    (-20000))/400000000*(27/125*y^2+125/27*p^2)) + ((-500000 + 10000)/200000000*y*b - (10000 -
    (-500000))/400000000*(30/125*y^2+125/30*b^2)) + ((-130570000 + (-124500000))/200000000*y*h -
    (-124500000 - (-130570000))/400000000*(28/125*y^2+125/28*h^2)) + ((-199660000 +
    (-158740000))/200000000*y*k - (-158740000 - (-199660000))/400000000*(45/125*y^2+125/45*k^2)) +
    ((77310000 + 91040000)/200000000*y*s - (91040000 - 77310000)/400000000*(285/125*y^2+125/285*s^2)) +
    ((-77030000 + (-62510000))/200000000*y*r - (-62510000 -
    (-77030000))/400000000*(14/125*y^2+125/14*r^2)) + ((-536290000 + (-534120000))/200000000*y*d -
    (-534120000 - (-536290000))/400000000*(2/125*y^2+125/2*d^2)) + (323400000 : ℝ)/100000000*z^2 +
    ((-1964350000 + (-1910290000))/200000000*z*p - (-1910290000 -
    (-1964350000))/400000000*(27/65*z^2+65/27*p^2)) + ((448970000 + 489340000)/200000000*z*b -
    (489340000 - 448970000)/400000000*(30/65*z^2+65/30*b^2)) + ((17100000 + 37240000)/200000000*z*s -
    (37240000 - 17100000)/400000000*(285/65*z^2+65/285*s^2)) + ((502960000 + 512800000)/200000000*z*r -
    (512800000 - 502960000)/400000000*(14/65*z^2+65/14*r^2)) + ((-328290000 +
    (-324250000))/200000000*z*d - (-324250000 - (-328290000))/400000000*(2/65*z^2+65/2*d^2)) +
    (4787490000 : ℝ)/100000000*p^2 + ((-2004820000 + (-1999990000))/200000000*p*b - (-1999990000 -
    (-2004820000))/400000000*(30/27*p^2+27/30*b^2)) + ((-373830000 + (-360490000))/200000000*p*s -
    (-360490000 - (-373830000))/400000000*(285/27*p^2+27/285*s^2)) + ((-733880000 +
    (-717990000))/200000000*p*r - (-717990000 - (-733880000))/400000000*(14/27*p^2+27/14*r^2)) +
    ((-429870000 + (-429830000))/200000000*p*d - (-429830000 -
    (-429870000))/400000000*(2/27*p^2+27/2*d^2)) + (387490000 : ℝ)/100000000*b^2 + ((38890000 +
    62400000)/200000000*b*s - (62400000 - 38890000)/400000000*(285/30*b^2+30/285*s^2)) + ((-162510000 +
    (-161650000))/200000000*b*r - (-161650000 - (-162510000))/400000000*(14/30*b^2+30/14*r^2)) +
    (87490000 : ℝ)/100000000*h^2 + ((-39370000 + (-32600000))/200000000*h*s - (-32600000 -
    (-39370000))/400000000*(285/28*h^2+28/285*s^2)) + ((-66360000 + (-66180000))/200000000*h*r -
    (-66180000 - (-66360000))/400000000*(14/28*h^2+28/14*r^2)) + (387490000 : ℝ)/100000000*k^2 +
    ((61500000 + 64040000)/200000000*k*s - (64040000 - 61500000)/400000000*(285/45*k^2+45/285*s^2)) +
    ((-16380000 + (-16360000))/200000000*k*r - (-16360000 -
    (-16380000))/400000000*(14/45*k^2+45/14*r^2)) + (45120000 : ℝ)/100000000*s^2 + ((-46500000 +
    (-43770000))/200000000*s*r - (-43770000 - (-46500000))/400000000*(14/285*s^2+285/14*r^2)) +
    ((-31820000 + (-30580000))/200000000*s*d - (-30580000 -
    (-31820000))/400000000*(2/285*s^2+285/2*d^2)) + (1229840000 : ℝ)/100000000*r^2 + ((-19270000 +
    (-18890000))/200000000*r*d - (-18890000 - (-19270000))/400000000*(2/14*r^2+14/2*d^2)) + (99993400000
    : ℝ)/100000000*d^2

set_option maxHeartbeats 2400000 in
private theorem minorant_nonneg : 0 ≤ minorant x y z p b h k s r d := by
  have he : minorant x y z p b h k s r d =
      (450000*x + (-806400)*y + 3089191*k + 282465*s + (-73665)*r)^2 * 1 / 2780271900000 + (47516*x +
        (-178549)*y + 135519*h + (-50379)*s + (-92778)*r)^2 * 1 / 37945320000 + (449574126714275411*x +
        (-341971055869749460)*y + 11022232753216740*s + 117983897944837320*r)^2 * 1 /
        414065397856496498374858976641800000 + ((-147)*y + 281493*z + (-1201443)*p + 369682*b + 30387*s
        + (-97248)*r)^2 * 1 / 44361840000 + ((-177721167)*y + (-91517604945)*z + 648778462265*p +
        (-44931217431)*s + (-277856990466)*r + (-95344684620)*d)^2 * 1 / 28781006338445967600000 +
        ((-27784469627213942)*y + (-20081263309504784)*z + (-3164445746830668)*s +
        (-10545241632946104)*r + 10364895955713073255*d)^2 * 1 / 107592340154947923326979171561200000 +
        ((-133101505288229509678524294772268039870837)*y + 423291614375804007547898719381925303413969*z
        + (-132707376560267703052292964726422624356344)*s +
        1580527968422568951661859286789496788774657*r)^2 * 1 /
        294597076678240985113784858635835329635490555246880069968006123571234036000915400000 +
        ((-9025363599928166968124881423791484900210111684)*y +
        390955151574929046942005662781780788521568284329*z +
        (-40063385471657637949982702063807773547824943619)*s)^2 * 1 /
        1606580433803956298623639306446366793644922637544450513742010299023337628329238769982170397800000
        + (574870661449684790424263497017487609094648458972188117*y +
        208841531538172069345355487648412343601106186420937600*s)^2 * 1 /
        561871616457603094112272403880756762870262391915686950509471542154513370917233409785010247276827796232500000
        + (1*s)^2 * 3458662963073705478834286028082933517406014212186174907501 /
        43690170270176044072244025773329058291193282881886296892000 := by
    unfold minorant
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1400000 in
theorem quad_nonneg (ok : u.Ok) : 0 ≤ u.quad x y z p b h k s r d := by
  have h00 := (Params.b00 ok).diag x
  have h01 := (Params.b01 ok).cross x y 110 125 (by norm_num) (by norm_num)
  have h05 := (Params.b05 ok).cross x h 110 28 (by norm_num) (by norm_num)
  have h06 := (Params.b06 ok).cross x k 110 45 (by norm_num) (by norm_num)
  have h07 := (Params.b07 ok).cross x s 110 285 (by norm_num) (by norm_num)
  have h11 := (Params.b11 ok).diag y
  have h12 := (Params.b12 ok).cross y z 125 65 (by norm_num) (by norm_num)
  have h13 := (Params.b13 ok).cross y p 125 27 (by norm_num) (by norm_num)
  have h14 := (Params.b14 ok).cross y b 125 30 (by norm_num) (by norm_num)
  have h15 := (Params.b15 ok).cross y h 125 28 (by norm_num) (by norm_num)
  have h16 := (Params.b16 ok).cross y k 125 45 (by norm_num) (by norm_num)
  have h17 := (Params.b17 ok).cross y s 125 285 (by norm_num) (by norm_num)
  have h18 := (Params.b18 ok).cross y r 125 14 (by norm_num) (by norm_num)
  have h19 := (Params.b19 ok).cross y d 125 2 (by norm_num) (by norm_num)
  have h22 := (Params.b22 ok).diag z
  have h23 := (Params.b23 ok).cross z p 65 27 (by norm_num) (by norm_num)
  have h24 := (Params.b24 ok).cross z b 65 30 (by norm_num) (by norm_num)
  have h27 := (Params.b27 ok).cross z s 65 285 (by norm_num) (by norm_num)
  have h28 := (Params.b28 ok).cross z r 65 14 (by norm_num) (by norm_num)
  have h29 := (Params.b29 ok).cross z d 65 2 (by norm_num) (by norm_num)
  have h33 := (Params.b33 ok).diag p
  have h34 := (Params.b34 ok).cross p b 27 30 (by norm_num) (by norm_num)
  have h37 := (Params.b37 ok).cross p s 27 285 (by norm_num) (by norm_num)
  have h38 := (Params.b38 ok).cross p r 27 14 (by norm_num) (by norm_num)
  have h39 := (Params.b39 ok).cross p d 27 2 (by norm_num) (by norm_num)
  have h44 := (Params.b44 ok).diag b
  have h47 := (Params.b47 ok).cross b s 30 285 (by norm_num) (by norm_num)
  have h48 := (Params.b48 ok).cross b r 30 14 (by norm_num) (by norm_num)
  have h55 := (Params.b55 ok).diag h
  have h57 := (Params.b57 ok).cross h s 28 285 (by norm_num) (by norm_num)
  have h58 := (Params.b58 ok).cross h r 28 14 (by norm_num) (by norm_num)
  have h66 := (Params.b66 ok).diag k
  have h67 := (Params.b67 ok).cross k s 45 285 (by norm_num) (by norm_num)
  have h68 := (Params.b68 ok).cross k r 45 14 (by norm_num) (by norm_num)
  have h77 := (Params.b77 ok).diag s
  have h78 := (Params.b78 ok).cross s r 285 14 (by norm_num) (by norm_num)
  have h79 := (Params.b79 ok).cross s d 285 2 (by norm_num) (by norm_num)
  have h88 := (Params.b88 ok).diag r
  have h89 := (Params.b89 ok).cross r d 14 2 (by norm_num) (by norm_num)
  have h99 := (Params.b99 ok).diag d
  apply (minorant_nonneg x y z p b h k s r d).trans
  unfold minorant quad
  simp only [Int.cast_ofNat, Int.cast_neg] at h00 h01 h05 h06 h07 h11 h12 h13 h14 h15 h16 h17 h18 h19 h22 h23 h24 h27 h28 h29 h33 h34 h37 h38 h39 h44 h47 h48 h55 h57 h58 h66 h67 h68 h77 h78 h79 h88 h89 h99
  repeat' first | assumption | apply add_le_add

theorem pay (ok : u.Ok) : 12*u.r^2 + 1000*u.d^2 ≤ u.q810*u.r + u.q910*u.d := by
  have hr := ok.r
  have hd := ok.d
  have h₁ := (b810 ok).1
  have h₂ := (b910 ok).1
  unfold Box at hr hd
  norm_num at hr hd h₁ h₂
  apply add_le_add
  · nlinarith only [hr.1, mul_le_mul_of_nonneg_right (show 12*u.r ≤ u.q810 by linarith only [hr.2, h₁])
      (show 0 ≤ u.r by linarith only [hr.1])]
  · nlinarith only [hd.1, mul_le_mul_of_nonneg_right (show 1000*u.d ≤ u.q910 by linarith only [hd.2, h₂])
      (show 0 ≤ u.d by linarith only [hd.1])]

end Params

end
end Mhd.RankOneKypMomentRigidity.Continuation.Central
