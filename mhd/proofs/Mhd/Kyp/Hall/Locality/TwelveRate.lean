import Mhd.Kyp.Hall.Locality.FirstMode

/-!
# A rational enclosure on twelve sites

Here the fundamental frequency is exactly one half. The lower certificate
specifies a temporal frequency and mixing coefficient. The upper one
specifies four entries of the unscaled storage.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Mhd.HallCycle

namespace TwelveRate

def lower : ℝ := 8328267938548395938803412572795 / 10^30

private theorem excluded : lower ∉ weakRates 6 := by
  rintro ⟨_,inst,c,B,hs,hw⟩
  obtain ⟨f,hf,he,hd⟩ := dark_wave (m := 6) (by decide)
  have h := hw.harmonic_bound hs hf (sq_pos_of_pos (gap_pos (by decide : 3 ≤ 6))) he (hd c)
    (249023447340902405681161088223927014 / 10^36)
    (409514302706339683719769623852424535 / 10^36) (by norm_num)
  norm_num [Real.sin_pi_div_six,lower] at h

private theorem feasible : lower + 9 / 10^31 ∈ weakRates 6 := by
  apply (weak_iff_scalars (by decide : 3 ≤ 6) (by norm_num [lower])).mpr
  refine ⟨80437752077682752523937779821919954 / 10^36,
    330003021046329641694860088742521744 / 10^36,
    300987248290710475214508592778324135 / 10^36,
    -82504550174182309040844890781627761 / 10^36,?_⟩
  norm_num [Real.sin_pi_div_six,FirstMode.Feasible,FirstMode.NonnegPair,lower]

theorem bracket :
    lower < sInf (weakRates 6) ∧ sInf (weakRates 6) < lower + 1 / 10^30 := by
  have h := weak_interval (by decide : 3 ≤ 6)
  have a := excluded
  have b := feasible
  rw [h,Set.mem_Ici] at a b
  exact ⟨lt_of_not_ge a,b.trans_lt (by norm_num)⟩

end TwelveRate
end
end Mhd.Kyp.Hall.Model.Cycle
