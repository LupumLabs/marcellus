import Navier.Arithmetic.TentCoefficient

/-! Ratio guards, seam and corner branches from actual coefficient calls. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Arithmetic.TentCoefficient

namespace Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions

theorem too_small : reference.observation.probe.coefficient_ratio 2#usize 0#usize = ok none :=
  coefficient_ratio_refused _ _ (by norm_num [Admitted])

theorem too_large : reference.observation.probe.coefficient_ratio 65#usize 0#usize = ok none :=
  coefficient_ratio_refused _ _ (by norm_num [Admitted])

theorem outside : reference.observation.probe.coefficient_ratio 3#usize 3#usize = ok none :=
  coefficient_ratio_refused _ _ (by norm_num [Admitted])

theorem seam : reference.observation.probe.coefficient_ratio 64#usize 0#usize =
    ok (some (504#u64, 512#u64)) := by
  apply coefficient_ratio_from_values _ _ _ _ (by norm_num [Admitted])
  · norm_num [numerator]
  · norm_num

theorem corner_width_one : reference.observation.probe.coefficient_ratio 3#usize 1#usize =
    ok (some (1#u64, 24#u64)) := by
  apply coefficient_ratio_from_values _ _ _ _ (by norm_num [Admitted])
  · norm_num [numerator]
  · norm_num

theorem corner_width_two : reference.observation.probe.coefficient_ratio 4#usize 1#usize =
    ok (some (4#u64, 32#u64)) := by
  apply coefficient_ratio_from_values _ _ _ _ (by norm_num [Admitted])
  · norm_num [numerator]
  · norm_num

theorem corner_width_three : reference.observation.probe.coefficient_ratio 5#usize 1#usize =
    ok (some (9#u64, 40#u64)) := by
  apply coefficient_ratio_from_values _ _ _ _ (by norm_num [Admitted])
  · norm_num [numerator]
  · norm_num

theorem full_support_equality : reference.observation.probe.coefficient_ratio 6#usize 1#usize =
    ok (some (16#u64, 48#u64)) := by
  apply coefficient_ratio_from_values _ _ _ _ (by norm_num [Admitted])
  · norm_num [numerator]
  · norm_num

theorem zero_support_equality : reference.observation.probe.coefficient_ratio 6#usize 2#usize =
    ok (some (0#u64, 48#u64)) := by
  apply coefficient_ratio_from_values _ _ _ _ (by norm_num [Admitted])
  · norm_num [numerator]
  · norm_num

theorem reflected_corner : reference.observation.probe.coefficient_ratio 5#usize 4#usize =
    ok (some (9#u64, 40#u64)) := by
  apply coefficient_ratio_from_values _ _ _ _ (by norm_num [Admitted])
  · norm_num [numerator]
  · norm_num

theorem mirror_tie : reference.observation.probe.coefficient_ratio 4#usize 2#usize =
    ok (some (0#u64, 32#u64)) := by
  apply coefficient_ratio_from_values _ _ _ _ (by norm_num [Admitted])
  · norm_num [numerator]
  · norm_num

end Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions

/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.too_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.too_small
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.too_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.too_large
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.outside
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.seam
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.corner_width_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.corner_width_one
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.corner_width_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.corner_width_two
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.corner_width_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.corner_width_three
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.full_support_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.full_support_equality
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.zero_support_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.zero_support_equality
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.reflected_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.reflected_corner
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.mirror_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.Regressions.mirror_tie
