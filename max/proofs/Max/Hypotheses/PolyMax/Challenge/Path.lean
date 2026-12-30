import Max.Hypotheses.PolyMax.Challenge.Path.Interval

/-! # Which regular counts can occur?

For nonzero total charge, `Path.record_trajectory` visits every count
of the correct parity from n−1 to the record. The integer sites move
with constant integer velocities. At every nonnegative integer time
the whole configuration is regular and admits a matching certificate.
`Path.positive_trajectory` keeps all strengths positive on a shorter
interval. No bound on the times or integer heights is asserted.
-/
