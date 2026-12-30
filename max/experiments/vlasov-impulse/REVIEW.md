# Review scope for the Vlasov impulse experiment

This note records the review scope used for the original experiment.

Review the pinned manuscript equations on pages 5–6 and 24–28 alongside
the account in [README.md](README.md). The archived PDF, text and
comparator are at `/Volumes/helio/rs-tgt/minerva-max/.local-vm/source/`.
The [source manifest](sources.json) lists their source URLs and hashes.

Check the separate Eq. (6.4) evaluation against the automatic
differentiation of the Eq. (6.5) primitive, including the transport sign,
receiver acceleration, `d/D` clock and inverse-square substitutions.
Inspect the timelike input cases and mutation coverage. Check analytic
orbit orientation, the position reference, the relativistic energy/work
identity, force-magnitude accumulation and refinement assertions.

Keep claims within the finite local algebra tests and prescribed fields.
The manuscript's coupled PDE and Proposition 2.1 are outside those tests.
Inspect the manuscript prerequisites and the comparator's `sorry`.
Check reproducibility, AGPL placement, the Rust API boundary and
preservation of the original sources.
