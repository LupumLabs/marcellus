"""The fast incompressible solver `navier::flow`, in two and three dimensions. Uncertified.

Functions of the position take one argument per axis, and those of a velocity take the axis
of the component before them: `velocity(axis, x, y)`.
"""

from ._native import (
    Body as Body,
    Domain as Domain,
    Drag as Drag,
    EnergyLedger as EnergyLedger,
    Field as Field,
    FieldAverager as FieldAverager,
    Flow as Flow,
    Fringe as Fringe,
    LineProbe as LineProbe,
    Oscillation as Oscillation,
    PlanarProfile as PlanarProfile,
    PointProbe as PointProbe,
    ProbeSample as ProbeSample,
    ProfileAverager as ProfileAverager,
    SampleTimes as SampleTimes,
    Scalar as Scalar,
    ScalarLedger as ScalarLedger,
    ScalarStatistics as ScalarStatistics,
    Series as Series,
    StepReport as StepReport,
    Trace as Trace,
)

__all__ = [
    "Body",
    "Domain",
    "Drag",
    "EnergyLedger",
    "Field",
    "FieldAverager",
    "Flow",
    "Fringe",
    "LineProbe",
    "Oscillation",
    "PlanarProfile",
    "PointProbe",
    "ProbeSample",
    "ProfileAverager",
    "SampleTimes",
    "Scalar",
    "ScalarLedger",
    "ScalarStatistics",
    "Series",
    "StepReport",
    "Trace",
]
