//! What a flow is made from, sampled through Python callables.

use std::{cell::RefCell, fmt::Display, ops::Range};

use navier::flow::{
    Boundary, Domain as RustDomain, Ends, Flow, FlowError, Side, Wall, WallSpeed, drag::fringe,
};
use pyo3::{
    PyTraverseError, PyVisit,
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyString, PyTuple},
};

use super::{Dim, Whole, each, refused, wall};
use crate::convert::{
    extract_bounded_any_vec, extract_bounded_entries, extract_bounded_f64_vec, extract_bounded_vec,
    extract_f64_strict, extract_usize,
};

/// One number for each axis.
pub(super) fn array<const D: usize>(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<[f64; D]> {
    each_axis(&extract_bounded_f64_vec(obj, name, D)?, name)
}

/// Keep the permissive numeric conversions of existing constructors.
/// New vector inputs use the same strict numbers as sampled fields.
pub(super) fn strict_array<const D: usize>(
    obj: &Bound<'_, PyAny>,
    name: &str,
) -> PyResult<[f64; D]> {
    let values = extract_bounded_vec(obj, name, D, |x| extract_f64_strict(&x, name))?;
    each_axis(&values, name)
}

/// Refuses numbers that are not finite. Called before anything samples a field, which can
/// take long and raise something else.
pub(super) fn finite(values: &[f64], name: &str) -> PyResult<()> {
    if values.iter().all(|value| value.is_finite()) {
        return Ok(());
    }
    Err(PyValueError::new_err(format!(
        "{name} must be finite, not {values:?}"
    )))
}

fn each_axis<const D: usize>(values: &[f64], name: &str) -> PyResult<[f64; D]> {
    values.try_into().map_err(|_| {
        let given = values.len();
        PyValueError::new_err(format!("{name} has {given} entries for {D} axes"))
    })
}

/// A Python function of the position.
///
/// The first exception ends the calls. From then on every value is NaN, which the solver
/// refuses, and [`Sampler::finish`] raises the exception in place of that refusal.
pub(super) struct Sampler<'py> {
    function: Bound<'py, PyAny>,
    raised: RefCell<Option<PyErr>>,
}

impl<'py> Sampler<'py> {
    pub(super) fn new(function: Bound<'py, PyAny>) -> Self {
        let raised = RefCell::new(None);
        Self { function, raised }
    }

    pub(super) fn checked(function: Bound<'py, PyAny>, name: &str) -> PyResult<Self> {
        let py = function.py();
        Ok(Self::new(callable(function, name)?.into_bound(py)))
    }

    pub(super) fn body_force<const D: usize>(self, flow: &mut Flow<D>) -> PyResult<()> {
        let result = flow.set_body_force(|axis, position| self.component(axis, position));
        self.finish(result)
    }

    pub(super) fn source<const D: usize>(self, flow: &mut Flow<D>) -> PyResult<()> {
        let result = flow.set_scalar_source(|position| self.value(position));
        self.finish(result)
    }

    /// The value of `function(axis, *position)`.
    pub(super) fn component<const D: usize>(&self, axis: usize, position: [f64; D]) -> f64 {
        self.call(Some(axis), position)
    }

    /// The value of `function(*position)`.
    fn value<const D: usize>(&self, position: [f64; D]) -> f64 {
        self.call(None, position)
    }

    fn call<const D: usize>(&self, axis: Option<usize>, position: [f64; D]) -> f64 {
        if self.raised.borrow().is_some() {
            return f64::NAN;
        }
        let call = || {
            let py = self.function.py();
            let axis = axis.map(|axis| axis.into_pyobject(py)).transpose()?;
            let position = position.iter().map(|x| x.into_pyobject(py));
            let position = position.collect::<Result<Vec<_>, _>>()?;
            let arguments = (axis.into_iter().map(Bound::into_any))
                .chain(position.into_iter().map(Bound::into_any));
            let arguments = PyTuple::new(py, arguments.collect::<Vec<_>>())?;
            extract_f64_strict(&self.function.call1(arguments)?, "a sampled value")
        };
        call().unwrap_or_else(|error| {
            *self.raised.borrow_mut() = Some(error);
            f64::NAN
        })
    }

    pub(super) fn finish<T>(self, result: Result<T, FlowError>) -> PyResult<T> {
        match self.raised.into_inner() {
            Some(error) => Err(error),
            None => result.map_err(refused),
        }
    }
}

/// A box starting at the origin, with two or three axes. Each axis is
/// `"periodic"` or a pair of walls, lower first. Each wall is its
/// no-slip velocity vector or `"free_slip"`.
#[pyclass(frozen, module = "navier.flow")]
#[derive(Clone, Copy)]
pub struct Domain(pub(super) Dim<RustDomain<2>, RustDomain<3>>);

impl Domain {
    /// Makes one from lengths whose number gives that of the axes.
    fn from_lengths(
        lengths: &Bound<'_, PyAny>,
        two: impl FnOnce([f64; 2]) -> PyResult<RustDomain<2>>,
        three: impl FnOnce([f64; 3]) -> PyResult<RustDomain<3>>,
    ) -> PyResult<Self> {
        let lengths = extract_bounded_f64_vec(lengths, "lengths", 3)?;
        if let Ok(lengths) = lengths.as_slice().try_into() {
            two(lengths).map(Dim::Two).map(Self)
        } else if let Ok(lengths) = lengths.as_slice().try_into() {
            three(lengths).map(Dim::Three).map(Self)
        } else {
            let given = lengths.len();
            Err(PyValueError::new_err(format!(
                "a domain has two or three axes, not {given}"
            )))
        }
    }
}

pub(super) fn scalar_side(condition: &Bound<'_, PyAny>) -> PyResult<Side> {
    if condition.is_instance_of::<PyString>() {
        return match condition.extract::<&str>()? {
            "insulated" => Ok(Side::Insulated),
            _ => Err(PyValueError::new_err(
                "expected 'insulated' or a ('held' or 'flux', value) pair",
            )),
        };
    }
    let (kind, value) = condition.extract::<(Bound<'_, PyAny>, Bound<'_, PyAny>)>()?;
    match kind.extract::<&str>()? {
        "held" => Ok(Side::Held(extract_f64_strict(&value, "held")?)),
        "flux" => Ok(Side::Flux(extract_f64_strict(&value, "flux")?)),
        _ => Err(PyValueError::new_err(
            "a scalar wall pair needs 'held' or 'flux'",
        )),
    }
}

/// A wall is either a prescribed tangential velocity or a free-slip boundary.
fn boundary<const D: usize>(obj: &Bound<'_, PyAny>) -> PyResult<Boundary<D>> {
    if obj.is_instance_of::<PyString>() {
        return match obj.extract::<&str>()? {
            "free_slip" => Ok(Boundary::FreeSlip),
            _ => Err(PyValueError::new_err(
                "a wall needs a velocity or 'free_slip'",
            )),
        };
    }
    array(obj, "a wall velocity").map(Boundary::NoSlip)
}

/// `"periodic"`, or the lower and upper wall.
fn ends<const D: usize>(obj: &Bound<'_, PyAny>) -> PyResult<[Ends<D>; D]> {
    let ends = extract_bounded_any_vec(obj, "ends", D)?;
    let ends = ends.iter().map(|ends| {
        if ends.is_instance_of::<PyString>() {
            return match ends.extract::<&str>()? {
                "periodic" => Ok(Ends::Periodic),
                _ => Err(PyValueError::new_err(
                    "use either 'periodic' or two wall velocities, with 'free_slip' allowed in place of either velocity",
                )),
            };
        }
        match extract_bounded_any_vec(ends, "ends", 2)?.as_slice() {
            [lower, upper] => Ok(match (boundary(lower)?, boundary(upper)?) {
                (Boundary::NoSlip(lower), Boundary::NoSlip(upper)) => Ends::Walls { lower, upper },
                (lower, upper) => Ends::Mixed { lower, upper },
            }),
            _ => Err(PyValueError::new_err("an axis between walls has two")),
        }
    });
    let ends = ends.collect::<PyResult<Vec<_>>>()?;
    ends.as_slice().try_into().map_err(|_| {
        let given = ends.len();
        PyValueError::new_err(format!("{given} pairs of ends for {D} axes"))
    })
}

#[pymethods]
impl Domain {
    #[new]
    fn new(lengths: &Bound<'_, PyAny>, ends: &Bound<'_, PyAny>) -> PyResult<Self> {
        Self::from_lengths(
            lengths,
            |lengths| RustDomain::new(lengths, self::ends(ends)?).map_err(refused),
            |lengths| RustDomain::new(lengths, self::ends(ends)?).map_err(refused),
        )
    }

    /// Periodic along every axis.
    #[staticmethod]
    fn periodic(lengths: &Bound<'_, PyAny>) -> PyResult<Self> {
        Self::from_lengths(
            lengths,
            |lengths| RustDomain::periodic(lengths).map_err(refused),
            |lengths| RustDomain::periodic(lengths).map_err(refused),
        )
    }

    /// Walls across axis 1, periodic along the others. The upper wall slides along axis 0 at
    /// `speed`; both are still without one.
    #[staticmethod]
    #[pyo3(signature = (lengths, speed=0.0))]
    fn channel(lengths: &Bound<'_, PyAny>, speed: f64) -> PyResult<Self> {
        let speed = WallSpeed::new(speed).map_err(refused)?;
        Self::from_lengths(
            lengths,
            |lengths| RustDomain::couette(lengths, speed).map_err(refused),
            |lengths| RustDomain::couette(lengths, speed).map_err(refused),
        )
    }

    /// Two free-slip walls across axis 1, periodic along the other axes.
    #[staticmethod]
    fn free_slip_channel(lengths: &Bound<'_, PyAny>) -> PyResult<Self> {
        Self::from_lengths(
            lengths,
            |lengths| RustDomain::free_slip_channel(lengths).map_err(refused),
            |lengths| RustDomain::free_slip_channel(lengths).map_err(refused),
        )
    }

    /// Stationary no-slip floor and free-slip ceiling across axis 1.
    #[staticmethod]
    fn half_channel(lengths: &Bound<'_, PyAny>) -> PyResult<Self> {
        Self::from_lengths(
            lengths,
            |lengths| RustDomain::half_channel(lengths).map_err(refused),
            |lengths| RustDomain::half_channel(lengths).map_err(refused),
        )
    }

    /// Walls on every side. The upper wall of axis 1 slides along axis 0 at `lid`.
    #[staticmethod]
    #[pyo3(signature = (lengths, lid=0.0))]
    fn cavity(lengths: &Bound<'_, PyAny>, lid: f64) -> PyResult<Self> {
        let lid = WallSpeed::new(lid).map_err(refused)?;
        Self::from_lengths(
            lengths,
            |lengths| RustDomain::cavity(lengths, lid).map_err(refused),
            |lengths| RustDomain::cavity(lengths, lid).map_err(refused),
        )
    }

    /// In metres.
    #[getter]
    fn lengths<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        each!(&self.0, domain => PyTuple::new(py, domain.lengths()))
    }

    /// As the constructor takes them.
    #[getter]
    fn ends<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        fn shown<'py, const D: usize>(
            py: Python<'py>,
            ends: [Ends<D>; D],
        ) -> PyResult<Bound<'py, PyTuple>> {
            let ends = ends.map(|ends| match ends {
                Ends::Periodic => Ok(PyString::new(py, "periodic").into_any()),
                Ends::Walls { lower, upper } => {
                    let walls = [PyTuple::new(py, lower)?, PyTuple::new(py, upper)?];
                    PyTuple::new(py, walls).map(Bound::into_any)
                }
                Ends::Mixed { lower, upper } => {
                    let show = |side| match side {
                        Boundary::FreeSlip => Ok(PyString::new(py, "free_slip").into_any()),
                        Boundary::NoSlip(v) => PyTuple::new(py, v).map(Bound::into_any),
                    };
                    PyTuple::new(py, [show(lower)?, show(upper)?]).map(Bound::into_any)
                }
            });
            PyTuple::new(py, ends.into_iter().collect::<PyResult<Vec<_>>>()?)
        }
        each!(&self.0, domain => shown(py, domain.ends()))
    }

    fn __eq__(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Dim::Two(one), Dim::Two(other)) => one == other,
            (Dim::Three(one), Dim::Three(other)) => one == other,
            _ => false,
        }
    }

    fn __repr__(&self, py: Python<'_>) -> PyResult<String> {
        let shown = |field: Bound<'_, PyTuple>| Ok::<_, PyErr>(field.repr()?.to_string());
        let (lengths, ends) = (shown(self.lengths(py)?)?, shown(self.ends(py)?)?);
        Ok(format!("Domain({lengths}, {ends})"))
    }
}

// `Body`, `Drag` and `Scalar` hold functions, which can lead back to them. They show these
// to the garbage collector but clear none, like a tuple: they never change, so every cycle
// also leads through something that does, and the collector clears that.

/// A solid body at rest.
#[pyclass(frozen, module = "navier.flow")]
pub struct Body {
    rate: f64,
    distance: Py<PyAny>,
}

#[pymethods]
impl Body {
    /// `distance(*position)` is that to the surface, negative inside. The body stops the fluid
    /// inside at `rate`, in 1/s.
    #[new]
    fn new(rate: f64, distance: Bound<'_, PyAny>) -> PyResult<Self> {
        finite(&[rate], "the rate of a body")?;
        let distance = callable(distance, "distance")?;
        Ok(Self { rate, distance })
    }

    fn __traverse__(&self, visit: PyVisit<'_>) -> Result<(), PyTraverseError> {
        visit.call(&self.distance)
    }
}

/// A force `rate * (velocity - u)` on the fluid.
#[pyclass(frozen, module = "navier.flow")]
pub struct Drag {
    rate: Rate,
    velocity: Py<PyAny>,
}

enum Rate {
    Function(Py<PyAny>),
    Fringe(Fringe),
}

#[pymethods]
impl Drag {
    /// `rate` is a `Fringe` or, like `velocity`, a function of `(axis, *position)`.
    #[new]
    fn new(rate: Bound<'_, PyAny>, velocity: Bound<'_, PyAny>) -> PyResult<Self> {
        let rate = match rate.cast::<Fringe>() {
            Ok(fringe) => Rate::Fringe(fringe.get().clone()),
            Err(_) => Rate::Function(callable(rate, "rate")?),
        };
        let velocity = callable(velocity, "velocity")?;
        Ok(Self { rate, velocity })
    }

    fn __traverse__(&self, visit: PyVisit<'_>) -> Result<(), PyTraverseError> {
        if let Rate::Function(rate) = &self.rate {
            visit.call(rate)?;
        }
        visit.call(&self.velocity)
    }
}

/// The rate of a strip that turns a wake back into the stream.
#[pyclass(frozen, module = "navier.flow")]
#[derive(Clone)]
pub struct Fringe {
    axis: usize,
    range: Range<f64>,
    rate: f64,
}

#[pymethods]
impl Fringe {
    /// Across `axis` from `start` to `end`, with `rate` in the middle and none at both ends.
    #[new]
    fn new(axis: Whole, start: f64, end: f64, rate: f64) -> PyResult<Self> {
        finite(&[start, end, rate], "what a fringe is made from")?;
        let (axis, range) = (axis.0, start..end);
        Ok(Self { axis, range, rate })
    }
}

fn callable(function: Bound<'_, PyAny>, name: impl Display) -> PyResult<Py<PyAny>> {
    if !function.is_callable() {
        return Err(PyTypeError::new_err(format!("{name} must be callable")));
    }
    Ok(function.unbind())
}

/// Adds a `Body` or a `Drag`.
pub(super) fn attach<const D: usize>(flow: Flow<D>, drag: &Bound<'_, PyAny>) -> PyResult<Flow<D>> {
    let py = drag.py();
    if let Ok(body) = drag.cast::<Body>() {
        let body = body.get();
        let distance = Sampler::new(body.distance.bind(py).clone());
        let flow = flow.with_body(body.rate, |position| distance.value(position));
        return distance.finish(flow);
    }
    let Ok(drag) = drag.cast::<Drag>() else {
        return Err(PyTypeError::new_err("drags holds a Body or a Drag each"));
    };
    let drag = drag.get();
    let velocity = Sampler::new(drag.velocity.bind(py).clone());
    let target = |axis, position| velocity.component(axis, position);
    match &drag.rate {
        Rate::Fringe(Fringe { axis, range, rate }) => {
            let flow = flow.with_drag(fringe(*axis, range.clone(), *rate), target);
            velocity.finish(flow)
        }
        Rate::Function(function) => {
            let rate = Sampler::new(function.bind(py).clone());
            let flow = flow.with_drag(|axis, position| rate.component(axis, position), target);
            // Whichever raised, the other has nothing to add.
            rate.finish(velocity.finish(Ok(flow))?)
        }
    }
}

/// A temperature or a concentration that the flow carries.
#[pyclass(frozen, module = "navier.flow")]
pub struct Scalar {
    diffusivity: f64,
    initial: Py<PyAny>,
    sides: Vec<((usize, Wall), Side)>,
    source: Option<Py<PyAny>>,
    buoyancy: Option<Vec<f64>>,
}

const MOST_AXES: usize = 3;

#[pymethods]
impl Scalar {
    /// Starts from `initial(*position)`. For each `(axis, "lower" or "upper")`,
    /// `held` sets a value and `flux` prescribes a signed inward flux per area.
    /// Unlisted walls insulate. `source(*position)` adds scalar per second
    /// and `buoyancy` gives the acceleration per unit of scalar.
    #[new]
    #[pyo3(signature = (diffusivity, initial, *, held=None, buoyancy=None, flux=None, source=None))]
    fn new(
        diffusivity: f64,
        initial: Bound<'_, PyAny>,
        held: Option<&Bound<'_, PyDict>>,
        buoyancy: Option<&Bound<'_, PyAny>>,
        flux: Option<&Bound<'_, PyDict>>,
        source: Option<Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        finite(&[diffusivity], "a diffusivity")?;
        let initial = callable(initial, "initial")?;
        let source = source.map(|f| callable(f, "source")).transpose()?;
        // Either mapping can change while Python converts a numeric value.
        let held = held.map(|d| extract_bounded_entries(d, "held", 2 * MOST_AXES));
        let flux = flux.map(|d| extract_bounded_entries(d, "flux", 2 * MOST_AXES));
        let mut sides = Vec::with_capacity(2 * MOST_AXES);
        let conditions = [
            (held.transpose()?, "held", Side::Held as fn(f64) -> Side),
            (flux.transpose()?, "flux", Side::Flux),
        ];
        for (entries, name, condition) in conditions {
            for (key, value) in entries.into_iter().flatten() {
                let (axis, side) = key.extract::<(Bound<'_, PyAny>, Bound<'_, PyAny>)>()?;
                let axis = extract_usize(&axis, "axis")?;
                let place = (axis, wall(side.extract()?)?);
                // Distinct Python keys can name the same wall.
                if sides.iter().any(|&(other, _)| other == place) {
                    return Err(PyValueError::new_err(format!(
                        "scalar conditions name one wall of axis {axis} twice"
                    )));
                }
                let value = extract_f64_strict(&value, name)?;
                finite(&[value], name)?;
                sides.push((place, condition(value)));
            }
        }
        let buoyancy = buoyancy.map(|b| extract_bounded_f64_vec(b, "buoyancy", MOST_AXES));
        let buoyancy = buoyancy.transpose()?;
        finite(buoyancy.as_deref().unwrap_or_default(), "buoyancy")?;
        Ok(Self {
            diffusivity,
            initial,
            sides,
            source,
            buoyancy,
        })
    }

    fn __traverse__(&self, visit: PyVisit<'_>) -> Result<(), PyTraverseError> {
        visit.call(&self.initial)?;
        if let Some(source) = &self.source {
            visit.call(source)?;
        }
        Ok(())
    }
}

impl Scalar {
    /// Refuses one that does not go with this domain. Returns its buoyancy.
    pub(super) fn check<const D: usize>(
        &self,
        domain: &RustDomain<D>,
    ) -> PyResult<Option<[f64; D]>> {
        if self.diffusivity < 0.0 {
            return Err(refused(FlowError::Diffusivity(self.diffusivity)));
        }
        let walls = domain.ends().map(|ends| ends != Ends::Periodic);
        for &((axis, _), _) in &self.sides {
            if !walls.get(axis).copied().unwrap_or(false) {
                return Err(PyValueError::new_err(format!(
                    "a scalar condition names a wall of axis {axis}, which has none"
                )));
            }
        }
        (self.buoyancy.as_deref())
            .map(|buoyancy| each_axis(buoyancy, "buoyancy"))
            .transpose()
    }

    /// With the `buoyancy` of [`Self::check`].
    pub(super) fn carried_by<const D: usize>(
        &self,
        py: Python<'_>,
        flow: Flow<D>,
        buoyancy: Option<[f64; D]>,
    ) -> PyResult<Flow<D>> {
        let side = |axis, wall| {
            self.sides
                .iter()
                .find(|&&(place, _)| place == (axis, wall))
                .map_or(Side::Insulated, |&(_, side)| side)
        };
        let initial = Sampler::new(self.initial.bind(py).clone());
        let flow = flow.with_scalar(self.diffusivity, side, |position| initial.value(position));
        let mut flow = initial.finish(flow)?;
        if let Some(source) = &self.source {
            Sampler::new(source.bind(py).clone()).source(&mut flow)?;
        }
        match buoyancy {
            Some(buoyancy) => flow.with_buoyancy(buoyancy).map_err(refused),
            None => Ok(flow),
        }
    }
}
