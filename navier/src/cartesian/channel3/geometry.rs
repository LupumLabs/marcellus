use super::*;

impl ChannelStokes3 {
    pub fn new(
        shape: [usize; 3],
        lengths: [f64; 3],
        viscosity: f64,
        limits: GridLimits,
    ) -> Result<Self, Error> {
        let layout = ChannelLayout3::new(shape).ok_or(Error::Dimensions)?;
        for (kind, requested, limit) in [
            ("cell", layout.cells(), limits.cells),
            ("face", layout.face_count(), limits.faces),
        ] {
            if requested > limit {
                return Err(Error::Count {
                    kind,
                    requested,
                    limit,
                });
            }
        }
        if !viscosity.is_finite() || viscosity <= 0.0 {
            return Err(Error::Viscosity);
        }
        let mut spacing = [0.0; 3];
        let mut inverse = [0.0; 3];
        let mut rates = [0.0; 3];
        for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
            let i = axis.index();
            if !lengths[i].is_finite() || lengths[i] <= 0.0 {
                return Err(Error::Geometry(axis));
            }
            spacing[i] = Scaled::new(lengths[i])
                .div(Scaled::new(shape[i] as f64))
                .round()
                .map_err(|_| Error::Geometry(axis))?;
            inverse[i] = Scaled::ONE
                .div(Scaled::new(spacing[i]))
                .round()
                .map_err(|_| Error::Geometry(axis))?;
            rates[i] = Scaled::new(viscosity)
                .div(Scaled::new(spacing[i]))
                .div(Scaled::new(spacing[i]))
                .round()
                .map_err(|_| Error::Geometry(axis))?;
        }
        // Each tangential wall has rate 2rY; both may act on one row.
        if !(2.0 * rates[1]).is_finite() {
            return Err(Error::Geometry(Axis3::Y));
        }
        let volume = product(&spacing)
            .expect("positive admitted spacings")
            .round()
            .map_err(|_| Error::Viscosity)?;
        Ok(Self {
            layout,
            lengths,
            spacing,
            inverse,
            rates,
            volume,
            viscosity,
        })
    }
    pub fn shape(&self) -> [usize; 3] {
        self.layout.shape()
    }
    pub fn cells(&self) -> usize {
        self.layout.cells()
    }
    pub fn face_count(&self) -> usize {
        self.layout.face_count()
    }
    pub fn lengths(&self) -> [f64; 3] {
        self.lengths
    }
    pub fn spacing(&self) -> [f64; 3] {
        self.spacing
    }
    pub fn inverse_spacing(&self) -> [f64; 3] {
        self.inverse
    }
    pub fn rates(&self) -> [f64; 3] {
        self.rates
    }
    pub fn volume(&self) -> f64 {
        self.volume
    }
    pub fn viscosity(&self) -> f64 {
        self.viscosity
    }
    pub fn cell_index(&self, coordinates: [usize; 3]) -> Option<usize> {
        self.layout.cell_index(coordinates)
    }
    pub fn coordinates(&self, cell: usize) -> Option<[usize; 3]> {
        self.layout.coordinates(cell)
    }
    pub fn face(&self, index: usize) -> Option<ChannelFaceInfo3> {
        self.layout.face(index).map(|f| ChannelFaceInfo3 {
            axis: f.axis(),
            tail: f.tail(),
            head: f.head(),
        })
    }
    fn field(&self, values: &[f64], expected: usize) -> Result<(), Error> {
        if values.len() != expected {
            return Err(Error::Length {
                expected,
                actual: values.len(),
            });
        }
        if let Some(i) = values.iter().position(|x| !x.is_finite()) {
            return Err(Error::Nonfinite(i));
        }
        Ok(())
    }
    pub fn velocity(&self, values: Vec<f64>) -> Result<ChannelVelocity3<'_>, Error> {
        self.field(&values, self.face_count())?;
        Ok(ChannelVelocity3 {
            operator: self,
            values,
        })
    }
    pub fn acceleration(&self, values: Vec<f64>) -> Result<ChannelAcceleration3<'_>, Error> {
        self.field(&values, self.face_count())?;
        Ok(ChannelAcceleration3 {
            operator: self,
            values,
        })
    }
    pub fn pressure(&self, values: Vec<f64>) -> Result<ChannelPressure3<'_>, Error> {
        self.field(&values, self.cells())?;
        if values[0] != 0.0 {
            return Err(Error::Gauge);
        }
        Ok(ChannelPressure3 {
            operator: self,
            values,
        })
    }
    pub fn state(
        &self,
        velocity: Vec<f64>,
        pressure: Vec<f64>,
        time: f64,
    ) -> Result<ChannelState3<'_>, Error> {
        if !time.is_finite() {
            return Err(Error::Time);
        }
        Ok(ChannelState3 {
            current: ChannelFrame3 {
                pair: ChannelPair3 {
                    velocity: self.velocity(velocity)?,
                    pressure: self.pressure(pressure)?,
                    time,
                },
                step: 0,
            },
            previous: None,
        })
    }
    pub(super) fn owner(&self, other: &Self) -> Result<(), Error> {
        if std::ptr::eq(self, other) {
            Ok(())
        } else {
            Err(Error::Owner)
        }
    }
}
