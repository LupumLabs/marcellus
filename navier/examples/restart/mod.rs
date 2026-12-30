//! Restart these small flows on four threads, preserving every sampled field.

use std::{env, error::Error, fs, io, num::NonZeroUsize, path::PathBuf, process};

use navier::flow::{Flow, io::Limits};

// Reserve a fresh directory so an example never replaces an existing checkpoint.
struct Checkpoint(PathBuf);

impl Checkpoint {
    fn create() -> io::Result<Self> {
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        for slot in 0..64 {
            let name = format!("navier-restart-{}-{slot}", process::id());
            let path = env::temp_dir().join(name);
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "no free checkpoint directory",
        ))
    }

    fn file(&self) -> PathBuf {
        self.0.join("state.flow")
    }
}

impl Drop for Checkpoint {
    fn drop(&mut self) {
        let _ = fs::remove_file(self.file());
        let _ = fs::remove_dir(&self.0);
    }
}

pub fn resume(flow: &Flow<2>) -> Result<Flow<2>, Box<dyn Error>> {
    let checkpoint = Checkpoint::create()?;
    flow.save(checkpoint.file())?;
    let limits = Limits::for_flow(flow, 1e-10)?;
    let mut resumed = Flow::load(checkpoint.file(), limits)?;
    let bytes = fs::read(checkpoint.file())?;
    resumed.save(checkpoint.file())?;
    if fs::read(checkpoint.file())? != bytes {
        return Err("checkpoint changed on reload".into());
    }
    check_state(flow, &resumed)?;
    resumed.set_threads(NonZeroUsize::new(4).unwrap())?;
    Ok(resumed)
}

fn field_bits(flow: &Flow<2>) -> impl Iterator<Item = u64> + '_ {
    let velocity = flow.velocity().faces().rows().flat_map(|(_, row)| row);
    let scalar = flow.scalar().into_iter().flat_map(|s| s.values());
    let source = flow.scalar_source().into_iter().flat_map(|s| s.values());
    let force = flow
        .body_force()
        .into_iter()
        .flat_map(|f| f.rows())
        .flat_map(|(_, row)| row);
    velocity
        .chain(scalar)
        .chain(source)
        .chain(force)
        .map(|v| v.to_bits())
}

pub fn check_state(serial: &Flow<2>, resumed: &Flow<2>) -> Result<(), Box<dyn Error>> {
    if serial.steps() != resumed.steps()
        || serial.time().to_bits() != resumed.time().to_bits()
        || serial.kinetic_energy().to_bits() != resumed.kinetic_energy().to_bits()
        || serial.velocity().layout() != resumed.velocity().layout()
        || serial.scalar().is_some() != resumed.scalar().is_some()
        || serial.body_force().is_some() != resumed.body_force().is_some()
        || serial.scalar_source().is_some() != resumed.scalar_source().is_some()
        || !field_bits(serial).eq(field_bits(resumed))
    {
        return Err(format!("restart diverged at step {}", serial.steps()).into());
    }
    Ok(())
}
