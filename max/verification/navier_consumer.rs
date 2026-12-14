use max::{Axis, Circuit, Face, Inputs, Limits, Node};
use navier::cartesian::{Axis as NavierAxis, Boundary, Grid2, GridLimits};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let grid = Grid2::new([3, 2], [0.75, 1.0], [Boundary::Periodic, Boundary::Insulated], GridLimits { cells:6, faces:20 })?;
    let depth = 1.0;
    let [dx, dy] = grid.spacing();
    let faces: Vec<_> = grid.faces().map(|f| {
        let (axis, distance, area) = match f.axis() {
            NavierAxis::X => (Axis::X, dx, dy * depth),
            NavierAxis::Y => (Axis::Y, dy, dx * depth),
        };
        Face { tail: Node::Cell(f.tail()), head: Node::Cell(f.head()), axis, distance, area, conductivity: 3.0 }
    }).collect();
    let circuit = Circuit::new(vec![grid.cell_area()*depth; grid.cells()], 0, faces, Limits { cells:6, electrodes:0, faces:20 })?;
    let velocity = vec![[0.0, 1.0, 0.0];grid.face_count()];
    let induction = vec![[0.0, 0.0, 2.0];grid.face_count()];
    let potential = vec![0.0;grid.cells()];
    let state = circuit.evaluate(Inputs { cell_potential:&potential, electrode_potential:&[], velocity:&velocity, magnetic_induction:&induction })?;
    state.check_steady(1e-12)?;
    assert_eq!(state.faces().len(),grid.face_count());
    for (source, result) in grid.faces().zip(state.faces()) {
        match source.axis() {
            NavierAxis::X => { assert_eq!(result.current(),3.0); assert_eq!(result.lorentz_force(),[0.0,-1.5,0.0]); }
            NavierAxis::Y => assert_eq!(result.current(),0.0),
        }
    }
    assert_eq!(state.power().electrical_power(),0.0);
    assert_eq!(state.power().ohmic_heat(),9.0);
    assert_eq!(state.power().mechanical_power(),-9.0);
    println!("Navier Grid2: {} cells, {} faces; Max continuity and -9 W/+9 W work/heat verified",grid.cells(),grid.face_count());
    Ok(())
}
