use std::{fs, path::Path};

use navier::flow::{
    Cells,
    io::{Series, SeriesError},
};

use proptest::prelude::*;

use super::*;

struct Image {
    cells: [usize; 3],
    spacing: [f64; 3],
    /// Name, components per cell, and values.
    arrays: Vec<(String, usize, Vec<f64>)>,
}

/// The value of `name` in the first tag of `xml`.
fn attribute<'a>(xml: &'a str, name: &str) -> &'a str {
    let tag = &xml[..xml.find('>').unwrap()];
    let (_, value) = tag.split_once(&format!(" {name}=\"")).unwrap();
    &value[..value.find('"').unwrap()]
}

/// The only `<tag` of `xml` and what follows it.
fn only<'a>(xml: &'a str, tag: &str) -> &'a str {
    let parts: Vec<_> = xml.split(&format!("<{tag} ")).collect();
    assert_eq!(parts.len(), 2, "{tag}");
    // With the space before the first attribute.
    &xml[xml.len() - parts[1].len() - 1..]
}

fn numbers<T: std::str::FromStr<Err: std::fmt::Debug>, const N: usize>(text: &str) -> [T; N] {
    let numbers: Vec<T> = text.split(' ').map(|n| n.parse().unwrap()).collect();
    numbers.try_into().ok().unwrap()
}

/// Reads image data as VTK would, and refuses a byte too many or too few.
fn image(path: &Path) -> Image {
    let bytes = fs::read(path).unwrap();
    let start = b"<AppendedData encoding=\"raw\">\n_";
    let end = b"\n  </AppendedData>\n</VTKFile>\n";
    let at = bytes.windows(start.len()).position(|w| w == start).unwrap();
    let xml = std::str::from_utf8(&bytes[..at]).unwrap();
    let mut data = bytes[at + start.len()..].strip_suffix(end).unwrap();

    let file = only(xml, "VTKFile");
    for (name, value) in [
        ("type", "ImageData"),
        ("version", "1.0"),
        ("byte_order", "LittleEndian"),
        ("header_type", "UInt64"),
    ] {
        assert_eq!(attribute(file, name), value);
    }
    let (whole, piece) = (only(xml, "ImageData"), only(xml, "Piece"));
    let extent = attribute(whole, "WholeExtent");
    assert_eq!(attribute(piece, "Extent"), extent);
    assert_eq!(attribute(whole, "Origin"), "0 0 0");
    let [0, nx, 0, ny, 0, nz] = numbers(extent) else {
        panic!("{extent}");
    };
    let cells: [usize; 3] = [nx, ny, nz];
    let count: usize = cells.iter().map(|&n| n.max(1)).product();
    // As many values as cells: with those of points VTK would refuse the file.
    let (_, arrays) = xml.split_once("<CellData Vectors=\"velocity\">").unwrap();
    let (arrays, rest) = arrays.split_once("</CellData>").unwrap();
    assert_eq!(rest, "\n    </Piece>\n  </ImageData>\n  ");
    let length = data.len();
    let arrays = arrays.split("<DataArray").skip(1).map(|array| {
        assert_eq!(attribute(array, "type"), "Float64");
        assert_eq!(attribute(array, "format"), "appended");
        let offset: usize = attribute(array, "offset").parse().unwrap();
        assert_eq!(offset, length - data.len());
        let components = attribute(array, "NumberOfComponents").parse().unwrap();
        let (size, rest) = data.split_first_chunk().unwrap();
        let size = usize::try_from(u64::from_le_bytes(*size)).unwrap();
        assert_eq!(size, 8 * components * count);
        let (values, rest) = rest.split_at(size);
        data = rest;
        let values = values.as_chunks().0.iter().map(|v| f64::from_le_bytes(*v));
        let name = attribute(array, "Name").to_owned();
        (name, components, values.collect())
    });
    let arrays = arrays.collect();
    assert!(data.is_empty());
    Image {
        cells,
        spacing: numbers(attribute(whole, "Spacing")),
        arrays,
    }
}

/// Distinct weights, so that no two axes can trade places.
fn linear([x, y, z]: [f64; 3]) -> f64 {
    1.0 + 2.0 * x + 30.0 * y + 500.0 * z
}

fn in_space<const D: usize, T: Copy>(values: [T; D], rest: T) -> [T; 3] {
    std::array::from_fn(|axis| values.get(axis).copied().unwrap_or(rest))
}

fn an_image_shows_the_flow<const D: usize>(directory: &Directory, cells: [usize; D]) {
    let lengths = std::array::from_fn(|axis| [0.7, 1.1, 2.3][axis]);
    let mut domain = Domain::cavity(lengths, speed(1.0)).unwrap().ends();
    domain[0] = navier::flow::Ends::Periodic;
    let domain = Domain::new(lengths, domain).unwrap();
    let flow = Flow::new(domain, cells, viscosity(0.1), noise(4)).unwrap();
    let layout = flow.velocity().layout();
    let mut field = Cells::zeros(layout).unwrap();
    // Lexicographic order, the last axis fastest.
    for (at, value) in field.values_mut().iter_mut().enumerate() {
        let mut rest = at;
        let mut index = [0; D];
        for axis in (0..D).rev() {
            (index[axis], rest) = (rest % cells[axis], rest / cells[axis]);
        }
        *value = linear(in_space(layout.cell_position(index), 0.0));
    }

    let mut twice = field.clone();
    twice
        .values_mut()
        .iter_mut()
        .for_each(|value| *value *= 2.0);

    let stem = format!("image-{D}d");
    let mut series = Series::create(&directory.0, &stem).unwrap();
    let fields = [("linear", &field), ("twice", &twice)];
    series.append(&flow, &fields).unwrap();
    let image = image(&directory.0.join(format!("{stem}_00000000.vti")));
    // One flat layer in two dimensions.
    assert_eq!(image.cells, in_space(cells, 0));
    assert_eq!(image.spacing, in_space(layout.spacing(), 1.0));
    let [
        (velocity, 3, velocities),
        (name, 1, linears),
        (other, 1, twices),
    ] = &image.arrays[..]
    else {
        panic!("three arrays");
    };
    let names = [velocity, name, other].map(String::as_str);
    assert_eq!(names, ["velocity", "linear", "twice"]);
    let doubled: Vec<_> = linears.iter().map(|value| 2.0 * value).collect();
    assert_eq!(*twices, doubled);

    let centred: [_; D] = std::array::from_fn(|axis| flow.cell_velocity(axis).unwrap());
    let [nx, ny, _] = image.cells;
    for (id, (value, velocity)) in linears.iter().zip(velocities.as_chunks().0).enumerate() {
        let index = [id % nx, id / nx % ny, id / (nx * ny)];
        let centre = std::array::from_fn(|axis| {
            let flat = axis == D;
            if flat {
                0.0
            } else {
                (index[axis] as f64 + 0.5) * image.spacing[axis]
            }
        });
        assert_eq!(*value, linear(centre));
        let own: [usize; D] = std::array::from_fn(|axis| index[axis]);
        let expected: [_; 3] = std::array::from_fn(|axis| {
            if axis == D {
                return 0.0;
            }
            let mut above = own;
            above[axis] += 1;
            // Axis 0 repeats. Nothing passes through the walls of the others.
            above[0] %= nx;
            let faces = flow.velocity().faces();
            let upper = faces.get(axis, above).unwrap_or(0.0);
            0.5 * (faces.get(axis, own).unwrap() + upper)
        });
        assert_eq!(*velocity, expected, "{index:?}");
        for (field, &sample) in centred.iter().zip(velocity) {
            assert_eq!(field.get(own).unwrap().to_bits(), sample.to_bits());
        }
    }
}

#[test]
fn an_image_holds_the_flow_at_the_centres_of_its_cells() {
    let directory = Directory::new("image");
    an_image_shows_the_flow(&directory, [4, 7]);
    an_image_shows_the_flow(&directory, [4, 3, 5]);
}

/// Time and file name of each entry of a `.pvd` file.
fn listed(path: &Path) -> Vec<(String, String)> {
    let xml = fs::read_to_string(path).unwrap();
    let start = r#"<?xml version="1.0"?>
<VTKFile type="Collection" version="0.1" byte_order="LittleEndian">
  <Collection>
"#;
    let entries = xml.strip_prefix(start).unwrap();
    let entries = entries.strip_suffix("  </Collection>\n</VTKFile>\n");
    let entries = entries.unwrap().split("<DataSet").skip(1);
    let entry = |e| {
        (
            attribute(e, "timestep").to_owned(),
            attribute(e, "file").to_owned(),
        )
    };
    entries.map(entry).collect()
}

#[test]
fn a_series_lists_exact_times_and_whole_files() {
    let directory = Directory::new("series");
    let index = directory.0.join("run.pvd");
    let domain = Domain::couette([1.0; 2], speed(1.0)).unwrap();
    let mut flow = Flow::at_rest(domain, [4, 4], viscosity(0.1)).unwrap();
    let mut series = Series::create(&directory.0, "run").unwrap();
    let expected = [0.0, 1e-7, 0.1, 0.12];
    let steps = [0, 1, 3, 4];
    for (last, time) in expected.into_iter().enumerate() {
        flow.run_until(time, TimeStep::Fixed(0.06), |_, _| {})
            .unwrap();
        assert_eq!(flow.steps(), steps[last]);
        series.append(&flow, &[]).unwrap();
        let listed = listed(&index);
        let times: Vec<f64> = listed
            .iter()
            .map(|(time, _)| time.parse().unwrap())
            .collect();
        assert_eq!(times, expected[..=last]);
        for (step, (_, file)) in steps.iter().zip(&listed) {
            assert_eq!(*file, format!("run_{step:08}.vti"));
            assert_eq!(image(&directory.0.join(file)).cells, [4, 4, 0]);
        }
    }
    let times: Vec<_> = listed(&index).into_iter().map(|(time, _)| time).collect();
    assert_eq!(times, ["0.0", "1e-7", "0.1", "0.12"]);

    // Another flow, whose first step ends later, would take the place of a file.
    let mut slow = Flow::at_rest(domain, [4, 4], viscosity(0.1)).unwrap();
    slow.step(TimeStep::Fixed(0.13)).unwrap();
    let refused = series.append(&slow, &[]).unwrap_err();
    assert!(matches!(refused, SeriesError::Step(1)));
}

#[test]
fn a_refused_snapshot_touches_no_file_and_no_state() {
    let directory = Directory::new("refused-series");
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let at_rest = |cells| Flow::at_rest(domain, cells, viscosity(0.1)).unwrap();
    let mut flow = at_rest([4, 4]);
    let mut series = Series::create(&directory.0, "run").unwrap();
    let pressure = flow.pressure().unwrap();
    let wide = Domain::periodic([1.0, 2.0]).unwrap();
    let wide = Flow::at_rest(wide, [4, 4], viscosity(0.1)).unwrap();
    let foreign = [&at_rest([4, 5]), &wide].map(|flow| flow.pressure().unwrap());
    assert_eq!(directory.names(), ["run.pvd"]);
    assert!(listed(&directory.0.join("run.pvd")).is_empty());

    let mut refused = |flow: &Flow<2>, fields: &[(&str, &Cells<2>)]| {
        let before = directory.names();
        let error = series.append(flow, fields).unwrap_err();
        assert_eq!(directory.names(), before);
        error
    };
    for name in [
        "", "a<b", "a>b", "a&b", "a\"b", "a'b", "a\nb", "\u{fffe}", "\u{ffff}",
    ] {
        let error = refused(&flow, &[(name, &pressure)]);
        assert!(matches!(error, SeriesError::Name(refused) if refused == name));
    }
    for fields in [&["velocity"][..], &["p", "q", "p"]] {
        let named: Vec<_> = fields.iter().map(|&name| (name, &pressure)).collect();
        let error = refused(&flow, &named);
        assert!(matches!(error, SeriesError::Duplicate(name) if name == fields[0]));
    }
    for foreign in &foreign {
        let error = refused(&flow, &[("p", &pressure), ("q", foreign)]);
        assert!(matches!(error, SeriesError::Layout(name) if name == "q"));
    }

    series.append(&flow, &[("ω z", &pressure)]).unwrap();
    let mut refused = |flow: &Flow<2>| {
        let before = directory.names();
        let error = series.append(flow, &[]).unwrap_err();
        assert_eq!(directory.names(), before);
        error
    };
    assert!(matches!(refused(&flow), SeriesError::Step(0)));
    flow.step(TimeStep::Fixed(0.01)).unwrap();
    series.append(&flow, &[]).unwrap();
    // Another flow takes two steps and is still no further.
    for (dt, reached) in [(0.005, 0.01), (0.002, 0.004)] {
        let mut late = at_rest([4, 4]);
        for _ in 0..2 {
            late.step(TimeStep::Fixed(dt)).unwrap();
        }
        let error = series.append(&late, &[]).unwrap_err();
        assert!(matches!(error, SeriesError::Time { last: 0.01, time } if time == reached));
    }
    let names = ["run.pvd", "run_00000000.vti", "run_00000001.vti"];
    assert_eq!(directory.names(), names);
}

#[test]
fn a_fresh_series_checks_names_before_creation_and_never_reuses_a_directory() {
    let parent = Directory::new("fresh");
    let path = parent.0.join("layers");
    for stem in ["", "../run", "~NaV0001", "a:b", "a/b", "a\0b"] {
        assert!(matches!(
            Series::in_new_directory(&path, stem),
            Err(SeriesError::Stem(_))
        ));
        assert!(!path.exists());
    }
    assert!(Series::in_new_directory(path.join("missing"), "run").is_err());
    assert!(!path.exists());
    fs::create_dir(&path).unwrap();
    assert!(Series::in_new_directory(&path, "run").is_err());
    fs::remove_dir(&path).unwrap();
    let mut series = Series::in_new_directory(&path, "run").unwrap();
    let flow = Flow::at_rest(Domain::periodic([1.0; 2]).unwrap(), [3; 2], Viscosity::ZERO).unwrap();
    series.append(&flow, &[]).unwrap();
    let index = path.join("run.pvd");
    let previous = fs::read(&index).unwrap();
    assert!(Series::in_new_directory(&path, "another").is_err());
    assert!(!path.join("another.pvd").exists());
    assert_eq!(fs::read(index).unwrap(), previous);
}

proptest! {
    #[test]
    fn refused_stems_leave_the_directory_available_for_a_valid_series(
        prefix in "~[Nn][Aa][Vv]",
        suffix in "[a-zA-Z0-9_ .β-]{0,20}",
        forbidden in prop::sample::select(vec![
            '/', '\\', ':', '\0', '\n', '\u{85}', '<', '>', '&', '"', '\'', '\u{fffe}', '\u{ffff}',
        ]),
    ) {
        let parent = Directory::new("series");
        let path = parent.0.join("trial");
        for stem in [format!("{prefix}{suffix}"), format!("run{forbidden}{suffix}")] {
            for refused in [
                Series::in_new_directory(&path, &stem),
                Series::create(&parent.0, &stem),
            ] {
                prop_assert!(matches!(refused, Err(SeriesError::Stem(name)) if name == stem));
            }
            prop_assert!(parent.names().is_empty());
        }

        // The temporary-file prefix is ordinary text inside a name.
        let stem = format!("run{prefix}{suffix}");
        let mut series = Series::in_new_directory(&path, &stem).unwrap();
        let flow = Flow::at_rest(Domain::periodic([1.0; 2]).unwrap(), [3; 2], Viscosity::ZERO).unwrap();
        series.append(&flow, &[]).unwrap();
        let entries = listed(&path.join(format!("{stem}.pvd")));
        prop_assert_eq!(entries.len(), 1);
        prop_assert_eq!(&entries[0].1, &format!("{stem}_00000000.vti"));
        prop_assert!(path.join(&entries[0].1).is_file());
    }
}

#[test]
fn a_stem_must_be_a_plain_file_name() {
    let directory = Directory::new("stems");
    for stem in [
        "", ".", "..", "~nav", "~NaV0001", "a/b", "/a", "a/", "../a", "a\\b", "a:b", "a\"b", "a\0b",
    ] {
        let refused = Series::create(&directory.0, stem).unwrap_err();
        assert!(matches!(refused, SeriesError::Stem(refused) if refused == stem));
    }
    assert!(directory.names().is_empty());
    let stems = ["..a", "a b", "a.b", "a", "été"];
    for stem in stems {
        Series::create(&directory.0, stem).unwrap();
    }
    assert_eq!(directory.names(), stems.map(|stem| format!("{stem}.pvd")));
}

/// ParaView would read a later snapshot with the extent of the first.
#[test]
fn a_series_keeps_to_one_grid() {
    let directory = Directory::new("grids");
    fn later<const D: usize>(lengths: [f64; D], cells: [usize; D]) -> Flow<D> {
        let domain = Domain::periodic(lengths).unwrap();
        let mut flow = Flow::at_rest(domain, cells, viscosity(0.1)).unwrap();
        flow.step(TimeStep::Fixed(0.01)).unwrap();
        flow
    }
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let first = Flow::at_rest(domain, [4, 4], viscosity(0.1)).unwrap();
    let mut series = Series::create(&directory.0, "run").unwrap();
    // A snapshot that is not listed does not count.
    let index = directory.0.join("run.pvd");
    fs::remove_file(&index).unwrap();
    fs::create_dir(&index).unwrap();
    series.append(&later([1.0; 2], [3, 3]), &[]).unwrap_err();
    fs::remove_dir(&index).unwrap();
    series.append(&first, &[]).unwrap();
    let before = fs::read(&index).unwrap();
    for refused in [
        series.append(&later([1.0; 2], [3, 3]), &[]),
        series.append(&later([1.0; 2], [4, 5]), &[]),
        series.append(&later([1.0, 2.0], [4, 4]), &[]),
        series.append(&later([1.0; 3], [4, 4, 4]), &[]),
    ] {
        assert!(matches!(refused, Err(SeriesError::Grid)));
    }
    assert_eq!(fs::read(&index).unwrap(), before);
    series.append(&later([1.0; 2], [4, 4]), &[]).unwrap();
    assert_eq!(listed(&index).len(), 2);
}

/// Its list would name snapshots of the new one under the old times.
#[test]
fn an_older_series_with_the_same_stem_stays_as_it_was() {
    let directory = Directory::new("older");
    let domain = Domain::couette([1.0; 2], speed(1.0)).unwrap();
    let mut flow = Flow::at_rest(domain, [4, 4], viscosity(0.1)).unwrap();
    flow.step(TimeStep::Fixed(0.01)).unwrap();
    let mut series = Series::create(&directory.0, "run").unwrap();
    series.append(&flow, &[]).unwrap();
    let files = || {
        directory
            .names()
            .into_iter()
            .map(|name| fs::read(directory.0.join(name)))
    };
    let before: Vec<_> = files().map(Result::unwrap).collect();
    let refused = Series::create(&directory.0, "run").unwrap_err();
    let SeriesError::Write { path, source } = refused else {
        panic!("{refused:?}");
    };
    assert_eq!(path, directory.0.join("run.pvd"));
    assert_eq!(source.kind(), std::io::ErrorKind::AlreadyExists);
    assert!(files().map(Result::unwrap).eq(before));
    // The older one goes on.
    flow.step(TimeStep::Fixed(0.01)).unwrap();
    series.append(&flow, &[]).unwrap();
    assert_eq!(listed(&directory.0.join("run.pvd")).len(), 2);
}

/// Or it would replace the files of another run, and list some that are not there.
#[cfg(unix)]
#[test]
fn a_series_stays_in_its_directory_when_a_link_to_it_moves() {
    use std::os::unix::fs::symlink;

    let directory = Directory::new("linked");
    let [first, second, latest] = ["1", "2", "latest"].map(|name| directory.0.join(name));
    fs::create_dir(&first).unwrap();
    fs::create_dir(&second).unwrap();
    symlink(&first, &latest).unwrap();
    let domain = Domain::couette([1.0; 2], speed(1.0)).unwrap();
    let mut flow = Flow::at_rest(domain, [4, 4], viscosity(0.1)).unwrap();
    let mut series = Series::create(&latest, "run").unwrap();
    series.append(&flow, &[]).unwrap();

    fs::remove_file(&latest).unwrap();
    symlink(&second, &latest).unwrap();
    let theirs = ["run.pvd", "run_00000001.vti"].map(|name| second.join(name));
    for file in &theirs {
        fs::write(file, b"theirs").unwrap();
    }
    flow.step(TimeStep::Fixed(0.01)).unwrap();
    series.append(&flow, &[]).unwrap();
    assert!(
        theirs
            .iter()
            .all(|file| fs::read(file).unwrap() == b"theirs")
    );
    assert_eq!(fs::read_dir(&second).unwrap().count(), theirs.len());
    let files = listed(&first.join("run.pvd"));
    assert_eq!(files.len(), 2);
    for (_, file) in files {
        assert_eq!(image(&first.join(file)).cells, [4, 4, 0]);
    }
}

#[test]
fn a_snapshot_that_cannot_be_written_is_not_listed_and_can_be_retried() {
    let directory = Directory::new("unwritable");
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [3, 3], viscosity(0.1)).unwrap();
    let inner = directory.0.join("inner");
    let at = |name: &str, error: SeriesError| {
        assert!(matches!(error, SeriesError::Write { path, .. } if path == inner.join(name)));
    };
    let missing = Series::create(&inner, "run").unwrap_err();
    assert!(matches!(missing, SeriesError::Directory { path, .. } if path == inner));
    assert!(directory.names().is_empty());
    fs::create_dir(&inner).unwrap();
    let mut series = Series::create(&inner, "run").unwrap();
    // A directory in the place of a file.
    let [snapshot, index] = ["run_00000000.vti", "run.pvd"].map(|name| inner.join(name));
    fs::create_dir(&snapshot).unwrap();
    at("run_00000000.vti", series.append(&flow, &[]).unwrap_err());
    fs::remove_dir(&snapshot).unwrap();
    assert!(listed(&index).is_empty());
    // The snapshot is whole now, but the list of files cannot take its place.
    fs::remove_file(&index).unwrap();
    fs::create_dir(&index).unwrap();
    at("run.pvd", series.append(&flow, &[]).unwrap_err());
    fs::remove_dir(&index).unwrap();
    series.append(&flow, &[]).unwrap();
    assert_eq!(listed(&inner.join("run.pvd")).len(), 1);
    assert_eq!(fs::read_dir(&inner).unwrap().count(), 2);
}
