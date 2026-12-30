use std::{array::from_fn, fs, path::Path};

use max::Axis;
use max::field::{
    Domain, Ends, Initial, Maxwell, Medium, Setup,
    io::{Series, SeriesError},
};

use crate::{Directory, Function, driven, setup, still, uniform};

struct Image {
    cells: [usize; 3],
    spacing: [f64; 3],
    /// Name and a vector for each cell.
    arrays: Vec<(String, Vec<[f64; 3]>)>,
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
    // As many vectors as cells: with those of points VTK would refuse the file.
    let (_, arrays) = xml.split_once("<CellData Vectors=\"E\">").unwrap();
    let (arrays, rest) = arrays.split_once("</CellData>").unwrap();
    assert_eq!(rest, "\n    </Piece>\n  </ImageData>\n  ");
    let length = data.len();
    let arrays = arrays.split("<DataArray").skip(1).map(|array| {
        assert_eq!(attribute(array, "type"), "Float64");
        assert_eq!(attribute(array, "format"), "appended");
        assert_eq!(attribute(array, "NumberOfComponents"), "3");
        let offset: usize = attribute(array, "offset").parse().unwrap();
        assert_eq!(offset, length - data.len());
        let (size, rest) = data.split_first_chunk().unwrap();
        let size = usize::try_from(u64::from_le_bytes(*size)).unwrap();
        assert_eq!(size, 24 * count);
        let (values, rest) = rest.split_at(size);
        data = rest;
        let values = values.as_chunks().0.iter().copied().map(f64::from_le_bytes);
        let values: Vec<f64> = values.collect();
        (
            attribute(array, "Name").to_owned(),
            values.as_chunks().0.to_vec(),
        )
    });
    let arrays = arrays.collect();
    assert!(data.is_empty());
    Image {
        cells,
        spacing: numbers(attribute(whole, "Spacing")),
        arrays,
    }
}

/// Of the position of a cell.
type Media<const D: usize> = fn([f64; D]) -> Medium;

/// A conductivity that differs from cell to cell.
fn metal<const D: usize>(x: [f64; D]) -> Medium {
    let conductivity = x.iter().rev().fold(0.1, |sum, x| 0.3 * sum + x);
    crate::medium().with_conductivity(conductivity).unwrap()
}

fn an_image_shows_the_fields<const D: usize>(
    make: fn(&Setup<D>, Media<D>) -> Maxwell<D>,
    cells: [usize; D],
) {
    let directory = Directory::new("image");
    for (case, media) in [uniform as Media<D>, metal].into_iter().enumerate() {
        let kinds = [Ends::Periodic, Ends::Conducting, Ends::Open];
        for shift in 0..3 {
            let domain = Domain::new(
                from_fn(|b| [0.7, 1.1, 2.3][b]),
                from_fn(|b| kinds[(b + shift) % 3]),
            );
            let mut solver = make(&setup(domain, cells), media);
            for _ in 0..3 {
                solver.step().unwrap();
            }
            let stem = format!("image-{case}{shift}");
            let mut series = Series::create(&directory.0, &stem).unwrap();
            series.append(&solver).unwrap();
            let image = image(&directory.0.join(format!("{stem}_00000003.vti")));

            // One flat layer in two dimensions.
            assert_eq!(image.cells, from_fn(|b| cells.get(b).copied().unwrap_or(0)));
            let spacing = |b: usize| solver.setup().domain().lengths[b] / cells[b] as f64;
            assert_eq!(image.spacing[..D], from_fn::<_, D, _>(spacing));
            let names: Vec<_> = image.arrays.iter().map(|(name, _)| name.as_str()).collect();
            assert_eq!(names, &["E", "B", "J"][..2 + case]);

            for (id, at) in columns(cells).enumerate() {
                let step = |b: usize, up: usize| {
                    let mut next = at;
                    if b < D {
                        next[b] += up;
                        if domain.ends[b] == Ends::Periodic {
                            next[b] %= cells[b];
                        }
                    }
                    next
                };
                // Zero in walls, which have no edges and faces to read.
                let electric = from_fn(|a| {
                    let [p, q] = [(a + 1) % 3, (a + 2) % 3];
                    let edges = [[0, 0], [0, 1], [1, 0], [1, 1]].map(|[i, j]| {
                        let mut edge = step(p, i);
                        if q < D {
                            edge[q] = step(q, j)[q];
                        }
                        solver.electric(Axis::ALL[a], edge).unwrap_or(0.0)
                    });
                    edges.iter().sum::<f64>() / 4.0
                });
                let induction = from_fn(|a| {
                    let faces = [0, 1].map(|up| solver.induction(Axis::ALL[a], step(a, up)));
                    faces.map(|b| b.unwrap_or(0.0)).iter().sum::<f64>() / 2.0
                });
                let centre = from_fn(|b| (at[b] as f64 + 0.5) * spacing(b));
                let density = electric.map(|e: f64| media(centre).conductivity() * e);
                let expected: [[f64; 3]; 3] = [electric, induction, density];
                for ((name, vectors), expected) in image.arrays.iter().zip(expected) {
                    for (found, expected) in vectors[id].iter().zip(expected) {
                        let error = (found - expected).abs();
                        assert!(error < 1e-13, "{name} {at:?}: {found} {expected}");
                    }
                }
            }
        }
    }
}

/// Every index below `cells`, the first axis fastest.
fn columns<const D: usize>(cells: [usize; D]) -> impl Iterator<Item = [usize; D]> {
    (0..cells.iter().product()).map(move |mut n: usize| cells.map(|c| (n % c, n /= c).0))
}

/// Both fields differ widely between neighbours.
fn rough<const D: usize>() -> Initial<Function<D>, Function<D>> {
    fn wild<const D: usize>(axis: usize, position: [f64; D]) -> f64 {
        let phase = position.iter().fold(axis as f64, |sum, x| 7.0 * sum + x);
        (1e3 * phase).sin()
    }
    Initial {
        electric: |axis: Axis, x| wild(axis.index(), x),
        potential: |axis: Axis, position| 0.1 * wild(axis.index() + 3, position),
    }
}

#[test]
fn an_image_holds_the_fields_at_the_centres_of_its_cells() {
    an_image_shows_the_fields(|s, m| Maxwell::new(s, m, rough()).unwrap(), [4, 3, 5]);
    an_image_shows_the_fields(|s, m| Maxwell::tm(s, m, rough()).unwrap(), [4, 7]);
    an_image_shows_the_fields(|s, m| Maxwell::te(s, m, rough()).unwrap(), [4, 7]);
}

/// Time and file name of each entry of a `.pvd` file.
fn listed(path: &Path) -> Vec<(f64, String)> {
    let xml = fs::read_to_string(path).unwrap();
    let start = r#"<?xml version="1.0"?>
<VTKFile type="Collection" version="0.1" byte_order="LittleEndian">
  <Collection>
"#;
    let entries = xml.strip_prefix(start).unwrap();
    let entries = entries.strip_suffix("  </Collection>\n</VTKFile>\n");
    let entries = entries.unwrap().split("<DataSet").skip(1);
    let entry = |e| {
        let time = attribute(e, "timestep").parse().unwrap();
        (time, attribute(e, "file").to_owned())
    };
    entries.map(entry).collect()
}

#[test]
fn a_series_lists_its_snapshots_with_their_times() {
    let directory = Directory::new("series");
    let wave = driven(|_, [x, y]: [f64; 2]| (7.0 * x + y).sin());
    let square = setup(Domain::periodic([1.0; 2]), [4; 2]);
    let mut solver = Maxwell::tm(&square, uniform, wave).unwrap();
    let mut series = Series::create(&directory.0, "wave").unwrap();
    let list = directory.0.join("wave.pvd");
    assert!(listed(&list).is_empty());

    let mut expected = Vec::new();
    for _ in 0..3 {
        series.append(&solver).unwrap();
        expected.push((solver.time(), format!("wave_{:08}.vti", solver.steps())));
        assert_eq!(listed(&list), expected);
        // The same step again is no news.
        let refused = series.append(&solver).unwrap_err();
        assert!(matches!(refused, SeriesError::Order { step, .. } if step == solver.steps()));
        for _ in 0..5 {
            solver.step().unwrap();
        }
    }
    let other = setup(Domain::periodic([1.0, 2.0]), [4; 2]);
    let mut other = Maxwell::tm(&other, uniform, still()).unwrap();
    while other.time() <= solver.time() {
        other.step().unwrap();
    }
    assert!(matches!(series.append(&other), Err(SeriesError::Grid)));
    // What was refused left no trace.
    assert_eq!(listed(&list), expected);
    let names = [
        "wave.pvd",
        "wave_00000000.vti",
        "wave_00000005.vti",
        "wave_00000010.vti",
    ];
    assert_eq!(directory.names(), names);
}

#[test]
fn a_snapshot_that_could_not_be_listed_can_be_appended_again() {
    let directory = Directory::new("again");
    let square = setup(Domain::periodic([1.0; 2]), [4; 2]);
    let solver = Maxwell::tm(&square, uniform, rough()).unwrap();
    let mut series = Series::create(&directory.0, "wave").unwrap();
    // No file takes the place of a directory.
    let list = directory.0.join("wave.pvd");
    fs::remove_file(&list).unwrap();
    fs::create_dir(&list).unwrap();
    let refused = series.append(&solver).unwrap_err();
    assert!(matches!(refused, SeriesError::Write { path, .. } if path.ends_with("wave.pvd")));
    let names = ["wave.pvd", "wave_00000000.vti"];
    assert_eq!(directory.names(), names);
    let shown = fs::read(directory.0.join(names[1])).unwrap();

    fs::remove_dir(&list).unwrap();
    series.append(&solver).unwrap();
    assert_eq!(listed(&list), [(0.0, names[1].to_owned())]);
    assert_eq!(directory.names(), names);
    assert_eq!(fs::read(directory.0.join(names[1])).unwrap(), shown);
}

#[test]
fn a_series_starts_only_where_none_was_and_under_a_plain_name() {
    let directory = Directory::new("start");
    Series::create(&directory.0, "one").unwrap();
    let refused = Series::create(&directory.0, "one").unwrap_err();
    assert!(matches!(refused, SeriesError::Write { .. }));
    let missing = Series::create(directory.0.join("missing"), "one").unwrap_err();
    assert!(matches!(missing, SeriesError::Directory { .. }));
    for stem in [
        "", ".", "..", "a/b", "a/", "a\\b", "a:b", "a&b", "a\"", "a\n",
    ] {
        let refused = Series::create(&directory.0, stem).unwrap_err();
        assert!(matches!(refused, SeriesError::Stem(_)), "{stem:?}");
    }
    assert_eq!(directory.names(), ["one.pvd"]);
}
