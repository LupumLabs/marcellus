//! Check the shader interface the host will actually bind.
use fusion::render::SHEET_WGSL;
use naga::{
    AddressSpace, ArraySize, Module, Scalar, ShaderStage, StorageAccess, TypeInner, VectorSize,
    valid::{Capabilities, ValidationFlags, Validator},
};

fn validate(source: &str) -> Module {
    let module = naga::front::wgsl::parse_str(source)
        .unwrap_or_else(|e| panic!("{}", e.emit_to_string(source)));
    Validator::new(ValidationFlags::all(), Capabilities::empty())
        .validate(&module)
        .unwrap();
    module
}

#[test]
fn sheet_matches_four_read_only_arrays_and_the_plane_uniform() {
    let module = validate(SHEET_WGSL);
    let entries: Vec<_> = module
        .entry_points
        .iter()
        .map(|e| (e.name.as_str(), e.stage))
        .collect();
    assert_eq!(
        entries,
        [
            ("sheet_vertex", ShaderStage::Vertex),
            ("sheet_fragment", ShaderStage::Fragment)
        ]
    );
    let mut bindings: Vec<_> = module
        .global_variables
        .iter()
        .filter_map(|(_, v)| v.binding.as_ref().map(|b| (b.binding, b.group, v)))
        .collect();
    bindings.sort_unstable_by_key(|entry| entry.0);
    assert_eq!(bindings.len(), 5);
    for (index, name) in ["axial", "potential", "increments", "levels", "plane"]
        .into_iter()
        .enumerate()
    {
        let (binding, group, v) = bindings[index];
        assert_eq!(
            (group, binding, v.name.as_deref()),
            (0, index as u32, Some(name))
        );
        let ty = &module.types[v.ty].inner;
        if index < 4 {
            assert_eq!(
                v.space,
                AddressSpace::Storage {
                    access: StorageAccess::LOAD
                }
            );
            let TypeInner::Array {
                base,
                size: ArraySize::Dynamic,
                stride: 4,
            } = ty
            else {
                panic!("bad storage array {ty:?}")
            };
            assert_eq!(module.types[*base].inner, TypeInner::Scalar(Scalar::F32));
        } else {
            assert_eq!(v.space, AddressSpace::Uniform);
            let TypeInner::Struct { members, span: 32 } = ty else {
                panic!("bad uniform {ty:?}")
            };
            let expected = [
                (
                    "cells",
                    0,
                    TypeInner::Vector {
                        size: VectorSize::Bi,
                        scalar: Scalar::U32,
                    },
                ),
                ("layers", 8, TypeInner::Scalar(Scalar::U32)),
                ("level_count", 12, TypeInner::Scalar(Scalar::U32)),
                ("limit", 16, TypeInner::Scalar(Scalar::F32)),
                ("emphasized", 20, TypeInner::Scalar(Scalar::U32)),
                ("step_count", 24, TypeInner::Scalar(Scalar::U32)),
                ("padding", 28, TypeInner::Scalar(Scalar::U32)),
            ];
            assert_eq!(members.len(), expected.len());
            for (m, (key, offset, ty)) in members.iter().zip(expected) {
                assert_eq!(
                    (m.name.as_deref(), m.offset, &module.types[m.ty].inner),
                    (Some(key), offset, &ty)
                );
            }
        }
    }
}

fn geometry_program(source: &str, pass: &str, attributes: &[TypeInner]) {
    let module = validate(source);
    let vertex = module
        .entry_points
        .iter()
        .find(|e| e.stage == ShaderStage::Vertex)
        .unwrap();
    let fragment = module
        .entry_points
        .iter()
        .find(|e| e.stage == ShaderStage::Fragment)
        .unwrap();
    assert_eq!(vertex.name, format!("{pass}_vertex"));
    assert_eq!(fragment.name, format!("{pass}_fragment"));
    let xyz = TypeInner::Vector {
        size: VectorSize::Tri,
        scalar: Scalar::F32,
    };
    let inputs = &vertex.function.arguments;
    assert_eq!(inputs.len(), attributes.len() + 1);
    for (location, expected) in core::iter::once(&xyz).chain(attributes).enumerate() {
        let argument = &inputs[location];
        assert_eq!(&module.types[argument.ty].inner, expected);
        let Some(naga::Binding::Location { location: slot, .. }) = argument.binding.as_ref() else {
            panic!("expected vertex input")
        };
        assert_eq!(*slot, location as u32);
    }
    let bound: Vec<_> = module
        .global_variables
        .iter()
        .filter(|(_, v)| v.binding.is_some())
        .collect();
    assert_eq!(bound.len(), 1);
    let (_, uniform) = bound[0];
    assert_eq!(uniform.space, AddressSpace::Uniform);
    assert_eq!(
        uniform.binding.as_ref().unwrap(),
        &naga::ResourceBinding {
            group: 0,
            binding: 0
        }
    );
    let TypeInner::Struct { members, span: 64 } = &module.types[uniform.ty].inner else {
        panic!("expected camera")
    };
    assert_eq!(members.len(), 4);
    for (slot, key) in ["right", "up", "eye", "style"].into_iter().enumerate() {
        let m = &members[slot];
        assert_eq!((m.offset, m.name.as_deref()), (16 * slot as u32, Some(key)));
        assert_eq!(
            module.types[m.ty].inner,
            TypeInner::Vector {
                size: VectorSize::Quad,
                scalar: Scalar::F32
            }
        );
    }
}

#[test]
fn marching_tetrahedra_uses_triangles_with_normals_and_scalar_tint() {
    geometry_program(
        fusion::render::SHELL_WGSL,
        "shell",
        &[
            TypeInner::Vector {
                size: VectorSize::Tri,
                scalar: Scalar::F32,
            },
            TypeInner::Scalar(Scalar::F32),
        ],
    );
}

#[test]
fn ribbon_uses_expanded_positions_and_four_display_coordinates() {
    geometry_program(
        fusion::render::RIBBON_WGSL,
        "ribbon",
        &[TypeInner::Vector {
            size: VectorSize::Quad,
            scalar: Scalar::F32,
        }],
    );
}

#[test]
fn volume_uses_five_bindings_and_one_compute_tile() {
    let module = validate(fusion::render::VOLUME_WGSL);
    let [entry] = module.entry_points.as_slice() else {
        panic!("one compute entry")
    };
    assert_eq!(entry.stage, ShaderStage::Compute);
    assert_eq!(entry.workgroup_size, [8, 8, 1]);
    assert_eq!(entry.name, "volume");
    let mut slots = module
        .global_variables
        .iter()
        .filter_map(|(_, v)| v.binding.as_ref().map(|b| (b.group, b.binding, v)))
        .collect::<Vec<_>>();
    slots.sort_by_key(|e| e.1);
    assert_eq!(slots.len(), 5);
    for (slot, (name, stride)) in [
        ("medium", 48),
        ("samples", 8),
        ("bricks", 8),
        ("sights", 32),
        ("pixels", 48),
    ]
    .into_iter()
    .enumerate()
    {
        let (group, binding, variable) = slots[slot];
        assert_eq!(
            (group, binding, variable.name.as_deref()),
            (0, slot as u32, Some(name))
        );
        let ty = &module.types[variable.ty].inner;
        if slot == 0 {
            assert_eq!(variable.space, AddressSpace::Uniform);
            assert!(matches!(ty, TypeInner::Struct { span: 48, .. }));
        } else {
            let access = if slot == 4 {
                StorageAccess::LOAD | StorageAccess::STORE
            } else {
                StorageAccess::LOAD
            };
            assert_eq!(variable.space, AddressSpace::Storage { access });
            let TypeInner::Array {
                size: ArraySize::Dynamic,
                stride: actual,
                ..
            } = ty
            else {
                panic!("storage array")
            };
            assert_eq!(*actual, stride);
        }
    }
}
