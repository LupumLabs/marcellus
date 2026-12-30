//! Device provisioning shared by training and inference.

/// The CPU device used for host runs, with gradient recording disabled.
#[cfg(any(test, feature = "ndarray"))]
#[allow(deprecated)] // Keep NdArray numerics until another CPU backend qualifies.
pub fn cpu_device() -> burn::tensor::Device {
    burn::tensor::Device::ndarray()
}

#[cfg(feature = "wgpu")]
pub use gpu::{metal_device, wgpu_device};

#[cfg(feature = "wgpu")]
mod gpu {
    use std::ffi::OsString;
    use std::sync::Mutex;

    use burn::tensor::Device;
    use burn::tensor::wgpu::{WgpuInitError, wgpu};
    use helena::{Error, Result};

    #[derive(Default, PartialEq, Eq)]
    struct Selection {
        adapter: Option<OsString>,
        tasks: Option<OsString>,
    }

    impl Selection {
        fn task_limit(&self) -> Result<usize> {
            // CubeCL 0.11.4 reserves one pointer per task per stream. Even at
            // u8::MAX streams this caps the initial table below 2 MiB on 64-bit.
            let Some(value) = &self.tasks else {
                return Ok(32); // CubeCL's default in both debug and release.
            };
            value
                .to_str()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|n| (1..=1024).contains(n))
                .ok_or_else(|| {
                    Error::Unsupported(
                        "CUBECL_WGPU_MAX_TASKS must be an integer from 1 through 1024".into(),
                    )
                })
        }

        fn current() -> Self {
            Self {
                adapter: std::env::var_os("CUBECL_WGPU_DEFAULT_DEVICE"),
                tasks: std::env::var_os("CUBECL_WGPU_MAX_TASKS"),
            }
        }
    }

    #[derive(Clone)]
    struct Runtime {
        device: Device,
        backend: wgpu::Backend,
        adapter: wgpu::DeviceType,
    }

    impl Runtime {
        fn open(tasks: usize) -> Result<Self> {
            // Let CubeCL select the adapter, including HighPerformance by default.
            // Its setup describes the exact registration used by tensor operations.
            let options = Device::wgpu_options().tasks_max(tasks);
            let (device, setup) = options.init_with_setup().map_err(|err| {
                let reason = match err {
                    WgpuInitError::InvalidConfiguration { .. } =>
                        "invalid WGPU configuration, check CUBECL_WGPU_DEFAULT_DEVICE and CUBECL_WGPU_MAX_TASKS",
                    WgpuInitError::AdapterUnavailable { .. } =>
                        "WGPU adapter unavailable, check CUBECL_WGPU_DEFAULT_DEVICE",
                    WgpuInitError::UnsupportedGraphicsApi { .. } => "WGPU graphics API unavailable",
                    WgpuInitError::RequestDevice { .. } => "WGPU driver rejected the device request",
                    WgpuInitError::Registration { .. } => "WGPU runtime registration failed",
                    _ => "WGPU device initialization failed",
                };
                Error::Unsupported(reason.into())
            })?;
            Ok(Self {
                device,
                backend: setup.backend,
                adapter: setup.adapter.get_info().device_type,
            })
        }

        fn require_metal(self) -> Result<Device> {
            if self.backend != wgpu::Backend::Metal
                || !matches!(
                    self.adapter,
                    wgpu::DeviceType::DiscreteGpu | wgpu::DeviceType::IntegratedGpu
                )
            {
                return Err(Error::Unsupported(format!(
                    "Metal qualification requires a hardware GPU, selected {:?} on {:?}",
                    self.adapter, self.backend,
                )));
            }
            Ok(self.device)
        }
    }

    /// Reuse the process's WGPU device without gradient recording.
    ///
    /// `CUBECL_WGPU_DEFAULT_DEVICE` selects the adapter. Set `CUBECL_WGPU_MAX_TASKS`
    /// to an integer from 1 through 1024 before first use (default 32).
    /// A failed acquisition can be retried. Changing either setting after the
    /// first successful registration requires a new process.
    pub fn wgpu_device() -> Result<Device> {
        Ok(runtime()?.device)
    }

    /// Resolve the same WGPU registration, requiring an actual Metal GPU.
    ///
    /// Use this when a measurement will be reported as Metal.
    pub fn metal_device() -> Result<Device> {
        runtime()?.require_metal()
    }

    fn runtime() -> Result<Runtime> {
        static ACTIVE: Mutex<Option<(Selection, Runtime)>> = Mutex::new(None);

        register(&ACTIVE, Selection::current(), Runtime::open)
    }

    fn register(
        cache: &Mutex<Option<(Selection, Runtime)>>,
        selection: Selection,
        open: impl FnOnce(usize) -> Result<Runtime>,
    ) -> Result<Runtime> {
        let tasks = selection.task_limit()?;
        // CubeCL permits a single registration per selector. Hold the lock
        // across acquisition so no competing caller opens a second device.
        let mut active = cache
            .lock()
            .map_err(|_| Error::Unsupported("WGPU initialization was interrupted".into()))?;
        if let Some((current, runtime)) = active.as_ref() {
            if current != &selection {
                return Err(Error::Unsupported(
                    "WGPU configuration changed after initialization".into(),
                ));
            }
            return Ok(runtime.clone());
        }
        let runtime = open(tasks)?;
        *active = Some((selection, runtime.clone()));
        Ok(runtime)
    }

    #[cfg(test)]
    mod tests {
        use std::sync::atomic::{AtomicUsize, Ordering};

        use proptest::prelude::*;

        use super::*;

        fn fixture() -> Runtime {
            Runtime {
                device: crate::cpu_device(),
                backend: wgpu::Backend::Metal,
                adapter: wgpu::DeviceType::IntegratedGpu,
            }
        }

        fn with_tasks(value: &str) -> Selection {
            Selection {
                tasks: Some(value.into()),
                ..Selection::default()
            }
        }

        #[test]
        fn invalid_task_limits_reject_before_open_and_allow_retry() {
            let cache = Mutex::new(None);
            for value in [
                "18014398509481984",
                "1025",
                "0",
                "-1",
                "",
                " 1",
                "not-a-limit",
                "18446744073709551616",
                &"9".repeat(4096),
            ] {
                let result = register(&cache, with_tasks(value), |_| panic!("opened an adapter"));
                assert!(matches!(result, Err(Error::Unsupported(message))
                    if message.contains("CUBECL_WGPU_MAX_TASKS") && !message.contains("not-a-limit")));
            }
            register(&cache, with_tasks("32"), |_| Ok(fixture())).unwrap();
        }

        #[cfg(unix)]
        #[test]
        fn task_limit_rejects_non_unicode() {
            use std::os::unix::ffi::OsStringExt;
            let selection = Selection {
                tasks: Some(OsString::from_vec(vec![0xff])),
                ..Selection::default()
            };
            assert!(matches!(selection.task_limit(), Err(Error::Unsupported(_))));
        }

        #[test]
        fn captured_task_limit_overrides_runtime_defaults() {
            for (selection, expected) in [
                (Selection::default(), 32),
                (with_tasks("1"), 1),
                (with_tasks("+0007"), 7),
                (with_tasks("1024"), 1024),
            ] {
                register(&Mutex::new(None), selection, |tasks| {
                    assert_eq!(tasks, expected);
                    Ok(fixture())
                })
                .unwrap();
            }
        }

        proptest! {
            #[test]
            fn decimal_task_limits_preserve_in_range_values(
                value in 0usize..=2048,
                padding in 0usize..32,
            ) {
                let selection = with_tasks(&format!("{value:0padding$}"));
                prop_assert_eq!(
                    selection.task_limit().ok(),
                    (1..=1024).contains(&value).then_some(value)
                );
            }
        }

        #[test]
        fn failed_registration_is_retryable_and_concurrent_callers_share_success() {
            let cache = Mutex::new(None);
            let first = register(&cache, Selection::default(), |_| {
                Err(Error::Unsupported("adapter unavailable".into()))
            });
            assert!(first.is_err());

            let opens = AtomicUsize::new(0);
            std::thread::scope(|threads| {
                for _ in 0..4 {
                    threads.spawn(|| {
                        let runtime = register(&cache, Selection::default(), |_| {
                            opens.fetch_add(1, Ordering::Relaxed);
                            Ok(fixture())
                        })
                        .unwrap();
                        assert!(!runtime.device.is_autodiff());
                    });
                }
            });
            assert_eq!(opens.load(Ordering::Relaxed), 1);
        }

        #[test]
        fn changed_selector_or_task_limit_cannot_reuse_a_registration() {
            let cache = Mutex::new(None);
            register(&cache, Selection::default(), |_| Ok(fixture())).unwrap();
            for selection in [
                Selection {
                    adapter: Some("IntegratedGpu(1)".into()),
                    tasks: None,
                },
                Selection {
                    adapter: None,
                    tasks: Some("2".into()),
                },
            ] {
                let result = register(&cache, selection, |_| panic!("reconfigured"));
                assert!(matches!(result, Err(Error::Unsupported(_))));
            }
            register(&cache, Selection::default(), |_| {
                panic!("lost registration")
            })
            .unwrap();
        }

        #[test]
        fn metal_reports_require_both_a_metal_backend_and_a_hardware_gpu() {
            for adapter in [
                wgpu::DeviceType::Cpu,
                wgpu::DeviceType::Other,
                wgpu::DeviceType::VirtualGpu,
            ] {
                assert!(
                    Runtime {
                        adapter,
                        ..fixture()
                    }
                    .require_metal()
                    .is_err()
                );
            }
            assert!(
                Runtime {
                    backend: wgpu::Backend::Vulkan,
                    ..fixture()
                }
                .require_metal()
                .is_err()
            );
            assert!(
                Runtime {
                    adapter: wgpu::DeviceType::DiscreteGpu,
                    ..fixture()
                }
                .require_metal()
                .is_ok()
            );
            assert!(fixture().require_metal().is_ok());
        }
    }
}
