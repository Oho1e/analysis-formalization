# Analysis Formalization

A Lean library for mathematical analysis. The toolchain and dependency revisions
are pinned in `lean-toolchain` and `lake-manifest.json`.

The **Linux module diagnostics** workflow runs manually. It builds two named
modules in separate Ubuntu jobs and saves the dependency-cache log, build log,
timing, and available memory measurements. The workflow reports the build status
of the selected modules.
