# syntax=docker/dockerfile:1
FROM ocaml/opam:debian-13-ocaml-5.4

# Source: https://discuss.ocaml.org/t/dockerfile-for-building-an-opam-application-with-dune-apt-opam-caching/16906

USER opam

# Update the opam repository (otherwise lockfile may contain a version we don't know about)
# RUN git -C /home/opam/opam-repository pull origin master && opam-2.3 update

# Enable the dune cache in copy mode
# (hardlink mode would fail with EXDEV if cache is on separate disk/partition)
# This caches the build of opam dependencies using dune and the main application
ENV DUNE_CACHE="enabled" DUNE_CACHE_STORAGE_MODE="copy"

# `apt` in containers is usually configured to always clean up after operations
# When we have a cache mount for the APT package cache we don't want to clean up, since the cache would be ineffective.
# Also change OPAM to use the 0install solver, this is faster, especially when a lockfile is present.
RUN sudo rm -f /etc/apt/apt.conf.d/docker-clean && \
  opam-2.5 option solver=builtin-0install

# Use a workdir outside of $HOME, to avoid having .opam as a subdir of the build
WORKDIR /app
# Copy dependency definitions first. See https://docs.docker.com/build/cache/optimize/#order-your-layers
COPY --chown=opam [ "sbb.opam", "sbb.opam.locked", "./" ]

# Install and cache system packages required by the build
# The cache is locked, so multiple container builds will wait here
# (apt would have a lock but it is stored outside of the cache dir, so we cannot rely on it to prevent concurrent accesses)
# A cache id is used, so that different distros would have different cache folders
RUN --mount=type=cache,id=/var/cache/apt#debian-13;amd64,target=/var/cache/apt,sharing=locked \
    --mount=type=cache,id=/var/lib/apt#debian-13;amd64,target=/var/lib/apt,sharing=locked \
    sudo apt-get update -y && \
    opam-2.5 install --locked --with-test . --depext-only

# Download and cache opam package dependencies
# The cache is locked, so multiple container builds will wait here
# To minimize the time the lock is held the actual package installations are done as a separate step
RUN --mount=type=cache,target=/home/opam/.opam/download-cache,sharing=locked,uid=1000,gid=1000 \
    opam-2.5 install --locked . --download-only

# Install (cached) downloaded opam dependencies
# The download cache is mounted readonly and shared, multiple container builds can proceed in parallel.
# The dune cache is mounted RW.
# Multiple concurrent builds will use the same cache, but dune must already be able to cope with this
# A cache id is used, so that different distros would have different cache folders (it is unlikely that dune caches would be sharable across distros)
RUN --mount=type=cache,target=/home/opam/.opam/download-cache,readonly,sharing=shared,uid=1000,gid=1000 \
    --mount=type=cache,target=/home/opam/.cache/dune,sharing=shared,uid=1000,gid=1000 \
    opam-2.5 install --locked . --deps-only

# Copy actual application source code
COPY --chown=opam [ ".", "." ]

# Build and install application code, using dune cache.
RUN --mount=type=cache,target=/home/opam/.cache/dune,sharing=shared,uid=1000,gid=1000 \
    opam-2.5 install --locked .

ENV DUNE_CACHE="disabled"

# The steps above use opam-2.5, which upgrades the format of ~/.opam, so plain `opam` (2.1, the image
# default) refuses to read it. Make `opam` be 2.5 as well.
RUN sudo ln -f /usr/bin/opam-2.5 /usr/bin/opam

# Put the switch's binaries (dune, sbb, ...) on PATH for interactive shells, equivalent to `eval $(opam env)`
ENV OPAM_SWITCH_PREFIX="/home/opam/.opam/5.4"
ENV PATH="${OPAM_SWITCH_PREFIX}/bin:${PATH}"
