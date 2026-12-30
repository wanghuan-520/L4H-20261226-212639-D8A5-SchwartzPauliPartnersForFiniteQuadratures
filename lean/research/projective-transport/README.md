# D8A5 Schwartz Pauli partners

This package contains eight Lean auxiliary modules, the frozen proposition they use, and two written derivations. The general existence question for arbitrary finite families of directions remains open.

## Lean replay

Install the pinned Lean toolchain with Elan. From this directory, use Lake to obtain Mathlib and its compiled cache, then run the strict replay.

```sh
lake exe cache get
./check.sh
```

`lean-toolchain` pins Lean 4.35.0. The committed Lake manifest pins Mathlib and its dependencies. The replay builds the local modules in dependency order in a temporary directory, runs `lean --trust=0 -j 1 -DwarningAsError=true` and invokes `leanchecker` for every module.

## Results covered

- `GaussianKernel`, `BoundaryKernel` and `ReciprocalIntegral` verify the Gaussian regularization, its boundary limit and the nonzero-slope reciprocal integral formula.
- `FrozenAmplitude` identifies the Schwartz representatives with the frozen `fangHouAmplitude` and `fangHouSameLaw`. `FourierTransport` proves reciprocal direction transport and preservation of orthonormal witnessing families. `ConjugateTransport` proves the corresponding result for sign reversal.
- `FourierMix` proves that normalized discrete Fourier mixing preserves orthonormality and that the resulting moduli agree at each point with at most one nonzero input. `FrozenMix` applies this to the frozen laws, conditional on a Schwartz input family satisfying the pointwise disjointness hypothesis.

The proof of the Zak support construction and the composition of projective generators are written arguments. The exact criterion for the single-Gaussian polynomial class is also a written argument. [Projective rational directions](notes/projective-rational.md) · [Gaussian polynomial criterion](notes/gaussian-classification.md)

## Provenance and licenses

The eight original auxiliary modules, replay script, documentation, and original expository text of the two notes are offered under CC BY 4.0. `Lean/Target.lean` is the byte-identical frozen file under the upstream Apache 2.0 license. The public sources cited by the notes retain their own terms. [Provenance and dependency licenses](PROVENANCE.md) · [CC BY 4.0](LICENSES/CC-BY-4.0.txt) · [Apache 2.0](LICENSES/Apache-2.0.txt)
