# Provenance and dependency licenses

## Frozen proposition

`Lean/Target.lean` is the byte-for-byte file `lean/targets/proposition/Target.lean` at Lean4Human commit `be420878bb0476c4ca7fc494b689443413cb22eb`. Its SHA-256 is `5e514c203f32aca7b219ceae3ef68b85189f9e42eee1e8430cf3798961276a5a`. The upstream repository's Apache 2.0 license is included verbatim. The pinned repository tree has no root NOTICE. [Frozen source](https://github.com/lean4human/L4H-20261226-212639-D8A5-SchwartzPauliPartnersForFiniteQuadratures/blob/be420878bb0476c4ca7fc494b689443413cb22eb/lean/targets/proposition/Target.lean) · [Upstream license](https://github.com/lean4human/L4H-20261226-212639-D8A5-SchwartzPauliPartnersForFiniteQuadratures/blob/be420878bb0476c4ca7fc494b689443413cb22eb/LICENSE)

## Local modules and reused results

| File | Direct imports |
| --- | --- |
| `Target.lean` | `Mathlib` |
| `GaussianKernel.lean` | `Target` |
| `BoundaryKernel.lean` | `GaussianKernel` |
| `ReciprocalIntegral.lean` | `BoundaryKernel` |
| `FrozenAmplitude.lean` | `Target` |
| `FourierTransport.lean` | `ReciprocalIntegral`, `FrozenAmplitude` |
| `FourierMix.lean` | `Mathlib` |
| `FrozenMix.lean` | `FrozenAmplitude`, `FourierMix` |
| `ConjugateTransport.lean` | `FrozenAmplitude` |

The eight auxiliary files use the frozen definitions by import. They use Mathlib through its APIs, including its Gaussian integral, Fourier and Plancherel identities, dominated convergence, roots of unity, and inner product space lemmas. They contain original proof scripts. The Lean toolchain, Mathlib and its transitive dependencies are fetched by Elan and Lake under their upstream licenses. The distribution contains no dependency source trees or compiled dependency artifacts.

| Tool or dependency | Verified upstream license |
| --- | --- |
| Lean 4.35.0 | [Apache-2.0](https://github.com/leanprover/lean4/blob/v4.35.0/LICENSE) |
| Mathlib | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/c24fe6078c630e89b489bffe59b3e20ac30d12c8/LICENSE) |
| LeanSearchClient | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/d6b4c7be5be75ec4917c873ac50c756dc1436372/LICENSE) |
| Qq | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/dce0ad79c486cb1fb504af04f953c3466b0c6db8/LICENSE) |
| aesop | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/4a174c490d8707121c4a9290800489f105d85e07/LICENSE) |
| batteries | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/66e469188fe07963e5cf666c7d4433f45b8131c5/LICENSE) |
| importGraph | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93/LICENSE) |
| plausible | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/dfa4f38190d07c37e315953e08b90fe2d95b3c24/LICENSE) |
| proofwidgets | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/df72b022e558978a1c50264cfc4d7fec86fa8e04/LICENSE) |

## Written notes

The notes supply original exposition with references to Fang–Hou, Andreys–Jaming, Carmeli–Heinosaari–Schultz–Toigo, Jaming, and the public Lean4Human discussion, according to their stated scope. The projective rational note credits the pre-existing rational-slope support construction and the previously published symplectic covariance. The Gaussian polynomial note credits Jaming's fixed-Gaussian uniqueness proof and the contextual arithmetic obstruction in Carmeli and coauthors' work. The package contains the notes and their citations. Original text is under CC BY 4.0. [Projective rational directions](notes/projective-rational.md) · [Gaussian polynomial criterion](notes/gaussian-classification.md)
