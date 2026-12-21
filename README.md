# The First Two Rank Drops under a Norm Error and a Divisible Error

Junho Yeo · Independent Researcher · [ORCID](https://orcid.org/0009-0005-7827-6941)

[Paper](paper/first-rank-drop.pdf) · [LaTeX](paper/first-rank-drop.tex) · [Zenodo v1.1](https://doi.org/10.5281/zenodo.25507291) · [Formal statements](Challenge.lean) · [Proofs](Solution.lean)

We study the two-error matrix model of arithmetic tensor geometry introduced by OpenAI. Rank is imposed on a dyadic matrix Z before correction. The error is the absolute Frobenius distance from Z − 2^q K to the identity, with K integral. For one and two lost ranks, we determine sharp thresholds, including exactly when the dimension permits attainment.

## Lean proofs

This is the module-system port of the paper's Lean development. It uses Lean 4.35.0 and a pinned Mathlib. The original Zenodo supplement uses Lean 4.34.1. A previous audit applies only to that exact archive.

With elan installed, run from this directory:

    lake exe cache get
    lake build Solution
    lake env lean Audit.lean

The [entry point](ATG.lean) imports the proof library. To read the results directly:

| Topic | Lean source |
| --- | --- |
| Model, grid and corrections | [Model](ATG/Model.lean) |
| General equality criteria | [Equality](ATG/Equality.lean) |
| Signed paths | [PathRigidity](ATG/PathRigidity.lean) |
| Second rank loss | [SecondOptimal](ATG/SecondOptimal.lean) |
| Small dimensions | [SmallSearch](ATG/SmallSearch.lean), [SmallTwo](ATG/SmallTwo.lean) |
| Limit and rates | [SmallLimit](ATG/SmallLimit.lean), [SmallRate](ATG/SmallRate.lean) |
| Exact recurrence | [Frames](ATG/Frames.lean) |

## Palomar configuration

[comparator.json](comparator.json) selects 16 declarations. Challenge.lean is an independent statement file: its intentional proof holes serve only as the comparison targets. Solution.lean imports the proofs, never the challenge. To build the two roots separately from the normal library, run:

    lake build Challenge Solution

The [manual preflight workflow](.github/workflows/palomar-preflight.yml) calls the pinned registry pipeline. Building the two roots alone does not run Comparator or imply registry acceptance. [formalization.yaml](formalization.yaml) describes authorship, automation, proof scope and review status.

## Examples and licensing

The scripts in [examples](examples/) use only the Python standard library. They are independent numerical checks, not inputs to the Lean proofs.

Original code is [MIT-licensed](LICENSE). The manuscript, its LaTeX and original non-code material are [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Third-party material retains its own terms. The paper and formalization metadata describe the use of AI tools.
