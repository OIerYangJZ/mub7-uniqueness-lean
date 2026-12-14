# Uniqueness of complete MUBs in dimension 7 — a Lean 4 formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25141977.svg)](https://doi.org/10.5281/zenodo.25141977)

This repository contains a complete Lean 4 / Mathlib formalization of the theorem:

> **Theorem.** In ℂ⁷, every complete set of 8 mutually unbiased bases is equivalent to the
> standard set — the computational basis together with the seven bases
> { 7^{-1/2} (ζ^{a x² + j x})_x : j ∈ 𝔽₇ }, a ∈ 𝔽₇, ζ = e^{2πi/7} —
> up to a common unitary, a permutation of the bases, a permutation of the vectors inside each
> basis, and a rephasing of each vector.

## Main statement

```lean
-- MUB7Defs.lean
def Unbiased (U V : Matrix (ZMod 7) (ZMod 7) ℂ) : Prop :=
  ∀ i j, Complex.normSq ((star U * V) i j) = 1 / 7

structure CompleteMUB where
  B : Fin 8 → Matrix (ZMod 7) (ZMod 7) ℂ
  unitary : ∀ k, B k ∈ Matrix.unitaryGroup (ZMod 7) ℂ
  unbiased : ∀ k l, k ≠ l → Unbiased (B k) (B l)

def EquivalentTo (S : CompleteMUB) (T : Fin 8 → Matrix (ZMod 7) (ZMod 7) ℂ) : Prop :=
  ∃ W ∈ Matrix.unitaryGroup (ZMod 7) ℂ, ∃ σ : Equiv.Perm (Fin 8), ∀ k,
    ∃ π : Equiv.Perm (ZMod 7), ∃ φ : ZMod 7 → ℂ, (∀ j, ‖φ j‖ = 1) ∧
      ∀ i j, (W * S.B k) i j = T (σ k) i (π j) * φ j

-- stdB: computational basis + the seven quadratic-phase bases (MUB7Defs.lean)
-- MUB7Label.lean
def IsStandard (S : CompleteMUB) : Prop := EquivalentTo S stdB

-- MUB7Main.lean
theorem mub7_unique (S : CompleteMUB) : IsStandard S
```

The formalization contains no `sorry`, no extra `axiom`, and no `native_decide`.
Building `MUB7.lean` prints:

```
'MUB7.mub7_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain is pinned in
`lean-toolchain` (`leanprover/lean4:v4.37.0-rc2`), and Mathlib is pinned in `lake-manifest.json`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build           # builds all MUB7*.lean files and prints the axiom report
```

Some files are large: `MUB7Deep.lean` has about 40k lines and `MUB7Petrescu.lean` about 17k
lines. A full build of the project files takes several minutes on a fast machine.

## Proof outline and file map

The proof gives a 7-adic valuation to the cross-ratios of the 28 transition matrices.
It does this by identifying ℂ with ℂ₇ through a field isomorphism, instead of a real-closed-field
transfer. Each pair of bases is then labelled P (some non-unit entry), U (all entries units, reduced
rank > 1) or D (all units, reduced rank 1). Local 7-adic analysis restricts which triangles
can occur, and a combinatorial argument shows that no labelling of the 28 edges of K₈
satisfies all the restrictions.

| Part | Files |
|---|---|
| Definitions, standard set | `MUB7Defs`, `MUB7Standard` |
| ℂ ≅ ℂ₇, valuation, basic algebra | `MUB7Cp`, `MUB7Val`, `MUB7Pair`, `MUB7LinAlg`, `MUB7Frob`, `MUB7PolyObs`, `MUB7Res` |
| P/U/D labels | `MUB7Label` |
| Theorem P (Petrescu classification of P edges) | `MUB7Petrescu`, `MUB7PetrescuHad` |
| Deep (D) edges | `MUB7Deep`, `MUB7LocData`, `MUB7DeepLocal`, `MUB7DeepFinal` |
| Unit (U) edges, no U-triangle | `MUB7UnitRank`, `MUB7Span`, `MUB7Unit33`, `MUB7Unit4`, `MUB7Unit43`, `MUB7UnitLift`, `MUB7Lift5`, `MUB7TriBase`, `MUB7TriRank`, `MUB7Tri` |
| Mixed triangles (no PPU / DPU / PPD, orientation of P edges) | `MUB7Sec5A`, `MUB7Sec5B`, `MUB7Sec5C` |
| Combinatorics of the 28 edges | `MUB7Graph` |
| Assembly | `MUB7Main`, `MUB7` (axiom report) |

## Informal proof

The informal proof is given in the accompanying paper and its supplementary
material. Some source comments refer to earlier informal notes by file name
(for example `notes/unit-pair.md`); these notes are not part of this
repository, and the corresponding arguments are in the paper.

## Citation

Archived on Zenodo: [10.5281/zenodo.25141977](https://doi.org/10.5281/zenodo.25141977)
(all versions).

## License

[MIT](LICENSE).
