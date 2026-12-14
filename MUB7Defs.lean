import Mathlib

/-!
# Complete MUBs in dimension seven: definitions and statement of the main theorem

Corresponds to the statement of the theorem at the beginning of `notes/main-proof.md`.

* An orthonormal basis is recorded as a unitary matrix whose columns are the basis vectors.
* Two bases `U, V` are unbiased if every entry of `U* V` has squared modulus `1/7`.
* A complete set consists of eight pairwise unbiased bases.
* The standard set: the computational basis together with the seven bases
  `7^{-1/2} (ζ^{a x² + j x})_x`, `a ∈ 𝔽₇`.
* Equivalence: a common unitary `W`, a permutation of the eight bases (`σ`), a permutation of the
  vectors within each basis (`π`), and a choice of phase for each vector (`φ`).
-/

open Matrix

namespace MUB7

/-- Two bases are unbiased: every entry of `U* V` has squared modulus `1/7`. -/
def Unbiased (U V : Matrix (ZMod 7) (ZMod 7) ℂ) : Prop :=
  ∀ i j, Complex.normSq ((star U * V) i j) = 1 / 7

/-- A complete set in `ℂ⁷`: eight pairwise unbiased orthonormal bases. -/
structure CompleteMUB where
  B : Fin 8 → Matrix (ZMod 7) (ZMod 7) ℂ
  unitary : ∀ k, B k ∈ Matrix.unitaryGroup (ZMod 7) ℂ
  unbiased : ∀ k l, k ≠ l → Unbiased (B k) (B l)

/-- `S` is equivalent to the eight matrices `T`: there are a common unitary `W` and a
permutation `σ` of the bases, and for each basis a permutation `π` of the vectors and unimodular
phases `φ`, such that the `j`-th vector after applying `W` equals the `π j`-th column of
`T (σ k)` times `φ j`. -/
def EquivalentTo (S : CompleteMUB) (T : Fin 8 → Matrix (ZMod 7) (ZMod 7) ℂ) : Prop :=
  ∃ W ∈ Matrix.unitaryGroup (ZMod 7) ℂ, ∃ σ : Equiv.Perm (Fin 8), ∀ k,
    ∃ π : Equiv.Perm (ZMod 7), ∃ φ : ZMod 7 → ℂ, (∀ j, ‖φ j‖ = 1) ∧
      ∀ i j, (W * S.B k) i j = T (σ k) i (π j) * φ j

/-- The additive character `x ↦ exp(2π i x / 7)`, i.e. `ζ^x`. -/
noncomputable abbrev ω : AddChar (ZMod 7) ℂ := ZMod.stdAddChar

/-- The normalizing constant `7^{-1/2}`. -/
noncomputable def r7 : ℝ := (Real.sqrt 7)⁻¹

/-- The quadratic-phase basis of slope `a`: the entry in row `x`, column `j` is
`7^{-1/2} ζ^{a x² + j x}`. -/
noncomputable def quadBasis (a : ZMod 7) : Matrix (ZMod 7) (ZMod 7) ℂ :=
  Matrix.of fun x j => (r7 : ℂ) * ω (a * x ^ 2 + j * x)

/-- The standard set indexed by `Option 𝔽₇`: `none` is the computational basis, `some a` is the
quadratic-phase basis of slope `a`. -/
noncomputable def stdOpt : Option (ZMod 7) → Matrix (ZMod 7) (ZMod 7) ℂ
  | none => 1
  | some a => quadBasis a

/-- The standard set indexed by `Fin 8`: `0` is the computational basis, `a+1` is the
quadratic-phase basis of slope `a`. -/
noncomputable def stdB (k : Fin 8) : Matrix (ZMod 7) (ZMod 7) ℂ :=
  stdOpt (finSuccEquiv 7 k)

end MUB7
