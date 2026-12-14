import MUB7Label
import MUB7Graph
import MUB7Tri
import MUB7DeepFinal
import MUB7Sec5A
import MUB7Sec5B
import MUB7Sec5C

/-!
# Main theorem: 7-adic local lemmas and the combinatorial argument

Corresponds to §§1–5 of `notes/main-proof.md`.

* §1: the main proof uses a transfer principle for real closed fields to obtain an algebraic
  counterexample, and then chooses a prime above 7 of a number field. Here we use instead the
  field isomorphism `ι : ℂ ≃+* ℂ₇` of `MUB7Cp.lean` and take the 7-adic valuation directly in ℂ₇;
  no algebraization is needed.
* For each pair of bases `k, l`, take the four-point cross-ratios of the Gram matrix
  `M = B_k* B_l`, `H_ij = M_ij M_00 / (M_i0 M_0j)` (the dephased matrix), and classify the pair as
  `P / U / D` according to `‖ι H_ij‖`.
* The local results of §§3, 4 and 5 are 7-adic analysis and are proved in the following files;
  this file only cites them: §3 in `MUB7Deep` (`D_isDeep`), `MUB7LocData`, `MUB7DeepLocal`,
  `MUB7DeepFinal`; §4 in `MUB7Tri` (`no_U_triangle`) and its dependencies; §5 in `MUB7Sec5A`,
  `MUB7Sec5B`, `MUB7Sec5C` (Theorem P of §2 is in `MUB7Petrescu`).
* The combinatorial part deriving a contradiction from them is proved in `MUB7Graph.lean`.
* `mub7_unique` depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

open Matrix

namespace MUB7

/-! ## Local lemmas from the 7-adic analysis (cited from the section files)

The real-closed-field transfer of §1 of the main proof is replaced by the isomorphism
`ι : ℂ ≃+* ℂ₇` of `MUB7Cp.lean`. -/

/-- §4 of the main proof (`notes/unit-pair.md`, `notes/unit-triangle.md`): there is no `U,U,U`
triangle. Obtained from `MUB7Tri.no_U_triangle`; completeness is not needed. -/
theorem no_UUU (S : CompleteMUB) (hS : ¬ IsStandard S) {a b c : Fin 8}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : label S a b = .U) (h2 : label S b c = .U) : label S a c ≠ .U := by
  intro h3
  exact no_U_triangle S hab hbc (Ne.symm hac) h1 h2 (by rw [label_symm]; exact h3)

/-- §3 of the main proof: `D` is transitive (from `MUB7Deep`). -/
theorem D_trans (S : CompleteMUB) (hS : ¬ IsStandard S) {a b c : Fin 8}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : label S a b = .D) (h2 : label S b c = .D) : label S a c = .D :=
  (deep_trans S hab hbc hac (D_isDeep S hS hab h1) (D_isDeep S hS hbc h2)).label_eq_D S hac

/-- §3 of the main proof: a `D` clique has at most three vertices (from `MUB7Deep`). -/
theorem D_no_K4 (S : CompleteMUB) (hS : ¬ IsStandard S) {a b c d : Fin 8}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d)
    (dab : label S a b = .D) (dac : label S a c = .D) (dad : label S a d = .D)
    (dbc : label S b c = .D) (dbd : label S b d = .D) : label S c d ≠ .D := fun _ =>
  deep_no_three S h1 h2 h3 h4 h5 h6 (D_isDeep S hS h1 dab) (D_isDeep S hS h2 dac)
    (D_isDeep S hS h3 dad)

/-- §5.1 of the main proof (`notes/petrescu-unit-rank.md`): there is no `P,P,U` triangle. -/
theorem no_PPU (S : CompleteMUB) (hS : ¬ IsStandard S) {a b c : Fin 8}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : label S a b = .P) (h2 : label S b c = .P) : label S a c ≠ .U :=
  no_PPU' S hS hab hbc hac h1 h2

/-- §5.1 of the main proof (`notes/petrescu-deep-alignment.md`, `notes/ppd-leading-terms.md`):
there is no `P,P,D` triangle. -/
theorem no_PPD (S : CompleteMUB) (hS : ¬ IsStandard S) {a b c : Fin 8}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : label S a b = .P) (h2 : label S b c = .P) : label S a c ≠ .D :=
  no_PPD' S hS hab hbc hac h1 h2

/-- §5.1 of the main proof (`notes/petrescu-deep-alignment.md`): there is no `D,P,U` triangle. -/
theorem no_DPU (S : CompleteMUB) (hS : ¬ IsStandard S) {a b c : Fin 8}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : label S a b = .D) (h2 : label S b c = .P) : label S a c ≠ .U :=
  no_DPU' S hS hab hbc hac h1 h2

/-- §5.2 of the main proof (`notes/petrescu-four-bases.md`): orient the `P` edges by the rank of
the leading `3 × 3` block; then there is no transitive triangle all of whose edges are `P`. -/
theorem P_orientation (S : CompleteMUB) (hS : ¬ IsStandard S) :
    ∃ o : Fin 8 → Fin 8 → Prop,
      (∀ a b, a ≠ b → label S a b = .P → o a b ∨ o b a) ∧
      (∀ a b c, a ≠ b → b ≠ c → a ≠ c →
        label S a b = .P → label S b c = .P → label S a c = .P →
        o a b → o b c → o a c → False) :=
  P_orientation' S hS

/-! ## Main theorem: assembly from the lemmas above and the combinatorial skeleton -/

/-- **Main theorem** (`notes/main-proof.md`): every complete set of MUBs in `ℂ⁷` is equivalent to
the standard set. -/
theorem mub7_unique (S : CompleteMUB) : IsStandard S := by
  by_contra hS
  have h : EdgeHyp (label S) :=
    { symm := label_symm S
      noUUU := fun _ _ _ hab hbc hac => no_UUU S hS hab hbc hac
      D_trans := fun _ _ _ hab hbc hac => D_trans S hS hab hbc hac
      D_noK4 := fun _ _ _ _ h1 h2 h3 h4 h5 h6 => D_no_K4 S hS h1 h2 h3 h4 h5 h6
      noPPU := fun _ _ _ hab hbc hac => no_PPU S hS hab hbc hac
      noPPD := fun _ _ _ hab hbc hac => no_PPD S hS hab hbc hac
      noDPU := fun _ _ _ hab hbc hac => no_DPU S hS hab hbc hac }
  obtain ⟨o, htot, hnt⟩ := P_orientation S hS
  exact h.not_hasPK4_of_orientation o htot hnt (h.hasPK4 (by simp))

end MUB7
