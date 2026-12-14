import Mathlib

/-!
# ℂ is isomorphic to ℂ₇ (replacing the real-closed-field transfer of §1 of the main proof)

Section 1 of `notes/main-proof.md` uses a transfer principle for real closed fields to reduce a
counterexample to algebraic numbers, and then chooses a prime above 7 of a number field.
Mathlib has no Tarski–Seidenberg transfer, so we argue differently: ℂ and ℂ₇ are both
algebraically closed fields of characteristic zero and of cardinality continuum, hence they are
isomorphic as fields. Fixing an isomorphism `ι : ℂ ≃+* ℂ_[7]` sends every complex coordinate into
ℂ₇, where the complete 7-adic valuation with value group ℚ is available.

This file proves `#ℂ_[7] = 𝔠` and deduces the isomorphism.
-/

open Cardinal Filter Topology

namespace MUB7

instance factPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- If `f : Y → X` has dense range and `X` is a sequential Hausdorff space, then
`#X ≤ #(ℕ → Y)`: choose for each point a sequence in the range converging to it; uniqueness of
limits makes this injective. -/
theorem card_le_of_denseRange {X Y : Type} [TopologicalSpace X] [FrechetUrysohnSpace X]
    [T2Space X] {f : Y → X} (hf : DenseRange f) : #X ≤ #(ℕ → Y) := by
  have key : ∀ x : X, ∃ w : ℕ → Y, Tendsto (f ∘ w) atTop (𝓝 x) := by
    intro x
    have hx : x ∈ closure (Set.range f) := by
      rw [hf.closure_range]; exact Set.mem_univ x
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    choose w hw using hu
    refine ⟨w, ?_⟩
    have : f ∘ w = u := funext hw
    rw [this]
    exact hlim
  choose g hg using key
  refine Cardinal.mk_le_of_injective (f := g) (fun x y hxy => ?_)
  have h1 := hg x
  rw [hxy] at h1
  exact tendsto_nhds_unique h1 (hg y)

theorem card_arrow_le_continuum (Y : Type) (hY : #Y ≤ 𝔠) : #(ℕ → Y) ≤ 𝔠 := by
  rw [← Cardinal.power_def, Cardinal.mk_nat]
  calc #Y ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hY
    _ = 𝔠 := Cardinal.continuum_power_aleph0

theorem card_padic_le : #ℚ_[7] ≤ 𝔠 :=
  (card_le_of_denseRange (Padic.denseRange_ratCast 7)).trans
    (card_arrow_le_continuum ℚ (by rw [Cardinal.mkRat]; exact Cardinal.aleph0_le_continuum))

theorem card_padicAlgCl_le : #(PadicAlgCl 7) ≤ 𝔠 :=
  (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[7] (PadicAlgCl 7)).trans
    (max_le card_padic_le Cardinal.aleph0_le_continuum)

theorem card_padicComplex_le : #ℂ_[7] ≤ 𝔠 :=
  (card_le_of_denseRange (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl 7))).trans
    (card_arrow_le_continuum _ card_padicAlgCl_le)

theorem continuum_le_card_padicComplex : 𝔠 ≤ #ℂ_[7] := by
  obtain ⟨f, -, -, hf⟩ :=
    Perfect.exists_nat_bool_injection (PerfectSpace.univ_perfect (α := ℂ_[7])) Set.univ_nonempty
  have h := Cardinal.mk_le_of_injective hf
  rwa [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0] at h

theorem card_padicComplex : #ℂ_[7] = 𝔠 :=
  le_antisymm card_padicComplex_le continuum_le_card_padicComplex

/-- ℂ and ℂ₇ are isomorphic as fields. -/
theorem nonempty_ringEquiv_padicComplex : Nonempty (ℂ ≃+* ℂ_[7]) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.mp (by rw [Cardinal.mk_complex, card_padicComplex]))

/-- The fixed isomorphism `ι : ℂ ≃+* ℂ₇`. All 7-adic arguments are carried out in ℂ₇ through it. -/
noncomputable def ι : ℂ ≃+* ℂ_[7] := Classical.choice nonempty_ringEquiv_padicComplex

end MUB7
