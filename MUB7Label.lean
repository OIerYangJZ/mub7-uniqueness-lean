import MUB7Pair
import MUB7UnitLift
import MUB7Graph

/-!
# P / U / D labels of pairs of bases (the classification table of §1 of the main proof)

The label is decided through `ι : ℂ ≃+* ℂ₇`: `P` if some cross-ratio is a non-unit; `D` if all
cross-ratios are units and the reduction is the all-ones matrix; `U` otherwise.
This file also provides the basic facts used in the triangle arguments: the label does not depend
on the order of the two bases, and the `U` and `D` labels connect to the unit-pair theorem
(`CHad`, `redMat`).
-/

open Matrix

namespace MUB7

open Classical in
/-- The classification table of §1 of `notes/main-proof.md`, decided in ℂ₇ through `ι`:
`P` if some cross-ratio is a non-unit; `D` if all cross-ratios are units and the reduction is the
all-ones matrix; `U` otherwise (all units, reduced rank greater than one). -/
noncomputable def rawLabel (S : CompleteMUB) (k l : Fin 8) : Label :=
  if ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1 then .P
  else if ∀ i j, ‖ι (cross S k l i j) - 1‖ < 1 then .D
  else .U

/-- The label of an unordered pair of bases (the smaller index comes first; by the main proof,
swapping the order does not change the class). -/
noncomputable def label (S : CompleteMUB) (k l : Fin 8) : Label :=
  rawLabel S (min k l) (max k l)

lemma label_symm (S : CompleteMUB) (k l : Fin 8) : label S k l = label S l k := by
  simp [label, min_comm, max_comm]

def IsStandard (S : CompleteMUB) : Prop := EquivalentTo S stdB

private lemma norm_inv_sub_one_of_norm_eq_one {x : ℂ_[7]} (hx : ‖x‖ = 1) :
    ‖x⁻¹ - 1‖ = ‖x - 1‖ := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    norm_num at hx
  have hsub : x⁻¹ - 1 = x⁻¹ * (1 - x) := by
    rw [mul_sub, mul_one, inv_mul_cancel₀ hx0]
  calc
    ‖x⁻¹ - 1‖ = ‖x⁻¹ * (1 - x)‖ := by rw [hsub]
    _ = ‖x⁻¹‖ * ‖1 - x‖ := norm_mul _ _
    _ = 1 * ‖1 - x‖ := by rw [norm_inv, hx, inv_one]
    _ = ‖x - 1‖ := by
      rw [one_mul]
      rw [show (1 : ℂ_[7]) - x = -(x - 1) by ring, norm_neg]

private lemma rawLabel_P_iff_aux (S : CompleteMUB) (k l : Fin 8) :
    rawLabel S k l = .P ↔ ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1 := by
  classical
  unfold rawLabel
  by_cases hP : ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1
  · rw [if_pos hP]
    constructor
    · intro _; exact hP
    · intro _; rfl
  · rw [if_neg hP]
    by_cases hD : ∀ i j, ‖ι (cross S k l i j) - 1‖ < 1
    · rw [if_pos hD]
      constructor
      · intro h; cases h
      · intro h; exact (hP h).elim
    · rw [if_neg hD]
      constructor
      · intro h; cases h
      · intro h; exact (hP h).elim

private lemma rawLabel_D_iff_aux (S : CompleteMUB) (k l : Fin 8) :
    rawLabel S k l = .D ↔
      (¬ ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1) ∧
        (∀ i j, ‖ι (cross S k l i j) - 1‖ < 1) := by
  classical
  unfold rawLabel
  by_cases hP : ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1
  · rw [if_pos hP]
    constructor
    · intro h; cases h
    · intro h; exact (h.1 hP).elim
  · rw [if_neg hP]
    by_cases hD : ∀ i j, ‖ι (cross S k l i j) - 1‖ < 1
    · rw [if_pos hD]
      constructor
      · intro _; exact ⟨hP, hD⟩
      · intro _; rfl
    · rw [if_neg hD]
      constructor
      · intro h; cases h
      · intro h; exact (hD h.2).elim

private lemma rawLabel_U_iff_aux (S : CompleteMUB) (k l : Fin 8) :
    rawLabel S k l = .U ↔
      (¬ ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1) ∧
        ¬ (∀ i j, ‖ι (cross S k l i j) - 1‖ < 1) := by
  classical
  unfold rawLabel
  by_cases hP : ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1
  · rw [if_pos hP]
    constructor
    · intro h; cases h
    · intro h; exact (h.1 hP).elim
  · rw [if_neg hP]
    by_cases hD : ∀ i j, ‖ι (cross S k l i j) - 1‖ < 1
    · rw [if_pos hD]
      constructor
      · intro h; cases h
      · intro h; exact (h.2 hD).elim
    · rw [if_neg hD]
      constructor
      · intro _; exact ⟨hP, hD⟩
      · intro _; rfl

private lemma redMat_of_cross_eq_allOnes_iff (S : CompleteMUB) (k l : Fin 8) :
    redMat (Matrix.of (cross S k l)) = allOnes ↔
      ∀ i j, red (ι (cross S k l i j)) = 1 := by
  constructor
  · intro h i j
    have h' : redMat (Matrix.of (cross S k l)) i j = allOnes i j := by rw [h]
    simpa [redMat, allOnes, Matrix.of_apply] using h'
  · intro h
    apply Matrix.ext
    intro i j
    simpa [redMat, allOnes, Matrix.of_apply] using h i j

/-- The dephased matrix satisfies `CHad`. -/
theorem cross_chad (S : CompleteMUB) {k l : Fin 8} (h : k ≠ l) :
    CHad (Matrix.of (cross S k l)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa [Matrix.of_apply] using norm_cross S h i j
  · intro j
    simpa [Matrix.of_apply] using cross_zero_left S h j
  · intro i
    simpa [Matrix.of_apply] using cross_zero_right S h i
  · intro i i'
    simpa [Matrix.of_apply] using sum_cross_div_row S h i i'
  · intro j j'
    simpa [Matrix.of_apply] using sum_cross_div_col S h j j'

/-- Swapping: `cross S l k i j = (cross S k l j i)⁻¹`. -/
theorem cross_swap (S : CompleteMUB) {k l : Fin 8} (h : k ≠ l) (i j : ZMod 7) :
    cross S l k i j = (cross S k l j i)⁻¹ := by
  have hconj : cross S l k i j = starRingEnd ℂ (cross S k l j i) := by
    unfold cross
    rw [gram_swap S k l j i, gram_swap S k l 0 0,
        gram_swap S k l 0 i, gram_swap S k l j 0]
    simp only [map_mul, map_div₀]
    ring_nf
  rw [hconj]
  exact conj_cross S h j i

private lemma cross_swap_norm (S : CompleteMUB) {k l : Fin 8} (h : k ≠ l)
    (i j : ZMod 7) :
    ‖ι (cross S l k i j)‖ = (‖ι (cross S k l j i)‖)⁻¹ := by
  rw [cross_swap S h i j, map_inv₀, norm_inv]

theorem rawLabel_swap (S : CompleteMUB) {k l : Fin 8} (h : k ≠ l) :
    rawLabel S l k = rawLabel S k l := by
  classical
  have hP_iff : (∃ i j, ‖ι (cross S l k i j)‖ ≠ 1) ↔
      ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1 := by
    constructor
    · rintro ⟨i, j, hij⟩
      refine ⟨j, i, ?_⟩
      rw [cross_swap_norm S h i j] at hij
      intro hji
      apply hij
      have := congrArg (fun x : ℝ => x⁻¹) hji
      simpa using this
    · rintro ⟨i, j, hij⟩
      refine ⟨j, i, ?_⟩
      rw [cross_swap_norm S h j i]
      intro hinv
      apply hij
      have := congrArg (fun x : ℝ => x⁻¹) hinv
      simpa using this
  have hD_iff (hNoP : ¬ ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1) :
      (∀ i j, ‖ι (cross S l k i j) - 1‖ < 1) ↔
        (∀ i j, ‖ι (cross S k l i j) - 1‖ < 1) := by
    constructor
    · intro hD i j
      have hunit : ‖ι (cross S k l i j)‖ = 1 := by
        by_contra hne
        exact hNoP ⟨i, j, hne⟩
      have hstep := hD j i
      rw [cross_swap S h j i, map_inv₀,
          norm_inv_sub_one_of_norm_eq_one hunit] at hstep
      exact hstep
    · intro hD i j
      have hunit : ‖ι (cross S k l j i)‖ = 1 := by
        by_contra hne
        exact hNoP ⟨j, i, hne⟩
      rw [cross_swap S h i j, map_inv₀,
          norm_inv_sub_one_of_norm_eq_one hunit]
      exact hD j i
  unfold rawLabel
  by_cases hP : ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1
  · have hPl : ∃ i j, ‖ι (cross S l k i j)‖ ≠ 1 := hP_iff.mpr hP
    rw [if_pos hPl, if_pos hP]
  · have hPl : ¬ ∃ i j, ‖ι (cross S l k i j)‖ ≠ 1 :=
      fun hh => hP (hP_iff.mp hh)
    rw [if_neg hPl, if_neg hP]
    by_cases hD : ∀ i j, ‖ι (cross S k l i j) - 1‖ < 1
    · have hDl : ∀ i j, ‖ι (cross S l k i j) - 1‖ < 1 :=
        (hD_iff hP).mpr hD
      rw [if_pos hDl, if_pos hD]
    · have hDl : ¬ ∀ i j, ‖ι (cross S l k i j) - 1‖ < 1 :=
        fun hh => hD ((hD_iff hP).mp hh)
      rw [if_neg hDl, if_neg hD]

theorem label_eq_rawLabel (S : CompleteMUB) {k l : Fin 8} (h : k ≠ l) :
    label S k l = rawLabel S k l := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [label, min_eq_left hlt.le, max_eq_right hlt.le]
  · rw [label, min_eq_right hgt.le, max_eq_left hgt.le, rawLabel_swap S h]

/-- The `U` label: all cross-ratios are units in ℂ₇ and the reduction is not all ones. -/
theorem label_eq_U_iff (S : CompleteMUB) {k l : Fin 8} (h : k ≠ l) :
    label S k l = .U ↔
      (∀ i j, ‖ι (cross S k l i j)‖ = 1) ∧ redMat (Matrix.of (cross S k l)) ≠ allOnes := by
  classical
  rw [label_eq_rawLabel S h]
  have hUaux := rawLabel_U_iff_aux S k l
  constructor
  · intro hlabel
    obtain ⟨hnotP, hnotD⟩ := hUaux.mp hlabel
    have hunits : ∀ i j, ‖ι (cross S k l i j)‖ = 1 := by
      intro i j
      by_contra hne
      exact hnotP ⟨i, j, hne⟩
    have hnotAll : redMat (Matrix.of (cross S k l)) ≠ allOnes := by
      intro hall
      apply hnotD
      intro i j
      have hred : red (ι (cross S k l i j)) = 1 :=
        (redMat_of_cross_eq_allOnes_iff S k l).mp hall i j
      have hle : ‖ι (cross S k l i j)‖ ≤ 1 := le_of_eq (hunits i j)
      have hiff := red_eq_red_iff (x := ι (cross S k l i j))
        (y := (1 : ℂ_[7])) hle (by simp)
      rw [red_one] at hiff
      exact hiff.mp hred
    exact ⟨hunits, hnotAll⟩
  · rintro ⟨hunits, hnotAll⟩
    apply hUaux.mpr
    constructor
    · intro hP
      obtain ⟨i, j, hij⟩ := hP
      exact hij (hunits i j)
    · intro hD
      apply hnotAll
      apply (redMat_of_cross_eq_allOnes_iff S k l).mpr
      intro i j
      have hle : ‖ι (cross S k l i j)‖ ≤ 1 := le_of_eq (hunits i j)
      have hiff := red_eq_red_iff (x := ι (cross S k l i j))
        (y := (1 : ℂ_[7])) hle (by simp)
      rw [red_one] at hiff
      exact hiff.mpr (hD i j)

/-- The `D` label: all cross-ratios are units in ℂ₇ and the reduction is all ones. -/
theorem label_eq_D_iff (S : CompleteMUB) {k l : Fin 8} (h : k ≠ l) :
    label S k l = .D ↔
      (∀ i j, ‖ι (cross S k l i j)‖ = 1) ∧ redMat (Matrix.of (cross S k l)) = allOnes := by
  classical
  rw [label_eq_rawLabel S h]
  have hDaux := rawLabel_D_iff_aux S k l
  constructor
  · intro hlabel
    obtain ⟨hnotP, hD⟩ := hDaux.mp hlabel
    have hunits : ∀ i j, ‖ι (cross S k l i j)‖ = 1 := by
      intro i j
      by_contra hne
      exact hnotP ⟨i, j, hne⟩
    have hall : redMat (Matrix.of (cross S k l)) = allOnes := by
      apply (redMat_of_cross_eq_allOnes_iff S k l).mpr
      intro i j
      have hle : ‖ι (cross S k l i j)‖ ≤ 1 := le_of_eq (hunits i j)
      have hiff := red_eq_red_iff (x := ι (cross S k l i j))
        (y := (1 : ℂ_[7])) hle (by simp)
      rw [red_one] at hiff
      exact hiff.mpr (hD i j)
    exact ⟨hunits, hall⟩
  · rintro ⟨hunits, hall⟩
    apply hDaux.mpr
    constructor
    · intro hP
      obtain ⟨i, j, hij⟩ := hP
      exact hij (hunits i j)
    · intro i j
      have hle : ‖ι (cross S k l i j)‖ ≤ 1 := le_of_eq (hunits i j)
      have hred : red (ι (cross S k l i j)) = 1 :=
        (redMat_of_cross_eq_allOnes_iff S k l).mp hall i j
      have hiff := red_eq_red_iff (x := ι (cross S k l i j))
        (y := (1 : ℂ_[7])) hle (by simp)
      rw [red_one] at hiff
      exact hiff.mp hred

/-- The `P` label: some cross-ratio is a non-unit. -/
theorem label_eq_P_iff (S : CompleteMUB) {k l : Fin 8} (h : k ≠ l) :
    label S k l = .P ↔ ∃ i j, ‖ι (cross S k l i j)‖ ≠ 1 := by
  rw [label_eq_rawLabel S h]
  exact rawLabel_P_iff_aux S k l

end MUB7
