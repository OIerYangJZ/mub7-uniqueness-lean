import MUB7Defs

/-!
# Gram matrices and dephased matrices of pairs of bases

`gram S k l = B_k* B_l` and `cross S k l i j = M_ij M_00 / (M_i0 M_0j)` (the four-point
cross-ratio, i.e. the dephased matrix). Only unitarity and unbiasedness of the complete set are
used; we derive the algebraic identities needed in the 7-adic arguments.
-/

open Matrix

namespace MUB7

/-- The Gram matrix `B_k* B_l` of the bases `k, l`. -/
noncomputable def gram (S : CompleteMUB) (k l : Fin 8) : Matrix (ZMod 7) (ZMod 7) ℂ :=
  star (S.B k) * S.B l

/-- The dephased matrix, i.e. the four-point cross-ratio `H_ij = M_ij M_00 / (M_i0 M_0j)`. -/
noncomputable def cross (S : CompleteMUB) (k l : Fin 8) (i j : ZMod 7) : ℂ :=
  gram S k l i j * gram S k l 0 0 / (gram S k l i 0 * gram S k l 0 j)

variable (S : CompleteMUB)

theorem gram_normSq {k l : Fin 8} (h : k ≠ l) (i j : ZMod 7) :
    Complex.normSq (gram S k l i j) = 1 / 7 := by
  simpa [gram] using S.unbiased k l h i j

theorem gram_ne_zero {k l : Fin 8} (h : k ≠ l) (i j : ZMod 7) : gram S k l i j ≠ 0 := by
  intro hz
  have hnorm := gram_normSq S h i j
  rw [hz] at hnorm
  have hzero : Complex.normSq (0 : ℂ) = 0 := by simp
  rw [hzero] at hnorm
  norm_num at hnorm

/-- `1 / M_ij = 7 · conj M_ij`. -/
theorem inv_gram {k l : Fin 8} (h : k ≠ l) (i j : ZMod 7) :
    (gram S k l i j)⁻¹ = 7 * starRingEnd ℂ (gram S k l i j) := by
  have hnorm : (Complex.normSq (gram S k l i j) : ℂ) = (1 / 7 : ℂ) := by
    rw [gram_normSq S h i j]
    norm_num
  apply inv_eq_of_mul_eq_one_right
  calc
    gram S k l i j * (7 * starRingEnd ℂ (gram S k l i j))
        = 7 * (gram S k l i j * starRingEnd ℂ (gram S k l i j)) := by ring
    _ = 7 * (Complex.normSq (gram S k l i j) : ℂ) := by rw [Complex.mul_conj]
    _ = 1 := by
      rw [hnorm]
      norm_num

theorem gram_swap (k l : Fin 8) (i j : ZMod 7) :
    gram S l k j i = starRingEnd ℂ (gram S k l i j) := by
  have hmat : gram S l k = star (gram S k l) := by
    simp only [gram, star_mul, star_star]
  simpa [Matrix.star_apply] using congrFun (congrFun hmat j) i

theorem gram_self (k : Fin 8) : gram S k k = 1 := by
  simpa [gram] using (Matrix.mem_unitaryGroup_iff').1 (S.unitary k)

theorem gram_mul (k l m : Fin 8) : gram S k l * gram S l m = gram S k m := by
  have hl : S.B l * star (S.B l) = 1 :=
    (Matrix.mem_unitaryGroup_iff).1 (S.unitary l)
  calc
    gram S k l * gram S l m
        = star (S.B k) * S.B l * (star (S.B l) * S.B m) := by simp [gram]
    _ = star (S.B k) * (S.B l * star (S.B l)) * S.B m := by noncomm_ring
    _ = star (S.B k) * 1 * S.B m := by rw [hl]
    _ = star (S.B k) * S.B m := by simp
    _ = gram S k m := by simp [gram]

theorem cross_ne_zero {k l : Fin 8} (h : k ≠ l) (i j : ZMod 7) : cross S k l i j ≠ 0 := by
  unfold cross
  exact div_ne_zero
    (mul_ne_zero (gram_ne_zero S h i j) (gram_ne_zero S h 0 0))
    (mul_ne_zero (gram_ne_zero S h i 0) (gram_ne_zero S h 0 j))

theorem cross_zero_left {k l : Fin 8} (h : k ≠ l) (j : ZMod 7) : cross S k l 0 j = 1 := by
  unfold cross
  have hden : gram S k l 0 0 * gram S k l 0 j ≠ 0 :=
    mul_ne_zero (gram_ne_zero S h 0 0) (gram_ne_zero S h 0 j)
  rw [mul_comm (gram S k l 0 j) (gram S k l 0 0)]
  exact div_self hden

theorem cross_zero_right {k l : Fin 8} (h : k ≠ l) (i : ZMod 7) : cross S k l i 0 = 1 := by
  unfold cross
  have hden : gram S k l i 0 * gram S k l 0 0 ≠ 0 :=
    mul_ne_zero (gram_ne_zero S h i 0) (gram_ne_zero S h 0 0)
  exact div_self hden

theorem norm_cross {k l : Fin 8} (h : k ≠ l) (i j : ZMod 7) : ‖cross S k l i j‖ = 1 := by
  have hns : Complex.normSq (cross S k l i j) = 1 := by
    simp only [cross, div_eq_mul_inv, Complex.normSq_mul, Complex.normSq_inv]
    rw [gram_normSq S h i j, gram_normSq S h 0 0,
        gram_normSq S h i 0, gram_normSq S h 0 j]
    norm_num
  have hsq : ‖cross S k l i j‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hns
  have hnonneg : 0 ≤ ‖cross S k l i j‖ := norm_nonneg _
  have hprod : (‖cross S k l i j‖ - 1) * (‖cross S k l i j‖ + 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hprod with hzero | hzero
  · linarith
  · linarith

theorem conj_cross {k l : Fin 8} (h : k ≠ l) (i j : ZMod 7) :
    starRingEnd ℂ (cross S k l i j) = (cross S k l i j)⁻¹ := by
  have hns : Complex.normSq (cross S k l i j) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_cross S h i j]
    norm_num
  have hmul : cross S k l i j * starRingEnd ℂ (cross S k l i j) = 1 := by
    rw [Complex.mul_conj, hns]
    norm_num
  exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- Row cross-ratio formula for `cross i j / cross i' j`. -/
lemma cross_div_cross_row {k l : Fin 8} (h : k ≠ l) (i i' j : ZMod 7) :
    cross S k l i j / cross S k l i' j =
      (gram S k l i j / gram S k l i' j) *
        (gram S k l i' 0 / gram S k l i 0) := by
  have hij : gram S k l i j ≠ 0 := gram_ne_zero S h i j
  have hi'j : gram S k l i' j ≠ 0 := gram_ne_zero S h i' j
  have hi0 : gram S k l i 0 ≠ 0 := gram_ne_zero S h i 0
  have hi'0 : gram S k l i' 0 ≠ 0 := gram_ne_zero S h i' 0
  have h0j : gram S k l 0 j ≠ 0 := gram_ne_zero S h 0 j
  have h00 : gram S k l 0 0 ≠ 0 := gram_ne_zero S h 0 0
  unfold cross
  field_simp [hij, hi'j, hi0, hi'0, h0j, h00]

/-- `gram i j / gram i' j = 7 · gram i j · conj (gram i' j)`. -/
lemma gram_div_conj_row {k l : Fin 8} (h : k ≠ l) (i i' j : ZMod 7) :
    gram S k l i j / gram S k l i' j =
      (7 : ℂ) * gram S k l i j * starRingEnd ℂ (gram S k l i' j) := by
  rw [div_eq_mul_inv, inv_gram S h i' j]
  ring

/-- Column cross-ratio formula for `cross i j / cross i j'`. -/
lemma cross_div_cross_col {k l : Fin 8} (h : k ≠ l) (i j j' : ZMod 7) :
    cross S k l i j / cross S k l i j' =
      (gram S k l i j / gram S k l i j') *
        (gram S k l 0 j' / gram S k l 0 j) := by
  have hij : gram S k l i j ≠ 0 := gram_ne_zero S h i j
  have hij' : gram S k l i j' ≠ 0 := gram_ne_zero S h i j'
  have hi0 : gram S k l i 0 ≠ 0 := gram_ne_zero S h i 0
  have h0j : gram S k l 0 j ≠ 0 := gram_ne_zero S h 0 j
  have h0j' : gram S k l 0 j' ≠ 0 := gram_ne_zero S h 0 j'
  have h00 : gram S k l 0 0 ≠ 0 := gram_ne_zero S h 0 0
  unfold cross
  field_simp [hij, hij', hi0, h0j, h0j', h00]

/-- `gram i j / gram i j' = 7 · gram i j · conj (gram i j')`. -/
lemma gram_div_conj_col {k l : Fin 8} (h : k ≠ l) (i j j' : ZMod 7) :
    gram S k l i j / gram S k l i j' =
      (7 : ℂ) * gram S k l i j * starRingEnd ℂ (gram S k l i j') := by
  rw [div_eq_mul_inv, inv_gram S h i j']
  ring

/-- Row orthogonality: `∑ⱼ H_ij / H_i'j = 7 δ_ii'`. -/
theorem sum_cross_div_row {k l : Fin 8} (h : k ≠ l) (i i' : ZMod 7) :
    ∑ j, cross S k l i j / cross S k l i' j = if i = i' then 7 else 0 := by
  have hcross : ∀ j, cross S k l i j / cross S k l i' j =
      (gram S k l i' 0 / gram S k l i 0) *
        ((7 : ℂ) * gram S k l i j * starRingEnd ℂ (gram S k l i' j)) := by
    intro j
    rw [cross_div_cross_row S h i i' j, gram_div_conj_row S h i i' j]
    ring
  have hsum :
      (∑ j, gram S k l i j * starRingEnd ℂ (gram S k l i' j)) =
        if i = i' then 1 else 0 := by
    have hrow :
        (∑ j, gram S k l i j * starRingEnd ℂ (gram S k l i' j)) =
          (gram S k l * gram S l k) i i' := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [← gram_swap S k l i' j]
    rw [hrow]
    have hprod : gram S k l * gram S l k = 1 := by
      rw [gram_mul S k l k, gram_self S k]
    rw [hprod, Matrix.one_apply]
  calc
    ∑ j, cross S k l i j / cross S k l i' j
        = ∑ j, (gram S k l i' 0 / gram S k l i 0) *
            ((7 : ℂ) * gram S k l i j * starRingEnd ℂ (gram S k l i' j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hcross j]
    _ = (gram S k l i' 0 / gram S k l i 0) *
          (∑ j, (7 : ℂ) * gram S k l i j * starRingEnd ℂ (gram S k l i' j)) := by
          rw [Finset.mul_sum]
    _ = (gram S k l i' 0 / gram S k l i 0) *
          ((7 : ℂ) * ∑ j, gram S k l i j * starRingEnd ℂ (gram S k l i' j)) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = (gram S k l i' 0 / gram S k l i 0) *
          ((7 : ℂ) * (if i = i' then 1 else 0)) := by
          rw [hsum]
    _ = if i = i' then 7 else 0 := by
          by_cases hii : i = i'
          · subst i'
            have hg : gram S k l i 0 ≠ 0 := gram_ne_zero S h i 0
            simp [div_self hg]
          · simp [hii]

/-- Column orthogonality: `∑ᵢ H_ij / H_ij' = 7 δ_jj'`. -/
theorem sum_cross_div_col {k l : Fin 8} (h : k ≠ l) (j j' : ZMod 7) :
    ∑ i, cross S k l i j / cross S k l i j' = if j = j' then 7 else 0 := by
  have hcross : ∀ i, cross S k l i j / cross S k l i j' =
      (gram S k l 0 j' / gram S k l 0 j) *
        ((7 : ℂ) * gram S k l i j * starRingEnd ℂ (gram S k l i j')) := by
    intro i
    rw [cross_div_cross_col S h i j j', gram_div_conj_col S h i j j']
    ring
  have hsum :
      (∑ i, gram S k l i j * starRingEnd ℂ (gram S k l i j')) =
        if j = j' then 1 else 0 := by
    have hcol :
        (∑ i, gram S k l i j * starRingEnd ℂ (gram S k l i j')) =
          (gram S l k * gram S k l) j' j := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [← gram_swap S k l i j']
      ring
    rw [hcol]
    have hprod : gram S l k * gram S k l = 1 := by
      rw [gram_mul S l k l, gram_self S l]
    rw [hprod, Matrix.one_apply]
    by_cases hjj : j = j'
    · subst j'
      simp
    · simp [hjj, Ne.symm hjj]
  calc
    ∑ i, cross S k l i j / cross S k l i j'
        = ∑ i, (gram S k l 0 j' / gram S k l 0 j) *
            ((7 : ℂ) * gram S k l i j * starRingEnd ℂ (gram S k l i j')) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hcross i]
    _ = (gram S k l 0 j' / gram S k l 0 j) *
          (∑ i, (7 : ℂ) * gram S k l i j * starRingEnd ℂ (gram S k l i j')) := by
          rw [Finset.mul_sum]
    _ = (gram S k l 0 j' / gram S k l 0 j) *
          ((7 : ℂ) * ∑ i, gram S k l i j * starRingEnd ℂ (gram S k l i j')) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (gram S k l 0 j' / gram S k l 0 j) *
          ((7 : ℂ) * (if j = j' then 1 else 0)) := by
          rw [hsum]
    _ = if j = j' then 7 else 0 := by
          by_cases hjj : j = j'
          · subst j'
            have hg : gram S k l 0 j ≠ 0 := gram_ne_zero S h 0 j
            simp [div_self hg]
          · simp [hjj]

end MUB7
