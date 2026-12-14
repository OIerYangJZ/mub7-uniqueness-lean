import MUB7Label
import MUB7Val
import MUB7Unit33

/-!
# Preparations for unit triangles (§1 of `notes/unit-triangle.md`)

* T0: if the two residual ranks are `{3,4}` and the rows and columns are pairwise distinct, every
  `3 × 3` submatrix has rank at least two.
* T1: with `g = i√7`, `u_AB = ι(g · B_A* B_B)` satisfies `u_BA = -(u_AB⁻)ᵀ` and
  `u_AB u_BC = ι(g) u_AC`, and the triangle product `T_ijk = u_AB(i,j) u_BC(j,k) u_CA(k,i)` sums
  to `-ι(g)` along each index.
* T3: depth of the determinant. For a matrix satisfying `CHad` whose two reduced ranks sum to
  seven, `val det = 6 (7 - rank)`.
-/

open Matrix

namespace MUB7

/-! ## T1: identities for the triangle product -/

/-- `g = i√7`, `g² = -7`. -/
noncomputable def gC : ℂ := Complex.I * (Real.sqrt 7 : ℂ)

theorem gC_sq : gC ^ 2 = -7 := by
  have hI : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
  have hsqrt : (Real.sqrt 7 : ℂ) * (Real.sqrt 7 : ℂ) = ((7 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (show (0 : ℝ) ≤ 7 by norm_num)]
  unfold gC
  calc
    (Complex.I * (Real.sqrt 7 : ℂ)) ^ 2
        = (Complex.I * Complex.I) * ((Real.sqrt 7 : ℂ) * (Real.sqrt 7 : ℂ)) := by ring
    _ = (-1) * ((7 : ℝ) : ℂ) := by rw [hI, hsqrt]
    _ = (-1) * (7 : ℂ) := by norm_num
    _ = -7 := by norm_num

theorem gC_ne_zero : gC ≠ 0 := by
  intro hz
  have hsq := gC_sq
  rw [hz] at hsq
  norm_num at hsq

/-- `u_AB(i,j) = ι(g ⟨A_i, B_j⟩)`. -/
noncomputable def uu (S : CompleteMUB) (A B : Fin 8) (i j : ZMod 7) : ℂ_[7] :=
  ι (gC * gram S A B i j)

theorem uu_ne_zero (S : CompleteMUB) {A B : Fin 8} (h : A ≠ B) (i j : ZMod 7) :
    uu S A B i j ≠ 0 := by
  intro hzero
  have h0 : ι (gC * gram S A B i j) = 0 := by
    simpa [uu] using hzero
  have hprod0 : gC * gram S A B i j = 0 := by
    apply ι.injective
    simpa using h0
  exact mul_ne_zero gC_ne_zero (gram_ne_zero S h i j) hprod0

theorem uu_swap (S : CompleteMUB) {A B : Fin 8} (h : A ≠ B) (i j : ZMod 7) :
    uu S B A j i = -(uu S A B i j)⁻¹ := by
  have hconj : starRingEnd ℂ (gram S A B i j) = (gram S A B i j)⁻¹ / 7 := by
    rw [inv_gram S h i j]
    field_simp
  have hg_inv : gC⁻¹ = -gC / 7 := by
    apply inv_eq_of_mul_eq_one_right
    rw [show gC * (-gC / 7) = -(gC ^ 2) / 7 by ring, gC_sq]
    norm_num
  have hdiv : gC / 7 = -gC⁻¹ := by
    rw [hg_inv]
    ring
  have harg : gC * starRingEnd ℂ (gram S A B i j) = -(gC * gram S A B i j)⁻¹ := by
    rw [hconj]
    calc
      gC * ((gram S A B i j)⁻¹ / 7) = (gC / 7) * (gram S A B i j)⁻¹ := by ring
      _ = (-gC⁻¹) * (gram S A B i j)⁻¹ := by rw [hdiv]
      _ = -(gC * gram S A B i j)⁻¹ := by
            rw [_root_.mul_inv_rev]
            ring
  unfold uu
  rw [gram_swap S A B i j, harg, map_neg, map_inv₀]

theorem sum_uu_mul (S : CompleteMUB) (A B C : Fin 8) (i k : ZMod 7) :
    ∑ j, uu S A B i j * uu S B C j k = ι gC * uu S A C i k := by
  have hmain : (∑ j, (gC * gram S A B i j) * (gC * gram S B C j k))
      = gC * (gC * gram S A C i k) := by
    rw [show (∑ j, (gC * gram S A B i j) * (gC * gram S B C j k))
        = gC * gC * ∑ j, gram S A B i j * gram S B C j k by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring]
    rw [← Matrix.mul_apply, gram_mul]
    ring
  calc
    ∑ j, uu S A B i j * uu S B C j k
        = ι (∑ j, (gC * gram S A B i j) * (gC * gram S B C j k)) := by
          simp only [uu, ← map_mul, ← map_sum]
    _ = ι (gC * (gC * gram S A C i k)) := by rw [hmain]
    _ = ι gC * uu S A C i k := by
          simp only [uu, ← map_mul]

theorem val_ι_gC : val (ι gC) = 3 := by
  have hx : ι gC ≠ 0 := by
    intro hz
    have hg0 : gC = 0 := ι.injective (by simpa using hz)
    exact gC_ne_zero hg0
  have hsq : (ι gC) ^ 2 = (-7 : ℂ_[7]) := by
    calc
      (ι gC) ^ 2 = ι (gC ^ 2) := by rw [← map_pow]
      _ = ι (-7 : ℂ) := by rw [gC_sq]
      _ = (-7 : ℂ_[7]) := by
            rw [show (-7 : ℂ) = -(7 : ℂ) by norm_num, map_neg, ι_seven]
  have hv : val ((ι gC) ^ 2) = 2 * val (ι gC) := by
    simpa using val_pow (x := ι gC) hx 2
  have h6 : val (-7 : ℂ_[7]) = 6 := by
    rw [val_neg, val_seven]
  have hv6 : 6 = 2 * val (ι gC) := by
    calc
      6 = val (-7 : ℂ_[7]) := h6.symm
      _ = val ((ι gC) ^ 2) := by rw [hsq]
      _ = 2 * val (ι gC) := hv
  linarith

/-- The triangle product summed over the first index is `-ι(g)` (the versions for the other two
indices follow by cyclic rotation). -/
theorem sum_tri (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A)
    (j k : ZMod 7) :
    ∑ i, uu S A B i j * uu S B C j k * uu S C A k i = -ι gC := by
  have hBCne : uu S B C j k ≠ 0 := uu_ne_zero S hBC j k
  have hsum : ∑ i, uu S C A k i * uu S A B i j = ι gC * uu S C B k j :=
    sum_uu_mul S C A B k j
  have hswap : uu S C B k j = -(uu S B C j k)⁻¹ := uu_swap S hBC j k
  calc
    ∑ i, uu S A B i j * uu S B C j k * uu S C A k i
        = uu S B C j k * (∑ i, uu S C A k i * uu S A B i j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = uu S B C j k * (ι gC * uu S C B k j) := by rw [hsum]
    _ = uu S B C j k * (ι gC * (-(uu S B C j k)⁻¹)) := by rw [hswap]
    _ = -(uu S B C j k * (uu S B C j k)⁻¹) * ι gC := by ring
    _ = -ι gC := by
          rw [mul_inv_cancel₀ hBCne]
          ring

/-- `u_AB` is the dephased matrix times row and column factors:
`u_AB(i,j) = α_i β_j ι(cross_ij)`. -/
theorem uu_eq_cross (S : CompleteMUB) {A B : Fin 8} (h : A ≠ B) (i j : ZMod 7) :
    uu S A B i j =
      (ι gC * ι (gram S A B i 0) / ι (gram S A B 0 0)) * ι (gram S A B 0 j) *
        ι (cross S A B i j) := by
  have h00 : gram S A B 0 0 ≠ 0 := gram_ne_zero S h 0 0
  have hi0 : gram S A B i 0 ≠ 0 := gram_ne_zero S h i 0
  have h0j : gram S A B 0 j ≠ 0 := gram_ne_zero S h 0 j
  have hij : gram S A B i j ≠ 0 := gram_ne_zero S h i j
  have hden : gram S A B i 0 * gram S A B 0 j ≠ 0 := mul_ne_zero hi0 h0j
  have harg : gC * gram S A B i j =
      (gC * gram S A B i 0 / gram S A B 0 0) * gram S A B 0 j *
        (gram S A B i j * gram S A B 0 0 /
          (gram S A B i 0 * gram S A B 0 j)) := by
    field_simp [h00, hi0, h0j, hij, hden]
  unfold uu cross
  rw [harg]
  simp only [map_mul, map_div₀]

end MUB7
