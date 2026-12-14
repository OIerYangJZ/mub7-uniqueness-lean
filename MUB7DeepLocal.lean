import MUB7Deep
import MUB7LocData

/-!
# §3.3 of the main proof: the four-basis lemma for deep edges

Let `EB` and `EC` be deep edges (with `E` as coordinate basis). Put `g = ι(i√7)` (`val g = 3`),
`H^B = ι(cross S E B)`, `A_ij = (H^B_ij - 1)/g`, `a_j = red A_{·j}`; similarly for `C` (`D`, `d`).
The ratio of the two reference columns (column 0 of each, normalized to one at coordinate 0) is
`q`. The quotient sums are
`S⁺_jk = Σ_i q_i H^C_ik / H^B_ij` and `S⁻_jk = Σ_i q_i⁻¹ H^B_ij / H^C_ik`, with `S⁺ S⁻ = 7`.

1. All coordinates of `q` have the same valuation (the reference columns of two deep neighbours
   automatically have the same differences of coordinate valuations);
2. hence every `S^±_jk` has valuation exactly 3 (mixed differences in both directions force every
   term to balance);
3. `red q = 1` (balancing forces the two reference columns to have a common residual direction);
4. `red(S⁺/g) ≡ ε`, `red(S⁻/g) ≡ -ε` with `ε² = 1`, and `val (q - 1) > 3/2` (equation (4));
5. the third edge `BC` is deep; the cyclic identity for three outer bases is contradictory in
   characteristic seven.
-/

open Matrix

namespace MUB7

/-- The image in ℂ₇ of the dephased matrix with `E` as coordinate basis. -/
noncomputable def Hm (S : CompleteMUB) (E B : Fin 8) (i j : ZMod 7) : ℂ_[7] :=
  ι (cross S E B i j)

/-- The ratio `q_i = c_i / b_i` of the two reference columns (column 0, normalized to one at
coordinate 0). -/
noncomputable def qr (S : CompleteMUB) (E B C : Fin 8) (i : ZMod 7) : ℂ_[7] :=
  ι ((gram S E C i 0 / gram S E C 0 0) / (gram S E B i 0 / gram S E B 0 0))

noncomputable def Sp (S : CompleteMUB) (E B C : Fin 8) (j k : ZMod 7) : ℂ_[7] :=
  ∑ i, qr S E B C i * Hm S E C i k / Hm S E B i j

noncomputable def Sm (S : CompleteMUB) (E B C : Fin 8) (j k : ZMod 7) : ℂ_[7] :=
  ∑ i, (qr S E B C i)⁻¹ * Hm S E B i j / Hm S E C i k

variable (S : CompleteMUB) {E B C : Fin 8}

theorem qr_zero (hEB : E ≠ B) (hEC : E ≠ C) : qr S E B C 0 = 1 := by
  unfold qr
  rw [div_self (gram_ne_zero S hEC 0 0), div_self (gram_ne_zero S hEB 0 0), div_one, map_one]

theorem qr_ne_zero (hEB : E ≠ B) (hEC : E ≠ C) (i : ZMod 7) : qr S E B C i ≠ 0 := by
  unfold qr
  rw [map_ne_zero]
  exact div_ne_zero (div_ne_zero (gram_ne_zero S hEC i 0) (gram_ne_zero S hEC 0 0))
    (div_ne_zero (gram_ne_zero S hEB i 0) (gram_ne_zero S hEB 0 0))

/-- Over ℂ: `S⁺_jk = 7 (G^B_0j / G^C_0k) G^{BC}_jk`. -/
private lemma Sp_complex (hEB : E ≠ B) (hEC : E ≠ C) (j k : ZMod 7) :
    ∑ i, (gram S E C i 0 / gram S E C 0 0) / (gram S E B i 0 / gram S E B 0 0) *
      cross S E C i k / cross S E B i j =
    7 * (gram S E B 0 j / gram S E C 0 k) * gram S B C j k := by
  have hterm : ∀ i, (gram S E C i 0 / gram S E C 0 0) / (gram S E B i 0 / gram S E B 0 0) *
      cross S E C i k / cross S E B i j =
      7 * (gram S E B 0 j / gram S E C 0 k) * (gram S B E j i * gram S E C i k) := by
    intro i
    have hconj : starRingEnd ℂ (gram S E B i j) = (gram S E B i j)⁻¹ / 7 := by
      rw [inv_gram S hEB i j]; ring
    rw [gram_swap S E B i j, hconj]
    unfold cross
    field_simp [gram_ne_zero S hEB i 0, gram_ne_zero S hEB 0 0, gram_ne_zero S hEB i j,
      gram_ne_zero S hEB 0 j, gram_ne_zero S hEC i 0, gram_ne_zero S hEC 0 0,
      gram_ne_zero S hEC i k, gram_ne_zero S hEC 0 k]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, ← Matrix.mul_apply, gram_mul]

/-- Over ℂ: `S⁻_jk = 7 (G^C_0k / G^B_0j) G^{CB}_kj`. -/
private lemma Sm_complex (hEB : E ≠ B) (hEC : E ≠ C) (j k : ZMod 7) :
    ∑ i, ((gram S E C i 0 / gram S E C 0 0) / (gram S E B i 0 / gram S E B 0 0))⁻¹ *
      cross S E B i j / cross S E C i k =
    7 * (gram S E C 0 k / gram S E B 0 j) * gram S C B k j := by
  have hterm : ∀ i, ((gram S E C i 0 / gram S E C 0 0) / (gram S E B i 0 / gram S E B 0 0))⁻¹ *
      cross S E B i j / cross S E C i k =
      7 * (gram S E C 0 k / gram S E B 0 j) * (gram S C E k i * gram S E B i j) := by
    intro i
    have hconj : starRingEnd ℂ (gram S E C i k) = (gram S E C i k)⁻¹ / 7 := by
      rw [inv_gram S hEC i k]; ring
    rw [gram_swap S E C i k, hconj]
    unfold cross
    field_simp [gram_ne_zero S hEB i 0, gram_ne_zero S hEB 0 0, gram_ne_zero S hEB i j,
      gram_ne_zero S hEB 0 j, gram_ne_zero S hEC i 0, gram_ne_zero S hEC 0 0,
      gram_ne_zero S hEC i k, gram_ne_zero S hEC 0 k]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, ← Matrix.mul_apply, gram_mul]

theorem Sp_eq (hEB : E ≠ B) (hEC : E ≠ C) (j k : ZMod 7) :
    Sp S E B C j k = ι (7 * (gram S E B 0 j / gram S E C 0 k) * gram S B C j k) := by
  rw [← Sp_complex S hEB hEC j k]
  simp only [Sp, qr, Hm, map_sum, map_mul, map_div₀]

theorem Sm_eq (hEB : E ≠ B) (hEC : E ≠ C) (j k : ZMod 7) :
    Sm S E B C j k = ι (7 * (gram S E C 0 k / gram S E B 0 j) * gram S C B k j) := by
  rw [← Sm_complex S hEB hEC j k]
  simp only [Sm, qr, Hm, map_sum, map_mul, map_div₀, map_inv₀]

/-- Unbiasedness: `S⁺_jk S⁻_jk = 7`. -/
theorem Sp_mul_Sm (hEB : E ≠ B) (hEC : E ≠ C) (hBC : B ≠ C) (j k : ZMod 7) :
    Sp S E B C j k * Sm S E B C j k = 7 := by
  rw [Sp_eq S hEB hEC, Sm_eq S hEB hEC, ← map_mul, ← ι_seven]
  congr 1
  have hn : gram S B C j k * starRingEnd ℂ (gram S B C j k) = 1 / 7 := by
    rw [Complex.mul_conj, gram_normSq S hBC j k]; norm_num
  rw [gram_swap S B C j k]
  have h1 := gram_ne_zero S hEB 0 j
  have h2 := gram_ne_zero S hEC 0 k
  calc 7 * (gram S E B 0 j / gram S E C 0 k) * gram S B C j k *
        (7 * (gram S E C 0 k / gram S E B 0 j) * starRingEnd ℂ (gram S B C j k))
      = 49 * (gram S B C j k * starRingEnd ℂ (gram S B C j k)) := by field_simp; ring
    _ = 7 := by rw [hn]; norm_num

/-- `Hm S E B` is a deep matrix with row 0 as base row (`MUB7LocData.DeepMat`). -/
theorem deepMat_Hm {B : Fin 8} (hEB : E ≠ B) (h : IsDeep S E B) : DeepMat 0 (Hm S E B) := by
  have hc := cross_chad S hEB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [Hm, cross_zero_right S hEB]
  · intro j; simp [Hm, cross_zero_left S hEB]
  · intro i j; exact h i j
  · intro j j'
    have := congrArg ι (hc.col_orth j j')
    simp only [Matrix.of_apply, map_sum, map_div₀] at this
    unfold Hm
    rw [this]
    split_ifs <;> simp [ι_seven]
  · intro i i'
    have := congrArg ι (hc.row_orth i i')
    simp only [Matrix.of_apply, map_sum, map_div₀] at this
    unfold Hm
    rw [this]
    split_ifs <;> simp [ι_seven]

theorem hprod_Hm (hEB : E ≠ B) (hEC : E ≠ C) (hBC : B ≠ C) (j k : ZMod 7) :
    sumP (Hm S E B) (Hm S E C) (qr S E B C) j k *
      sumP (Hm S E C) (Hm S E B) (fun i => (qr S E B C i)⁻¹) k j = 7 :=
  Sp_mul_Sm S hEB hEC hBC j k

/-- Step 1: all coordinates of the ratio of the two reference columns have the same valuation. -/
theorem deep_qr_val_const (hEB : E ≠ B) (hEC : E ≠ C) (hBC : B ≠ C)
    (h1 : IsDeep S E B) (h2 : IsDeep S E C) (i i' : ZMod 7) :
    val (qr S E B C i) = val (qr S E B C i') := by
  have := (deepMat_Hm S hEB h1).norm_q_const (deepMat_Hm S hEC h2) (qr S E B C)
    (qr_ne_zero S hEB hEC) (hprod_Hm S hEB hEC hBC) i i'
  unfold val; rw [this]

/-- Step 2: every quotient sum has valuation exactly 3. -/
theorem deep_S_val (hEB : E ≠ B) (hEC : E ≠ C) (hBC : B ≠ C)
    (h1 : IsDeep S E B) (h2 : IsDeep S E C) (j k : ZMod 7) :
    Sp S E B C j k ≠ 0 ∧ val (Sp S E B C j k) = 3 ∧ val (Sm S E B C j k) = 3 := by
  obtain ⟨hP, hN, -, -⟩ := (deepMat_Hm S hEB h1).S_all (deepMat_Hm S hEC h2) (qr S E B C)
    (qr_zero S hEB hEC) (qr_ne_zero S hEB hEC) (hprod_Hm S hEB hEC hBC) j k
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have : ‖Sp S E B C j k‖ = ‖g7‖ := hP
    rw [h0, norm_zero] at this
    exact g7_ne_zero (norm_eq_zero.mp this.symm)
  · have : ‖Sp S E B C j k‖ = ‖g7‖ := hP
    unfold val; rw [this]; exact val_g7
  · have : ‖Sm S E B C j k‖ = ‖g7‖ := hN
    unfold val; rw [this]; exact val_g7

/-- Step 3: `red q = 1`. -/
theorem deep_red_qr (hEB : E ≠ B) (hEC : E ≠ C) (hBC : B ≠ C)
    (h1 : IsDeep S E B) (h2 : IsDeep S E C) (i : ZMod 7) :
    red (qr S E B C i) = 1 :=
  (deepMat_Hm S hEB h1).red_q_one (deepMat_Hm S hEC h2) (qr S E B C) (qr_zero S hEB hEC)
    (qr_ne_zero S hEB hEC) (hprod_Hm S hEB hEC hBC) i

/-- Step 4 (equation (4)): `red(S⁺/g)` is a constant `ε`, `red(S⁻/g) = -ε`, and `ε² = 1`. -/
theorem deep_eps (hEB : E ≠ B) (hEC : E ≠ C) (hBC : B ≠ C)
    (h1 : IsDeep S E B) (h2 : IsDeep S E C) :
    ∃ ε : k7, ε ^ 2 = 1 ∧ ∀ j k, red (Sp S E B C j k / g7) = ε ∧
      red (Sm S E B C j k / g7) = -ε := by
  obtain ⟨-, -, ⟨ε, hε, hεP, hεN⟩, -, -⟩ := (deepMat_Hm S hEB h1).step4 (deepMat_Hm S hEC h2)
    (qr S E B C) (qr_zero S hEB hEC) (qr_ne_zero S hEB hEC) (hprod_Hm S hEB hEC hBC)
  refine ⟨ε, hε, fun j k => ?_⟩
  obtain ⟨-, -, hP, hN⟩ := (deepMat_Hm S hEB h1).S_all (deepMat_Hm S hEC h2) (qr S E B C)
    (qr_zero S hEB hEC) (qr_ne_zero S hEB hEC) (hprod_Hm S hEB hEC hBC) j k
  exact ⟨hP.trans hεP, hN.trans hεN⟩

/-- Second half of step 4: `val (q - 1) > 3/2`. -/
theorem deep_qr_close (hEB : E ≠ B) (hEC : E ≠ C) (hBC : B ≠ C)
    (h1 : IsDeep S E B) (h2 : IsDeep S E C) (i : ZMod 7) :
    qr S E B C i = 1 ∨ 3 / 2 < val (qr S E B C i - 1) := by
  by_cases h : qr S E B C i = 1
  · exact Or.inl h
  · right
    have hne : qr S E B C i - 1 ≠ 0 := sub_ne_zero.mpr h
    have hc := (deepMat_Hm S hEB h1).q_close (deepMat_Hm S hEC h2) (qr S E B C)
      (qr_zero S hEB hEC) (qr_ne_zero S hEB hEC) (hprod_Hm S hEB hEC hBC) i
    rw [← norm_pow] at hc
    have hv : val g7 < val ((qr S E B C i - 1) ^ 2) := lt_of_not_ge (fun hle =>
      absurd ((val_le_val_iff (pow_ne_zero 2 hne) g7_ne_zero).mp hle) (not_le.mpr hc))
    rw [val_g7, val_pow hne] at hv
    push_cast at hv
    linarith

/-- The cross-ratios of `BC` expressed through the forward quotient sums. -/
theorem cross_eq_Sp (hEB : E ≠ B) (hEC : E ≠ C) (hBC : B ≠ C) (j k : ZMod 7) :
    ι (cross S B C j k) = Sp S E B C j k * Sp S E B C 0 0 /
      (Sp S E B C j 0 * Sp S E B C 0 k) := by
  have a1 := gram_ne_zero S hEB 0 j
  have a2 := gram_ne_zero S hEB 0 0
  have a3 := gram_ne_zero S hEC 0 k
  have a4 := gram_ne_zero S hEC 0 0
  have b3 := gram_ne_zero S hBC j 0
  have b4 := gram_ne_zero S hBC 0 k
  have key : cross S B C j k =
      7 * (gram S E B 0 j / gram S E C 0 k) * gram S B C j k *
        (7 * (gram S E B 0 0 / gram S E C 0 0) * gram S B C 0 0) /
      (7 * (gram S E B 0 j / gram S E C 0 0) * gram S B C j 0 *
        (7 * (gram S E B 0 0 / gram S E C 0 k) * gram S B C 0 k)) := by
    unfold cross
    have hY : 7 * (gram S E B 0 j / gram S E C 0 0) * gram S B C j 0 *
        (7 * (gram S E B 0 0 / gram S E C 0 k) * gram S B C 0 k) ≠ 0 := by
      simp [a1, a2, a3, a4, b3, b4]
    rw [div_eq_div_iff (mul_ne_zero b3 b4) hY]
    ring
  rw [Sp_eq S hEB hEC j k, Sp_eq S hEB hEC 0 0, Sp_eq S hEB hEC j 0, Sp_eq S hEB hEC 0 k,
    ← map_mul, ← map_mul, ← map_div₀, key]

/-- Step 5 (transitivity of deep edges): `BC` is deep. This proves `MUB7Deep.deep_trans`. -/
theorem deep_third (hEB : E ≠ B) (hEC : E ≠ C) (hBC : B ≠ C)
    (h1 : IsDeep S E B) (h2 : IsDeep S E C) : IsDeep S B C := by
  intro j k
  rw [cross_eq_Sp S hEB hEC hBC j k]
  exact (deepMat_Hm S hEB h1).cross_deep (deepMat_Hm S hEC h2) (qr S E B C) (qr_zero S hEB hEC)
    (qr_ne_zero S hEB hEC) (hprod_Hm S hEB hEC hBC) j k

/-- Step 5 (three outer rays): no basis has three deep edges. This proves
`MUB7Deep.deep_no_three`. -/
theorem deep_three_false {D : Fin 8} (hEB : E ≠ B) (hEC : E ≠ C) (hED : E ≠ D) (hBC : B ≠ C)
    (hBD : B ≠ D) (hCD : C ≠ D) (h1 : IsDeep S E B) (h2 : IsDeep S E C) (h3 : IsDeep S E D) :
    False := by
  have hrst : ∀ i, qr S E B C i * qr S E C D i * qr S E D B i = 1 := by
    intro i
    unfold qr
    rw [← map_mul, ← map_mul]
    have a1 := gram_ne_zero S hEB i 0
    have a2 := gram_ne_zero S hEB 0 0
    have a3 := gram_ne_zero S hEC i 0
    have a4 := gram_ne_zero S hEC 0 0
    have a5 := gram_ne_zero S hED i 0
    have a6 := gram_ne_zero S hED 0 0
    rw [show gram S E C i 0 / gram S E C 0 0 / (gram S E B i 0 / gram S E B 0 0) *
        (gram S E D i 0 / gram S E D 0 0 / (gram S E C i 0 / gram S E C 0 0)) *
        (gram S E B i 0 / gram S E B 0 0 / (gram S E D i 0 / gram S E D 0 0)) = 1 by
      field_simp, map_one]
  exact DeepMat.three_false (deepMat_Hm S hEB h1) (deepMat_Hm S hEC h2) (deepMat_Hm S hED h3)
    (qr S E B C) (qr S E C D) (qr S E D B) (qr_zero S hEB hEC) (qr_zero S hEC hED)
    (qr_zero S hED hEB) (qr_ne_zero S hEB hEC) (qr_ne_zero S hEC hED) (qr_ne_zero S hED hEB)
    hrst (hprod_Hm S hEB hEC hBC) (hprod_Hm S hEC hED hCD) (hprod_Hm S hED hEB (Ne.symm hBD))

end MUB7
