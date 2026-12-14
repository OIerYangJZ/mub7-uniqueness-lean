import MUB7TriBase
import MUB7Res

/-!
# Abstract data for the local four-basis statement on deep edges

`DeepMat r H`: a matrix of complex Hadamard type (row and column orthogonality relations `= 7δ`),
dephased with row `r` as base row and column `0` as reference column, whose entries are all
congruent to one modulo `g = ι(i√7)`. Write `A = (H - 1)/g` and `a = red A`.

* row `r` and column `0` of `a` vanish, and all row sums and column sums of `a` vanish;
* for `j, j' ≠ 0`, `Σ_i a_ij a_ij' = δ + 1` (`Gram = I + J`);
* columns `1..5` are linearly independent and hence span `V = {x_r = 0, Σ x = 0}` (of dimension
  five).

`reframe`: move the base row to an arbitrary `r'` (`H_ij / H_r'j`); this is used in the step that
places the base row outside the support.
-/

open Matrix

namespace MUB7

/-- `g = ι(i√7)`. -/
noncomputable abbrev g7 : ℂ_[7] := ι gC

theorem g7_ne_zero : g7 ≠ 0 := by
  intro h
  exact gC_ne_zero (ι.injective (by simpa using h))

theorem val_g7 : val g7 = 3 := val_ι_gC

theorem g7_sq : g7 ^ 2 = -7 := by
  show (ι gC) ^ 2 = -7
  rw [← map_pow, gC_sq, show (-7 : ℂ) = -(7 : ℂ) by norm_num, map_neg, ι_seven]

theorem norm_g7_lt_one : ‖g7‖ < 1 :=
  (val_pos_iff g7_ne_zero).mp (by rw [val_g7]; norm_num)

theorem red_g7 : red g7 = 0 := (red_eq_zero_iff norm_g7_lt_one.le).mpr norm_g7_lt_one

theorem seven_eq_neg_g7_sq : (7 : ℂ_[7]) = -g7 ^ 2 := by rw [g7_sq]; ring

/-- If `‖x - 1‖ < 1`, then `‖x‖ = 1`. -/
theorem ld_norm_eq_one {x : ℂ_[7]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have hupper : ‖x‖ ≤ 1 := by
    have hle := IsUltrametricDist.norm_add_le_max (x - 1) (1 : ℂ_[7])
    have hx : x - 1 + 1 = x := by ring
    rw [hx, norm_one] at hle
    exact hle.trans (max_eq_right (le_of_lt h)).le
  have hlower : 1 ≤ ‖x‖ := by
    have hle := IsUltrametricDist.norm_add_le_max x (-(x - 1))
    have hx : x + -(x - 1) = 1 := by ring
    rw [hx, norm_one, norm_neg] at hle
    by_contra hcon
    have hxlt : ‖x‖ < 1 := not_le.mp hcon
    have hmax : max ‖x‖ ‖x - 1‖ < 1 := max_lt hxlt h
    linarith
  exact le_antisymm hupper hlower

theorem ld_ne_zero_of_norm_eq_one {x : ℂ_[7]} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro hx; rw [hx, norm_zero] at h; exact zero_ne_one h

theorem ld_red_two : red (2 : ℂ_[7]) = 2 := by
  rw [show (2 : ℂ_[7]) = 1 + 1 by norm_num, red_add (by simp) (by simp), red_one]
  norm_num

theorem ld_six_ne_zero : (6 : k7) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff k7 7 6).mp (by exact_mod_cast h)
  omega

theorem ld_two_ne_zero : (2 : k7) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff k7 7 2).mp (by exact_mod_cast h)
  omega

/-- A dephased deep matrix with row `r` as base row and column `0` as reference column. -/
structure DeepMat (r : ZMod 7) (H : ZMod 7 → ZMod 7 → ℂ_[7]) : Prop where
  col0 : ∀ i, H i 0 = 1
  rowr : ∀ j, H r j = 1
  deep : ∀ i j, ‖H i j - 1‖ ≤ ‖g7‖
  col_orth : ∀ j j', ∑ i, H i j / H i j' = if j = j' then 7 else 0
  row_orth : ∀ i i', ∑ j, H i j / H i' j = if i = i' then 7 else 0

/-- `A_ij = (H_ij - 1)/g`. -/
noncomputable def dA (H : ZMod 7 → ZMod 7 → ℂ_[7]) (i j : ZMod 7) : ℂ_[7] :=
  (H i j - 1) / g7

/-- `a_ij = red A_ij`. -/
noncomputable def rA (H : ZMod 7 → ZMod 7 → ℂ_[7]) (i j : ZMod 7) : k7 :=
  red (dA H i j)

namespace DeepMat

variable {r : ZMod 7} {H : ZMod 7 → ZMod 7 → ℂ_[7]}

theorem norm_eq_one (h : DeepMat r H) (i j : ZMod 7) : ‖H i j‖ = 1 :=
  ld_norm_eq_one ((h.deep i j).trans_lt norm_g7_lt_one)

theorem ne_zero (h : DeepMat r H) (i j : ZMod 7) : H i j ≠ 0 :=
  ld_ne_zero_of_norm_eq_one (h.norm_eq_one i j)

theorem norm_dA_le (h : DeepMat r H) (i j : ZMod 7) : ‖dA H i j‖ ≤ 1 := by
  unfold dA
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr g7_ne_zero)).mpr (h.deep i j)

theorem H_eq (i j : ZMod 7) : H i j = 1 + g7 * dA H i j := by
  unfold dA
  rw [mul_comm, div_mul_cancel₀ (H i j - 1) g7_ne_zero]
  ring

theorem red_H (h : DeepMat r H) (i j : ZMod 7) : red (H i j) = 1 := by
  have hg : ‖g7 * dA H i j‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖g7‖ * ‖dA H i j‖ ≤ 1 * 1 :=
          mul_le_mul norm_g7_lt_one.le (h.norm_dA_le i j) (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  rw [H_eq (H := H) i j, red_add (by simp) hg, red_mul norm_g7_lt_one.le (h.norm_dA_le i j), red_g7,
    red_one]
  ring

theorem dA_rowr (h : DeepMat r H) (j : ZMod 7) : dA H r j = 0 := by
  simp [dA, h.rowr j]

theorem dA_col0 (h : DeepMat r H) (i : ZMod 7) : dA H i 0 = 0 := by
  simp [dA, h.col0 i]

theorem rA_rowr (h : DeepMat r H) (j : ZMod 7) : rA H r j = 0 := by
  rw [rA, h.dA_rowr j, red_zero]

theorem rA_col0 (h : DeepMat r H) (i : ZMod 7) : rA H i 0 = 0 := by
  rw [rA, h.dA_col0 i, red_zero]

theorem sum_col (h : DeepMat r H) {j : ZMod 7} (hj : j ≠ 0) : ∑ i, H i j = 0 := by
  have := h.col_orth j 0
  simp only [h.col0, div_one, if_neg hj] at this
  exact this

theorem sum_inv_col (h : DeepMat r H) {j : ZMod 7} (hj : j ≠ 0) : ∑ i, (H i j)⁻¹ = 0 := by
  have := h.col_orth 0 j
  simp only [h.col0, one_div, if_neg (Ne.symm hj)] at this
  exact this

theorem sum_row (h : DeepMat r H) {i : ZMod 7} (hi : i ≠ r) : ∑ j, H i j = 0 := by
  have := h.row_orth i r
  simp only [h.rowr, div_one, if_neg hi] at this
  exact this

/-- Column sums: `Σ_i a_ij = 0`. -/
theorem sum_rA_col (h : DeepMat r H) (j : ZMod 7) : ∑ i, rA H i j = 0 := by
  by_cases hj : j = 0
  · subst hj; simp [h.rA_col0]
  · have hsum : ∑ i, dA H i j = g7 := by
      unfold dA
      rw [← Finset.sum_div, Finset.sum_sub_distrib, h.sum_col hj]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      rw [show ((7 : ℕ) : ℂ_[7]) = 7 by norm_num, seven_eq_neg_g7_sq, zero_sub, neg_neg,
        pow_two, mul_div_assoc, div_self g7_ne_zero, mul_one]
    unfold rA
    rw [← red_sum _ _ (fun i _ => h.norm_dA_le i j), hsum, red_g7]

/-- Row sums: `Σ_j a_ij = 0`. -/
theorem sum_rA_row (h : DeepMat r H) (i : ZMod 7) : ∑ j, rA H i j = 0 := by
  by_cases hi : i = r
  · subst hi; simp [h.rA_rowr]
  · have hsum : ∑ j, dA H i j = g7 := by
      unfold dA
      rw [← Finset.sum_div, Finset.sum_sub_distrib, h.sum_row hi]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      rw [show ((7 : ℕ) : ℂ_[7]) = 7 by norm_num, seven_eq_neg_g7_sq, zero_sub, neg_neg,
        pow_two, mul_div_assoc, div_self g7_ne_zero, mul_one]
    unfold rA
    rw [← red_sum _ _ (fun j _ => h.norm_dA_le i j), hsum, red_g7]

/-- `Gram = I + J`: for `j, j' ≠ 0`, `Σ_i a_ij a_ij' = δ + 1`. -/
theorem gram (h : DeepMat r H) {j j' : ZMod 7} (hj : j ≠ 0) (hj' : j' ≠ 0) :
    ∑ i, rA H i j * rA H i j' = if j = j' then 2 else 1 := by
  have hC : ∑ i, dA H i j * dA H i j' / H i j' = if j = j' then 2 else 1 := by
    have hterm : ∀ i, dA H i j * dA H i j' / H i j' =
        (H i j / H i j' - H i j - (H i j')⁻¹ + 1) / 7 := by
      intro i
      have hH := h.ne_zero i j'
      unfold dA
      rw [seven_eq_neg_g7_sq]
      field_simp [g7_ne_zero]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, h.col_orth j j', h.sum_col hj,
      h.sum_inv_col hj']
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    split_ifs <;> norm_num
  have hn : ∀ i, ‖dA H i j * dA H i j' / H i j'‖ ≤ 1 := by
    intro i
    rw [norm_div, norm_mul, h.norm_eq_one, div_one]
    calc ‖dA H i j‖ * ‖dA H i j'‖ ≤ 1 * 1 :=
          mul_le_mul (h.norm_dA_le i j) (h.norm_dA_le i j') (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hred := congrArg red hC
  rw [red_sum _ _ (fun i _ => hn i)] at hred
  have hterm : ∀ i, red (dA H i j * dA H i j' / H i j') = rA H i j * rA H i j' := by
    intro i
    rw [div_eq_mul_inv, red_mul (by
        rw [norm_mul]
        calc ‖dA H i j‖ * ‖dA H i j'‖ ≤ 1 * 1 :=
              mul_le_mul (h.norm_dA_le i j) (h.norm_dA_le i j') (norm_nonneg _) zero_le_one
          _ = 1 := by norm_num)
      (by rw [norm_inv, h.norm_eq_one, inv_one]),
      red_mul (h.norm_dA_le i j) (h.norm_dA_le i j'), red_inv (h.norm_eq_one i j'), h.red_H,
      inv_one, mul_one]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i)] at hred
  rw [hred]
  split_ifs
  · exact ld_red_two
  · exact red_one

/-- Changing the base row: `H_ij / H_r'j` has row `r'` as base row. -/
theorem reframe (h : DeepMat r H) (r' : ZMod 7) :
    DeepMat r' (fun i j => H i j / H r' j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [h.col0]
  · intro j; exact div_self (h.ne_zero r' j)
  · intro i j
    have hH := h.norm_eq_one r' j
    have heq : H i j / H r' j - 1 = ((H i j - 1) - (H r' j - 1)) / H r' j := by
      field_simp [h.ne_zero r' j]
      ring
    rw [heq, norm_div, hH, div_one]
    have := IsUltrametricDist.norm_add_le_max (H i j - 1) (-(H r' j - 1))
    rw [← sub_eq_add_neg, norm_neg] at this
    exact this.trans (max_le (h.deep i j) (h.deep r' j))
  · intro j j'
    have hterm : ∀ i, H i j / H r' j / (H i j' / H r' j') =
        H r' j' / H r' j * (H i j / H i j') := by
      intro i
      field_simp [h.ne_zero r' j, h.ne_zero r' j', h.ne_zero i j']
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, h.col_orth j j']
    split_ifs with hjj
    · subst hjj; rw [div_self (h.ne_zero r' j), one_mul]
    · rw [mul_zero]
  · intro i i'
    have hterm : ∀ j, H i j / H r' j / (H i' j / H r' j) = H i j / H i' j := by
      intro j
      field_simp [h.ne_zero r' j, h.ne_zero i' j]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), h.row_orth i i']

end DeepMat

/-! ## Columns `1..5` span `V_r` -/

/-- `x ↦ (x_r, Σ x)`. -/
noncomputable def phiV (r : ZMod 7) : (ZMod 7 → k7) →ₗ[k7] k7 × k7 where
  toFun x := (x r, ∑ i, x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem phiV_apply (r : ZMod 7) (x : ZMod 7 → k7) : phiV r x = (x r, ∑ i, x i) := rfl

/-- `V_r = {x | x_r = 0, Σ x = 0}`. -/
noncomputable def Vsp (r : ZMod 7) : Submodule k7 (ZMod 7 → k7) := LinearMap.ker (phiV r)

theorem mem_Vsp {r : ZMod 7} {x : ZMod 7 → k7} : x ∈ Vsp r ↔ x r = 0 ∧ ∑ i, x i = 0 := by
  rw [Vsp, LinearMap.mem_ker]
  show ((x r, ∑ i, x i) : k7 × k7) = 0 ↔ _
  exact Prod.mk_eq_zero

theorem ld_add_one_ne (r : ZMod 7) : r + 1 ≠ r := by simp

theorem finrank_Vsp (r : ZMod 7) : Module.finrank k7 (Vsp r) = 5 := by
  have hsurj : Function.Surjective (phiV r) := by
    rintro ⟨α, β⟩
    have hne := ld_add_one_ne r
    refine ⟨Pi.single r α + Pi.single (r + 1) (β - α), ?_⟩
    rw [phiV_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), add_zero]
    have hs : ∑ i, (Pi.single r α + Pi.single (r + 1) (β - α) : ZMod 7 → k7) i = β := by
      simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, Finset.sum_pi_single', Finset.sum_pi_single',
        if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), add_sub_cancel]
    rw [hs]
  have h := LinearMap.finrank_range_add_finrank_ker (phiV r)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, ZMod.card] at h
  unfold Vsp
  omega

/-- Column `j`, `a_j`. -/
noncomputable def colA (H : ZMod 7 → ZMod 7 → ℂ_[7]) (j : ZMod 7) : ZMod 7 → k7 :=
  fun i => rA H i j

/-- The column indices `1..5`. -/
def T5 : Finset (ZMod 7) := {1, 2, 3, 4, 5}

theorem T5_ne_zero {j : ZMod 7} (hj : j ∈ T5) : j ≠ 0 := by
  revert j; decide

theorem card_T5 : T5.card = 5 := by decide

namespace DeepMat

variable {r : ZMod 7} {H : ZMod 7 → ZMod 7 → ℂ_[7]}

theorem colA_mem (h : DeepMat r H) (j : ZMod 7) : colA H j ∈ Vsp r :=
  mem_Vsp.mpr ⟨h.rA_rowr j, h.sum_rA_col j⟩

theorem indep (h : DeepMat r H) : LinearIndependent k7 (fun j : T5 => colA H j) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ j' : T5, c j' + ∑ j, c j = 0 := by
    intro j'
    have h0 := congrArg (fun x => ∑ i, x i * rA H i j') hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, colA, Finset.sum_mul] at h0
    rw [Finset.sum_comm] at h0
    have hrw : ∀ j : T5, ∑ i, c j * rA H i j * rA H i j' =
        c j + (if j = j' then c j else 0) := by
      intro j
      rw [show ∑ i, c j * rA H i j * rA H i j' = c j * ∑ i, rA H i j * rA H i j' by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring),
        h.gram (T5_ne_zero j.2) (T5_ne_zero j'.2)]
      by_cases hjj : j = j'
      · rw [if_pos (congrArg Subtype.val hjj), if_pos hjj]; ring
      · rw [if_neg (fun e => hjj (Subtype.ext e)), if_neg hjj]; ring
    rw [Finset.sum_congr rfl (fun j _ => hrw j), Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j', if_pos (Finset.mem_univ _)] at h0
    rw [add_comm]; exact h0
  have hs : ∑ j, c j = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, t = ∑ j, c j := ⟨_, rfl⟩
    have hall : ∀ j : T5, c j = -t := fun j => by rw [ht]; exact eq_neg_of_add_eq_zero_left (key j)
    have h5 : t = 5 * -t := by
      calc t = ∑ j, c j := ht
        _ = ∑ _j : T5, -t := Finset.sum_congr rfl (fun j _ => hall j)
        _ = 5 * -t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_T5, nsmul_eq_mul]
          norm_num
    have h6 : (6 : k7) * t = 0 := by linear_combination h5
    rw [← ht]
    exact (mul_eq_zero.mp h6).resolve_left ld_six_ne_zero
  intro j
  have := key j
  rw [hs, add_zero] at this
  exact this

theorem span_eq (h : DeepMat r H) :
    Submodule.span k7 (Set.range fun j : T5 => colA H j) = Vsp r := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact h.colA_mem j
  · rw [finrank_span_eq_card h.indep, finrank_Vsp, Fintype.card_coe, card_T5]

theorem exists_comb (h : DeepMat r H) {z : ZMod 7 → k7} (hz : z ∈ Vsp r) :
    ∃ c : T5 → k7, ∀ i, z i = ∑ j, c j * rA H i j := by
  rw [← h.span_eq, Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, hc⟩ := hz
  exact ⟨c, fun i => by rw [← hc]; simp [Finset.sum_apply, colA]⟩

/-- If `x ⊥ a_j` for all `j`, then `x` is constant outside `r`. -/
theorem perp_const (h : DeepMat r H) {x : ZMod 7 → k7} (hx : ∀ j, ∑ i, x i * rA H i j = 0)
    {i i' : ZMod 7} (hi : i ≠ r) (hi' : i' ≠ r) : x i = x i' := by
  classical
  by_cases hii : i = i'
  · rw [hii]
  let z : ZMod 7 → k7 := Pi.single i 1 - Pi.single i' 1
  have hz : z ∈ Vsp r := by
    refine mem_Vsp.mpr ⟨?_, ?_⟩
    · simp [z, Pi.single_apply, Ne.symm hi, Ne.symm hi']
    · simp [z, Finset.sum_sub_distrib]
  obtain ⟨c, hc⟩ := h.exists_comb hz
  have h1 : ∑ l, x l * z l = x i - x i' := by
    simp [z, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ l, x l * z l = 0 := by
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [show ∑ l, x l * (c j * rA H l j) = c j * ∑ l, x l * rA H l j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring), hx, mul_zero]
  linear_combination h1.symm.trans h2

/-- A nonzero vector in `V_r` has nonzero dot product with some `a_j`. -/
theorem exists_dot_ne_zero (h : DeepMat r H) {z : ZMod 7 → k7} (hz : z ∈ Vsp r)
    (hz0 : z ≠ 0) : ∃ j, ∑ i, z i * rA H i j ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  apply hz0
  obtain ⟨hzr, hzs⟩ := mem_Vsp.mp hz
  have hc := ld_add_one_ne r
  have hall : ∀ i, z i = z (r + 1) - (if i = r then z (r + 1) else 0) := by
    intro i
    by_cases hir : i = r
    · rw [if_pos hir, hir, hzr, sub_self]
    · rw [if_neg hir, sub_zero]; exact h.perp_const hcon hir hc
  have hsum : ∑ i, z i = -z (r + 1) := by
    rw [Finset.sum_congr rfl (fun i _ => hall i), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ _),
      nsmul_eq_mul]
    have h7 : ((7 : ℕ) : k7) = 0 := (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
    rw [h7]; ring
  have hz1 : z (r + 1) = 0 := by rw [hzs] at hsum; exact neg_eq_zero.mp hsum.symm
  funext i
  rw [hall i, hz1]; simp

end DeepMat

/-- Rank at most one: if all `2 × 2` minors vanish, the matrix is an outer product. -/
theorem ld_outer_of_minors {ι κ : Type*} (Q : ι → κ → k7)
    (hQ : ∀ j j' k k', Q j k * Q j' k' = Q j k' * Q j' k) :
    ∃ u : ι → k7, ∃ v : κ → k7, ∀ j k, Q j k = u j * v k := by
  classical
  by_cases h0 : ∃ j k, Q j k ≠ 0
  · obtain ⟨j0, k0, hne⟩ := h0
    refine ⟨fun j => Q j k0, fun k => Q j0 k / Q j0 k0, fun j k => ?_⟩
    have := hQ j j0 k k0
    field_simp
    linear_combination this
  · push Not at h0
    exact ⟨0, 0, fun j k => by simp [h0 j k]⟩

/-- Bilinear expansion: `Σ_i w_i (Σ_t c_t a_it)(Σ_s e_s d_is) = Σ_t Σ_s c_t e_s Q_ts`. -/
theorem ld_bilin_expand {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ZMod 7 → k7)
    (a : ZMod 7 → ι → k7) (d : ZMod 7 → κ → k7) (c : ι → k7) (e : κ → k7) :
    ∑ i, w i * (∑ t, c t * a i t) * (∑ s, e s * d i s) =
      ∑ t, ∑ s, c t * e s * ∑ i, w i * a i t * d i s := by
  calc ∑ i, w i * (∑ t, c t * a i t) * (∑ s, e s * d i s)
      = ∑ i, ∑ t, ∑ s, c t * e s * (w i * a i t * d i s) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        ring
    _ = ∑ t, ∑ i, ∑ s, c t * e s * (w i * a i t * d i s) := Finset.sum_comm
    _ = ∑ t, ∑ s, ∑ i, c t * e s * (w i * a i t * d i s) :=
        Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => by
        rw [Finset.mul_sum]))

/-- The weighted pairing matrix `Q_jk = Σ w_i a_ij d_ik` of two deep matrices (column families
`a`, `d`) dephased with the same base row. -/
noncomputable def Qmat (H K : ZMod 7 → ZMod 7 → ℂ_[7]) (w : ZMod 7 → k7) (j k : ZMod 7) : k7 :=
  ∑ i, w i * rA H i j * rA K i k

theorem ld_exists_two_avoid (r i : ZMod 7) :
    ∃ c c' : ZMod 7, c ≠ c' ∧ c ≠ r ∧ c ≠ i ∧ c' ≠ r ∧ c' ≠ i := by
  classical
  have hcard : 1 < ((Finset.univ.erase r).erase i).card := by
    have h1 := Finset.card_erase_le (s := Finset.univ.erase r) (a := i)
    have h2 : ((Finset.univ.erase r).erase i).card ≥ (Finset.univ.erase r).card - 1 :=
      Finset.pred_card_le_card_erase
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, ZMod.card] at h2
    omega
  obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc hc'
  exact ⟨c, c', hne, hc.2, hc.1, hc'.2, hc'.1⟩

theorem ld_exists_two_avoid3 (r i1 i2 : ZMod 7) :
    ∃ c c' : ZMod 7, c ≠ c' ∧ c ≠ r ∧ c ≠ i1 ∧ c ≠ i2 ∧ c' ≠ r ∧ c' ≠ i1 ∧ c' ≠ i2 := by
  classical
  have hcard : 1 < (((Finset.univ.erase r).erase i1).erase i2).card := by
    have h2 : (((Finset.univ.erase r).erase i1).erase i2).card ≥
        ((Finset.univ.erase r).erase i1).card - 1 := Finset.pred_card_le_card_erase
    have h3 : ((Finset.univ.erase r).erase i1).card ≥ (Finset.univ.erase r).card - 1 :=
      Finset.pred_card_le_card_erase
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, ZMod.card] at h3
    omega
  obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc hc'
  exact ⟨c, c', hne, hc.2.2, hc.2.1, hc.1, hc'.2.2, hc'.2.1, hc'.1⟩

/-- The weighted pairing of unit difference vectors. -/
theorem ld_pair_single (w : ZMod 7 → k7) (a b a' b' : ZMod 7) :
    ∑ l, w l * (Pi.single a 1 - Pi.single b 1 : ZMod 7 → k7) l *
      (Pi.single a' 1 - Pi.single b' 1 : ZMod 7 → k7) l =
    (if a = a' then w a else 0) - (if a = b' then w a else 0) -
      (if b = a' then w b else 0) + (if b = b' then w b else 0) := by
  have hs : ∀ x y : ZMod 7, ∑ l, w l * (Pi.single x 1 : ZMod 7 → k7) l *
      (Pi.single y 1 : ZMod 7 → k7) l = if x = y then w x else 0 := by
    intro x y
    rw [Finset.sum_eq_single x (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [Pi.single_apply, hxy, Ne.symm hxy]
  have hterm : ∀ l, w l * (Pi.single a 1 - Pi.single b 1 : ZMod 7 → k7) l *
      (Pi.single a' 1 - Pi.single b' 1 : ZMod 7 → k7) l =
      w l * (Pi.single a 1 : ZMod 7 → k7) l * (Pi.single a' 1 : ZMod 7 → k7) l -
      w l * (Pi.single a 1 : ZMod 7 → k7) l * (Pi.single b' 1 : ZMod 7 → k7) l -
      w l * (Pi.single b 1 : ZMod 7 → k7) l * (Pi.single a' 1 : ZMod 7 → k7) l +
      w l * (Pi.single b 1 : ZMod 7 → k7) l * (Pi.single b' 1 : ZMod 7 → k7) l := by
    intro l; simp only [Pi.sub_apply]; ring
  rw [Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hs, hs, hs, hs]

/-- If `Q = u ⊗ v`, the pairing of the combined vectors is a product. -/
theorem ld_pair_outer {H K : ZMod 7 → ZMod 7 → ℂ_[7]} (w : ZMod 7 → k7) (c e : T5 → k7)
    {x y : ZMod 7 → k7} (hx : ∀ i, x i = ∑ t, c t * rA H i t)
    (hy : ∀ i, y i = ∑ s, e s * rA K i s) (u v : ZMod 7 → k7)
    (huv : ∀ j k, Qmat H K w j k = u j * v k) :
    ∑ i, w i * x i * y i = (∑ t, c t * u t) * (∑ s, e s * v s) := by
  have h1 : ∑ i, w i * x i * y i =
      ∑ i, w i * (∑ t, c t * (fun i (t : T5) => rA H i t) i t) *
        (∑ s, e s * (fun i (s : T5) => rA K i s) i s) :=
    Finset.sum_congr rfl (fun i _ => by rw [hx i, hy i])
  rw [h1, ld_bilin_expand, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
  have := huv t s
  unfold Qmat at this
  rw [this]; ring

namespace DeepMat

variable {r : ZMod 7} {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

theorem single_sub_mem {a b : ZMod 7} (ha : a ≠ r) (hb : b ≠ r) :
    (Pi.single a 1 - Pi.single b 1 : ZMod 7 → k7) ∈ Vsp r :=
  mem_Vsp.mpr ⟨by simp [Pi.single_apply, Ne.symm ha, Ne.symm hb],
    by simp [Finset.sum_sub_distrib]⟩

/-- If `w` is nonzero at some point other than `r`, then `Q ≠ 0`. -/
theorem Q_ne_zero (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → k7) {i : ZMod 7}
    (hir : i ≠ r) (hw : w i ≠ 0) : ∃ j k, Qmat H K w j k ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨c, c', hcc, hcr, hci, hc'r, hc'i⟩ := ld_exists_two_avoid r i
  obtain ⟨cx, hcx⟩ := hH.exists_comb (single_sub_mem hir hcr)
  obtain ⟨ey, hey⟩ := hK.exists_comb (single_sub_mem hir hc'r)
  have h0 := ld_pair_outer w cx ey hcx hey 0 0 (fun j k => by simp [hcon j k])
  rw [ld_pair_single] at h0
  have hv : ((if i = i then w i else 0) - (if i = c' then w i else 0) -
      (if c = i then w c else 0) + (if c = c' then w c else 0)) = w i := by
    simp [hci, Ne.symm hc'i, hcc]
  rw [hv] at h0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
  exact hw h0

/-- If `w` is nonzero at two points other than `r`, then `Q` has a nonzero `2 × 2` minor. -/
theorem Q_minor_ne_zero (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → k7)
    {i1 i2 : ZMod 7} (h12 : i1 ≠ i2) (h1r : i1 ≠ r) (h2r : i2 ≠ r) (hw1 : w i1 ≠ 0)
    (hw2 : w i2 ≠ 0) :
    ∃ j j' k k', Qmat H K w j k * Qmat H K w j' k' - Qmat H K w j k' * Qmat H K w j' k ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨u, v, huv⟩ := ld_outer_of_minors (Qmat H K w)
    (fun j j' k k' => sub_eq_zero.mp (hcon j j' k k'))
  obtain ⟨c, c', hcc, hcr, hc1, hc2, hc'r, hc'1, hc'2⟩ := ld_exists_two_avoid3 r i1 i2
  obtain ⟨c1, hc1x⟩ := hH.exists_comb (single_sub_mem h1r hcr)
  obtain ⟨c2, hc2x⟩ := hH.exists_comb (single_sub_mem h2r hcr)
  obtain ⟨e1, he1y⟩ := hK.exists_comb (single_sub_mem h1r hc'r)
  obtain ⟨e2, he2y⟩ := hK.exists_comb (single_sub_mem h2r hc'r)
  have b11 := ld_pair_outer w c1 e1 hc1x he1y u v huv
  have b12 := ld_pair_outer w c1 e2 hc1x he2y u v huv
  have b21 := ld_pair_outer w c2 e1 hc2x he1y u v huv
  have b22 := ld_pair_outer w c2 e2 hc2x he2y u v huv
  rw [ld_pair_single] at b11 b12 b21 b22
  have v11 : ((if i1 = i1 then w i1 else 0) - (if i1 = c' then w i1 else 0) -
      (if c = i1 then w c else 0) + (if c = c' then w c else 0)) = w i1 := by
    simp [hc1, Ne.symm hc'1, hcc]
  have v12 : ((if i1 = i2 then w i1 else 0) - (if i1 = c' then w i1 else 0) -
      (if c = i2 then w c else 0) + (if c = c' then w c else 0)) = 0 := by
    simp [h12, hc2, Ne.symm hc'1, hcc]
  have v21 : ((if i2 = i1 then w i2 else 0) - (if i2 = c' then w i2 else 0) -
      (if c = i1 then w c else 0) + (if c = c' then w c else 0)) = 0 := by
    simp [Ne.symm h12, hc1, Ne.symm hc'2, hcc]
  have v22 : ((if i2 = i2 then w i2 else 0) - (if i2 = c' then w i2 else 0) -
      (if c = i2 then w c else 0) + (if c = c' then w c else 0)) = w i2 := by
    simp [hc2, Ne.symm hc'2, hcc]
  rw [v11] at b11
  rw [v12] at b12
  rw [v21] at b21
  rw [v22] at b22
  have : w i1 * w i2 = 0 := by
    rw [b11, b22]
    linear_combination (-(∑ t, c2 t * u t) * (∑ s, e1 s * v s)) * b12
  rcases mul_eq_zero.mp this with h | h
  · exact hw1 h
  · exact hw2 h

end DeepMat

/-! ## Quotient sums and the edge lemma -/

theorem ld_norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ_[7])
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  by_cases h0 : ∑ i ∈ s, f i = 0
  · simp [h0]
  · have hle : 0 ≤ val (∑ i ∈ s, f i) :=
      le_val_sum s f 0 (fun i hi hfi => (val_nonneg_iff hfi).2 (hf i hi)) h0
    exact (val_nonneg_iff h0).1 hle

theorem ld_norm_eq_one_of_red_ne_zero {x : ℂ_[7]} (hx : ‖x‖ ≤ 1) (hr : red x ≠ 0) :
    ‖x‖ = 1 := by
  rcases lt_or_eq_of_le hx with h | h
  · exact absurd ((red_eq_zero_iff hx).mpr h) hr
  · exact h

theorem ld_red_eq_one {x : ℂ_[7]} (h : ‖x - 1‖ < 1) : red x = 1 := by
  have hx : ‖x‖ ≤ 1 := (ld_norm_eq_one h).le
  have h0 := (red_eq_zero_iff h.le).mpr h
  rw [red_sub hx (by simp), red_one, sub_eq_zero] at h0
  exact h0

theorem ld_norm_sub_le {a b : ℂ_[7]} : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have := IsUltrametricDist.norm_add_le_max a (-b)
  rwa [← sub_eq_add_neg, norm_neg] at this

theorem ld_norm_inv_sub_one {x : ℂ_[7]} (h : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ = ‖x - 1‖ := by
  have hx := ld_norm_eq_one h
  have hx0 := ld_ne_zero_of_norm_eq_one hx
  have : x⁻¹ - 1 = -(x - 1) / x := by field_simp; ring
  rw [this, norm_div, norm_neg, hx, div_one]

/-- The forward quotient sum `P_jk = Σ_i w_i K_ik / H_ij` (the backward sum is
`sumP K H w' k j`). -/
noncomputable def sumP (H K : ZMod 7 → ZMod 7 → ℂ_[7]) (w : ZMod 7 → ℂ_[7]) (j k : ZMod 7) :
    ℂ_[7] :=
  ∑ i, w i * K i k / H i j

/-- One-sided difference divided by `g`. -/
noncomputable def sumPd (H K : ZMod 7 → ZMod 7 → ℂ_[7]) (w : ZMod 7 → ℂ_[7]) (j k : ZMod 7) :
    ℂ_[7] :=
  ∑ i, w i * (dA K i k - dA H i j) / H i j

/-- Mixed difference divided by `-g²`. -/
noncomputable def sumPdd (H K : ZMod 7 → ZMod 7 → ℂ_[7]) (w : ZMod 7 → ℂ_[7]) (j k : ZMod 7) :
    ℂ_[7] :=
  ∑ i, w i * dA H i j * dA K i k / H i j

theorem ld_g7_ne : ι gC ≠ 0 := g7_ne_zero

namespace DeepMat

variable {r : ZMod 7} {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

theorem sumP_00 (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7]) :
    sumP H K w 0 0 = ∑ i, w i := by
  unfold sumP; simp [hH.col0, hK.col0]

theorem sumP_sub (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7]) (j k : ZMod 7) :
    sumP H K w j k = sumP H K w 0 0 + g7 * sumPd H K w j k := by
  rw [hH.sumP_00 hK]
  unfold sumP sumPd
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hh : 1 + g7 * dA H i j ≠ 0 := by rw [← DeepMat.H_eq]; exact hH.ne_zero i j
  rw [DeepMat.H_eq (H := K) i k, DeepMat.H_eq (H := H) i j]
  field_simp
  ring

theorem sumP_mixed (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7]) (j k : ZMod 7) :
    sumP H K w j k - sumP H K w j 0 - sumP H K w 0 k + sumP H K w 0 0 =
      -g7 ^ 2 * sumPdd H K w j k := by
  unfold sumP sumPdd
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hH.col0, hK.col0]
  have hh : 1 + g7 * dA H i j ≠ 0 := by rw [← DeepMat.H_eq]; exact hH.ne_zero i j
  rw [DeepMat.H_eq (H := K) i k, DeepMat.H_eq (H := H) i j]
  field_simp
  ring

theorem norm_dA_sub_le (hH : DeepMat r H) (hK : DeepMat r K) (i j k : ZMod 7) :
    ‖dA K i k - dA H i j‖ ≤ 1 :=
  ld_norm_sub_le.trans (max_le (hK.norm_dA_le i k) (hH.norm_dA_le i j))

theorem norm_sumPd_le (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7])
    (hw : ∀ i, ‖w i‖ ≤ 1) (j k : ZMod 7) : ‖sumPd H K w j k‖ ≤ 1 := by
  refine ld_norm_sum_le_one _ _ (fun i _ => ?_)
  rw [norm_div, hH.norm_eq_one, div_one, norm_mul]
  calc ‖w i‖ * ‖dA K i k - dA H i j‖ ≤ 1 * 1 :=
        mul_le_mul (hw i) (hH.norm_dA_sub_le hK i j k) (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

theorem norm_sumPdd_le (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7])
    (hw : ∀ i, ‖w i‖ ≤ 1) (j k : ZMod 7) : ‖sumPdd H K w j k‖ ≤ 1 := by
  refine ld_norm_sum_le_one _ _ (fun i _ => ?_)
  rw [norm_div, hH.norm_eq_one, div_one, norm_mul, norm_mul]
  calc ‖w i‖ * ‖dA H i j‖ * ‖dA K i k‖ ≤ 1 * 1 * 1 := by
        gcongr
        · exact hw i
        · exact hH.norm_dA_le i j
        · exact hK.norm_dA_le i k
    _ = 1 := by norm_num

theorem red_sumPdd (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7])
    (hw : ∀ i, ‖w i‖ ≤ 1) (j k : ZMod 7) :
    red (sumPdd H K w j k) = ∑ i, red (w i) * rA H i j * rA K i k := by
  have hn : ∀ i, ‖w i * dA H i j * dA K i k‖ ≤ 1 := by
    intro i
    rw [norm_mul, norm_mul]
    calc ‖w i‖ * ‖dA H i j‖ * ‖dA K i k‖ ≤ 1 * 1 * 1 := by
          gcongr
          · exact hw i
          · exact hH.norm_dA_le i j
          · exact hK.norm_dA_le i k
      _ = 1 := by norm_num
  unfold sumPdd
  rw [red_sum _ _ (fun i _ => by rw [norm_div, hH.norm_eq_one, div_one]; exact hn i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hwa : ‖w i * dA H i j‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖w i‖ * ‖dA H i j‖ ≤ 1 * 1 :=
          mul_le_mul (hw i) (hH.norm_dA_le i j) (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  rw [div_eq_mul_inv, red_mul (hn i) (by rw [norm_inv, hH.norm_eq_one, inv_one]),
    red_inv (hH.norm_eq_one i j), hH.red_H, inv_one, mul_one, red_mul hwa (hK.norm_dA_le i k),
    red_mul (hw i) (hH.norm_dA_le i j)]
  rfl

end DeepMat

/-- The mixed-difference identity for the inverse (equation (2) of the main proof with
denominators cleared). -/
theorem ld_inv_identity {x y z : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (x⁻¹ - y⁻¹ - z⁻¹ + 1) * (x * y * z) = (x + 1) * ((y - 1) * (z - 1)) - (x - y - z + 1) := by
  field_simp
  ring

/-- If all entries are congruent to one, the mixed difference of the inverse has positive
valuation. -/
theorem ld_inv_mixed_small {x y z : ℂ_[7]} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1)
    (hz : ‖z - 1‖ < 1) : ‖x⁻¹ - y⁻¹ - z⁻¹ + 1‖ < 1 := by
  have e : x⁻¹ - y⁻¹ - z⁻¹ + 1 = (x⁻¹ - 1) - (y⁻¹ - 1) - (z⁻¹ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (ld_norm_sub_le) (max_lt (lt_of_le_of_lt ld_norm_sub_le (max_lt ?_ ?_)) ?_)
  · rw [ld_norm_inv_sub_one hx]; exact hx
  · rw [ld_norm_inv_sub_one hy]; exact hy
  · rw [ld_norm_inv_sub_one hz]; exact hz

/-- Layer analysis of equation (2) of the main proof: if the mixed difference of the inverse is
`κ Y` and the forward mixed difference `E` is deeper than `κ`, then `l r / κ` is integral and
`2 red(l r/κ) = red Y`. -/
theorem ld_level {x y z κ Y : ℂ_[7]} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) (hz : ‖z - 1‖ < 1)
    (hκ : κ ≠ 0) (hY : ‖Y‖ ≤ 1) (hEκ : ‖(x - y - z + 1) / κ‖ < 1)
    (hδ : x⁻¹ - y⁻¹ - z⁻¹ + 1 = κ * Y) :
    ‖(y - 1) * (z - 1) / κ‖ ≤ 1 ∧ 2 * red ((y - 1) * (z - 1) / κ) = red Y := by
  have hxn := ld_norm_eq_one hx
  have hyn := ld_norm_eq_one hy
  have hzn := ld_norm_eq_one hz
  have hx0 := ld_ne_zero_of_norm_eq_one hxn
  have hy0 := ld_ne_zero_of_norm_eq_one hyn
  have hz0 := ld_ne_zero_of_norm_eq_one hzn
  have hid := ld_inv_identity hx0 hy0 hz0
  rw [hδ] at hid
  have hmain : (y - 1) * (z - 1) / κ * (x + 1) =
      Y * (x * y * z) + (x - y - z + 1) / κ := by
    field_simp
    linear_combination -hid
  have hx1 : ‖x + 1‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max x 1
    rw [hxn, norm_one, max_self] at this; exact this
  have hx1red : red (x + 1) = 2 := by
    rw [red_add hxn.le (by simp), ld_red_eq_one hx, red_one]; norm_num
  have hx1n : ‖x + 1‖ = 1 :=
    ld_norm_eq_one_of_red_ne_zero hx1 (by rw [hx1red]; exact ld_two_ne_zero)
  have hxyz : ‖x * y * z‖ = 1 := by rw [norm_mul, norm_mul, hxn, hyn, hzn]; norm_num
  have hYx : ‖Y * (x * y * z)‖ ≤ 1 := by rw [norm_mul, hxyz, mul_one]; exact hY
  have hR : ‖Y * (x * y * z) + (x - y - z + 1) / κ‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (Y * (x * y * z)) ((x - y - z + 1) / κ)
    exact this.trans (max_le hYx hEκ.le)
  have hL : ‖(y - 1) * (z - 1) / κ‖ ≤ 1 := by
    have := congrArg norm hmain
    rw [norm_mul, hx1n, mul_one] at this
    rw [this]; exact hR
  refine ⟨hL, ?_⟩
  have := congrArg red hmain
  rw [red_mul hL hx1, hx1red, red_add hYx hEκ.le, red_mul hY hxyz.le,
    red_mul (by rw [norm_mul, hxn, hyn]; norm_num) hzn.le, red_mul hxn.le hyn.le,
    ld_red_eq_one hx, ld_red_eq_one hy, ld_red_eq_one hz,
    (red_eq_zero_iff hEκ.le).mpr hEκ] at this
  linear_combination this

namespace DeepMat

variable {r : ZMod 7} {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

/-- **Edge lemma**: if `P N = 7θ` (`‖θ‖ ≤ 1`, both weights integral) and the reduction of the
backward weight is nonzero at two points other than `r`, then the forward sum `P_00` has valuation
at least `val g`. -/
theorem side (hH : DeepMat r H) (hK : DeepMat r K) (wp wn : ZMod 7 → ℂ_[7])
    (hwp : ∀ i, ‖wp i‖ ≤ 1) (hwn : ∀ i, ‖wn i‖ ≤ 1) (θ : ℂ_[7]) (hθ0 : θ ≠ 0)
    (hθ1 : ‖θ‖ ≤ 1) (hprod : ∀ j k, sumP H K wp j k * sumP K H wn k j = 7 * θ)
    {i1 i2 : ZMod 7} (h12 : i1 ≠ i2) (h1r : i1 ≠ r) (h2r : i2 ≠ r)
    (hw1 : red (wn i1) ≠ 0) (hw2 : red (wn i2) ≠ 0) :
    ‖sumP H K wp 0 0‖ ≤ ‖g7‖ := by
  by_contra hM
  push Not at hM
  have hg0 : 0 < ‖g7‖ := norm_pos_iff.mpr g7_ne_zero
  have h7n : ‖(7 : ℂ_[7])‖ = ‖g7‖ ^ 2 := by rw [seven_eq_neg_g7_sq, norm_neg, norm_pow]
  have h7θ : (7 : ℂ_[7]) * θ ≠ 0 := mul_ne_zero (by norm_num) hθ0
  have hPne : ∀ j k, sumP H K wp j k ≠ 0 := fun j k h =>
    h7θ (by rw [← hprod j k, h, zero_mul])
  have hNne : ∀ j k, sumP K H wn k j ≠ 0 := fun j k h =>
    h7θ (by rw [← hprod j k, h, mul_zero])
  have hP0 : 0 < ‖sumP H K wp 0 0‖ := lt_trans hg0 hM
  -- `F = P / P_00 ≡ 1`
  have hF1 : ∀ j k, ‖sumP H K wp j k / sumP H K wp 0 0 - 1‖ < 1 := by
    intro j k
    have e : sumP H K wp j k / sumP H K wp 0 0 - 1 =
        g7 * sumPd H K wp j k / sumP H K wp 0 0 := by
      rw [hH.sumP_sub hK wp j k]; field_simp [hPne 0 0]; ring
    rw [e, norm_div, norm_mul]
    calc ‖g7‖ * ‖sumPd H K wp j k‖ / ‖sumP H K wp 0 0‖
        ≤ ‖g7‖ * 1 / ‖sumP H K wp 0 0‖ := by
          gcongr; exact hH.norm_sumPd_le hK wp hwp j k
      _ < 1 := by rw [mul_one, div_lt_one hP0]; exact hM
  -- `G = N / N_00 = F⁻¹`
  have hG : ∀ j k, sumP K H wn k j / sumP K H wn 0 0 =
      (sumP H K wp j k / sumP H K wp 0 0)⁻¹ := by
    intro j k
    rw [inv_div, div_eq_div_iff (hNne 0 0) (hPne j k)]
    linear_combination hprod j k - hprod 0 0
  -- the mixed difference of the inverse
  have hδ : ∀ j k, (sumP H K wp j k / sumP H K wp 0 0)⁻¹ -
      (sumP H K wp j 0 / sumP H K wp 0 0)⁻¹ - (sumP H K wp 0 k / sumP H K wp 0 0)⁻¹ + 1 =
      (-g7 ^ 2 / sumP K H wn 0 0) * sumPdd K H wn k j := by
    intro j k
    rw [← hG j k, ← hG j 0, ← hG 0 k]
    have hm := hK.sumP_mixed hH wn k j
    calc sumP K H wn k j / sumP K H wn 0 0 - sumP K H wn 0 j / sumP K H wn 0 0 -
          sumP K H wn k 0 / sumP K H wn 0 0 + 1
        = (sumP K H wn k j - sumP K H wn k 0 - sumP K H wn 0 j + sumP K H wn 0 0) /
            sumP K H wn 0 0 := by field_simp [hNne 0 0]; ring
      _ = _ := by rw [hm]; ring
  -- `‖κ‖ ‖θ‖ = ‖P_00‖`
  have hN00 : ‖sumP H K wp 0 0‖ * ‖sumP K H wn 0 0‖ = ‖g7‖ ^ 2 * ‖θ‖ := by
    have := congrArg norm (hprod 0 0)
    rw [norm_mul, norm_mul, h7n] at this; exact this
  have hNpos : 0 < ‖sumP K H wn 0 0‖ := norm_pos_iff.mpr (hNne 0 0)
  have hθpos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
  have hκn : ‖-g7 ^ 2 / sumP K H wn 0 0‖ * ‖θ‖ = ‖sumP H K wp 0 0‖ := by
    rw [norm_div, norm_neg, norm_pow]
    field_simp
    nlinarith [hN00]
  have hQ : ∀ j k, red (sumPdd K H wn k j) = Qmat H K (fun i => red (wn i)) j k := by
    intro j k
    rw [hK.red_sumPdd hH wn hwn k j]
    unfold Qmat
    exact Finset.sum_congr rfl (fun i _ => by ring)
  obtain ⟨j1, j2, k1, k2, hminor⟩ :=
    hH.Q_minor_ne_zero hK (fun i => red (wn i)) h12 h1r h2r hw1 hw2
  by_cases hκ1 : 1 ≤ ‖-g7 ^ 2 / sumP K H wn 0 0‖
  · have hex : ∃ j k, Qmat H K (fun i => red (wn i)) j k ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hminor
      rw [hc, hc, hc, hc]; ring
    obtain ⟨j, k, hjk⟩ := hex
    have hn1 : ‖sumPdd K H wn k j‖ = 1 :=
      ld_norm_eq_one_of_red_ne_zero (hK.norm_sumPdd_le hH wn hwn k j) (by rw [hQ]; exact hjk)
    have hs := ld_inv_mixed_small (hF1 j k) (hF1 j 0) (hF1 0 k)
    rw [hδ j k, norm_mul, hn1, mul_one] at hs
    linarith
  · push Not at hκ1
    have hκ0 : -g7 ^ 2 / sumP K H wn 0 0 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 g7_ne_zero)) (hNne 0 0)
    have key : ∀ j k,
        ‖(sumP H K wp j 0 / sumP H K wp 0 0 - 1) * (sumP H K wp 0 k / sumP H K wp 0 0 - 1) /
          (-g7 ^ 2 / sumP K H wn 0 0)‖ ≤ 1 ∧
        2 * red ((sumP H K wp j 0 / sumP H K wp 0 0 - 1) *
          (sumP H K wp 0 k / sumP H K wp 0 0 - 1) / (-g7 ^ 2 / sumP K H wn 0 0)) =
          Qmat H K (fun i => red (wn i)) j k := by
      intro j k
      rw [← hQ j k]
      refine ld_level (hF1 j k) (hF1 j 0) (hF1 0 k) hκ0 (hK.norm_sumPdd_le hH wn hwn k j) ?_
        (hδ j k)
      -- the forward mixed difference is deeper than `κ`
      have hE : sumP H K wp j k / sumP H K wp 0 0 - sumP H K wp j 0 / sumP H K wp 0 0 -
          sumP H K wp 0 k / sumP H K wp 0 0 + 1 =
          -g7 ^ 2 * sumPdd H K wp j k / sumP H K wp 0 0 := by
        rw [← hH.sumP_mixed hK wp j k]; field_simp [hPne 0 0] <;> ring
      rw [hE, norm_div, norm_div, norm_mul, norm_neg, norm_pow]
      have hPdd := hH.norm_sumPdd_le hK wp hwp j k
      have hκpos : 0 < ‖-g7 ^ 2 / sumP K H wn 0 0‖ := norm_pos_iff.mpr hκ0
      rw [div_lt_one hκpos]
      have hκeq : ‖-g7 ^ 2 / sumP K H wn 0 0‖ = ‖sumP H K wp 0 0‖ / ‖θ‖ := by
        rw [eq_div_iff hθpos.ne']; exact hκn
      rw [hκeq, div_lt_div_iff₀ hP0 hθpos]
      calc ‖g7‖ ^ 2 * ‖sumPdd H K wp j k‖ * ‖θ‖ ≤ ‖g7‖ ^ 2 * 1 * 1 := by
            gcongr
        _ < ‖sumP H K wp 0 0‖ * ‖sumP H K wp 0 0‖ := by nlinarith
    apply hminor
    obtain ⟨n11, q11⟩ := key j1 k1
    obtain ⟨n22, q22⟩ := key j2 k2
    obtain ⟨n12, q12⟩ := key j1 k2
    obtain ⟨n21, q21⟩ := key j2 k1
    rw [← q11, ← q22, ← q12, ← q21]
    have e1 := red_mul n11 n22
    have e2 := red_mul n12 n21
    have e3 : (sumP H K wp j1 0 / sumP H K wp 0 0 - 1) * (sumP H K wp 0 k1 / sumP H K wp 0 0 - 1) /
          (-g7 ^ 2 / sumP K H wn 0 0) *
        ((sumP H K wp j2 0 / sumP H K wp 0 0 - 1) * (sumP H K wp 0 k2 / sumP H K wp 0 0 - 1) /
          (-g7 ^ 2 / sumP K H wn 0 0)) =
        (sumP H K wp j1 0 / sumP H K wp 0 0 - 1) * (sumP H K wp 0 k2 / sumP H K wp 0 0 - 1) /
          (-g7 ^ 2 / sumP K H wn 0 0) *
        ((sumP H K wp j2 0 / sumP H K wp 0 0 - 1) * (sumP H K wp 0 k1 / sumP H K wp 0 0 - 1) /
          (-g7 ^ 2 / sumP K H wn 0 0)) := by ring
    rw [e3] at e1
    linear_combination 4 * (e2 - e1)

end DeepMat

/-! ## Step 1: the coordinates of the ratio of the two reference columns have equal valuations -/

/-- A non-constant function on seven points with zero sum takes at least three values. -/
theorem ld_three_vals (f : ZMod 7 → k7) (hs : ∑ l, f l = 0) {j j' : ZMod 7} (hne : f j ≠ f j') :
    ∃ l, f l ≠ f j ∧ f l ≠ f j' := by
  classical
  by_contra hcon
  push Not at hcon
  have hall : ∀ l, f l = f j' + (if f l = f j then f j - f j' else 0) := by
    intro l
    by_cases hl : f l = f j
    · rw [if_pos hl, hl]; ring
    · rw [if_neg hl, add_zero]
      exact hcon l hl
  have hsum : ∑ l, f l = ((Finset.univ.filter fun l => f l = f j).card : k7) * (f j - f j') := by
    rw [Finset.sum_congr rfl (fun l _ => hall l), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    have h7 : ((7 : ℕ) : k7) = 0 := (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
    rw [h7, zero_mul, zero_add]
  rw [hs] at hsum
  have hn1 : 1 ≤ (Finset.univ.filter fun l => f l = f j).card :=
    Finset.card_pos.mpr ⟨j, by simp⟩
  have hn6 : (Finset.univ.filter fun l => f l = f j).card ≤ 6 := by
    have hsub : (Finset.univ.filter fun l => f l = f j) ⊆ Finset.univ.erase j' := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_erase.mpr ⟨fun h => hne (by rw [← hl, h]), Finset.mem_univ l⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at this
    exact this
  have hn0 : ((Finset.univ.filter fun l => f l = f j).card : k7) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff k7 7 _).mp h
    omega
  have := (mul_eq_zero.mp hsum.symm).resolve_left hn0
  exact hne (sub_eq_zero.mp this)

/-- Point-set argument: if `(U_j + w_k)(V_j + x_k) = 0` holds for all `j, k`, then `U` and `V`
cannot both be non-constant while `w` takes three values. -/
theorem ld_point_contra (U V w x : ZMod 7 → k7) (h : ∀ j k, (U j + w k) * (V j + x k) = 0)
    (hU : ∃ j j', U j ≠ U j') (hV : ∃ j j', V j ≠ V j')
    (hw : ∃ k1 k2 k3, w k1 ≠ w k2 ∧ w k1 ≠ w k3 ∧ w k2 ≠ w k3) : False := by
  by_cases hA : ∃ j1 j2, U j1 ≠ U j2 ∧ V j1 ≠ V j2
  · obtain ⟨j1, j2, hU12, hV12⟩ := hA
    have hk : ∀ k, w k = -U j1 ∨ w k = -U j2 := by
      intro k
      by_contra hc
      push Not at hc
      have e1 := h j1 k
      have e2 := h j2 k
      have a1 : V j1 + x k = 0 :=
        (mul_eq_zero.mp e1).resolve_left (fun e => hc.1 (by linear_combination e))
      have a2 : V j2 + x k = 0 :=
        (mul_eq_zero.mp e2).resolve_left (fun e => hc.2 (by linear_combination e))
      exact hV12 (by linear_combination a1 - a2)
    obtain ⟨k1, k2, k3, h12, h13, h23⟩ := hw
    rcases hk k1 with a | a <;> rcases hk k2 with b | b <;> rcases hk k3 with c | c <;>
      first
      | exact h12 (a.trans b.symm)
      | exact h13 (a.trans c.symm)
      | exact h23 (b.trans c.symm)
  · push Not at hA
    obtain ⟨j1, j2, hU12⟩ := hU
    have hV12 := hA j1 j2 hU12
    obtain ⟨l1, l2, hV'⟩ := hV
    have hall : ∀ j, V j = V j1 := by
      intro j
      by_cases h1 : U j = U j1
      · have : U j ≠ U j2 := by rw [h1]; exact hU12
        rw [hA j j2 this, ← hV12]
      · exact hA j j1 h1
    exact hV' (by rw [hall l1, hall l2])

namespace DeepMat

variable {r : ZMod 7} {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

/-- Changing the base row multiplies the quotient sums only by unit row and column factors. -/
theorem sumP_reframe (hH : DeepMat r H) (hK : DeepMat r K) (r' : ZMod 7) (w : ZMod 7 → ℂ_[7])
    (j k : ZMod 7) :
    sumP (fun i j => H i j / H r' j) (fun i k => K i k / K r' k) w j k =
      H r' j / K r' k * sumP H K w j k := by
  unfold sumP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 := hH.ne_zero r' j
  have h2 := hK.ne_zero r' k
  have h3 := hH.ne_zero i j
  field_simp

theorem norm_sumP_sub_le (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7])
    (hw : ∀ i, ‖w i‖ ≤ 1) (j k : ZMod 7) :
    ‖sumP H K w j k - sumP H K w 0 0‖ ≤ ‖g7‖ := by
  rw [hH.sumP_sub hK w j k, add_sub_cancel_left, norm_mul]
  calc ‖g7‖ * ‖sumPd H K w j k‖ ≤ ‖g7‖ * 1 :=
        mul_le_mul_of_nonneg_left (hH.norm_sumPd_le hK w hw j k) (norm_nonneg _)
    _ = ‖g7‖ := mul_one _

theorem norm_sumP_le (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7])
    (hw : ∀ i, ‖w i‖ ≤ 1) (j k : ZMod 7) : ‖sumP H K w j k‖ ≤ 1 := by
  refine ld_norm_sum_le_one _ _ (fun i _ => ?_)
  rw [norm_div, hH.norm_eq_one, div_one, norm_mul, hK.norm_eq_one, mul_one]
  exact hw i

theorem red_sumP (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7])
    (hw : ∀ i, ‖w i‖ ≤ 1) (j k : ZMod 7) :
    red (sumP H K w j k) = ∑ i, red (w i) := by
  have hsub := hH.norm_sumP_sub_le hK w hw j k
  have hsmall : red (sumP H K w j k - sumP H K w 0 0) = 0 :=
    (red_eq_zero_iff (hsub.trans norm_g7_lt_one.le)).mpr (hsub.trans_lt norm_g7_lt_one)
  rw [red_sub (hH.norm_sumP_le hK w hw j k) (hH.norm_sumP_le hK w hw 0 0), sub_eq_zero] at hsmall
  rw [hsmall, hH.sumP_00 hK, red_sum _ _ (fun i _ => hw i)]

/-- If the forward sum is a unit and `‖θ‖ < 1`, then the backward mixed difference vanishes at
layer `g²`. -/
theorem unit_side (hH : DeepMat r H) (hK : DeepMat r K) (wp wn : ZMod 7 → ℂ_[7])
    (hwp : ∀ i, ‖wp i‖ ≤ 1) (hwn : ∀ i, ‖wn i‖ ≤ 1) (θ : ℂ_[7]) (hθ1 : ‖θ‖ < 1)
    (hprod : ∀ j k, sumP H K wp j k * sumP K H wn k j = 7 * θ)
    (hP : ∑ i, red (wp i) ≠ 0) (j k : ZMod 7) : Qmat H K (fun i => red (wn i)) j k = 0 := by
  have hPn : ∀ j k, ‖sumP H K wp j k‖ = 1 := fun j k =>
    ld_norm_eq_one_of_red_ne_zero (hH.norm_sumP_le hK wp hwp j k)
      (by rw [hH.red_sumP hK wp hwp]; exact hP)
  have h7n : ‖(7 : ℂ_[7])‖ = ‖g7‖ ^ 2 := by rw [seven_eq_neg_g7_sq, norm_neg, norm_pow]
  have hNn : ∀ j k, ‖sumP K H wn k j‖ < ‖g7‖ ^ 2 := by
    intro j k
    have := congrArg norm (hprod j k)
    rw [norm_mul, norm_mul, hPn, one_mul, h7n] at this
    rw [this]
    have hg : 0 < ‖g7‖ ^ 2 := by have := norm_pos_iff.mpr g7_ne_zero; positivity
    calc ‖g7‖ ^ 2 * ‖θ‖ < ‖g7‖ ^ 2 * 1 := mul_lt_mul_of_pos_left hθ1 hg
      _ = ‖g7‖ ^ 2 := mul_one _
  have hm := hK.sumP_mixed hH wn k j
  have hsmall : ‖-g7 ^ 2 * sumPdd K H wn k j‖ < ‖g7‖ ^ 2 := by
    rw [← hm]
    refine lt_of_le_of_lt ?_ (max_lt (max_lt (max_lt (hNn j k) (hNn 0 k)) (hNn j 0)) (hNn 0 0))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ le_rfl)
    refine ld_norm_sub_le.trans (max_le_max ?_ le_rfl)
    exact ld_norm_sub_le
  rw [norm_mul, norm_neg, norm_pow] at hsmall
  have hg : 0 < ‖g7‖ ^ 2 := by have := norm_pos_iff.mpr g7_ne_zero; positivity
  have hlt : ‖sumPdd K H wn k j‖ < 1 := by
    by_contra hc
    push Not at hc
    have : ‖g7‖ ^ 2 * 1 ≤ ‖g7‖ ^ 2 * ‖sumPdd K H wn k j‖ := mul_le_mul_of_nonneg_left hc hg.le
    linarith
  have h0 := (red_eq_zero_iff hlt.le).mpr hlt
  rw [hK.red_sumPdd hH wn hwn k j] at h0
  unfold Qmat
  rw [← h0]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- If `w` is orthogonal to all `a_j`, then outside `0` it is either identically zero or nowhere
zero. -/
theorem perp_support (h : DeepMat r H) {x : ZMod 7 → k7} (hx : ∀ j, ∑ i, x i * rA H i j = 0) :
    (∀ i, i ≠ r → x i = 0) ∨ (∀ i, i ≠ r → x i ≠ 0) := by
  by_cases h0 : x (r + 1) = 0
  · left; intro i hi; rw [h.perp_const hx hi (ld_add_one_ne r)]; exact h0
  · right; intro i hi; rw [h.perp_const hx hi (ld_add_one_ne r)]; exact h0

end DeepMat

theorem ld_red_ne_zero_iff {x : ℂ_[7]} (hx : ‖x‖ ≤ 1) : red x ≠ 0 ↔ ‖x‖ = 1 :=
  ⟨ld_norm_eq_one_of_red_ne_zero hx, fun h h0 => by
    have := (red_eq_zero_iff hx).mp h0; linarith⟩

namespace DeepMat

variable {r : ZMod 7} {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

theorem red_sumPd (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7])
    (hw : ∀ i, ‖w i‖ ≤ 1) (j k : ZMod 7) :
    red (sumPd H K w j k) = ∑ i, red (w i) * (rA K i k - rA H i j) := by
  have hn : ∀ i, ‖w i * (dA K i k - dA H i j)‖ ≤ 1 := by
    intro i
    rw [norm_mul]
    calc ‖w i‖ * ‖dA K i k - dA H i j‖ ≤ 1 * 1 :=
          mul_le_mul (hw i) (hH.norm_dA_sub_le hK i j k) (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  unfold sumPd
  rw [red_sum _ _ (fun i _ => by rw [norm_div, hH.norm_eq_one, div_one]; exact hn i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [div_eq_mul_inv, red_mul (hn i) (by rw [norm_inv, hH.norm_eq_one, inv_one]),
    red_inv (hH.norm_eq_one i j), hH.red_H, inv_one, mul_one,
    red_mul (hw i) (hH.norm_dA_sub_le hK i j k),
    red_sub (hK.norm_dA_le i k) (hH.norm_dA_le i j)]
  rfl

/-- Additive decomposition: `red(P_jk/g) = red(P_00/g) + Σ_i w̃_i (d_ik - a_ij)`. -/
theorem red_sumP_div_g (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7])
    (hw : ∀ i, ‖w i‖ ≤ 1) (hP : ‖sumP H K w 0 0‖ ≤ ‖g7‖) (j k : ZMod 7) :
    red (sumP H K w j k / g7) =
      red (sumP H K w 0 0 / g7) + ∑ i, red (w i) * (rA K i k - rA H i j) := by
  have hg : 0 < ‖g7‖ := norm_pos_iff.mpr g7_ne_zero
  have h0 : ‖sumP H K w 0 0 / g7‖ ≤ 1 := by rw [norm_div, div_le_one hg]; exact hP
  have e : sumP H K w j k / g7 = sumP H K w 0 0 / g7 + sumPd H K w j k := by
    rw [hH.sumP_sub hK w j k, add_div, mul_div_cancel_left₀ _ g7_ne_zero]
  rw [e, red_add h0 (hH.norm_sumPd_le hK w hw j k), hH.red_sumPd hK w hw]

/-- **Step 1**: all coordinates of the ratio `q` of the two reference columns have the same
absolute value. -/
theorem norm_q_const (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7])
    (hq0 : ∀ i, q i ≠ 0)
    (hprod : ∀ j k, sumP H K q j k * sumP K H (fun i => (q i)⁻¹) k j = 7) (i i' : ZMod 7) :
    ‖q i‖ = ‖q i'‖ := by
  classical
  by_contra hne
  obtain ⟨i₁, -, h₁⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖q i‖) Finset.univ_nonempty
  obtain ⟨i₂, -, h₂⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖q i‖) Finset.univ_nonempty
  have hmax : ∀ i, ‖q i‖ ≤ ‖q i₁‖ := fun i => h₁ i (Finset.mem_univ i)
  have hmin : ∀ i, ‖q i₂‖ ≤ ‖q i‖ := fun i => h₂ i (Finset.mem_univ i)
  have hlt : ‖q i₂‖ < ‖q i₁‖ := by
    by_contra hc
    push Not at hc
    apply hne
    have a := le_antisymm (hmax i) (hc.trans (hmin i))
    have b := le_antisymm (hmax i') (hc.trans (hmin i'))
    rw [a, b]
  have hq1 := hq0 i₁
  have hq2 := hq0 i₂
  have hn1 : 0 < ‖q i₁‖ := norm_pos_iff.mpr hq1
  let wp : ZMod 7 → ℂ_[7] := fun i => q i / q i₁
  let wn : ZMod 7 → ℂ_[7] := fun i => q i₂ / q i
  let θ : ℂ_[7] := q i₂ / q i₁
  have hwp : ∀ i, ‖wp i‖ ≤ 1 := fun i => by
    show ‖q i / q i₁‖ ≤ 1
    rw [norm_div, div_le_one hn1]; exact hmax i
  have hwn : ∀ i, ‖wn i‖ ≤ 1 := fun i => by
    show ‖q i₂ / q i‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hq0 i))]; exact hmin i
  have hθ0 : θ ≠ 0 := div_ne_zero hq2 hq1
  have hθ1 : ‖θ‖ < 1 := by
    show ‖q i₂ / q i₁‖ < 1
    rw [norm_div, div_lt_one hn1]; exact hlt
  have hprod' : ∀ j k, sumP H K wp j k * sumP K H wn k j = 7 * θ := by
    intro j k
    have e1 : sumP H K wp j k = (q i₁)⁻¹ * sumP H K q j k := by
      unfold sumP
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      show q i / q i₁ * K i k / H i j = _
      ring
    have e2 : sumP K H wn k j = q i₂ * sumP K H (fun i => (q i)⁻¹) k j := by
      unfold sumP
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      show q i₂ / q i * H i j / K i k = _
      ring
    rw [e1, e2]
    have := hprod j k
    show (q i₁)⁻¹ * sumP H K q j k * (q i₂ * sumP K H (fun i => (q i)⁻¹) k j) =
      7 * (q i₂ / q i₁)
    linear_combination (q i₂ / q i₁) * this
  have hprod'' : ∀ j k, sumP K H wn j k * sumP H K wp k j = 7 * θ := by
    intro j k; rw [mul_comm]; exact hprod' k j
  have hredp : ∀ i, red (wp i) ≠ 0 ↔ ‖q i‖ = ‖q i₁‖ := by
    intro i
    rw [ld_red_ne_zero_iff (hwp i)]
    show ‖q i / q i₁‖ = 1 ↔ _
    rw [norm_div, div_eq_one_iff_eq hn1.ne']
  have hredn : ∀ i, red (wn i) ≠ 0 ↔ ‖q i‖ = ‖q i₂‖ := by
    intro i
    rw [ld_red_ne_zero_iff (hwn i)]
    show ‖q i₂ / q i‖ = 1 ↔ _
    rw [norm_div, div_eq_one_iff_eq (norm_pos_iff.mpr (hq0 i)).ne', eq_comm]
  let Ip := Finset.univ.filter (fun i => red (wp i) ≠ 0)
  let In := Finset.univ.filter (fun i => red (wn i) ≠ 0)
  have memp : ∀ i, i ∈ Ip ↔ red (wp i) ≠ 0 := fun i => by simp [Ip]
  have memn : ∀ i, i ∈ In ↔ red (wn i) ≠ 0 := fun i => by simp [In]
  have hdisj : ∀ i, i ∈ Ip → i ∉ In := by
    intro i hp hn
    rw [memp, hredp] at hp
    rw [memn, hredn] at hn
    rw [hp] at hn; linarith
  have hi₁ : i₁ ∈ Ip := (memp i₁).mpr ((hredp i₁).mpr rfl)
  have hi₂ : i₂ ∈ In := (memn i₂).mpr ((hredn i₂).mpr rfl)
  have hcard : Ip.card + In.card ≤ 7 := by
    have := Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hdisj)
    have h2 := Finset.card_le_univ (Ip ∪ In)
    rw [ZMod.card] at h2
    omega
  have hwp1 : wp i₁ = 1 := div_self hq1
  have hwn1 : wn i₂ = 1 := div_self hq2
  -- with support of size one, the sum is a unit
  have hsum_single : ∀ (S : Finset (ZMod 7)) (y : ZMod 7 → k7) (a : ZMod 7),
      (∀ i, i ∈ S ↔ y i ≠ 0) → a ∈ S → S.card ≤ 1 → y a = 1 → ∑ i, y i = 1 := by
    intro S y a hS ha hc hya
    rw [Finset.sum_eq_single a]
    · exact hya
    · intro b _ hb
      by_contra hyb
      have hbS := (hS b).mpr hyb
      have : 1 < S.card := Finset.one_lt_card.mpr ⟨a, ha, b, hbS, Ne.symm hb⟩
      omega
    · simp
  -- with support of size 2..5, `w` is not orthogonal to all `a_j`
  have hsupp : ∀ (S : Finset (ZMod 7)) (y : ZMod 7 → k7) (M : ZMod 7 → ZMod 7 → ℂ_[7]),
      DeepMat 0 M → (∀ i, i ∈ S ↔ y i ≠ 0) → 2 ≤ S.card → S.card ≤ 5 →
      ¬ (∀ j, ∑ i, y i * rA M i j = 0) := by
    intro S y M hM hS h2 h5 hperp
    rcases hM.perp_support hperp with hz | hnz
    · have hsub : S ⊆ {0} := by
        intro i hi
        by_contra h0
        exact ((hS i).mp hi) (hz i (by simpa using h0))
      have := Finset.card_le_card hsub
      simp at this; omega
    · have hsub : Finset.univ.erase 0 ⊆ S := by
        intro i hi
        exact (hS i).mpr (hnz i (Finset.ne_of_mem_erase hi))
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at this
      omega
  by_cases hp1 : Ip.card ≤ 1
  · have hP : ∑ i, red (wp i) ≠ 0 := by
      rw [hsum_single Ip (fun i => red (wp i)) i₁ memp hi₁ hp1 (by rw [hwp1, red_one])]
      exact one_ne_zero
    have hQ0 := hH.unit_side hK wp wn hwp hwn θ hθ1 hprod' hP
    by_cases hn1 : In.card ≤ 1
    · have hN : ∑ i, red (wn i) ≠ 0 := by
        rw [hsum_single In (fun i => red (wn i)) i₂ memn hi₂ hn1 (by rw [hwn1, red_one])]
        exact one_ne_zero
      have hPn := ld_norm_eq_one_of_red_ne_zero (hH.norm_sumP_le hK wp hwp 0 0)
        (by rw [hH.red_sumP hK wp hwp]; exact hP)
      have hNn := ld_norm_eq_one_of_red_ne_zero (hK.norm_sumP_le hH wn hwn 0 0)
        (by rw [hK.red_sumP hH wn hwn]; exact hN)
      have := congrArg norm (hprod' 0 0)
      rw [norm_mul, norm_mul, hPn, hNn, one_mul, seven_eq_neg_g7_sq, norm_neg, norm_pow] at this
      have hg := norm_g7_lt_one
      have hg0 : 0 ≤ ‖g7‖ := norm_nonneg _
      nlinarith [norm_nonneg θ]
    · push Not at hn1
      obtain ⟨b, hb, hb0⟩ := Finset.exists_mem_ne hn1 0
      obtain ⟨j, k, hjk⟩ := hH.Q_ne_zero hK (fun i => red (wn i)) hb0 ((memn b).mp hb)
      exact hjk (hQ0 j k)
  push Not at hp1
  by_cases hn1 : In.card ≤ 1
  · have hN : ∑ i, red (wn i) ≠ 0 := by
      rw [hsum_single In (fun i => red (wn i)) i₂ memn hi₂ hn1 (by rw [hwn1, red_one])]
      exact one_ne_zero
    have hQ0 := hK.unit_side hH wn wp hwn hwp θ hθ1 hprod'' hN
    obtain ⟨b, hb, hb0⟩ := Finset.exists_mem_ne hp1 0
    obtain ⟨j, k, hjk⟩ := hK.Q_ne_zero hH (fun i => red (wp i)) hb0 ((memp b).mp hb)
    exact hjk (hQ0 j k)
  push Not at hn1
  -- both supports have at least two points: edge lemma (with base rows `i₁ ∈ I₊` and `i₂ ∈ I₋`)
  have hPs : ‖sumP H K wp 0 0‖ ≤ ‖g7‖ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn1
    have ha1 : a ≠ i₁ := fun e => hdisj i₁ hi₁ (e ▸ ha)
    have hb1 : b ≠ i₁ := fun e => hdisj i₁ hi₁ (e ▸ hb)
    have hside := (hH.reframe i₁).side (hK.reframe i₁) wp wn hwp hwn θ hθ0 hθ1.le
      (fun j k => by
        rw [hH.sumP_reframe hK i₁ wp j k, hK.sumP_reframe hH i₁ wn k j]
        have h1 := hH.ne_zero i₁ j
        have h2 := hK.ne_zero i₁ k
        rw [← hprod' j k]; field_simp)
      hab ha1 hb1 ((memn a).mp ha) ((memn b).mp hb)
    rwa [hH.sumP_reframe hK i₁ wp 0 0, hH.col0, hK.col0, div_one, one_mul] at hside
  have hNs : ‖sumP K H wn 0 0‖ ≤ ‖g7‖ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hp1
    have ha2 : a ≠ i₂ := fun e => hdisj a ha (e ▸ hi₂)
    have hb2 : b ≠ i₂ := fun e => hdisj b hb (e ▸ hi₂)
    have hside := (hK.reframe i₂).side (hH.reframe i₂) wn wp hwn hwp θ hθ0 hθ1.le
      (fun j k => by
        rw [hK.sumP_reframe hH i₂ wn j k, hH.sumP_reframe hK i₂ wp k j]
        have h1 := hK.ne_zero i₂ j
        have h2 := hH.ne_zero i₂ k
        rw [← hprod'' j k]; field_simp)
      hab ha2 hb2 ((memp a).mp ha) ((memp b).mp hb)
    rwa [hK.sumP_reframe hH i₂ wn 0 0, hH.col0, hK.col0, div_one, one_mul] at hside
  -- additive decomposition and the point-set argument
  let U : ZMod 7 → k7 := fun j => red (sumP H K wp 0 0 / g7) - ∑ i, red (wp i) * rA H i j
  let W : ZMod 7 → k7 := fun k => ∑ i, red (wp i) * rA K i k
  let V : ZMod 7 → k7 := fun j => red (sumP K H wn 0 0 / g7) + ∑ i, red (wn i) * rA H i j
  let X : ZMod 7 → k7 := fun k => -∑ i, red (wn i) * rA K i k
  have hdecP : ∀ j k, red (sumP H K wp j k / g7) = U j + W k := by
    intro j k
    rw [hH.red_sumP_div_g hK wp hwp hPs j k]
    show _ = red (sumP H K wp 0 0 / g7) - ∑ i, red (wp i) * rA H i j +
      ∑ i, red (wp i) * rA K i k
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hdecN : ∀ j k, red (sumP K H wn k j / g7) = V j + X k := by
    intro j k
    rw [hK.red_sumP_div_g hH wn hwn hNs k j]
    show _ = red (sumP K H wn 0 0 / g7) + ∑ i, red (wn i) * rA H i j +
      -∑ i, red (wn i) * rA K i k
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hg : 0 < ‖g7‖ := norm_pos_iff.mpr g7_ne_zero
  have hzero : ∀ j k, (U j + W k) * (V j + X k) = 0 := by
    intro j k
    rw [← hdecP, ← hdecN]
    have hPg : ‖sumP H K wp j k / g7‖ ≤ 1 := by
      rw [norm_div, div_le_one hg]
      have := hH.norm_sumP_sub_le hK wp hwp j k
      have e : sumP H K wp j k = (sumP H K wp j k - sumP H K wp 0 0) + sumP H K wp 0 0 := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this hPs)
    have hNg : ‖sumP K H wn k j / g7‖ ≤ 1 := by
      rw [norm_div, div_le_one hg]
      have := hK.norm_sumP_sub_le hH wn hwn k j
      have e : sumP K H wn k j = (sumP K H wn k j - sumP K H wn 0 0) + sumP K H wn 0 0 := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this hNs)
    rw [← red_mul hPg hNg]
    have e : sumP H K wp j k / g7 * (sumP K H wn k j / g7) = -θ := by
      rw [div_mul_div_comm, hprod' j k, seven_eq_neg_g7_sq, show g7 * g7 = g7 ^ 2 by ring,
        neg_mul, neg_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 g7_ne_zero)]
    rw [e, red_neg hθ1.le, (red_eq_zero_iff hθ1.le).mpr hθ1, neg_zero]
  have hcp : 2 ≤ Ip.card ∧ Ip.card ≤ 5 := ⟨hp1, by omega⟩
  have hcn : 2 ≤ In.card ∧ In.card ≤ 5 := ⟨hn1, by omega⟩
  have hUnc : ∃ j j', U j ≠ U j' := by
    by_contra hc
    push Not at hc
    apply hsupp Ip (fun i => red (wp i)) H hH memp hcp.1 hcp.2
    intro j
    have := hc j 0
    simp only [U, hH.rA_col0, mul_zero, Finset.sum_const_zero, sub_zero] at this
    linear_combination -this
  have hVnc : ∃ j j', V j ≠ V j' := by
    by_contra hc
    push Not at hc
    apply hsupp In (fun i => red (wn i)) H hH memn hcn.1 hcn.2
    intro j
    have := hc j 0
    simp only [V, hH.rA_col0, mul_zero, Finset.sum_const_zero, add_zero] at this
    linear_combination this
  have hWnc : ∃ k k', W k ≠ W k' := by
    by_contra hc
    push Not at hc
    apply hsupp Ip (fun i => red (wp i)) K hK memp hcp.1 hcp.2
    intro k
    have := hc k 0
    simp only [W, hK.rA_col0, mul_zero, Finset.sum_const_zero] at this
    exact this
  have hWsum : ∑ k, W k = 0 := by
    simp only [W]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [← Finset.mul_sum, hK.sum_rA_row, mul_zero]
  obtain ⟨k1, k2, hk12⟩ := hWnc
  obtain ⟨k3, hk31, hk32⟩ := ld_three_vals W hWsum hk12
  exact ld_point_contra U V W X hzero hUnc hVnc
    ⟨k1, k2, k3, hk12, Ne.symm hk31, Ne.symm hk32⟩

end DeepMat

/-! ## Steps 2 and 3 -/

namespace DeepMat

variable {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

/-- Corollary of step 1: `‖q_i‖ = 1`. -/
theorem norm_q_one (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7]) (hq00 : q 0 = 1)
    (hq0 : ∀ i, q i ≠ 0)
    (hprod : ∀ j k, sumP H K q j k * sumP K H (fun i => (q i)⁻¹) k j = 7) (i : ZMod 7) :
    ‖q i‖ = 1 := by
  rw [hH.norm_q_const hK q hq0 hprod i 0, hq00, norm_one]

/-- **Step 2**: the zeroth terms of the quotient sums in both directions have valuation at least
`val g` (hence all of them have absolute value exactly `‖g‖`). -/
theorem S00_small (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7]) (hq00 : q 0 = 1)
    (hq0 : ∀ i, q i ≠ 0)
    (hprod : ∀ j k, sumP H K q j k * sumP K H (fun i => (q i)⁻¹) k j = 7) :
    ‖sumP H K q 0 0‖ ≤ ‖g7‖ ∧ ‖sumP K H (fun i => (q i)⁻¹) 0 0‖ ≤ ‖g7‖ := by
  have hqn := hH.norm_q_one hK q hq00 hq0 hprod
  have hqi : ∀ i, ‖(q i)⁻¹‖ = 1 := fun i => by rw [norm_inv, hqn, inv_one]
  have h12 : (1 : ZMod 7) ≠ 2 := by decide
  have h10 : (1 : ZMod 7) ≠ 0 := by decide
  have h20 : (2 : ZMod 7) ≠ 0 := by decide
  constructor
  · exact hH.side hK q (fun i => (q i)⁻¹) (fun i => (hqn i).le) (fun i => (hqi i).le) 1
      one_ne_zero (by simp) (fun j k => by rw [mul_one]; exact hprod j k) h12 h10 h20
      (by rw [ld_red_ne_zero_iff (hqi 1).le]; exact hqi 1)
      (by rw [ld_red_ne_zero_iff (hqi 2).le]; exact hqi 2)
  · exact hK.side hH (fun i => (q i)⁻¹) q (fun i => (hqi i).le) (fun i => (hqn i).le) 1
      one_ne_zero (by simp) (fun j k => by rw [mul_one, mul_comm]; exact hprod k j) h12 h10 h20
      (by rw [ld_red_ne_zero_iff (hqn 1).le]; exact hqn 1)
      (by rw [ld_red_ne_zero_iff (hqn 2).le]; exact hqn 2)

/-- **Step 3**: `red q = 1`. -/
theorem red_q_one (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7]) (hq00 : q 0 = 1)
    (hq0 : ∀ i, q i ≠ 0)
    (hprod : ∀ j k, sumP H K q j k * sumP K H (fun i => (q i)⁻¹) k j = 7) (i : ZMod 7) :
    red (q i) = 1 := by
  classical
  have hqn := hH.norm_q_one hK q hq00 hq0 hprod
  have hqi : ∀ i, ‖(q i)⁻¹‖ = 1 := fun i => by rw [norm_inv, hqn, inv_one]
  obtain ⟨hPs, hNs⟩ := hH.S00_small hK q hq00 hq0 hprod
  have hg : 0 < ‖g7‖ := norm_pos_iff.mpr g7_ne_zero
  set e := red (sumP H K q 0 0 / g7)
  set f := red (sumP K H (fun i => (q i)⁻¹) 0 0 / g7)
  let u : ZMod 7 → k7 := fun j => -∑ i, red (q i) * rA H i j
  let w : ZMod 7 → k7 := fun k => ∑ i, red (q i) * rA K i k
  let v : ZMod 7 → k7 := fun j => ∑ i, red ((q i)⁻¹) * rA H i j
  let x : ZMod 7 → k7 := fun k => -∑ i, red ((q i)⁻¹) * rA K i k
  have hL : ∀ j k, red (sumP H K q j k / g7) = e + u j + w k := by
    intro j k
    rw [hH.red_sumP_div_g hK q (fun i => (hqn i).le) hPs j k]
    simp only [u, w, mul_sub, Finset.sum_sub_distrib]
    ring
  have hL' : ∀ j k, red (sumP K H (fun i => (q i)⁻¹) k j / g7) = f + v j + x k := by
    intro j k
    rw [hK.red_sumP_div_g hH (fun i => (q i)⁻¹) (fun i => (hqi i).le) hNs k j]
    simp only [v, x, mul_sub, Finset.sum_sub_distrib]
    ring
  have hnormg : ∀ j k, ‖sumP H K q j k / g7‖ ≤ 1 ∧
      ‖sumP K H (fun i => (q i)⁻¹) k j / g7‖ ≤ 1 := by
    intro j k
    constructor
    · rw [norm_div, div_le_one hg]
      have := hH.norm_sumP_sub_le hK q (fun i => (hqn i).le) j k
      have e' : sumP H K q j k = (sumP H K q j k - sumP H K q 0 0) + sumP H K q 0 0 := by ring
      rw [e']; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this hPs)
    · rw [norm_div, div_le_one hg]
      have := hK.norm_sumP_sub_le hH (fun i => (q i)⁻¹) (fun i => (hqi i).le) k j
      have e' : sumP K H (fun i => (q i)⁻¹) k j = (sumP K H (fun i => (q i)⁻¹) k j -
          sumP K H (fun i => (q i)⁻¹) 0 0) + sumP K H (fun i => (q i)⁻¹) 0 0 := by ring
      rw [e']; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this hNs)
  have hLL : ∀ j k, (e + u j + w k) * (f + v j + x k) = -1 := by
    intro j k
    rw [← hL, ← hL', ← red_mul (hnormg j k).1 (hnormg j k).2]
    have e' : sumP H K q j k / g7 * (sumP K H (fun i => (q i)⁻¹) k j / g7) = -1 := by
      rw [div_mul_div_comm, hprod j k, seven_eq_neg_g7_sq, show g7 * g7 = g7 ^ 2 by ring,
        neg_div, div_self (pow_ne_zero 2 g7_ne_zero)]
    rw [e', red_neg (by simp), red_one]
  -- equation (3)
  have h3 : ∀ j j' k k', (u j' - u j) * (w k' - w k) * (2 * e + u j + u j' + w k + w k') = 0 := by
    intro j j' k k'
    linear_combination ((e + u j + w k') * (e + u j' + w k) * (e + u j' + w k')) * hLL j k -
      ((e + u j + w k) * (e + u j' + w k) * (e + u j' + w k')) * hLL j k' -
      ((e + u j + w k) * (e + u j + w k') * (e + u j' + w k')) * hLL j' k +
      ((e + u j + w k) * (e + u j + w k') * (e + u j' + w k)) * hLL j' k'
  have hu0 : u 0 = 0 := by simp [u, hH.rA_col0]
  have hw0 : w 0 = 0 := by simp [w, hK.rA_col0]
  have husum : ∑ j, u j = 0 := by
    simp only [u, Finset.sum_neg_distrib, neg_eq_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun i _ => by rw [← Finset.mul_sum, hH.sum_rA_row, mul_zero])
  -- at least one of `u`, `w` is constant
  have hconst : (∀ j, u j = 0) ∨ (∀ k, w k = 0) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hc
    have hj' : u j ≠ u 0 := by rw [hu0]; exact hj
    have hk' : w k ≠ w 0 := by rw [hw0]; exact hk
    obtain ⟨l, hl1, hl2⟩ := ld_three_vals u husum hj'
    have a1 := h3 j 0 k 0
    have a2 := h3 j l k 0
    have n1 : u 0 - u j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj')
    have n2 : w 0 - w k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk')
    have n3 : u l - u j ≠ 0 := sub_ne_zero.mpr hl1
    have s1 := (mul_eq_zero.mp a1).resolve_left (mul_ne_zero n1 n2)
    have s2 := (mul_eq_zero.mp a2).resolve_left (mul_ne_zero n3 n2)
    exact hl2 (by linear_combination s2 - s1)
  -- hence `q̃` is constant outside `0`
  have hperp : ∀ i, i ≠ 0 → red (q i) = red (q 1) := by
    intro i hi
    have h10 : (1 : ZMod 7) ≠ 0 := by decide
    rcases hconst with hu' | hw'
    · exact hH.perp_const (x := fun i => red (q i))
        (fun j => by have := hu' j; simp only [u, neg_eq_zero] at this; exact this) hi h10
    · exact hK.perp_const (x := fun i => red (q i)) (fun k => hw' k) hi h10
  have hsum0 : ∑ i, red (q i) = 0 := by
    rw [← hH.red_sumP hK q (fun i => (hqn i).le) 0 0]
    exact (red_eq_zero_iff (hPs.trans norm_g7_lt_one.le)).mpr (hPs.trans_lt norm_g7_lt_one)
  have hall : ∀ i, red (q i) = red (q 1) + (if i = 0 then 1 - red (q 1) else 0) := by
    intro i
    by_cases hi : i = 0
    · rw [if_pos hi, hi, hq00, red_one]; ring
    · rw [if_neg hi, add_zero, hperp i hi]
  have hc1 : red (q 1) = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hall i), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, Finset.sum_ite_eq' Finset.univ (0 : ZMod 7),
      if_pos (Finset.mem_univ _), nsmul_eq_mul] at hsum0
    have h7 : ((7 : ℕ) : k7) = 0 := (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
    rw [h7, zero_mul, zero_add] at hsum0
    linear_combination -hsum0
  rw [hall i, hc1]
  split_ifs <;> ring

end DeepMat

/-! ## Step 4: the sign and the strict half-depth bound -/

/-- Layer analysis of equation (2) of the main proof (general form): if the mixed difference of the
inverse is `κ Y` and the forward mixed difference is `κ Z`, then `l r/κ` is integral and
`2 red(l r/κ) = red Y + red Z`. -/
theorem ld_level2 {x y z κ Y Z : ℂ_[7]} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) (hz : ‖z - 1‖ < 1)
    (hκ : κ ≠ 0) (hY : ‖Y‖ ≤ 1) (hZ : ‖Z‖ ≤ 1) (hE : x - y - z + 1 = κ * Z)
    (hδ : x⁻¹ - y⁻¹ - z⁻¹ + 1 = κ * Y) :
    ‖(y - 1) * (z - 1) / κ‖ ≤ 1 ∧ 2 * red ((y - 1) * (z - 1) / κ) = red Y + red Z := by
  have hxn := ld_norm_eq_one hx
  have hyn := ld_norm_eq_one hy
  have hzn := ld_norm_eq_one hz
  have hx0 := ld_ne_zero_of_norm_eq_one hxn
  have hy0 := ld_ne_zero_of_norm_eq_one hyn
  have hz0 := ld_ne_zero_of_norm_eq_one hzn
  have hid := ld_inv_identity hx0 hy0 hz0
  rw [hδ, hE] at hid
  have hmain : (y - 1) * (z - 1) / κ * (x + 1) = Y * (x * y * z) + Z := by
    field_simp
    linear_combination -hid
  have hx1 : ‖x + 1‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max x 1
    rw [hxn, norm_one, max_self] at this; exact this
  have hx1red : red (x + 1) = 2 := by
    rw [red_add hxn.le (by simp), ld_red_eq_one hx, red_one]; norm_num
  have hx1n : ‖x + 1‖ = 1 :=
    ld_norm_eq_one_of_red_ne_zero hx1 (by rw [hx1red]; exact ld_two_ne_zero)
  have hxyz : ‖x * y * z‖ = 1 := by rw [norm_mul, norm_mul, hxn, hyn, hzn]; norm_num
  have hYx : ‖Y * (x * y * z)‖ ≤ 1 := by rw [norm_mul, hxyz, mul_one]; exact hY
  have hR : ‖Y * (x * y * z) + Z‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hYx hZ)
  have hL : ‖(y - 1) * (z - 1) / κ‖ ≤ 1 := by
    have := congrArg norm hmain
    rw [norm_mul, hx1n, mul_one] at this
    rw [this]; exact hR
  refine ⟨hL, ?_⟩
  have := congrArg red hmain
  rw [red_mul hL hx1, hx1red, red_add hYx hZ, red_mul hY hxyz.le,
    red_mul (by rw [norm_mul, hxn, hyn]; norm_num) hzn.le, red_mul hxn.le hyn.le,
    ld_red_eq_one hx, ld_red_eq_one hy, ld_red_eq_one hz] at this
  linear_combination this

namespace DeepMat

variable {r : ZMod 7} {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

theorem fwd_mixed (hH : DeepMat r H) (hK : DeepMat r K) (w : ZMod 7 → ℂ_[7]) (j k : ZMod 7)
    (hP : sumP H K w 0 0 ≠ 0) :
    sumP H K w j k / sumP H K w 0 0 - sumP H K w j 0 / sumP H K w 0 0 -
      sumP H K w 0 k / sumP H K w 0 0 + 1 = -g7 ^ 2 * sumPdd H K w j k / sumP H K w 0 0 := by
  rw [← hH.sumP_mixed hK w j k]; field_simp <;> ring

theorem inv_mixed (hH : DeepMat r H) (hK : DeepMat r K) (wp wn : ZMod 7 → ℂ_[7]) (c : ℂ_[7])
    (hc : c ≠ 0) (hprod : ∀ j k, sumP H K wp j k * sumP K H wn k j = c) (j k : ZMod 7) :
    (sumP H K wp j k / sumP H K wp 0 0)⁻¹ - (sumP H K wp j 0 / sumP H K wp 0 0)⁻¹ -
      (sumP H K wp 0 k / sumP H K wp 0 0)⁻¹ + 1 =
      (-g7 ^ 2 / sumP K H wn 0 0) * sumPdd K H wn k j := by
  have hPne : ∀ j k, sumP H K wp j k ≠ 0 := fun j k h => hc (by rw [← hprod j k, h, zero_mul])
  have hNne : ∀ j k, sumP K H wn k j ≠ 0 := fun j k h => hc (by rw [← hprod j k, h, mul_zero])
  have hG : ∀ j k, sumP K H wn k j / sumP K H wn 0 0 =
      (sumP H K wp j k / sumP H K wp 0 0)⁻¹ := by
    intro j k
    rw [inv_div, div_eq_div_iff (hNne 0 0) (hPne j k)]
    linear_combination hprod j k - hprod 0 0
  rw [← hG j k, ← hG j 0, ← hG 0 k]
  have hm := hK.sumP_mixed hH wn k j
  calc sumP K H wn k j / sumP K H wn 0 0 - sumP K H wn 0 j / sumP K H wn 0 0 -
        sumP K H wn k 0 / sumP K H wn 0 0 + 1
      = (sumP K H wn k j - sumP K H wn k 0 - sumP K H wn 0 j + sumP K H wn 0 0) /
          sumP K H wn 0 0 := by field_simp [hNne 0 0]; ring
    _ = _ := by rw [hm]; ring

end DeepMat

namespace DeepMat

variable {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

/-- All conclusions of step 4: `F ≡ 1`, `ε² = 1`, equation (4) `‖l_j r_k‖ < ‖g‖`, and the forward
mixed difference has valuation at least `val g`. -/
theorem step4 (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7]) (hq00 : q 0 = 1)
    (hq0 : ∀ i, q i ≠ 0)
    (hprod : ∀ j k, sumP H K q j k * sumP K H (fun i => (q i)⁻¹) k j = 7) :
    ‖sumP H K q 0 0‖ = ‖g7‖ ∧
    (∀ j k, ‖sumP H K q j k / sumP H K q 0 0 - 1‖ < 1) ∧
    (∃ ε : k7, ε ^ 2 = 1 ∧ red (sumP H K q 0 0 / g7) = ε ∧
      red (sumP K H (fun i => (q i)⁻¹) 0 0 / g7) = -ε) ∧
    (∀ j k, ‖(sumP H K q j 0 / sumP H K q 0 0 - 1) * (sumP H K q 0 k / sumP H K q 0 0 - 1)‖ <
      ‖g7‖) ∧
    (∀ j k, ‖sumP H K q j k / sumP H K q 0 0 - sumP H K q j 0 / sumP H K q 0 0 -
      sumP H K q 0 k / sumP H K q 0 0 + 1‖ ≤ ‖g7‖) := by
  classical
  have hqn := hH.norm_q_one hK q hq00 hq0 hprod
  have hqi : ∀ i, ‖(q i)⁻¹‖ = 1 := fun i => by rw [norm_inv, hqn, inv_one]
  have hrq := hH.red_q_one hK q hq00 hq0 hprod
  have hrqi : ∀ i, red ((q i)⁻¹) = 1 := fun i => by rw [red_inv (hqn i), hrq, inv_one]
  obtain ⟨hPs, hNs⟩ := hH.S00_small hK q hq00 hq0 hprod
  have hg : 0 < ‖g7‖ := norm_pos_iff.mpr g7_ne_zero
  have h7n : ‖(7 : ℂ_[7])‖ = ‖g7‖ ^ 2 := by rw [seven_eq_neg_g7_sq, norm_neg, norm_pow]
  have hP0 : sumP H K q 0 0 ≠ 0 := fun h => by
    have := hprod 0 0; rw [h, zero_mul] at this; norm_num at this
  have hN0 : sumP K H (fun i => (q i)⁻¹) 0 0 ≠ 0 := fun h => by
    have := hprod 0 0; rw [h, mul_zero] at this; norm_num at this
  have hPN : ‖sumP H K q 0 0‖ * ‖sumP K H (fun i => (q i)⁻¹) 0 0‖ = ‖g7‖ ^ 2 := by
    rw [← norm_mul, hprod 0 0, h7n]
  have hPeq : ‖sumP H K q 0 0‖ = ‖g7‖ := by
    by_contra hne
    have hlt : ‖sumP H K q 0 0‖ < ‖g7‖ := lt_of_le_of_ne hPs hne
    have : ‖sumP H K q 0 0‖ * ‖sumP K H (fun i => (q i)⁻¹) 0 0‖ < ‖g7‖ ^ 2 :=
      calc ‖sumP H K q 0 0‖ * ‖sumP K H (fun i => (q i)⁻¹) 0 0‖
          ≤ ‖sumP H K q 0 0‖ * ‖g7‖ := mul_le_mul_of_nonneg_left hNs (norm_nonneg _)
        _ < ‖g7‖ * ‖g7‖ := mul_lt_mul_of_pos_right hlt hg
        _ = ‖g7‖ ^ 2 := by ring
    linarith
  have hNeq : ‖sumP K H (fun i => (q i)⁻¹) 0 0‖ = ‖g7‖ := by
    rw [hPeq] at hPN
    exact mul_left_cancel₀ hg.ne' (by rw [hPN]; ring)
  -- `red(P_jk/g)` and `red(N_jk/g)` are constant
  have hLc : ∀ j k, red (sumP H K q j k / g7) = red (sumP H K q 0 0 / g7) := by
    intro j k
    rw [hH.red_sumP_div_g hK q (fun i => (hqn i).le) hPs j k]
    simp [hrq, hH.sum_rA_col, hK.sum_rA_col, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
  have hLc' : ∀ j k, red (sumP K H (fun i => (q i)⁻¹) k j / g7) =
      red (sumP K H (fun i => (q i)⁻¹) 0 0 / g7) := by
    intro j k
    rw [hK.red_sumP_div_g hH (fun i => (q i)⁻¹) (fun i => (hqi i).le) hNs k j]
    simp [hrqi, hH.sum_rA_col, hK.sum_rA_col, mul_sub, Finset.sum_sub_distrib]
  set e := red (sumP H K q 0 0 / g7) with he
  set f := red (sumP K H (fun i => (q i)⁻¹) 0 0 / g7) with hf
  have hPg1 : ‖sumP H K q 0 0 / g7‖ = 1 := by rw [norm_div, hPeq, div_self hg.ne']
  have hNg1 : ‖sumP K H (fun i => (q i)⁻¹) 0 0 / g7‖ = 1 := by
    rw [norm_div, hNeq, div_self hg.ne']
  have hef : e * f = -1 := by
    rw [he, hf, ← red_mul hPg1.le hNg1.le]
    have e' : sumP H K q 0 0 / g7 * (sumP K H (fun i => (q i)⁻¹) 0 0 / g7) = -1 := by
      rw [div_mul_div_comm, hprod 0 0, seven_eq_neg_g7_sq, show g7 * g7 = g7 ^ 2 by ring,
        neg_div, div_self (pow_ne_zero 2 g7_ne_zero)]
    rw [e', red_neg (by simp), red_one]
  have he0 : e ≠ 0 := fun h => by
    rw [h, zero_mul] at hef; exact one_ne_zero (neg_eq_zero.mp hef.symm)
  have hf0 : f ≠ 0 := fun h => by
    rw [h, mul_zero] at hef; exact one_ne_zero (neg_eq_zero.mp hef.symm)
  -- `F ≡ 1`
  have hPle : ∀ j k, ‖sumP H K q j k / g7‖ ≤ 1 := by
    intro j k
    rw [norm_div, div_le_one hg]
    have := hH.norm_sumP_sub_le hK q (fun i => (hqn i).le) j k
    have e' : sumP H K q j k = (sumP H K q j k - sumP H K q 0 0) + sumP H K q 0 0 := by ring
    rw [e']; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this hPs)
  have hF1 : ∀ j k, ‖sumP H K q j k / sumP H K q 0 0 - 1‖ < 1 := by
    intro j k
    have hd : red (sumP H K q j k / g7 - sumP H K q 0 0 / g7) = 0 := by
      rw [red_sub (hPle j k) (hPle 0 0), hLc, sub_self]
    have hlt := (red_eq_zero_iff (ld_norm_sub_le.trans (max_le (hPle j k) (hPle 0 0)))).mp hd
    rw [div_sub_div_same, norm_div, div_lt_one hg] at hlt
    have e' : sumP H K q j k / sumP H K q 0 0 - 1 =
        (sumP H K q j k - sumP H K q 0 0) / sumP H K q 0 0 := by field_simp
    rw [e', norm_div, hPeq, div_lt_one hg]; exact hlt
  -- layer analysis
  have hC : ∀ j k, red (sumPdd H K q j k) = Qmat H K (fun _ => 1) j k ∧
      red (sumPdd K H (fun i => (q i)⁻¹) k j) = Qmat H K (fun _ => 1) j k := by
    intro j k
    refine ⟨?_, ?_⟩
    · rw [hH.red_sumPdd hK q (fun i => (hqn i).le) j k]
      unfold Qmat; simp [hrq]
    · rw [hK.red_sumPdd hH (fun i => (q i)⁻¹) (fun i => (hqi i).le) k j]
      unfold Qmat; simp only [hrqi]
      exact Finset.sum_congr rfl (fun i _ => by ring)
  have hlev : ∀ j k,
      ‖(sumP H K q j 0 / sumP H K q 0 0 - 1) * (sumP H K q 0 k / sumP H K q 0 0 - 1) / g7‖ ≤ 1 ∧
      2 * red ((sumP H K q j 0 / sumP H K q 0 0 - 1) * (sumP H K q 0 k / sumP H K q 0 0 - 1) / g7) =
        -(Qmat H K (fun _ => 1) j k) * (f⁻¹ + e⁻¹) := by
    intro j k
    have hY : ‖-g7 * sumPdd K H (fun i => (q i)⁻¹) k j / sumP K H (fun i => (q i)⁻¹) 0 0‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_neg, hNeq, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hg.ne']
      exact hK.norm_sumPdd_le hH _ (fun i => (hqi i).le) k j
    have hZ : ‖-g7 * sumPdd H K q j k / sumP H K q 0 0‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_neg, hPeq, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hg.ne']
      exact hH.norm_sumPdd_le hK q (fun i => (hqn i).le) j k
    have hl := ld_level2 (hF1 j k) (hF1 j 0) (hF1 0 k) g7_ne_zero hY hZ
      (by rw [hH.fwd_mixed hK q j k hP0]; ring)
      (by rw [hH.inv_mixed hK q (fun i => (q i)⁻¹) 7 (by norm_num) hprod j k]; ring)
    refine ⟨hl.1, ?_⟩
    rw [hl.2]
    have rY : red (-g7 * sumPdd K H (fun i => (q i)⁻¹) k j / sumP K H (fun i => (q i)⁻¹) 0 0) =
        -(Qmat H K (fun _ => 1) j k) * f⁻¹ := by
      have e' : -g7 * sumPdd K H (fun i => (q i)⁻¹) k j / sumP K H (fun i => (q i)⁻¹) 0 0 =
          -(sumPdd K H (fun i => (q i)⁻¹) k j * (sumP K H (fun i => (q i)⁻¹) 0 0 / g7)⁻¹) := by
        field_simp [hN0, ld_g7_ne, g7_ne_zero]
      have hNd := hK.norm_sumPdd_le hH _ (fun i => (hqi i).le) k j
      have hm : ‖sumPdd K H (fun i => (q i)⁻¹) k j * (sumP K H (fun i => (q i)⁻¹) 0 0 / g7)⁻¹‖ ≤
          1 := by rw [norm_mul, norm_inv, hNg1, inv_one, mul_one]; exact hNd
      rw [e', red_neg hm, red_mul hNd (by rw [norm_inv, hNg1, inv_one]), red_inv hNg1, (hC j k).2]
      ring
    have rZ : red (-g7 * sumPdd H K q j k / sumP H K q 0 0) =
        -(Qmat H K (fun _ => 1) j k) * e⁻¹ := by
      have e' : -g7 * sumPdd H K q j k / sumP H K q 0 0 =
          -(sumPdd H K q j k * (sumP H K q 0 0 / g7)⁻¹) := by
        field_simp [hP0, ld_g7_ne, g7_ne_zero]
      have hPd := hH.norm_sumPdd_le hK q (fun i => (hqn i).le) j k
      have hm : ‖sumPdd H K q j k * (sumP H K q 0 0 / g7)⁻¹‖ ≤ 1 := by
        rw [norm_mul, norm_inv, hPg1, inv_one, mul_one]; exact hPd
      rw [e', red_neg hm, red_mul hPd (by rw [norm_inv, hPg1, inv_one]), red_inv hPg1, (hC j k).1]
      ring
    rw [rY, rZ]; ring
  -- `f⁻¹ + e⁻¹ = 0`
  have h10 : (1 : ZMod 7) ≠ 0 := by decide
  have h20 : (2 : ZMod 7) ≠ 0 := by decide
  have h12 : (1 : ZMod 7) ≠ 2 := by decide
  obtain ⟨j1, j2, k1, k2, hminor⟩ :=
    hH.Q_minor_ne_zero hK (fun _ => 1) h12 h10 h20 one_ne_zero one_ne_zero
  have hs0 : f⁻¹ + e⁻¹ = 0 := by
    obtain ⟨n11, q11⟩ := hlev j1 k1
    obtain ⟨n22, q22⟩ := hlev j2 k2
    obtain ⟨n12, q12⟩ := hlev j1 k2
    obtain ⟨n21, q21⟩ := hlev j2 k1
    have m1 := red_mul n11 n22
    have m2 := red_mul n12 n21
    have e3 : (sumP H K q j1 0 / sumP H K q 0 0 - 1) * (sumP H K q 0 k1 / sumP H K q 0 0 - 1) /
          g7 * ((sumP H K q j2 0 / sumP H K q 0 0 - 1) *
            (sumP H K q 0 k2 / sumP H K q 0 0 - 1) / g7) =
        (sumP H K q j1 0 / sumP H K q 0 0 - 1) * (sumP H K q 0 k2 / sumP H K q 0 0 - 1) /
          g7 * ((sumP H K q j2 0 / sumP H K q 0 0 - 1) *
            (sumP H K q 0 k1 / sumP H K q 0 0 - 1) / g7) := by ring
    rw [e3] at m1
    have hm : red ((sumP H K q j1 0 / sumP H K q 0 0 - 1) *
          (sumP H K q 0 k1 / sumP H K q 0 0 - 1) / g7) *
        red ((sumP H K q j2 0 / sumP H K q 0 0 - 1) * (sumP H K q 0 k2 / sumP H K q 0 0 - 1) / g7) =
        red ((sumP H K q j1 0 / sumP H K q 0 0 - 1) *
          (sumP H K q 0 k2 / sumP H K q 0 0 - 1) / g7) *
        red ((sumP H K q j2 0 / sumP H K q 0 0 - 1) * (sumP H K q 0 k1 / sumP H K q 0 0 - 1) / g7) :=
      m1.symm.trans m2
    have key : (f⁻¹ + e⁻¹) ^ 2 * (Qmat H K (fun _ => 1) j1 k1 * Qmat H K (fun _ => 1) j2 k2 -
        Qmat H K (fun _ => 1) j1 k2 * Qmat H K (fun _ => 1) j2 k1) = 0 := by
      linear_combination 4 * hm
        - (2 * red ((sumP H K q j2 0 / sumP H K q 0 0 - 1) *
          (sumP H K q 0 k2 / sumP H K q 0 0 - 1) / g7)) * q11
        + (Qmat H K (fun _ => 1) j1 k1 * (f⁻¹ + e⁻¹)) * q22
        + (2 * red ((sumP H K q j2 0 / sumP H K q 0 0 - 1) *
          (sumP H K q 0 k1 / sumP H K q 0 0 - 1) / g7)) * q12
        - (Qmat H K (fun _ => 1) j1 k2 * (f⁻¹ + e⁻¹)) * q21
    have := (mul_eq_zero.mp key).resolve_right hminor
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hfi : f⁻¹ = -e := by
    have hf' : f = -e⁻¹ := by
      field_simp
      linear_combination hef
    rw [hf', inv_neg, inv_inv]
  have hee : e ^ 2 = 1 := by
    have : e⁻¹ = e := by linear_combination hs0 - hfi
    field_simp at this
    linear_combination -this
  refine ⟨hPeq, hF1, ⟨e, hee, rfl, ?_⟩, ?_, ?_⟩
  · have : f = (f⁻¹)⁻¹ := (inv_inv f).symm
    rw [this, hfi, inv_neg]
    have : e⁻¹ = e := by field_simp; linear_combination -hee
    rw [this]
  · intro j k
    obtain ⟨hn, hq⟩ := hlev j k
    rw [hs0, mul_zero] at hq
    have hr0 := (mul_eq_zero.mp hq).resolve_left ld_two_ne_zero
    have hlt := (red_eq_zero_iff hn).mp hr0
    rw [norm_div, div_lt_one hg] at hlt
    exact hlt
  · intro j k
    rw [hH.fwd_mixed hK q j k hP0, norm_div, norm_mul, norm_neg, norm_pow, hPeq]
    have hPd := hH.norm_sumPdd_le hK q (fun i => (hqn i).le) j k
    rw [div_le_iff₀ hg]
    nlinarith [norm_nonneg (sumPdd H K q j k)]



end DeepMat

/-! ## Second half of step 4, and step 5 -/

namespace DeepMat

variable {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

/-- Exact formula for the one-sided difference (`j ≠ 0`):
`P_j0 - P_00 = -7 - g Σ (q_i - 1) A_ij / H_ij`. -/
theorem sumP_row_sub (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7]) {j : ZMod 7}
    (hj : j ≠ 0) :
    sumP H K q j 0 - sumP H K q 0 0 = -7 - g7 * ∑ i, (q i - 1) * dA H i j / H i j := by
  have hs : ∑ i, ((H i j)⁻¹ - 1) = -7 := by
    rw [Finset.sum_sub_distrib, hH.sum_inv_col hj]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    norm_num
  unfold sumP
  simp only [hK.col0, hH.col0, mul_one, div_one]
  rw [← hs, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hh : 1 + g7 * dA H i j ≠ 0 := by rw [← DeepMat.H_eq]; exact hH.ne_zero i j
  rw [DeepMat.H_eq (H := H) i j]
  field_simp
  ring

/-- Exact formula for the one-sided difference (`k ≠ 0`):
`P_0k - P_00 = -7 + g Σ (q_i - 1) D_ik`. -/
theorem sumP_col_sub (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7]) {k : ZMod 7}
    (hk : k ≠ 0) :
    sumP H K q 0 k - sumP H K q 0 0 = -7 + g7 * ∑ i, (q i - 1) * dA K i k := by
  have hs : ∑ i, (K i k - 1) = -7 := by
    rw [Finset.sum_sub_distrib, hK.sum_col hk]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    norm_num
  unfold sumP
  simp only [hK.col0, hH.col0, mul_one, div_one]
  rw [← hs, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold dA
  rw [mul_comm g7, mul_assoc, div_mul_cancel₀ _ g7_ne_zero]
  ring

/-- If `X = A + B` with `‖A‖ < 1`, `‖B‖ ≤ 1` and `red B ≠ 0`, then `‖X‖ = 1`. -/
theorem ld_norm_one_of_split {A B : ℂ_[7]} (hA : ‖A‖ < 1) (hB : ‖B‖ ≤ 1) (hr : red B ≠ 0) :
    ‖A + B‖ = 1 := by
  have hX : ‖A + B‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA.le hB)
  refine ld_norm_eq_one_of_red_ne_zero hX ?_
  rw [red_add hA.le hB, (red_eq_zero_iff hA.le).mpr hA, zero_add]
  exact hr

/-- **Second half of step 4**: `‖q_i - 1‖² < ‖g‖` (i.e. `val (q - 1) > 3/2`). -/
theorem q_close (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7]) (hq00 : q 0 = 1)
    (hq0 : ∀ i, q i ≠ 0)
    (hprod : ∀ j k, sumP H K q j k * sumP K H (fun i => (q i)⁻¹) k j = 7) (i : ZMod 7) :
    ‖q i - 1‖ ^ 2 < ‖g7‖ := by
  classical
  obtain ⟨hPeq, -, -, h4, -⟩ := hH.step4 hK q hq00 hq0 hprod
  have hqn := hH.norm_q_one hK q hq00 hq0 hprod
  have hrq := hH.red_q_one hK q hq00 hq0 hprod
  have hg : 0 < ‖g7‖ := norm_pos_iff.mpr g7_ne_zero
  have hg1 := norm_g7_lt_one
  have hq1 : ∀ i, ‖q i - 1‖ < 1 := fun i =>
    (red_eq_zero_iff (ld_norm_sub_le.trans (max_le (hqn i).le (by simp)))).mp
      (by rw [red_sub (hqn i).le (by simp), hrq, red_one, sub_self])
  by_contra hcon
  push Not at hcon
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖q i - 1‖) Finset.univ_nonempty
  have hmax : ∀ i, ‖q i - 1‖ ≤ ‖q m - 1‖ := fun i => hm i (Finset.mem_univ i)
  set h := ‖q m - 1‖ with hh
  have hh2 : ‖g7‖ ≤ h ^ 2 := le_trans hcon (pow_le_pow_left₀ (norm_nonneg _) (hmax i) 2)
  have hh1 : h < 1 := hq1 m
  have hh0 : 0 < h := by
    by_contra hc
    push Not at hc
    have h00 : h = 0 := le_antisymm hc (by rw [hh]; exact norm_nonneg _)
    rw [h00, show (0 : ℝ) ^ 2 = 0 by norm_num] at hh2
    linarith
  have hgh : ‖g7‖ < h := by nlinarith [mul_pos hh0 (sub_pos.mpr hh1)]
  have hlam : q m - 1 ≠ 0 := norm_pos_iff.mp hh0
  have hP0 : sumP H K q 0 0 ≠ 0 := by
    intro e; rw [e, norm_zero] at hPeq; linarith
  -- `z = red((q - 1)/λ)`
  have hzn : ∀ i, ‖(q i - 1) / (q m - 1)‖ ≤ 1 := fun i => by
    rw [norm_div, div_le_one hh0]; exact hmax i
  let z : ZMod 7 → k7 := fun i => red ((q i - 1) / (q m - 1))
  have hz0 : z 0 = 0 := by simp [z, hq00, red_zero]
  have hzs : ∑ i, z i = 0 := by
    have hn7 : ‖(sumP H K q 0 0 - 7) / (q m - 1)‖ < 1 := by
      rw [norm_div, div_lt_one hh0]
      have h7 : ‖(7 : ℂ_[7])‖ ≤ ‖g7‖ := by
        rw [seven_eq_neg_g7_sq, norm_neg, norm_pow]; nlinarith [norm_nonneg g7]
      exact lt_of_le_of_lt (ld_norm_sub_le.trans (max_le hPeq.le h7)) hgh
    have e : (sumP H K q 0 0 - 7) / (q m - 1) = ∑ i, (q i - 1) / (q m - 1) := by
      rw [hH.sumP_00 hK, ← Finset.sum_div, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      norm_num
    have := (red_eq_zero_iff hn7.le).mpr hn7
    rw [e, red_sum _ _ (fun i _ => hzn i)] at this
    exact this
  have hzV : z ∈ Vsp 0 := mem_Vsp.mpr ⟨hz0, hzs⟩
  have hzne : z ≠ 0 := by
    intro e
    have := congrFun e m
    simp only [z, Pi.zero_apply, div_self hlam, red_one] at this
    exact one_ne_zero this
  obtain ⟨j, hj⟩ := hH.exists_dot_ne_zero hzV hzne
  obtain ⟨k, hk⟩ := hK.exists_dot_ne_zero hzV hzne
  have hj0 : j ≠ 0 := by intro e; apply hj; simp [e, hH.rA_col0]
  have hk0 : k ≠ 0 := by intro e; apply hk; simp [e, hK.rA_col0]
  have h7lam : ‖7 / (g7 * (q m - 1))‖ < 1 := by
    rw [norm_div, norm_mul, seven_eq_neg_g7_sq, norm_neg, norm_pow, div_lt_one (by positivity)]
    nlinarith
  -- `‖P_j0 - P_00‖ = ‖g‖ h`
  have hl : ‖sumP H K q j 0 - sumP H K q 0 0‖ = ‖g7‖ * h := by
    have hS : ‖∑ i, (q i - 1) / (q m - 1) * (dA H i j / H i j)‖ ≤ 1 := by
      refine ld_norm_sum_le_one _ _ (fun i _ => ?_)
      rw [norm_mul, norm_div (dA H i j), hH.norm_eq_one, div_one]
      calc ‖(q i - 1) / (q m - 1)‖ * ‖dA H i j‖ ≤ 1 * 1 :=
            mul_le_mul (hzn i) (hH.norm_dA_le i j) (norm_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have hred : red (-∑ i, (q i - 1) / (q m - 1) * (dA H i j / H i j)) ≠ 0 := by
      rw [red_neg hS, red_sum _ _ (fun i _ => by
        rw [norm_mul, norm_div (dA H i j), hH.norm_eq_one, div_one]
        calc ‖(q i - 1) / (q m - 1)‖ * ‖dA H i j‖ ≤ 1 * 1 :=
              mul_le_mul (hzn i) (hH.norm_dA_le i j) (norm_nonneg _) zero_le_one
          _ = 1 := by norm_num)]
      intro e
      apply hj
      rw [neg_eq_zero] at e
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans e
      rw [red_mul (hzn i) (by rw [norm_div, hH.norm_eq_one, div_one]; exact hH.norm_dA_le i j),
        div_eq_mul_inv (dA H i j), red_mul (hH.norm_dA_le i j)
          (by rw [norm_inv, hH.norm_eq_one, inv_one]),
        red_inv (hH.norm_eq_one i j), hH.red_H, inv_one, mul_one]
      rfl
    have hsplit := ld_norm_one_of_split (B := -∑ i, (q i - 1) / (q m - 1) * (dA H i j / H i j))
      (by rw [norm_neg]; exact h7lam) (by rw [norm_neg]; exact hS) hred
    have e : -(7 / (g7 * (q m - 1))) + -∑ i, (q i - 1) / (q m - 1) * (dA H i j / H i j) =
        (sumP H K q j 0 - sumP H K q 0 0) / (g7 * (q m - 1)) := by
      rw [hH.sumP_row_sub hK q hj0, sub_div, neg_div, Finset.mul_sum, Finset.sum_div,
        sub_eq_add_neg (-(7 / (g7 * (q m - 1))))]
      congr 1
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_div_mul_left _ _ g7_ne_zero]
      ring
    rw [e, norm_div, norm_mul, div_eq_one_iff_eq (by positivity)] at hsplit
    rw [hsplit]
  have hr : ‖sumP H K q 0 k - sumP H K q 0 0‖ = ‖g7‖ * h := by
    have hS : ‖∑ i, (q i - 1) / (q m - 1) * dA K i k‖ ≤ 1 := by
      refine ld_norm_sum_le_one _ _ (fun i _ => ?_)
      rw [norm_mul]
      calc ‖(q i - 1) / (q m - 1)‖ * ‖dA K i k‖ ≤ 1 * 1 :=
            mul_le_mul (hzn i) (hK.norm_dA_le i k) (norm_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have hred : red (∑ i, (q i - 1) / (q m - 1) * dA K i k) ≠ 0 := by
      rw [red_sum _ _ (fun i _ => by
        rw [norm_mul]
        calc ‖(q i - 1) / (q m - 1)‖ * ‖dA K i k‖ ≤ 1 * 1 :=
              mul_le_mul (hzn i) (hK.norm_dA_le i k) (norm_nonneg _) zero_le_one
          _ = 1 := by norm_num)]
      intro e
      apply hk
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans e
      rw [red_mul (hzn i) (hK.norm_dA_le i k)]
      rfl
    have hsplit := ld_norm_one_of_split (B := ∑ i, (q i - 1) / (q m - 1) * dA K i k)
      (by rw [norm_neg]; exact h7lam) hS hred
    have e : -(7 / (g7 * (q m - 1))) + ∑ i, (q i - 1) / (q m - 1) * dA K i k =
        (sumP H K q 0 k - sumP H K q 0 0) / (g7 * (q m - 1)) := by
      rw [hH.sumP_col_sub hK q hk0, add_div, neg_div, Finset.mul_sum, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_div_mul_left _ _ g7_ne_zero]
      ring
    rw [e, norm_div, norm_mul, div_eq_one_iff_eq (by positivity)] at hsplit
    rw [hsplit]
  have := h4 j k
  rw [norm_mul, show sumP H K q j 0 / sumP H K q 0 0 - 1 =
      (sumP H K q j 0 - sumP H K q 0 0) / sumP H K q 0 0 by field_simp,
    show sumP H K q 0 k / sumP H K q 0 0 - 1 =
      (sumP H K q 0 k - sumP H K q 0 0) / sumP H K q 0 0 by field_simp,
    norm_div, norm_div, hl, hr, hPeq] at this
  field_simp at this
  nlinarith

/-- **Step 5 (transitivity of deep edges, abstract form)**: the cross-ratios of `P` are entrywise
congruent to one modulo `g`. -/
theorem cross_deep (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7]) (hq00 : q 0 = 1)
    (hq0 : ∀ i, q i ≠ 0)
    (hprod : ∀ j k, sumP H K q j k * sumP K H (fun i => (q i)⁻¹) k j = 7) (j k : ZMod 7) :
    ‖sumP H K q j k * sumP H K q 0 0 / (sumP H K q j 0 * sumP H K q 0 k) - 1‖ ≤ ‖g7‖ := by
  obtain ⟨hPeq, hF1, -, h4, hE⟩ := hH.step4 hK q hq00 hq0 hprod
  have hg : 0 < ‖g7‖ := norm_pos_iff.mpr g7_ne_zero
  have hP0 : sumP H K q 0 0 ≠ 0 := by
    intro e; rw [e, norm_zero] at hPeq; linarith
  have hyn := ld_norm_eq_one (hF1 j 0)
  have hzn := ld_norm_eq_one (hF1 0 k)
  have hy0 := ld_ne_zero_of_norm_eq_one hyn
  have hz0 := ld_ne_zero_of_norm_eq_one hzn
  have hPj0 : sumP H K q j 0 ≠ 0 := fun e => hy0 (by rw [e, zero_div])
  have hP0k : sumP H K q 0 k ≠ 0 := fun e => hz0 (by rw [e, zero_div])
  have e : sumP H K q j k * sumP H K q 0 0 / (sumP H K q j 0 * sumP H K q 0 k) - 1 =
      ((sumP H K q j k / sumP H K q 0 0 - sumP H K q j 0 / sumP H K q 0 0 -
        sumP H K q 0 k / sumP H K q 0 0 + 1) -
        (sumP H K q j 0 / sumP H K q 0 0 - 1) * (sumP H K q 0 k / sumP H K q 0 0 - 1)) /
      (sumP H K q j 0 / sumP H K q 0 0 * (sumP H K q 0 k / sumP H K q 0 0)) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, hyn, hzn, mul_one, div_one]
  exact ld_norm_sub_le.trans (max_le (hE j k) (h4 j k).le)

end DeepMat

/-- With `ε² = 1`, twice the sum of three values `±1` is nonzero in characteristic seven. -/
theorem ld_three_signs {a b c : k7} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) :
    2 * (a + b + c) ≠ 0 := by
  have sq : ∀ x : k7, x ^ 2 = 1 → x = 1 ∨ x = -1 := by
    intro x hx
    have : (x - 1) * (x + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have c2 : (2 : k7) ≠ 0 := ld_two_ne_zero
  have c6 : (6 : k7) ≠ 0 := ld_six_ne_zero
  rcases sq a ha with rfl | rfl <;> rcases sq b hb with rfl | rfl <;> rcases sq c hc with rfl | rfl <;>
    norm_num <;> first | exact c2 | exact c6 | (intro h; apply c6; linear_combination -h) |
      (intro h; apply c2; linear_combination -h)

namespace DeepMat

variable {H1 H2 H3 : ZMod 7 → ZMod 7 → ℂ_[7]}

/-- **Step 5 (three outer rays, abstract form)**. -/
theorem three_false (h1 : DeepMat 0 H1) (h2 : DeepMat 0 H2) (h3 : DeepMat 0 H3)
    (r s t : ZMod 7 → ℂ_[7]) (hr0 : r 0 = 1) (hs0 : s 0 = 1) (ht0 : t 0 = 1)
    (hrn : ∀ i, r i ≠ 0) (hsn : ∀ i, s i ≠ 0) (htn : ∀ i, t i ≠ 0)
    (hrst : ∀ i, r i * s i * t i = 1)
    (pr : ∀ j k, sumP H1 H2 r j k * sumP H2 H1 (fun i => (r i)⁻¹) k j = 7)
    (ps : ∀ j k, sumP H2 H3 s j k * sumP H3 H2 (fun i => (s i)⁻¹) k j = 7)
    (pt : ∀ j k, sumP H3 H1 t j k * sumP H1 H3 (fun i => (t i)⁻¹) k j = 7) : False := by
  obtain ⟨-, -, ⟨a, ha, har, har'⟩, -, -⟩ := h1.step4 h2 r hr0 hrn pr
  obtain ⟨-, -, ⟨b, hb, hbs, hbs'⟩, -, -⟩ := h2.step4 h3 s hs0 hsn ps
  obtain ⟨-, -, ⟨c, hc, hct, hct'⟩, -, -⟩ := h3.step4 h1 t ht0 htn pt
  have cr := h1.q_close h2 r hr0 hrn pr
  have cs := h2.q_close h3 s hs0 hsn ps
  have ct := h3.q_close h1 t ht0 htn pt
  have hg : 0 < ‖g7‖ := norm_pos_iff.mpr g7_ne_zero
  have hg1 := norm_g7_lt_one
  -- each term `(r-1)(s-1)(t-1)/g` has positive valuation
  have hterm : ∀ i, ‖(r i - 1) * (s i - 1) * (t i - 1) / g7‖ < 1 := by
    intro i
    rw [norm_div, norm_mul, norm_mul, div_lt_one hg]
    have a1 := cr i; have a2 := cs i; have a3 := ct i
    have n1 := norm_nonneg (r i - 1); have n2 := norm_nonneg (s i - 1)
    have n3 := norm_nonneg (t i - 1)
    have hprod2 : (‖r i - 1‖ * ‖s i - 1‖ * ‖t i - 1‖) ^ 2 < ‖g7‖ ^ 2 := by
      calc (‖r i - 1‖ * ‖s i - 1‖ * ‖t i - 1‖) ^ 2 =
            ‖r i - 1‖ ^ 2 * ‖s i - 1‖ ^ 2 * ‖t i - 1‖ ^ 2 := by ring
        _ ≤ ‖g7‖ * ‖g7‖ * ‖t i - 1‖ ^ 2 := by gcongr
        _ < ‖g7‖ * ‖g7‖ * ‖g7‖ := by
            apply mul_lt_mul_of_pos_left a3; positivity
        _ ≤ ‖g7‖ * ‖g7‖ * 1 := by gcongr
        _ = ‖g7‖ ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 hg.le hprod2
  have hid : ∀ i, (r i - 1) * (s i - 1) * (t i - 1) =
      (r i - (r i)⁻¹) + (s i - (s i)⁻¹) + (t i - (t i)⁻¹) := by
    intro i
    have e1 : (r i)⁻¹ = s i * t i :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hrst i)
    have e2 : (s i)⁻¹ = t i * r i :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; linear_combination hrst i)
    have e3 : (t i)⁻¹ = r i * s i :=
      inv_eq_of_mul_eq_one_right (by linear_combination hrst i)
    rw [e1, e2, e3]
    linear_combination hrst i
  have e1 : ∑ i, (r i - 1) * (s i - 1) * (t i - 1) =
      (sumP H1 H2 r 0 0 - sumP H2 H1 (fun i => (r i)⁻¹) 0 0) +
      (sumP H2 H3 s 0 0 - sumP H3 H2 (fun i => (s i)⁻¹) 0 0) +
      (sumP H3 H1 t 0 0 - sumP H1 H3 (fun i => (t i)⁻¹) 0 0) := by
    rw [h1.sumP_00 h2, h2.sumP_00 h1, h2.sumP_00 h3, h3.sumP_00 h2, h3.sumP_00 h1,
      h1.sumP_00 h3, Finset.sum_congr rfl (fun i _ => hid i)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hL : red ((∑ i, (r i - 1) * (s i - 1) * (t i - 1)) / g7) = 0 := by
    rw [Finset.sum_div, red_sum _ _ (fun i _ => (hterm i).le)]
    exact Finset.sum_eq_zero (fun i _ => (red_eq_zero_iff (hterm i).le).mpr (hterm i))
  obtain ⟨Pr, Nr⟩ := h1.S00_small h2 r hr0 hrn pr
  obtain ⟨Ps, Ns⟩ := h2.S00_small h3 s hs0 hsn ps
  obtain ⟨Pt, Nt⟩ := h3.S00_small h1 t ht0 htn pt
  have nd : ∀ x : ℂ_[7], ‖x‖ ≤ ‖g7‖ → ‖x / g7‖ ≤ 1 := fun x hx => by
    rw [norm_div, div_le_one hg]; exact hx
  have e2 : (∑ i, (r i - 1) * (s i - 1) * (t i - 1)) / g7 =
      (sumP H1 H2 r 0 0 / g7 - sumP H2 H1 (fun i => (r i)⁻¹) 0 0 / g7) +
      (sumP H2 H3 s 0 0 / g7 - sumP H3 H2 (fun i => (s i)⁻¹) 0 0 / g7) +
      (sumP H3 H1 t 0 0 / g7 - sumP H1 H3 (fun i => (t i)⁻¹) 0 0 / g7) := by
    rw [e1]; ring
  have dr : ‖sumP H1 H2 r 0 0 / g7 - sumP H2 H1 (fun i => (r i)⁻¹) 0 0 / g7‖ ≤ 1 :=
    ld_norm_sub_le.trans (max_le (nd _ Pr) (nd _ Nr))
  have ds : ‖sumP H2 H3 s 0 0 / g7 - sumP H3 H2 (fun i => (s i)⁻¹) 0 0 / g7‖ ≤ 1 :=
    ld_norm_sub_le.trans (max_le (nd _ Ps) (nd _ Ns))
  have dt : ‖sumP H3 H1 t 0 0 / g7 - sumP H1 H3 (fun i => (t i)⁻¹) 0 0 / g7‖ ≤ 1 :=
    ld_norm_sub_le.trans (max_le (nd _ Pt) (nd _ Nt))
  have drs := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le dr ds)
  rw [e2, red_add drs dt, red_add dr ds, red_sub (nd _ Pr) (nd _ Nr), red_sub (nd _ Ps) (nd _ Ns),
    red_sub (nd _ Pt) (nd _ Nt), har, har', hbs, hbs', hct, hct'] at hL
  exact ld_three_signs ha hb hc (by linear_combination hL)

end DeepMat

namespace DeepMat

variable {H K : ZMod 7 → ZMod 7 → ℂ_[7]}

/-- All quotient sums have absolute value exactly `‖g‖`, and their reductions after division by
`g` are constant. -/
theorem S_all (hH : DeepMat 0 H) (hK : DeepMat 0 K) (q : ZMod 7 → ℂ_[7]) (hq00 : q 0 = 1)
    (hq0 : ∀ i, q i ≠ 0)
    (hprod : ∀ j k, sumP H K q j k * sumP K H (fun i => (q i)⁻¹) k j = 7) (j k : ZMod 7) :
    ‖sumP H K q j k‖ = ‖g7‖ ∧ ‖sumP K H (fun i => (q i)⁻¹) k j‖ = ‖g7‖ ∧
    red (sumP H K q j k / g7) = red (sumP H K q 0 0 / g7) ∧
    red (sumP K H (fun i => (q i)⁻¹) k j / g7) = red (sumP K H (fun i => (q i)⁻¹) 0 0 / g7) := by
  have hqn := hH.norm_q_one hK q hq00 hq0 hprod
  have hqi : ∀ i, ‖(q i)⁻¹‖ = 1 := fun i => by rw [norm_inv, hqn, inv_one]
  have hrq := hH.red_q_one hK q hq00 hq0 hprod
  have hrqi : ∀ i, red ((q i)⁻¹) = 1 := fun i => by rw [red_inv (hqn i), hrq, inv_one]
  obtain ⟨hPs, hNs⟩ := hH.S00_small hK q hq00 hq0 hprod
  have hg : 0 < ‖g7‖ := norm_pos_iff.mpr g7_ne_zero
  have hP : ‖sumP H K q j k‖ ≤ ‖g7‖ := by
    have := hH.norm_sumP_sub_le hK q (fun i => (hqn i).le) j k
    have e' : sumP H K q j k = (sumP H K q j k - sumP H K q 0 0) + sumP H K q 0 0 := by ring
    rw [e']; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this hPs)
  have hN : ‖sumP K H (fun i => (q i)⁻¹) k j‖ ≤ ‖g7‖ := by
    have := hK.norm_sumP_sub_le hH (fun i => (q i)⁻¹) (fun i => (hqi i).le) k j
    have e' : sumP K H (fun i => (q i)⁻¹) k j = (sumP K H (fun i => (q i)⁻¹) k j -
        sumP K H (fun i => (q i)⁻¹) 0 0) + sumP K H (fun i => (q i)⁻¹) 0 0 := by ring
    rw [e']; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this hNs)
  have hPN : ‖sumP H K q j k‖ * ‖sumP K H (fun i => (q i)⁻¹) k j‖ = ‖g7‖ ^ 2 := by
    rw [← norm_mul, hprod j k, seven_eq_neg_g7_sq, norm_neg, norm_pow]
  have hPeq : ‖sumP H K q j k‖ = ‖g7‖ := by
    by_contra hne
    have hlt : ‖sumP H K q j k‖ < ‖g7‖ := lt_of_le_of_ne hP hne
    have : ‖sumP H K q j k‖ * ‖sumP K H (fun i => (q i)⁻¹) k j‖ < ‖g7‖ ^ 2 :=
      calc ‖sumP H K q j k‖ * ‖sumP K H (fun i => (q i)⁻¹) k j‖
          ≤ ‖sumP H K q j k‖ * ‖g7‖ := mul_le_mul_of_nonneg_left hN (norm_nonneg _)
        _ < ‖g7‖ * ‖g7‖ := mul_lt_mul_of_pos_right hlt hg
        _ = ‖g7‖ ^ 2 := by ring
    linarith
  have hNeq : ‖sumP K H (fun i => (q i)⁻¹) k j‖ = ‖g7‖ := by
    rw [hPeq] at hPN
    exact mul_left_cancel₀ hg.ne' (by rw [hPN]; ring)
  refine ⟨hPeq, hNeq, ?_, ?_⟩
  · rw [hH.red_sumP_div_g hK q (fun i => (hqn i).le) hPs j k]
    simp [hrq, hH.sum_rA_col, hK.sum_rA_col, mul_sub, Finset.sum_sub_distrib]
  · rw [hK.red_sumP_div_g hH (fun i => (q i)⁻¹) (fun i => (hqi i).le) hNs k j]
    simp [hrqi, hH.sum_rA_col, hK.sum_rA_col, mul_sub, Finset.sum_sub_distrib]

end DeepMat

end MUB7
