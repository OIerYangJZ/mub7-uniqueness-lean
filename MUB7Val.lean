import MUB7Cp

/-!
# The additive valuation on ℂ₇

As in the main proof, normalized by `v(7) = 6`: `val x = -6 · log₇ ‖x‖`.
Used only for nonzero elements (`val 0 = 0` is a meaningless convention).
-/

open scoped NNReal

namespace MUB7

/-- The additive valuation, `val 7 = 6`. -/
noncomputable def val (x : ℂ_[7]) : ℝ := -6 * Real.logb 7 ‖x‖

theorem val_mul {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) : val (x * y) = val x + val y := by
  simp only [val, norm_mul]
  have hlog : Real.logb 7 (‖x‖ * ‖y‖) = Real.logb 7 ‖x‖ + Real.logb 7 ‖y‖ := by
    apply Real.logb_mul
    · exact norm_ne_zero_iff.mpr hx
    · exact norm_ne_zero_iff.mpr hy
  rw [hlog]
  ring

theorem val_inv (x : ℂ_[7]) : val x⁻¹ = -val x := by
  simp only [val, norm_inv, Real.logb_inv]
  ring

theorem val_div {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) : val (x / y) = val x - val y := by
  rw [div_eq_mul_inv, val_mul hx (inv_ne_zero hy), val_inv]
  ring

theorem val_one : val 1 = 0 := by
  simp [val, Real.logb]

theorem val_neg (x : ℂ_[7]) : val (-x) = val x := by
  simp only [val, norm_neg]

theorem val_pow {x : ℂ_[7]} (hx : x ≠ 0) (n : ℕ) : val (x ^ n) = n * val x := by
  induction n with
  | zero => simp [val_one]
  | succ n ih =>
    rw [pow_succ, val_mul (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem norm_seven : ‖(7 : ℂ_[7])‖ = (7 : ℝ)⁻¹ := by
  have hcoe : (((7 : ℕ) : ℚ_[7]) : ℂ_[7]) = (7 : ℂ_[7]) := by
    have h1 : (algebraMap ℚ_[7] (PadicAlgCl 7)) 7 = (7 : PadicAlgCl 7) :=
      map_ofNat (algebraMap ℚ_[7] (PadicAlgCl 7)) 7
    norm_cast
    rw [h1]
    change ((7 : PadicAlgCl 7) : UniformSpace.Completion (PadicAlgCl 7)) =
      (7 : UniformSpace.Completion (PadicAlgCl 7))
    have h7a : (7 : PadicAlgCl 7) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
    have h7b : (7 : UniformSpace.Completion (PadicAlgCl 7)) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
      norm_num
    rw [h7a, h7b]
    push_cast
    rfl
  calc ‖(7 : ℂ_[7])‖
      = ‖(((7 : ℕ) : ℚ_[7]) : ℂ_[7])‖ := by rw [hcoe]
    _ = ‖((7 : ℕ) : ℚ_[7])‖ := by apply PadicComplex.norm_extends'
    _ = (7 : ℝ)⁻¹ := by
      rw [Padic.norm_p]
      norm_num

theorem val_seven : val 7 = 6 := by
  have hlog7 : Real.logb 7 7 = 1 := by
    apply Real.logb_self_eq_one
    norm_num
  rw [val, norm_seven, Real.logb_inv, hlog7]
  ring

theorem val_natCast_seven : val ((7 : ℕ) : ℂ_[7]) = 6 := by
  rw [Nat.cast_ofNat]
  exact val_seven

private theorem logb_seven_lt_logb_seven_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logb 7 a < Real.logb 7 b ↔ a < b := by
  have hlog7 : 0 < Real.log 7 := by
    apply Real.log_pos
    norm_num
  have hinv : 0 < (Real.log 7)⁻¹ := inv_pos.mpr hlog7
  rw [Real.logb, Real.logb, div_eq_mul_inv, div_eq_mul_inv, ← Real.log_lt_log_iff ha hb]
  constructor <;> intro h <;> nlinarith

private theorem val_lt_val_iff {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) :
    val x < val y ↔ ‖y‖ < ‖x‖ := by
  simp only [val]
  rw [← logb_seven_lt_logb_seven_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]
  constructor <;> intro h <;> linarith

theorem val_eq_zero_iff {x : ℂ_[7]} (hx : x ≠ 0) : val x = 0 ↔ ‖x‖ = 1 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : val 1 < val x := (val_lt_val_iff one_ne_zero hx).mpr (by simpa using hlt)
      linarith [val_one]
    · have : val x < val 1 := (val_lt_val_iff hx one_ne_zero).mpr (by simpa using hgt)
      linarith [val_one]
  · intro h
    simp [val, h, Real.logb]

theorem val_pos_iff {x : ℂ_[7]} (hx : x ≠ 0) : 0 < val x ↔ ‖x‖ < 1 := by
  rw [← val_one, val_lt_val_iff one_ne_zero hx, norm_one]

theorem val_nonneg_iff {x : ℂ_[7]} (hx : x ≠ 0) : 0 ≤ val x ↔ ‖x‖ ≤ 1 := by
  rw [← not_lt, ← val_one, val_lt_val_iff hx one_ne_zero, norm_one, not_lt]

/-- `‖x‖` is determined by the valuation: `val x ≤ val y ↔ ‖y‖ ≤ ‖x‖` (both nonzero). -/
theorem val_le_val_iff {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) :
    val x ≤ val y ↔ ‖y‖ ≤ ‖x‖ := by
  rw [← not_lt, val_lt_val_iff hy hx, not_lt]

/-- The ultrametric inequality. -/
theorem min_le_val_add {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (val x) (val y) ≤ val (x + y) := by
  have h : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by apply IsUltrametricDist.norm_add_le_max
  rcases le_total ‖x‖ ‖y‖ with hle | hle
  · rw [max_eq_right hle] at h
    exact (min_le_right _ _).trans ((val_le_val_iff hy hxy).mpr h)
  · rw [max_eq_left hle] at h
    exact (min_le_left _ _).trans ((val_le_val_iff hx hxy).mpr h)

/-- Strict ultrametric inequality: the term of smaller valuation determines the valuation of the
sum. -/
theorem val_add_eq_left {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : val x < val y) :
    x + y ≠ 0 ∧ val (x + y) = val x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hx_eq : x = -y := by
      calc x = x + y - y := (add_sub_cancel_right x y).symm
        _ = 0 - y := by rw [h0]
        _ = -y := zero_sub y
    rw [hx_eq, val_neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · have hsum : x + y + -y = x := add_neg_cancel_right x y
    have h1 : min (val (x + y)) (val (-y)) ≤ val (x + y + -y) :=
      min_le_val_add hxy (neg_ne_zero.mpr hy) (by rw [hsum]; exact hx)
    rw [val_neg, hsum] at h1
    rcases le_total (val (x + y)) (val y) with hle | hle
    · rwa [min_eq_left hle] at h1
    · rw [min_eq_right hle] at h1
      linarith
  · have h2 := min_le_val_add hx hy hxy
    rwa [min_eq_left hlt.le] at h2

/-- The valuation of a finite sum is at least the minimum of the valuations of its nonzero
terms. -/
theorem le_val_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ_[7]) (c : ℝ)
    (hf : ∀ i ∈ s, f i ≠ 0 → c ≤ val (f i)) (hs : ∑ i ∈ s, f i ≠ 0) :
    c ≤ val (∑ i ∈ s, f i) := by
  classical
  revert hf hs
  refine Finset.induction_on s ?_ ?_
  · intro _ hs
    simp at hs
  · intro a t ha ih hf hs
    rw [Finset.sum_insert ha] at hs ⊢
    by_cases hfa : f a = 0
    · rw [hfa, zero_add] at hs ⊢
      exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hs
    · by_cases ht : ∑ i ∈ t, f i = 0
      · rw [ht, add_zero]
        exact hf a (Finset.mem_insert_self a t) hfa
      · have hc_a : c ≤ val (f a) := hf a (Finset.mem_insert_self a t) hfa
        have hc_t : c ≤ val (∑ i ∈ t, f i) :=
          ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) ht
        exact (le_min hc_a hc_t).trans (min_le_val_add hfa ht hs)

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
private theorem val_le_one_iff_norm_le_one (x : ℂ_[7]) :
    Valued.v x ≤ 1 ↔ Valued.v.norm x ≤ 1 := by
  first
  | simp
    done
  | simp [Valuation.norm]
    done
  | simp [Valuation.norm_def]
    done
  | rw [Valuation.norm_le_one_iff]
    done
  | rw [← Valuation.norm_le_one_iff]
    done
  | unfold Valuation.norm
    let hv : Valuation.RankOne (Valued.v : Valuation ℂ_[7] ℝ≥0) := inferInstance
    change Valued.v x ≤ 1 ↔ (hv.hom (Valued.v x) : ℝ) ≤ 1
    rw [← NNReal.coe_one, NNReal.coe_le_coe]
    have hmono : hv.hom (Valued.v x) ≤ hv.hom 1 ↔ Valued.v x ≤ 1 := hv.strictMono.le_iff_le
    rw [map_one] at hmono
    exact hmono.symm
  | let hv : Valuation.RankOne (Valued.v : Valuation ℂ_[7] ℝ≥0) := inferInstance
    change Valued.v x ≤ 1 ↔ (hv.hom (Valued.v x) : ℝ) ≤ 1
    rw [← NNReal.coe_one, NNReal.coe_le_coe]
    have hmono : hv.hom (Valued.v x) ≤ hv.hom 1 ↔ Valued.v x ≤ 1 := hv.strictMono.le_iff_le
    rw [map_one] at hmono
    exact hmono.symm
  | unfold Valuation.norm
    change Valued.v x ≤ 1 ↔
      (Valuation.RankOne.hom (Valued.v : Valuation ℂ_[7] ℝ≥0) (Valued.v x) : ℝ) ≤ 1
    rw [← NNReal.coe_one, NNReal.coe_le_coe]
    have hmono :
        Valuation.RankOne.hom (Valued.v : Valuation ℂ_[7] ℝ≥0) (Valued.v x) ≤
          Valuation.RankOne.hom (Valued.v : Valuation ℂ_[7] ℝ≥0) 1 ↔
        Valued.v x ≤ 1 :=
      (Valuation.RankOne.strictMono (Valued.v : Valuation ℂ_[7] ℝ≥0)).le_iff_le
    rw [map_one] at hmono
    exact hmono.symm
  | unfold Valuation.norm
    change Valued.v x ≤ 1 ↔
      (Valuation.RankOne.hom (v := (Valued.v : Valuation ℂ_[7] ℝ≥0)) (Valued.v x) : ℝ) ≤ 1
    rw [← NNReal.coe_one, NNReal.coe_le_coe]
    have hmono :
        Valuation.RankOne.hom (v := (Valued.v : Valuation ℂ_[7] ℝ≥0)) (Valued.v x) ≤
          Valuation.RankOne.hom (v := (Valued.v : Valuation ℂ_[7] ℝ≥0)) 1 ↔
        Valued.v x ≤ 1 :=
      (Valuation.RankOne.strictMono (v := (Valued.v : Valuation ℂ_[7] ℝ≥0))).le_iff_le
    rw [map_one] at hmono
    exact hmono.symm
  | unfold Valuation.norm
    let hv : Valuation.RankOne (Valued.v : Valuation ℂ_[7] ℝ≥0) := inferInstance
    change Valued.v x ≤ 1 ↔ hv.hom (Valued.v x) ≤ 1
    have hmono : hv.hom (Valued.v x) ≤ hv.hom 1 ↔ Valued.v x ≤ 1 := hv.strictMono.le_iff_le
    rw [map_one] at hmono
    exact hmono.symm

/-- The ring of integers `𝓞_ℂ_[7]` consists exactly of the elements of norm at most one. -/
theorem mem_integers_iff (x : ℂ_[7]) : x ∈ 𝓞_ℂ_[7] ↔ ‖x‖ ≤ 1 := by
  erw [Valuation.mem_valuationSubring_iff]
  rw [PadicComplex.norm_eq_norm 7]
  exact val_le_one_iff_norm_le_one x

/-- `ι` sends 7 to 7. -/
theorem ι_seven : ι 7 = 7 := by
  exact map_ofNat ι 7

end MUB7
