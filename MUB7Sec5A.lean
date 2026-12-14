import MUB7Label
import MUB7Deep
import MUB7TriBase
import MUB7Tri
import MUB7Petrescu
import MUB7Lift5
import MUB7LocData
import MUB7Unit43

/-!
# The first two items of §5.1 of the main proof: there are no `P,P,U` and `D,P,U` triangles

Corresponds to the first two items of §5.1 of `notes/main-proof.md`, together with
`notes/four-petrescu-reduction.md` §§1–2, `notes/petrescu-unit-rank.md` (`P,P,U`),
`notes/ppd-leading-terms.md` §§1–3, `notes/petrescu-deep-alignment.md` §§1–3 (`D,P,U`), and the
last section of `notes/depth-unit-anchor.md` (balance in the case of zero width).

The final theorems `MUB7.no_PPU'` and `MUB7.no_DPU'` have exactly the statements of `no_PPU` and
`no_DPU` in `MUB7Main.lean` (`no_DPU'` turns the `D` edge into a deep edge via
`MUB7Deep.D_isDeep`).

## Structure

* §0 General tools (valuation layers, leading-term vectors, the leading-layer lemma
  `sum_div_lowIdx`).
* §1 The projection bound for the outer unit edge; the only external input is
  `Unit43.four_rows_einv` (§6 of `notes/unit-pair.md`).
* §2 Petrescu row families `PetData`: valuation table, coefficient decomposition, finite checks of
  proportionality.
* §3 `P,P,U`: `PPUConfig`, the lowest layers of the triangle products in both directions
  (equations (3)–(5)), and the contradiction `14 ≤ 12`.
* §4 Coordinates at the two ends of a deep edge, `DeepPair`: equal widths and zero sums of leading
  terms (§1 of `notes/petrescu-deep-alignment.md`).
* §5 Classification of the column potentials of a single Petrescu table at the endpoint of a deep
  edge (§2, equation (1) of `notes/petrescu-deep-alignment.md`) and widths.
* §6 Assembly of `D,P,U`.

## Notation and conventions

* `val` is the valuation on `ℂ₇` (`v(7) = 6`), `g = ι(i√7)`, `val g = 3`.
* For a vector `x : ZMod 7 → ℂ₇` with nonzero entries: `vmin x`, `vmax x` are the minimal and
  maximal valuations, `lowSet x`, `highSet x` the sets of coordinates attaining them, and
  `width x = vmax x - vmin x` (the "width" or "range" of the notes).
* `lowVec x` is `x_-` of the notes: divide by a coordinate of minimal valuation and reduce; it is
  nonzero only on `lowSet x`. The notes take leading coefficients with respect to a fixed
  uniformizer; `ℂ₇` has no uniformizer, and the definition here differs from the notes by a
  nonzero constant, which does not affect any of the statements in which it is used (zero sums,
  proportionality, vanishing products, supports).
* `highVec x` is `x_+` of the notes: the low-end leading-term vector of the entrywise inverse,
  supported on `highSet x`.
* Petrescu matrices use the blocks `G = {0,1,2}`, `A = {3,4}`, `D = {5,6}` of
  `MUB7Petrescu.petrescuMat`. Note that `notes/petrescu-unit-rank.md` uses a different labelling
  by sixth roots and a cyclic core (`G = {0,2,5}` etc.); the two differ by permutations of rows
  and columns and unit scalings. The finite checks of this file (`petCoef_*`) use the labelling
  of `petrescuMat`.
-/

open Matrix

namespace MUB7

namespace Sec5A

open Classical

/-! ## 0. General tools: valuation layers and leading-term vectors -/

/-- An index maximizing `‖x k‖` (i.e. minimizing the valuation), used as the normalizing
coordinate of the low-end leading-term vector. -/
noncomputable def lowIdx (x : ZMod 7 → ℂ_[7]) : ZMod 7 :=
  Classical.choose (Finite.exists_max fun k => ‖x k‖)

/-- The low-end leading-term vector `x_-` (`h_{i,-}` of §1 of `notes/petrescu-unit-rank.md`,
`x_-` of §1 of `notes/petrescu-deep-alignment.md`): `k ↦ red (x k / x k₀)`, where `k₀` is a
coordinate of minimal valuation. It is nonzero only on the layer of minimal valuation. -/
noncomputable def lowVec (x : ZMod 7 → ℂ_[7]) : ZMod 7 → k7 :=
  fun k => red (x k / x (lowIdx x))

/-- The high-end leading-term vector `x_+`: the low-end leading-term vector of the entrywise
inverse (`h_{i,+}` of §1 of `notes/petrescu-unit-rank.md`). -/
noncomputable def highVec (x : ZMod 7 → ℂ_[7]) : ZMod 7 → k7 :=
  lowVec fun k => (x k)⁻¹

/-- The minimal valuation. -/
noncomputable def vmin (x : ZMod 7 → ℂ_[7]) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k => val (x k)

/-- The maximal valuation. -/
noncomputable def vmax (x : ZMod 7 → ℂ_[7]) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => val (x k)

/-- The width (range) `max v(x) - min v(x)` (§1 of `notes/petrescu-deep-alignment.md`). -/
noncomputable def width (x : ZMod 7 → ℂ_[7]) : ℝ := vmax x - vmin x

/-- The layer of minimal valuation. -/
noncomputable def lowSet (x : ZMod 7 → ℂ_[7]) : Finset (ZMod 7) :=
  Finset.univ.filter fun k => val (x k) = vmin x

/-- The layer of maximal valuation. -/
noncomputable def highSet (x : ZMod 7 → ℂ_[7]) : Finset (ZMod 7) :=
  Finset.univ.filter fun k => val (x k) = vmax x

/-- The support of a vector at the residue layer. -/
noncomputable def vsupp {K : Type*} [Zero K] (v : ZMod 7 → K) : Finset (ZMod 7) :=
  Finset.univ.filter fun k => v k ≠ 0

/-- Nonzero multiples do not change the support. -/
theorem vsupp_smul {K : Type*} [Field K] {v : ZMod 7 → K} {c : K} (hc : c ≠ 0) :
    vsupp (c • v) = vsupp v := by
  ext k
  simp [vsupp, hc]

/-- From `d • v = e • w` (`d ≠ 0`) we get `v = (e / d) • w`. -/
theorem eq_smul_of_smul_eq {K : Type*} [Field K] {v w : ZMod 7 → K} {d e : K} (hd : d ≠ 0)
    (h : d • v = e • w) : v = (e / d) • w := by
  calc v = (d⁻¹ * d) • v := by rw [inv_mul_cancel₀ hd, one_smul]
    _ = d⁻¹ • (d • v) := by rw [mul_smul]
    _ = d⁻¹ • (e • w) := by rw [h]
    _ = (e / d) • w := by rw [smul_smul, div_eq_inv_mul]

/-! ### Auxiliary: valuations and absolute values, characterization of the lowest layer -/

private theorem s5_val_eq_iff {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) :
    val x = val y ↔ ‖x‖ = ‖y‖ :=
  ⟨fun h => le_antisymm ((val_le_val_iff hy hx).mp h.ge) ((val_le_val_iff hx hy).mp h.le),
    fun h => le_antisymm ((val_le_val_iff hx hy).mpr h.ge) ((val_le_val_iff hy hx).mpr h.le)⟩

private theorem s5_lowIdx_spec (x : ZMod 7 → ℂ_[7]) (k : ZMod 7) : ‖x k‖ ≤ ‖x (lowIdx x)‖ :=
  Classical.choose_spec (Finite.exists_max fun k => ‖x k‖) k

private theorem s5_val_lowIdx_le {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) (k : ZMod 7) :
    val (x (lowIdx x)) ≤ val (x k) :=
  (val_le_val_iff (hx _) (hx k)).mpr (s5_lowIdx_spec x k)

private theorem s5_ratio_le {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) (k : ZMod 7) :
    ‖x k / x (lowIdx x)‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (hx _))]; exact s5_lowIdx_spec x k

private theorem s5_mem_lowSet {x : ZMod 7 → ℂ_[7]} {k : ZMod 7} :
    k ∈ lowSet x ↔ ∀ k', val (x k) ≤ val (x k') := by
  simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k'; rw [h]; exact Finset.inf'_le _ (Finset.mem_univ k')
  · intro h
    exact le_antisymm (Finset.le_inf' _ _ (fun k' _ => h k')) (Finset.inf'_le _ (Finset.mem_univ k))

private theorem s5_mem_highSet {x : ZMod 7 → ℂ_[7]} {k : ZMod 7} :
    k ∈ highSet x ↔ ∀ k', val (x k') ≤ val (x k) := by
  simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k'; rw [h]; exact Finset.le_sup' (fun k => val (x k)) (Finset.mem_univ k')
  · intro h
    exact le_antisymm (Finset.le_sup' (fun k => val (x k)) (Finset.mem_univ k))
      (Finset.sup'_le _ _ (fun k' _ => h k'))

private theorem s5_lowSet_inv (x : ZMod 7 → ℂ_[7]) :
    lowSet (fun k => (x k)⁻¹) = highSet x := by
  ext k
  rw [s5_mem_lowSet, s5_mem_highSet]
  simp only [val_inv, neg_le_neg_iff]

private theorem s5_inv_ne {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) : ∀ k, (x k)⁻¹ ≠ 0 :=
  fun k => inv_ne_zero (hx k)

private theorem s5_lowIdx_mem {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) : lowIdx x ∈ lowSet x :=
  s5_mem_lowSet.mpr (s5_val_lowIdx_le hx)

private theorem s5_inf'_add (f : ZMod 7 → ℝ) (c : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun k => c + f k) =
      c + Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  refine le_antisymm ?_ (Finset.le_inf' _ _ (fun k _ => by
    have := Finset.inf'_le f (Finset.mem_univ k); linarith))
  rw [hk₀]; exact Finset.inf'_le (fun k => c + f k) (Finset.mem_univ k₀)

private theorem s5_sup'_add (f : ZMod 7 → ℝ) (c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k => c + f k) =
      c + Finset.univ.sup' Finset.univ_nonempty f := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  refine le_antisymm (Finset.sup'_le _ _ (fun k _ => by
    have := Finset.le_sup' f (Finset.mem_univ k); linarith)) ?_
  rw [hk₀]; exact Finset.le_sup' (fun k => c + f k) (Finset.mem_univ k₀)

private theorem s5_inf'_neg (f : ZMod 7 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun k => -f k) =
      -Finset.univ.sup' Finset.univ_nonempty f := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  refine le_antisymm ?_ (Finset.le_inf' _ _ (fun k _ => by
    have := Finset.le_sup' f (Finset.mem_univ k); linarith))
  rw [hk₀]; exact Finset.inf'_le (fun k => -f k) (Finset.mem_univ k₀)

private theorem s5_sup'_neg (f : ZMod 7 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k => -f k) =
      -Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  refine le_antisymm (Finset.sup'_le _ _ (fun k _ => by
    have := Finset.inf'_le f (Finset.mem_univ k); linarith)) ?_
  rw [hk₀]; exact Finset.le_sup' (fun k => -f k) (Finset.mem_univ k₀)

/-- `val` takes the value `vmin` on the lowest layer. -/
theorem val_lowIdx {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) : val (x (lowIdx x)) = vmin x :=
  le_antisymm (Finset.le_inf' _ _ (fun k _ => s5_val_lowIdx_le hx k))
    (Finset.inf'_le _ (Finset.mem_univ _))

/-- The support of the low-end leading-term vector is exactly the layer of minimal valuation. -/
theorem vsupp_lowVec {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) : vsupp (lowVec x) = lowSet x := by
  ext k
  have h1 : k ∈ vsupp (lowVec x) ↔ lowVec x k ≠ 0 := by simp [vsupp]
  have h2 : k ∈ lowSet x ↔ val (x k) = vmin x := by simp [lowSet]
  rw [h1, h2]
  unfold lowVec
  rw [ld_red_ne_zero_iff (s5_ratio_le hx k), norm_div,
    div_eq_one_iff_eq (norm_pos_iff.mpr (hx _)).ne', ← val_lowIdx hx,
    s5_val_eq_iff (hx k) (hx _)]

/-- The support of the high-end leading-term vector is exactly the layer of maximal valuation. -/
theorem vsupp_highVec {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) :
    vsupp (highVec x) = highSet x := by
  unfold highVec
  rw [vsupp_lowVec (s5_inv_ne hx), s5_lowSet_inv]

theorem lowVec_ne_zero {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) : lowVec x ≠ 0 := by
  intro h
  have := congrFun h (lowIdx x)
  simp only [lowVec, div_self (hx _), red_one, Pi.zero_apply] at this
  exact one_ne_zero this

theorem highVec_ne_zero {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) : highVec x ≠ 0 :=
  lowVec_ne_zero (s5_inv_ne hx)

/-- Two vectors with the same valuations have the same lowest layer. -/
theorem lowSet_of_val_eq {x y : ZMod 7 → ℂ_[7]} (h : ∀ k, val (x k) = val (y k)) :
    lowSet x = lowSet y := by
  ext k; rw [s5_mem_lowSet, s5_mem_lowSet]; simp only [h]

/-- Two vectors with the same valuations have the same highest layer. -/
theorem highSet_of_val_eq {x y : ZMod 7 → ℂ_[7]} (h : ∀ k, val (x k) = val (y k)) :
    highSet x = highSet y := by
  ext k; rw [s5_mem_highSet, s5_mem_highSet]; simp only [h]

/-- Proportional low-end leading-term vectors have the same support, hence the same lowest
layer. -/
theorem lowSet_eq_of_lowVec_eq_smul {x y : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (hy : ∀ k, y k ≠ 0) {c : k7} (h : lowVec y = c • lowVec x) : lowSet y = lowSet x := by
  have hc : c ≠ 0 := by
    rintro rfl; rw [zero_smul] at h; exact lowVec_ne_zero hy h
  rw [← vsupp_lowVec hy, ← vsupp_lowVec hx, h, vsupp_smul hc]

theorem highSet_eq_of_highVec_eq_smul {x y : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (hy : ∀ k, y k ≠ 0) {c : k7} (h : highVec y = c • highVec x) : highSet y = highSet x := by
  rw [← s5_lowSet_inv, ← s5_lowSet_inv]
  exact lowSet_eq_of_lowVec_eq_smul (s5_inv_ne hx) (s5_inv_ne hy) h

/-- If the lowest and highest layers meet, the valuation is constant and both layers are
everything. -/
theorem lowSet_eq_univ_of_not_disjoint {x : ZMod 7 → ℂ_[7]}
    (h : ¬ Disjoint (lowSet x) (highSet x)) :
    lowSet x = Finset.univ ∧ highSet x = Finset.univ := by
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨k, hl, hh⟩ := h
  rw [s5_mem_lowSet] at hl
  rw [s5_mem_highSet] at hh
  constructor
  · ext k'; simp only [Finset.mem_univ, iff_true, s5_mem_lowSet]
    intro k''; exact (hh k').trans (hl k'')
  · ext k'; simp only [Finset.mem_univ, iff_true, s5_mem_highSet]
    intro k''; exact (hh k'').trans (hl k')

/-- If the valuation is not constant, the lowest and highest layers are disjoint. -/
theorem disjoint_lowSet_highSet {x : ZMod 7 → ℂ_[7]} (h : vmin x < vmax x) :
    Disjoint (lowSet x) (highSet x) := by
  rw [Finset.disjoint_left]
  intro k hl hh
  simp only [lowSet, highSet, Finset.mem_filter, Finset.mem_univ, true_and] at hl hh
  rw [← hl, ← hh] at h
  exact lt_irrefl _ h

/-- A leading-term vector with zero sum is supported on at least two points (a single term has
nonzero sum). -/
theorem two_le_card_lowSet {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (h : ∑ k, lowVec x k = 0) : 2 ≤ (lowSet x).card := by
  by_contra hc
  push Not at hc
  have hmem := s5_lowIdx_mem hx
  have hsum : ∑ k, lowVec x k = lowVec x (lowIdx x) := by
    rw [Finset.sum_eq_single (lowIdx x)]
    · intro b _ hb
      by_contra hne
      have hbm : b ∈ lowSet x := by
        rw [← vsupp_lowVec hx]; simp [vsupp, hne]
      have : 1 < (lowSet x).card := Finset.one_lt_card.mpr ⟨b, hbm, lowIdx x, hmem, hb⟩
      omega
    · simp
  rw [hsum] at h
  simp only [lowVec, div_self (hx _), red_one] at h
  exact one_ne_zero h

theorem two_le_card_highSet {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (h : ∑ k, highVec x k = 0) : 2 ≤ (highSet x).card := by
  rw [← s5_lowSet_inv]
  exact two_le_card_lowSet (s5_inv_ne hx) h

/-- **Leading-layer lemma** (the common form of "taking the lowest layer" in the notes):
`∑ a_k m_k` (`m_k` integral) divided by an `a_k₀` of minimal valuation is still integral, and
its reduction is `∑ (a_-)_k · red m_k`. -/
theorem sum_div_lowIdx (a m : ZMod 7 → ℂ_[7]) (ha : ∀ k, a k ≠ 0) (hm : ∀ k, ‖m k‖ ≤ 1) :
    ‖(∑ k, a k * m k) / a (lowIdx a)‖ ≤ 1 ∧
      red ((∑ k, a k * m k) / a (lowIdx a)) = ∑ k, lowVec a k * red (m k) := by
  have e : (∑ k, a k * m k) / a (lowIdx a) = ∑ k, a k / a (lowIdx a) * m k := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hn : ∀ k, ‖a k / a (lowIdx a) * m k‖ ≤ 1 := fun k => by
    rw [norm_mul]
    calc ‖a k / a (lowIdx a)‖ * ‖m k‖ ≤ 1 * 1 :=
          mul_le_mul (s5_ratio_le ha k) (hm k) (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  rw [e]
  refine ⟨ld_norm_sum_le_one _ _ (fun k _ => hn k), ?_⟩
  rw [red_sum _ _ (fun k _ => hn k)]
  exact Finset.sum_congr rfl (fun k _ => by rw [red_mul (s5_ratio_le ha k) (hm k)]; rfl)

/-- Multiplying by a nonzero constant multiplies the low-end leading-term vector by a nonzero
constant. -/
theorem lowVec_mul_left {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {c : ℂ_[7]} (hc : c ≠ 0) :
    ∃ e : k7, e ≠ 0 ∧ lowVec (fun k => c * x k) = e • lowVec x := by
  have h1 : ‖x (lowIdx fun k => c * x k)‖ = ‖x (lowIdx x)‖ := by
    refine le_antisymm (s5_lowIdx_spec x _) ?_
    have := s5_lowIdx_spec (fun k => c * x k) (lowIdx x)
    simp only [norm_mul] at this
    exact le_of_mul_le_mul_left this (norm_pos_iff.mpr hc)
  have hu : ‖x (lowIdx x) / x (lowIdx fun k => c * x k)‖ = 1 := by
    rw [norm_div, h1, div_self (norm_pos_iff.mpr (hx _)).ne']
  refine ⟨red (x (lowIdx x) / x (lowIdx fun k => c * x k)), red_ne_zero_of_norm_eq_one hu, ?_⟩
  funext k
  simp only [lowVec, Pi.smul_apply, smul_eq_mul]
  rw [← red_mul hu.le (s5_ratio_le hx k)]
  congr 1
  have a1 := hx (lowIdx x)
  have a2 := hx (lowIdx fun k => c * x k)
  have a3 := hx k
  field_simp

theorem highVec_mul_left {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {c : ℂ_[7]} (hc : c ≠ 0) :
    ∃ e : k7, e ≠ 0 ∧ highVec (fun k => c * x k) = e • highVec x := by
  unfold highVec
  have e : (fun k => (c * x k)⁻¹) = fun k => c⁻¹ * (x k)⁻¹ := by
    funext k; rw [mul_inv]
  rw [e]
  exact lowVec_mul_left (s5_inv_ne hx) (inv_ne_zero hc)

theorem highVec_inv (x : ZMod 7 → ℂ_[7]) : highVec (fun k => (x k)⁻¹) = lowVec x := by
  simp [highVec]

private theorem s5_vmin_mul {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {c : ℂ_[7]} (hc : c ≠ 0) :
    vmin (fun k => c * x k) = val c + vmin x := by
  unfold vmin
  simp only [val_mul hc (hx _)]
  exact s5_inf'_add (fun k => val (x k)) (val c)

private theorem s5_vmax_mul {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {c : ℂ_[7]} (hc : c ≠ 0) :
    vmax (fun k => c * x k) = val c + vmax x := by
  unfold vmax
  simp only [val_mul hc (hx _)]
  exact s5_sup'_add (fun k => val (x k)) (val c)

theorem width_mul_left {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {c : ℂ_[7]} (hc : c ≠ 0) :
    width (fun k => c * x k) = width x := by
  unfold width
  rw [s5_vmin_mul hx hc, s5_vmax_mul hx hc]; ring

theorem vmin_inv {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) :
    vmin (fun k => (x k)⁻¹) = -vmax x := by
  unfold vmin vmax
  simp only [val_inv]
  exact s5_inf'_neg (fun k => val (x k))

private theorem s5_vmax_inv (x : ZMod 7 → ℂ_[7]) :
    vmax (fun k => (x k)⁻¹) = -vmin x := by
  unfold vmin vmax
  simp only [val_inv]
  exact s5_sup'_neg (fun k => val (x k))

theorem width_inv {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) :
    width (fun k => (x k)⁻¹) = width x := by
  unfold width
  rw [vmin_inv hx, s5_vmax_inv]; ring

theorem vmin_le_vmax (x : ZMod 7 → ℂ_[7]) : vmin x ≤ vmax x :=
  (Finset.inf'_le _ (Finset.mem_univ 0)).trans
    (Finset.le_sup' (fun k => val (x k)) (Finset.mem_univ 0))

theorem vmin_le_val (x : ZMod 7 → ℂ_[7]) (k : ZMod 7) : vmin x ≤ val (x k) :=
  Finset.inf'_le _ (Finset.mem_univ k)

theorem val_le_vmax (x : ZMod 7 → ℂ_[7]) (k : ZMod 7) : val (x k) ≤ vmax x :=
  Finset.le_sup' (fun k => val (x k)) (Finset.mem_univ k)

/-- Characteristic seven: the sum of seven ones is zero. -/
theorem sum_one_k7 : ∑ _k : ZMod 7, (1 : k7) = 0 := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  exact (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl

/-- If the low-end leading-term vector is identically one, all coordinates have the same valuation
(width zero). -/
theorem vmax_eq_vmin_of_lowVec_eq_one {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (h : ∀ k, lowVec x k = 1) : vmax x = vmin x := by
  have hall : ∀ k, k ∈ lowSet x := fun k => by
    rw [← vsupp_lowVec hx]; simp [vsupp, h k]
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => val (x k))
  have := hall k₀
  simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
  unfold vmax; rw [hk₀, this]

/-- If the low-end leading-term vector is identically one, so is the high-end leading-term
vector. -/
theorem highVec_eq_one_of_lowVec_eq_one {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (h : ∀ k, lowVec x k = 1) : ∀ k, highVec x k = 1 := by
  have hn : ∀ k, ‖x k / x (lowIdx x)‖ = 1 := fun k =>
    ld_norm_eq_one_of_red_ne_zero (s5_ratio_le hx k) (by
      show lowVec x k ≠ 0; rw [h k]; exact one_ne_zero)
  intro k
  set k₁ := lowIdx (fun k => (x k)⁻¹)
  show red ((x k)⁻¹ / (x k₁)⁻¹) = 1
  have e : (x k)⁻¹ / (x k₁)⁻¹ = (x k₁ / x (lowIdx x)) * (x k / x (lowIdx x))⁻¹ := by
    field_simp [hx k, hx k₁, hx (lowIdx x)]
  rw [e, red_mul (hn k₁).le (by rw [norm_inv, hn k, inv_one]), red_inv (hn k)]
  show lowVec x k₁ * (lowVec x k)⁻¹ = 1
  rw [h, h, inv_one, mul_one]

theorem lowVec_eq_one_of_highVec_eq_one {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (h : ∀ k, highVec x k = 1) : ∀ k, lowVec x k = 1 := by
  have := highVec_eq_one_of_lowVec_eq_one (s5_inv_ne hx) h
  intro k
  have hk := this k
  rw [highVec_inv] at hk
  exact hk

/-- Within the lowest layer, the ratio of the leading terms of two coordinates is the reduction of
the ratio of the coordinates. -/
theorem lowVec_ratio {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {k k' : ZMod 7}
    (hk : k ∈ lowSet x) (hk' : k' ∈ lowSet x) :
    lowVec x k' = lowVec x k * red (x k' / x k) := by
  have hv : val (x k') = val (x k) := by
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    rw [hk, hk']
  have hn : ‖x k' / x k‖ = 1 := by
    rw [norm_div, (s5_val_eq_iff (hx k') (hx k)).mp hv, div_self (norm_pos_iff.mpr (hx k)).ne']
  unfold lowVec
  rw [← red_mul (s5_ratio_le hx k) hn.le]
  congr 1
  field_simp [hx k, hx (lowIdx x)]

/-- The valuation form of a zero sum. -/
theorem sum_lowVec_eq_zero_iff {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) :
    ∑ k, lowVec x k = 0 ↔
      (∑ k ∈ lowSet x, x k = 0 ∨ vmin x < val (∑ k ∈ lowSet x, x k)) := by
  have hsupp : ∀ k, k ∉ lowSet x → lowVec x k = 0 := fun k hk => by
    by_contra hne
    apply hk
    rw [← vsupp_lowVec hx]; simp [vsupp, hne]
  have hsum : ∑ k, lowVec x k = red ((∑ k ∈ lowSet x, x k) / x (lowIdx x)) := by
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hsupp k hk), Finset.sum_div,
      red_sum _ _ (fun k _ => s5_ratio_le hx k)]
    rfl
  have hle : ‖(∑ k ∈ lowSet x, x k) / x (lowIdx x)‖ ≤ 1 := by
    rw [Finset.sum_div]
    exact ld_norm_sum_le_one _ _ (fun k _ => s5_ratio_le hx k)
  rw [hsum, red_eq_zero_iff hle]
  have hpos := norm_pos_iff.mpr (hx (lowIdx x))
  by_cases h0 : ∑ k ∈ lowSet x, x k = 0
  · simp [h0]
  · simp only [h0, false_or]
    rw [norm_div, div_lt_one hpos, ← val_lowIdx hx]
    constructor
    · intro hlt
      exact lt_of_not_ge (fun hge => absurd ((val_le_val_iff h0 (hx _)).mp hge) (not_le.mpr hlt))
    · intro hlt
      exact lt_of_not_ge (fun hge => absurd ((val_le_val_iff h0 (hx _)).mpr hge) (not_le.mpr hlt))

/-- If the lowest layer of `y` is contained in that of `x`, and `y = c x` on this layer, then the
low-end leading terms of the two differ on this layer by a nonzero constant. -/
theorem lowVec_eq_smul_of_agree {x y : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (hy : ∀ k, y k ≠ 0) {c : ℂ_[7]} (hsub : lowSet y ⊆ lowSet x)
    (hagree : ∀ k ∈ lowSet y, y k = c * x k) :
    ∃ e : k7, e ≠ 0 ∧ ∀ k ∈ lowSet y, lowVec y k = e * lowVec x k := by
  set k₁ := lowIdx y
  have hk₁ : k₁ ∈ lowSet y := s5_lowIdx_mem hy
  have hk₁x : k₁ ∈ lowSet x := hsub hk₁
  have hc : c ≠ 0 := by
    intro h0; apply hy k₁; rw [hagree k₁ hk₁, h0, zero_mul]
  have hv : val (x k₁) = val (x (lowIdx x)) := by
    rw [val_lowIdx hx]
    simpa [lowSet] using hk₁x
  have hu : ‖x (lowIdx x) / x k₁‖ = 1 := by
    rw [norm_div, (s5_val_eq_iff (hx k₁) (hx _)).mp hv, div_self (norm_pos_iff.mpr (hx _)).ne']
  refine ⟨red (x (lowIdx x) / x k₁), red_ne_zero_of_norm_eq_one hu, fun k hk => ?_⟩
  unfold lowVec
  rw [hagree k hk, hagree k₁ hk₁, ← red_mul hu.le (s5_ratio_le hx k)]
  congr 1
  field_simp [hx k, hx k₁, hx (lowIdx x), hc]

/-- The high-end version. -/
theorem highVec_eq_smul_of_agree {x y : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (hy : ∀ k, y k ≠ 0) {c : ℂ_[7]} (hsub : highSet y ⊆ highSet x)
    (hagree : ∀ k ∈ highSet y, y k = c * x k) :
    ∃ e : k7, e ≠ 0 ∧ ∀ k ∈ highSet y, highVec y k = e * highVec x k := by
  rw [← s5_lowSet_inv, ← s5_lowSet_inv] at hsub
  rw [← s5_lowSet_inv]
  exact lowVec_eq_smul_of_agree (s5_inv_ne hx) (s5_inv_ne hy) hsub
    (fun k hk => by rw [hagree k (by rw [← s5_lowSet_inv]; exact hk), mul_inv])

/-! ## 1. The projection bound for the outer unit edge (§6 of `notes/unit-pair.md`)

`P,P,U` uses the support table for the reduction `R` of the outer unit edge (the first table of
§3 of `notes/petrescu-unit-rank.md`). Assume that `R` has rank four, `R⁻` has rank three, and the
seven rows and seven columns are pairwise distinct. -/

/-- The output of the unit-pair theorem (`MUB7Lift5.CHad.unit_pair'`) in the rank-four
direction. -/
structure Unit43 {K : Type*} [Field K] (M : Matrix (ZMod 7) (ZMod 7) K) : Prop where
  had : ResHad M
  rank4 : M.rank = 4
  rank3 : (einv M).rank = 3
  rows : numRows M = 7
  cols : numCols M = 7

theorem einv_transpose {K : Type*} [Field K] (M : Matrix (ZMod 7) (ZMod 7) K) :
    einv Mᵀ = (einv M)ᵀ := by
  ext i j
  rfl

section Unit43

variable {K : Type*} [Field K] [CharP K 7] [IsAlgClosed K] {M : Matrix (ZMod 7) (ZMod 7) K}

theorem Unit43.transpose (h : Unit43 M) : Unit43 Mᵀ := by
  refine ⟨h.had.transpose, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.rank_transpose]; exact h.rank4
  · rw [einv_transpose, Matrix.rank_transpose]; exact h.rank3
  · rw [numRows_transpose]; exact h.cols
  · have := numRows_transpose (M := Mᵀ)
    rw [Matrix.transpose_transpose] at this
    rw [← this]; exact h.rows

/-- Residual orthogonality: `M (M⁻)ᵀ = 0` (row orthogonality; in characteristic seven this
includes `i = i'`). -/
theorem ResHad.mul_einv_transpose (h : ResHad M) : M * (einv M)ᵀ = 0 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, einv, Matrix.of_apply, Matrix.zero_apply]
  exact h.row_orth i i'

/-- Residual orthogonality: `M⁻ Mᵀ = 0`. -/
theorem ResHad.einv_mul_transpose (h : ResHad M) : einv M * Mᵀ = 0 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, einv, Matrix.of_apply, Matrix.zero_apply]
  rw [← h.row_orth i' i]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- Residual orthogonality: `(M⁻)ᵀ M = 0` (column orthogonality). -/
theorem ResHad.transpose_einv_mul (h : ResHad M) : (einv M)ᵀ * M = 0 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, einv, Matrix.of_apply, Matrix.zero_apply]
  rw [← h.col_orth j' j]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private theorem s5_finrank_ker {m : Type*} [Fintype m] (A : Matrix m (ZMod 7) K) :
    Module.finrank K (LinearMap.ker A.mulVecLin) = 7 - A.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, ZMod.card] at h
  omega

/-- The left kernel equals the column space of `M⁻`: `vᵀ M = 0 ↔ v ∈` column space of `M⁻`
(`(M⁻)ᵀ M = 0` gives the inclusion, and the dimension `7 - 4 = 3` gives equality). -/
theorem Unit43.vecMul_eq_zero_iff (h : Unit43 M) (v : ZMod 7 → K) :
    Matrix.vecMul v M = 0 ↔ ∃ w, v = einv M *ᵥ w := by
  have hle : LinearMap.range (einv M).mulVecLin ≤ LinearMap.ker Mᵀ.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
      ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ResHad.transpose_einv_mul h.had, Matrix.vecMul_zero]
  have heq : LinearMap.range (einv M).mulVecLin = LinearMap.ker Mᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [Matrix.finrank_range_mulVecLin, s5_finrank_ker, Matrix.rank_transpose, h.rank4, h.rank3]
  constructor
  · intro hv
    have : v ∈ LinearMap.ker Mᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]; exact hv
    rw [← heq] at this
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw.symm⟩
  · rintro ⟨w, rfl⟩
    have := hle ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at this
    exact this

/-- Likewise: `vᵀ M⁻ = 0 ↔ v ∈` column space of `M` (dimension `7 - 3 = 4`). -/
theorem Unit43.vecMul_einv_eq_zero_iff (h : Unit43 M) (v : ZMod 7 → K) :
    Matrix.vecMul v (einv M) = 0 ↔ ∃ w, v = M *ᵥ w := by
  have h0 : Mᵀ * einv M = 0 := by
    rw [← Matrix.transpose_transpose (einv M), ← Matrix.transpose_mul,
      ResHad.transpose_einv_mul h.had, Matrix.transpose_zero]
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker (einv M)ᵀ.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
      ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, h0, Matrix.vecMul_zero]
  have heq : LinearMap.range M.mulVecLin = LinearMap.ker (einv M)ᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [Matrix.finrank_range_mulVecLin, s5_finrank_ker, Matrix.rank_transpose, h.rank4, h.rank3]
  constructor
  · intro hv
    have : v ∈ LinearMap.ker (einv M)ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]; exact hv
    rw [← heq] at this
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw.symm⟩
  · rintro ⟨w, rfl⟩
    have := hle ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at this
    exact this

/-- **Projection theorem (input)**, §6 of `notes/unit-pair.md`: on the rank-three side any four
rows span. (That section uses the polynomial obstruction of §2 to exclude four collinear
rows.) -/
theorem Unit43.four_rows_einv (h : Unit43 M) (I : Finset (ZMod 7)) (hI : I.card = 4) :
    ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).rank = 3 :=
  u43_four_rows_einv h.had h.rank4 h.rank3 h.rows h.cols I hI

/-- §6 of `notes/unit-pair.md`, "passing to orthogonal complements, any three rows on the
rank-four side are independent": if `v` is supported on at most three points and `vᵀ M = 0`,
then `v = 0`. Follows from `four_rows_einv` and `dim V|_I = |I| - 3 + dim U|_{I^c}`. -/
theorem Unit43.three_rows_indep (h : Unit43 M) (v : ZMod 7 → K) (hv : (vsupp v).card ≤ 3)
    (h0 : Matrix.vecMul v M = 0) : v = 0 := by
  classical
  obtain ⟨w, rfl⟩ := (h.vecMul_eq_zero_iff v).mp h0
  -- the complement of `vsupp` has at least four points; choose four of them, `J`
  have hc : 4 ≤ (Finset.univ \ vsupp (einv M *ᵥ w)).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (vsupp (einv M *ᵥ w)))
    rw [Finset.card_univ, ZMod.card] at this; omega
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hc
  have hJ := h.four_rows_einv J hJcard
  -- the two kernels have the same dimension
  have hle : LinearMap.ker (einv M).mulVecLin ≤
      LinearMap.ker ((einv M).submatrix (fun i : J => (i : ZMod 7)) id).mulVecLin := by
    intro p hp
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hp ⊢
    funext i
    have := congrFun hp (i : ZMod 7)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
  have heq : LinearMap.ker (einv M).mulVecLin =
      LinearMap.ker ((einv M).submatrix (fun i : J => (i : ZMod 7)) id).mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [s5_finrank_ker, s5_finrank_ker, hJ, h.rank3])
  have hwJ : w ∈ LinearMap.ker ((einv M).submatrix (fun i : J => (i : ZMod 7)) id).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    have hi := hJsub i.2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, vsupp, Finset.mem_filter,
      not_not] at hi
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hi
  rw [← heq, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hwJ
  exact hwJ

/-- Likewise, the column version (apply `three_rows_indep` to the transpose). -/
theorem Unit43.three_cols_indep (h : Unit43 M) (w : ZMod 7 → K) (hw : (vsupp w).card ≤ 3)
    (h0 : M *ᵥ w = 0) : w = 0 :=
  h.transpose.three_rows_indep w hw (by rw [Matrix.vecMul_transpose]; exact h0)

private theorem s5_rows_inj (h : Unit43 M) {i i' : ZMod 7}
    (e : (fun j => M i j) = (fun j => M i' j)) : i = i' := by
  classical
  have himg : (Finset.univ.image fun i : ZMod 7 => fun j : ZMod 7 => M i j).card = 7 := by
    have := h.rows
    unfold numRows at this
    convert this using 2
  have hinjOn := Finset.card_image_iff.mp (by rw [himg]; simp)
  exact hinjOn (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ i')) e

/-- On the rank-three side any two rows are independent: the seven rows of `M⁻` are pairwise
distinct with first column all ones, hence pairwise non-proportional. -/
theorem Unit43.two_rows_einv_indep (h : Unit43 M) (v : ZMod 7 → K) (hv : (vsupp v).card ≤ 2)
    (h0 : Matrix.vecMul v (einv M) = 0) : v = 0 := by
  classical
  -- choose `a ≠ b` with support contained in `{a, b}`
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_superset_card_eq (s := vsupp v) (n := 2) hv
    (by simp)
  obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.mp hTcard
  have hsub : vsupp v ⊆ {a, b} := hT ▸ hTsub
  have hzero : ∀ i, i ≠ a → i ≠ b → v i = 0 := by
    intro i ha hb
    by_contra hne
    have : i ∈ vsupp v := by simp [vsupp, hne]
    have := hsub this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  have hrel : v a • (fun j => (M a j)⁻¹) + v b • (fun j => (M b j)⁻¹) = 0 := by
    funext j
    have := congrFun h0 j
    simp only [Matrix.vecMul, dotProduct, einv, Matrix.of_apply, Pi.zero_apply] at this
    rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hzero i hi.1 hi.2, zero_mul]), Finset.sum_pair hab] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact this
  have hind := pair_indep_of_row0 (fun j => (M a j)⁻¹) (fun j => (M b j)⁻¹)
    (by simp [h.had.col0]) (by simp [h.had.col0])
    (fun e => hab (s5_rows_inj h (by
      funext j; have := congrFun e j; simpa using this)))
  rw [LinearIndependent.pair_iff] at hind
  obtain ⟨hva, hvb⟩ := hind (v a) (v b) hrel
  funext i
  by_cases hia : i = a
  · rw [hia, hva]; rfl
  by_cases hib : i = b
  · rw [hib, hvb]; rfl
  exact hzero i hia hib

theorem Unit43.two_cols_einv_indep (h : Unit43 M) (w : ZMod 7 → K) (hw : (vsupp w).card ≤ 2)
    (h0 : einv M *ᵥ w = 0) : w = 0 :=
  h.transpose.two_rows_einv_indep w hw (by
    rw [einv_transpose, Matrix.vecMul_transpose]; exact h0)

/-- First row of the table of §3 of `notes/petrescu-unit-rank.md`: a nonzero vector in
`V = (column space of R)^⊥` has support of size at least four. (`vᵀ R = 0` means `v ∈ V`.) -/
theorem Unit43.four_le_vsupp (h : Unit43 M) {v : ZMod 7 → K} (h0 : Matrix.vecMul v M = 0)
    (hv : v ≠ 0) : 4 ≤ (vsupp v).card := by
  by_contra hlt
  exact hv (h.three_rows_indep v (by omega) h0)

/-- Second row of the same table: a nonzero vector in `U = (column space of R⁻)^⊥` has support
of size at least three. -/
theorem Unit43.three_le_vsupp (h : Unit43 M) {v : ZMod 7 → K}
    (h0 : Matrix.vecMul v (einv M) = 0) (hv : v ≠ 0) : 3 ≤ (vsupp v).card := by
  by_contra hlt
  exact hv (h.two_rows_einv_indep v (by omega) h0)

/-- Last column of the first row of the same table: the vectors in `V` supported on at most five
points form a space of dimension at most one. -/
theorem Unit43.ker_line (h : Unit43 M) {v w : ZMod 7 → K} {T : Finset (ZMod 7)}
    (hT : T.card ≤ 5) (hv0 : Matrix.vecMul v M = 0) (hw0 : Matrix.vecMul w M = 0)
    (hvT : vsupp v ⊆ T) (hwT : vsupp w ⊆ T) (hv : v ≠ 0) : ∃ c : K, w = c • v :=
  u43_ker_line h.had h.rank4 h.rank3 h.rows h.cols hT hv0 hw0 hvT hwT hv

/-- Last column of the second row of the same table: the vectors in `U` supported on at most four
points form a space of dimension at most one. -/
theorem Unit43.einv_ker_line (h : Unit43 M) {v w : ZMod 7 → K} {T : Finset (ZMod 7)}
    (hT : T.card ≤ 4) (hv0 : Matrix.vecMul v (einv M) = 0)
    (hw0 : Matrix.vecMul w (einv M) = 0)
    (hvT : vsupp v ⊆ T) (hwT : vsupp w ⊆ T) (hv : v ≠ 0) : ∃ c : K, w = c • v :=
  u43_einv_ker_line h.had h.rank4 h.rank3 h.rows h.cols hT hv0 hw0 hvT hwT hv

/-- §3 of `notes/petrescu-unit-rank.md`: a nonzero output of (4) lies in the row space of `R`
and has support of size at least three. (From `M (M⁻)ᵀ = 0` and `two_cols_einv_indep`.) -/
theorem Unit43.three_le_vsupp_vecMul (h : Unit43 M) (v : ZMod 7 → K)
    (h0 : Matrix.vecMul v M ≠ 0) : 3 ≤ (vsupp (Matrix.vecMul v M)).card := by
  by_contra hlt
  apply h0
  refine h.two_cols_einv_indep _ (by omega) ?_
  rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ResHad.mul_einv_transpose h.had,
    Matrix.vecMul_zero]

/-- §3 of `notes/petrescu-unit-rank.md`: a nonzero output of (5) lies in the row space of `R⁻`
and has support of size at least four. (From `M⁻ Mᵀ = 0` and `three_cols_indep`.) -/
theorem Unit43.four_le_vsupp_vecMul_einv (h : Unit43 M) (v : ZMod 7 → K)
    (h0 : Matrix.vecMul v (einv M) ≠ 0) : 4 ≤ (vsupp (Matrix.vecMul v (einv M))).card := by
  by_contra hlt
  apply h0
  refine h.three_cols_indep _ (by omega) ?_
  rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ResHad.einv_mul_transpose h.had,
    Matrix.vecMul_zero]

end Unit43

/-! ## 2. Petrescu tables (in the labelling of `petrescuMat`)

`PetData` represents a "Petrescu row family" `x_i(k) = b_k · ι(H_r(u)(σ i, τ k))` with parameter
valuation `par = v(u) > 0` (Theorem P already provides a positive parameter depth). -/

/-- The Petrescu block `G`. -/
def petG : Finset (ZMod 7) := {0, 1, 2}
/-- The Petrescu block `A` (the pair carrying the parameters `±u`). -/
def petA : Finset (ZMod 7) := {3, 4}
/-- The Petrescu block `D` (the pair carrying the parameters `±u⁻¹`). -/
def petD : Finset (ZMod 7) := {5, 6}

/-- The three blocks cover `ZMod 7`. -/
theorem pet_groups (g : ZMod 7) : g ∈ petG ∨ g ∈ petA ∨ g ∈ petD := by
  revert g
  decide

theorem petA_disj_petD : Disjoint petA petD := by decide

/-- The three blocks are pairwise disjoint. -/
theorem pet_excl (g : ZMod 7) :
    ¬ (g ∈ petG ∧ g ∈ petA) ∧ ¬ (g ∈ petG ∧ g ∈ petD) ∧ ¬ (g ∈ petA ∧ g ∈ petD) := by
  revert g
  decide

/-- The exponent of the parameter power (integer version of `petrescuPattern`): one on `A × A`,
minus one on `D × D`. -/
def patZ (g k : ZMod 7) : ℤ :=
  if (g = 3 ∨ g = 4) ∧ (k = 3 ∨ k = 4) then 1
  else if (g = 5 ∨ g = 6) ∧ (k = 5 ∨ k = 6) then -1 else 0

theorem petrescuPattern_eq_patZ (g k : ZMod 7) : petrescuPattern g k = (patZ g k : ℝ) := by
  unfold petrescuPattern patZ
  split_ifs <;> simp

/-- The residual coefficients of `petrescuMat` after removing the parameter powers
(`ρ = red(ι r)`, `±u, ±u⁻¹ ↦ ±1`). -/
noncomputable def petCoef (ρ : k7) : Matrix (ZMod 7) (ZMod 7) k7 :=
  (!![-1, ρ, 1, ρ, ρ, 1, 1;
      ρ, -ρ, ρ ^ 2, ρ ^ 2, ρ ^ 2, 1, 1;
      1, ρ ^ 2, -ρ ^ 2, 1, 1, 1, 1;
      ρ, ρ ^ 2, 1, 1, -1, ρ ^ 2, ρ;
      ρ, ρ ^ 2, 1, -1, 1, ρ, ρ ^ 2;
      1, 1, 1, ρ ^ 2, ρ, 1, -1;
      1, 1, 1, ρ, ρ ^ 2, -1, 1] : Matrix (Fin 7) (Fin 7) k7)

/-- Rows `i, i'` of a matrix are proportional on the column set `T` (row `i'` is a multiple of
row `i`). -/
def RowsProp {K : Type*} [Mul K] (A : Matrix (ZMod 7) (ZMod 7) K) (i i' : ZMod 7)
    (T : Finset (ZMod 7)) : Prop :=
  ∃ c : K, ∀ k ∈ T, A i' k = c * A i k

/-- `petrescuMat` is a symmetric matrix (§1 of `notes/petrescu-unit-rank.md`). -/
theorem petrescuMat_symm (r u : ℂ) (i j : ZMod 7) :
    petrescuMat r u i j = petrescuMat r u j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- In the residue field the cube roots of unity are `2` and `4`:
`ρ² + ρ + 1 = (ρ - 2)(ρ - 4)` (characteristic seven). -/
theorem cube_root_red {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : red (ι r) = 2 ∨ red (ι r) = 4 := by
  have h3 : (ι r) ^ 3 = 1 := by
    rw [← map_pow, show r ^ 3 = 1 by linear_combination (r - 1) * hr, map_one]
  have hn : ‖ι r‖ = 1 := by
    have := congrArg norm h3
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hq : (ι r) ^ 2 + ι r + 1 = 0 := by
    rw [← map_pow, ← map_one ι, ← map_add, ← map_add, hr, map_zero]
  have hred : red (ι r) ^ 2 + red (ι r) + 1 = 0 := by
    have := congrArg red hq
    rw [red_zero, red_add (by
        have := IsUltrametricDist.norm_add_le_max ((ι r) ^ 2) (ι r)
        rw [norm_pow, hn] at this; simpa using this) (by simp),
      red_add (by rw [norm_pow, hn]; simp) hn.le, red_pow hn.le, red_one] at this
    exact this
  have h7 : (7 : k7) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
  have hf : (red (ι r) - 2) * (red (ι r) - 4) = 0 := by
    linear_combination hred + (1 - red (ι r)) * h7
  rcases mul_eq_zero.mp hf with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- The entrywise inverse is again a Petrescu matrix, and the parameter can be restored:
`H_r(u)⁻ = H_{r²}(u⁻¹)`, and `H_{r²}(u⁻¹)` becomes `H_{r²}(u)` after swapping `A, D` (and a
transposition within `G`) and multiplying by row and column factors that are cube roots of unity
(cf. §2 of `notes/ppd-leading-terms.md`, which obtains `Q_r(r/t)` for negative parameter
depth). -/
theorem petrescuMat_inv_perm {r u : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : u ≠ 0) :
    ∃ (π : Equiv.Perm (ZMod 7)) (s : ZMod 7 → ℂ), (∀ i, s i ^ 3 = 1) ∧
      ∀ i j, (petrescuMat r u i j)⁻¹ = s i * s j * petrescuMat (r ^ 2) u (π i) (π j) := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have hu' : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  set π : Equiv.Perm (ZMod 7) := Equiv.swap 0 1 * Equiv.swap 3 5 * Equiv.swap 4 6 with hπ
  set s : ZMod 7 → ℂ := fun i => if i = 0 then r ^ 2 else if i = 1 then r else 1 with hs
  refine ⟨π, s, fun i => ?_, fun i j => ?_⟩
  · simp only [hs]
    split_ifs
    · linear_combination (r ^ 3 + 1) * h3
    · exact h3
    · exact one_pow 3
  apply inv_eq_of_mul_eq_one_right
  have hg : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by revert i; decide
  have hk : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by revert j; decide
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show petrescuMat r u 0 0 = -1 from rfl, show s 0 = r ^ 2 from rfl,
      show π 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 1 1 = -((r ^ 2)) from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 0 1 = r from rfl, show s 0 = r ^ 2 from rfl,
      show s 1 = r from rfl, show π 0 = 1 from rfl, show π 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 1 0 = (r ^ 2) from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 0 2 = 1 from rfl, show s 0 = r ^ 2 from rfl,
      show s 2 = 1 from rfl, show π 0 = 1 from rfl, show π 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 1 2 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 0 3 = r from rfl, show s 0 = r ^ 2 from rfl,
      show s 3 = 1 from rfl, show π 0 = 1 from rfl, show π 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 1 5 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 0 4 = r from rfl, show s 0 = r ^ 2 from rfl,
      show s 4 = 1 from rfl, show π 0 = 1 from rfl, show π 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 1 6 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 0 5 = 1 from rfl, show s 0 = r ^ 2 from rfl,
      show s 5 = 1 from rfl, show π 0 = 1 from rfl, show π 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 1 3 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 0 6 = 1 from rfl, show s 0 = r ^ 2 from rfl,
      show s 6 = 1 from rfl, show π 0 = 1 from rfl, show π 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 1 4 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 1 0 = r from rfl, show s 1 = r from rfl,
      show s 0 = r ^ 2 from rfl, show π 1 = 0 from rfl, show π 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 0 1 = (r ^ 2) from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 1 1 = -(r) from rfl, show s 1 = r from rfl,
      show π 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 0 0 = -1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 2 = r ^ 2 from rfl, show s 1 = r from rfl,
      show s 2 = 1 from rfl, show π 1 = 0 from rfl, show π 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 0 2 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 3 = r ^ 2 from rfl, show s 1 = r from rfl,
      show s 3 = 1 from rfl, show π 1 = 0 from rfl, show π 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 0 5 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 4 = r ^ 2 from rfl, show s 1 = r from rfl,
      show s 4 = 1 from rfl, show π 1 = 0 from rfl, show π 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 0 6 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 5 = 1 from rfl, show s 1 = r from rfl,
      show s 5 = 1 from rfl, show π 1 = 0 from rfl, show π 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 0 3 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 6 = 1 from rfl, show s 1 = r from rfl,
      show s 6 = 1 from rfl, show π 1 = 0 from rfl, show π 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 0 4 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 2 0 = 1 from rfl, show s 2 = 1 from rfl,
      show s 0 = r ^ 2 from rfl, show π 2 = 2 from rfl, show π 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 2 1 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 2 1 = r ^ 2 from rfl, show s 2 = 1 from rfl,
      show s 1 = r from rfl, show π 2 = 2 from rfl, show π 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 2 0 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 2 2 = -(r ^ 2) from rfl, show s 2 = 1 from rfl,
      show π 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 2 2 = -((r ^ 2) ^ 2) from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 2 3 = 1 from rfl, show s 2 = 1 from rfl,
      show s 3 = 1 from rfl, show π 2 = 2 from rfl, show π 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 2 5 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 2 4 = 1 from rfl, show s 2 = 1 from rfl,
      show s 4 = 1 from rfl, show π 2 = 2 from rfl, show π 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 2 6 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 2 5 = 1 from rfl, show s 2 = 1 from rfl,
      show s 5 = 1 from rfl, show π 2 = 2 from rfl, show π 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 2 3 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 2 6 = 1 from rfl, show s 2 = 1 from rfl,
      show s 6 = 1 from rfl, show π 2 = 2 from rfl, show π 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 2 4 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 3 0 = r from rfl, show s 3 = 1 from rfl,
      show s 0 = r ^ 2 from rfl, show π 3 = 5 from rfl, show π 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 5 1 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 3 1 = r ^ 2 from rfl, show s 3 = 1 from rfl,
      show s 1 = r from rfl, show π 3 = 5 from rfl, show π 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 5 0 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 3 2 = 1 from rfl, show s 3 = 1 from rfl,
      show s 2 = 1 from rfl, show π 3 = 5 from rfl, show π 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 5 2 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 3 3 = u from rfl, show s 3 = 1 from rfl,
      show π 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 5 5 = u⁻¹ from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 3 4 = -(u) from rfl, show s 3 = 1 from rfl,
      show s 4 = 1 from rfl, show π 3 = 5 from rfl, show π 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 5 6 = -(u⁻¹) from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 3 5 = r ^ 2 from rfl, show s 3 = 1 from rfl,
      show s 5 = 1 from rfl, show π 3 = 5 from rfl, show π 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 5 3 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 3 6 = r from rfl, show s 3 = 1 from rfl,
      show s 6 = 1 from rfl, show π 3 = 5 from rfl, show π 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 5 4 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 4 0 = r from rfl, show s 4 = 1 from rfl,
      show s 0 = r ^ 2 from rfl, show π 4 = 6 from rfl, show π 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 6 1 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 4 1 = r ^ 2 from rfl, show s 4 = 1 from rfl,
      show s 1 = r from rfl, show π 4 = 6 from rfl, show π 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 6 0 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 4 2 = 1 from rfl, show s 4 = 1 from rfl,
      show s 2 = 1 from rfl, show π 4 = 6 from rfl, show π 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 6 2 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 4 3 = -(u) from rfl, show s 4 = 1 from rfl,
      show s 3 = 1 from rfl, show π 4 = 6 from rfl, show π 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 6 5 = -(u⁻¹) from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 4 4 = u from rfl, show s 4 = 1 from rfl,
      show π 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 6 6 = u⁻¹ from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 4 5 = r from rfl, show s 4 = 1 from rfl,
      show s 5 = 1 from rfl, show π 4 = 6 from rfl, show π 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 6 3 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 4 6 = r ^ 2 from rfl, show s 4 = 1 from rfl,
      show s 6 = 1 from rfl, show π 4 = 6 from rfl, show π 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 6 4 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 5 0 = 1 from rfl, show s 5 = 1 from rfl,
      show s 0 = r ^ 2 from rfl, show π 5 = 3 from rfl, show π 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 3 1 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 5 1 = 1 from rfl, show s 5 = 1 from rfl,
      show s 1 = r from rfl, show π 5 = 3 from rfl, show π 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 3 0 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 5 2 = 1 from rfl, show s 5 = 1 from rfl,
      show s 2 = 1 from rfl, show π 5 = 3 from rfl, show π 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 3 2 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 5 3 = r ^ 2 from rfl, show s 5 = 1 from rfl,
      show s 3 = 1 from rfl, show π 5 = 3 from rfl, show π 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 3 5 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 5 4 = r from rfl, show s 5 = 1 from rfl,
      show s 4 = 1 from rfl, show π 5 = 3 from rfl, show π 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 3 6 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 5 5 = u⁻¹ from rfl, show s 5 = 1 from rfl,
      show π 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 3 3 = u from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 5 6 = -(u⁻¹) from rfl, show s 5 = 1 from rfl,
      show s 6 = 1 from rfl, show π 5 = 3 from rfl, show π 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 3 4 = -(u) from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 6 0 = 1 from rfl, show s 6 = 1 from rfl,
      show s 0 = r ^ 2 from rfl, show π 6 = 4 from rfl, show π 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 4 1 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 6 1 = 1 from rfl, show s 6 = 1 from rfl,
      show s 1 = r from rfl, show π 6 = 4 from rfl, show π 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 4 0 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 6 2 = 1 from rfl, show s 6 = 1 from rfl,
      show s 2 = 1 from rfl, show π 6 = 4 from rfl, show π 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 4 2 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 6 3 = r from rfl, show s 6 = 1 from rfl,
      show s 3 = 1 from rfl, show π 6 = 4 from rfl, show π 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 4 5 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 6 4 = r ^ 2 from rfl, show s 6 = 1 from rfl,
      show s 4 = 1 from rfl, show π 6 = 4 from rfl, show π 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 4 6 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 6 5 = -(u⁻¹) from rfl, show s 6 = 1 from rfl,
      show s 5 = 1 from rfl, show π 6 = 4 from rfl, show π 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 4 3 = -(u) from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 6 6 = u⁻¹ from rfl, show s 6 = 1 from rfl,
      show π 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 4 4 = u from rfl]
    linear_combination hu'

/-- A copy of `petCoef` over `ZMod 7` (`ρ₀ ∈ {2, 4}`), used for finite checks. -/
def petCoefZ (ρ : ZMod 7) : Matrix (ZMod 7) (ZMod 7) (ZMod 7) :=
  (!![-1, ρ, 1, ρ, ρ, 1, 1;
      ρ, -ρ, ρ ^ 2, ρ ^ 2, ρ ^ 2, 1, 1;
      1, ρ ^ 2, -ρ ^ 2, 1, 1, 1, 1;
      ρ, ρ ^ 2, 1, 1, -1, ρ ^ 2, ρ;
      ρ, ρ ^ 2, 1, -1, 1, ρ, ρ ^ 2;
      1, 1, 1, ρ ^ 2, ρ, 1, -1;
      1, 1, 1, ρ, ρ ^ 2, -1, 1] : Matrix (Fin 7) (Fin 7) (ZMod 7))

/-- In a field of characteristic seven, `ρ² + ρ + 1 = 0` forces `ρ = 2` or `ρ = 4`. -/
theorem k7_cube_root {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) : ρ = 2 ∨ ρ = 4 := by
  have h7 : (7 : k7) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
  have : (ρ - 2) * (ρ - 4) = 0 := by linear_combination hρ + (1 - ρ) * h7
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- `petCoef` is the image of `petCoefZ` under `ZMod 7 → k7`. -/
theorem petCoef_cast (ρ₀ : ZMod 7) :
    petCoef (ZMod.castHom (dvd_refl 7) k7 ρ₀) =
      (petCoefZ ρ₀).map (ZMod.castHom (dvd_refl 7) k7) := by
  ext i j
  rw [Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simp [petCoef, petCoefZ, map_neg, map_pow]

private theorem s5_cast_inj : Function.Injective (ZMod.castHom (dvd_refl 7) k7) :=
  (ZMod.castHom (dvd_refl 7) k7).injective

/-- For nonzero entries, proportionality is preserved and reflected by the injection
`ZMod 7 → k7` (the proportionality constant must lie in the image). -/
theorem rowsProp_cast_iff (A : Matrix (ZMod 7) (ZMod 7) (ZMod 7)) (hA : ∀ i k, A i k ≠ 0)
    (i i' : ZMod 7) (T : Finset (ZMod 7)) :
    RowsProp (A.map (ZMod.castHom (dvd_refl 7) k7)) i i' T ↔ RowsProp A i i' T := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases hT : T = ∅
    · exact ⟨0, by simp [hT]⟩
    obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    refine ⟨A i' k₀ / A i k₀, fun k hk => ?_⟩
    apply s5_cast_inj
    have e0 := hc k₀ hk₀
    have e1 := hc k hk
    simp only [Matrix.map_apply] at e0 e1
    have hne : ZMod.castHom (dvd_refl 7) k7 (A i k₀) ≠ 0 := by
      rw [map_ne_zero]; exact hA i k₀
    rw [map_mul, map_div₀, e1, e0]
    field_simp
  · rintro ⟨c, hc⟩
    exact ⟨ZMod.castHom (dvd_refl 7) k7 c, fun k hk => by
      simp only [Matrix.map_apply]; rw [hc k hk, map_mul]⟩

private theorem s5_rowsProp_sub {A : Matrix (ZMod 7) (ZMod 7) (ZMod 7)} {i i' : ZMod 7}
    {T : Finset (ZMod 7)} (h : RowsProp A i i' T) :
    ∃ c, T ⊆ Finset.univ.filter fun k => A i' k = c * A i k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun k hk => by simp [hc k hk]⟩

private theorem s5_cnt3 : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i i' : ZMod 7, i ≠ i' →
    ∀ c : ZMod 7, (Finset.univ.filter fun k => petCoefZ ρ₀ i' k = c * petCoefZ ρ₀ i k).card ≤ 3 := by
  decide

private theorem s5_cntG : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i ∈ petG, ∀ i' ∈ petG, i ≠ i' →
    ∀ c : ZMod 7, (Finset.univ.filter fun k => petCoefZ ρ₀ i' k = c * petCoefZ ρ₀ i k).card ≤ 2 := by
  decide

private theorem s5_cnt_three : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i i' i'' : ZMod 7,
    i ≠ i' → i ≠ i'' → i' ≠ i'' → ∀ c c' : ZMod 7,
    (Finset.univ.filter fun k => petCoefZ ρ₀ i' k = c * petCoefZ ρ₀ i k ∧
      petCoefZ ρ₀ i'' k = c' * petCoefZ ρ₀ i k).card ≤ 2 := by
  decide

private theorem s5_cnt_pair : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i i' : ZMod 7,
    ((i ∈ petA ∧ i' ∈ petA) ∨ (i ∈ petD ∧ i' ∈ petD)) → i ≠ i' → ∀ c : ZMod 7,
    (Finset.univ.filter fun k => petCoefZ ρ₀ i' k = c * petCoefZ ρ₀ i k).card = 3 →
    (Finset.univ.filter fun k => petCoefZ ρ₀ i' k = c * petCoefZ ρ₀ i k) = petG := by
  decide

/-- Finite check (by `decide`): any two rows of `petCoefZ` are proportional on at most three
columns. -/
theorem petCoefZ_prop_card_le_three : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i i' : ZMod 7,
    i ≠ i' → ∀ T : Finset (ZMod 7), RowsProp (petCoefZ ρ₀) i i' T → T.card ≤ 3 := by
  intro ρ₀ hρ i i' hii T hT
  obtain ⟨c, hsub⟩ := s5_rowsProp_sub hT
  exact (Finset.card_le_card hsub).trans (s5_cnt3 ρ₀ hρ i i' hii c)

/-- Finite check: any two rows in `G` are proportional on at most two columns. -/
theorem petCoefZ_G_prop_card_le_two : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i ∈ petG,
    ∀ i' ∈ petG, i ≠ i' → ∀ T : Finset (ZMod 7), RowsProp (petCoefZ ρ₀) i i' T →
      T.card ≤ 2 := by
  intro ρ₀ hρ i hi i' hi' hii T hT
  obtain ⟨c, hsub⟩ := s5_rowsProp_sub hT
  exact (Finset.card_le_card hsub).trans (s5_cntG ρ₀ hρ i hi i' hi' hii c)

/-- Finite check: no three rows are proportional on the same three columns. -/
theorem petCoefZ_three_prop_card_le_two : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)),
    ∀ i i' i'' : ZMod 7, i ≠ i' → i ≠ i'' → i' ≠ i'' → ∀ T : Finset (ZMod 7),
      RowsProp (petCoefZ ρ₀) i i' T → RowsProp (petCoefZ ρ₀) i i'' T → T.card ≤ 2 := by
  intro ρ₀ hρ i i' i'' h1 h2 h3 T hT hT'
  obtain ⟨c, hc⟩ := hT
  obtain ⟨c', hc'⟩ := hT'
  have hsub : T ⊆ Finset.univ.filter fun k => petCoefZ ρ₀ i' k = c * petCoefZ ρ₀ i k ∧
      petCoefZ ρ₀ i'' k = c' * petCoefZ ρ₀ i k := fun k hk => by simp [hc k hk, hc' k hk]
  exact (Finset.card_le_card hsub).trans (s5_cnt_three ρ₀ hρ i i' i'' h1 h2 h3 c c')

/-- Finite check: if two rows of the same pair are proportional on three columns, these three
columns are exactly `G`. -/
theorem petCoefZ_pair_prop_eq_G : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i i' : ZMod 7,
    ((i ∈ petA ∧ i' ∈ petA) ∨ (i ∈ petD ∧ i' ∈ petD)) → i ≠ i' → ∀ T : Finset (ZMod 7),
      RowsProp (petCoefZ ρ₀) i i' T → T.card = 3 → T = petG := by
  intro ρ₀ hρ i i' hX hii T hT h3
  obtain ⟨c, hsub⟩ := s5_rowsProp_sub hT
  have hle := s5_cnt3 ρ₀ hρ i i' hii c
  have hge := Finset.card_le_card hsub
  have heq := s5_cnt_pair ρ₀ hρ i i' hX hii c (by omega)
  rw [← heq]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

private theorem s5_petCoefZ_ne : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i k : ZMod 7,
    petCoefZ ρ₀ i k ≠ 0 := by
  intro ρ₀ hρ i k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
  rcases hρ with rfl | rfl <;> fin_cases i <;> fin_cases k <;> decide

private theorem s5_rowsProp_mono {K : Type*} [Mul K] {A : Matrix (ZMod 7) (ZMod 7) K}
    {i i' : ZMod 7} {T T' : Finset (ZMod 7)} (hT : T ⊆ T') (h : RowsProp A i i' T') :
    RowsProp A i i' T := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun k hk => hc k (hT hk)⟩

private theorem s5_block_Z' : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i i' : ZMod 7,
    ((i ∈ petG ∧ i' ∈ petG) → (∃ c : ZMod 7, ∀ k ∈ petA, petCoefZ ρ₀ i' k = c * petCoefZ ρ₀ i k) ∧
      (∃ c : ZMod 7, ∀ k ∈ petD, petCoefZ ρ₀ i' k = c * petCoefZ ρ₀ i k)) ∧
    ((i ∈ petA ∧ i' ∈ petA) →
      ∃ c : ZMod 7, ∀ k ∈ petA, petCoefZ ρ₀ i' k = c * petCoefZ ρ₀ i k) := by
  decide

private theorem s5_block_Z : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i i' : ZMod 7,
    ((i ∈ petG ∧ i' ∈ petG) → RowsProp (petCoefZ ρ₀) i i' petA ∧
      RowsProp (petCoefZ ρ₀) i i' petD) ∧
    ((i ∈ petA ∧ i' ∈ petA) → RowsProp (petCoefZ ρ₀) i i' petA) :=
  s5_block_Z'

private theorem s5_rho_cast {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) :
    ∃ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ZMod.castHom (dvd_refl 7) k7 ρ₀ = ρ := by
  rcases k7_cube_root hρ with h | h
  · exact ⟨2, by decide, by rw [h]; exact map_ofNat _ 2⟩
  · exact ⟨4, by decide, by rw [h]; exact map_ofNat _ 4⟩

section PetCoef

variable {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0)
include hρ

/-- The second table of §3 of `notes/petrescu-unit-rank.md` (in the labelling of `petrescuMat`):
any two rows are proportional on at most three columns. Proof: `k7_cube_root`, `petCoef_cast` and
`rowsProp_cast_iff` reduce it to `petCoefZ_prop_card_le_three`; the next three lemmas are
analogous. -/
theorem petCoef_prop_card_le_three {i i' : ZMod 7} (hii' : i ≠ i') {T : Finset (ZMod 7)}
    (h : RowsProp (petCoef ρ) i i' T) : T.card ≤ 3 := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5_rho_cast hρ
  rw [petCoef_cast, rowsProp_cast_iff _ (s5_petCoefZ_ne ρ₀ hρ₀)] at h
  exact petCoefZ_prop_card_le_three ρ₀ hρ₀ i i' hii' T h

/-- Likewise: any two rows in `G` are proportional on at most two columns. -/
theorem petCoef_G_prop_card_le_two {i i' : ZMod 7} (hi : i ∈ petG) (hi' : i' ∈ petG)
    (hii' : i ≠ i') {T : Finset (ZMod 7)} (h : RowsProp (petCoef ρ) i i' T) : T.card ≤ 2 := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5_rho_cast hρ
  rw [petCoef_cast, rowsProp_cast_iff _ (s5_petCoefZ_ne ρ₀ hρ₀)] at h
  exact petCoefZ_G_prop_card_le_two ρ₀ hρ₀ i hi i' hi' hii' T h

/-- Likewise: there are no three rows proportional on the same three columns (each set of three
columns corresponds to only two disjoint pairs of rows). -/
theorem petCoef_three_prop_card_le_two {i i' i'' : ZMod 7} (h1 : i ≠ i') (h2 : i ≠ i'')
    (h3 : i' ≠ i'') {T : Finset (ZMod 7)} (hp : RowsProp (petCoef ρ) i i' T)
    (hp' : RowsProp (petCoef ρ) i i'' T) : T.card ≤ 2 := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5_rho_cast hρ
  rw [petCoef_cast, rowsProp_cast_iff _ (s5_petCoefZ_ne ρ₀ hρ₀)] at hp hp'
  exact petCoefZ_three_prop_card_le_two ρ₀ hρ₀ i i' i'' h1 h2 h3 T hp hp'

/-- Likewise: if two rows in `A` or two rows in `D` are proportional on three columns, these three
columns are exactly `G`. -/
theorem petCoef_pair_prop_eq_G {i i' : ZMod 7}
    (hX : (i ∈ petA ∧ i' ∈ petA) ∨ (i ∈ petD ∧ i' ∈ petD)) (hii' : i ≠ i')
    {T : Finset (ZMod 7)} (hp : RowsProp (petCoef ρ) i i' T) (h3 : T.card = 3) :
    T = petG := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5_rho_cast hρ
  rw [petCoef_cast, rowsProp_cast_iff _ (s5_petCoefZ_ne ρ₀ hρ₀)] at hp
  exact petCoefZ_pair_prop_eq_G ρ₀ hρ₀ i i' hX hii' T hp h3

/-- Rank-one blocks (§4 of `notes/petrescu-unit-rank.md`): the blocks `G × A`, `G × D`, `A × A`
have rank one; on a single column any two rows are trivially proportional. -/
theorem petCoef_block_prop {i i' : ZMod 7} {T : Finset (ZMod 7)}
    (h : (i ∈ petG ∧ i' ∈ petG ∧ (T ⊆ petA ∨ T ⊆ petD)) ∨
      (i ∈ petA ∧ i' ∈ petA ∧ T ⊆ petA) ∨ T.card ≤ 1) :
    RowsProp (petCoef ρ) i i' T := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5_rho_cast hρ
  rw [petCoef_cast, rowsProp_cast_iff _ (s5_petCoefZ_ne ρ₀ hρ₀)]
  rcases h with ⟨hi, hi', hT | hT⟩ | ⟨hi, hi', hT⟩ | hT
  · exact s5_rowsProp_mono hT ((s5_block_Z ρ₀ hρ₀ i i').1 ⟨hi, hi'⟩).1
  · exact s5_rowsProp_mono hT ((s5_block_Z ρ₀ hρ₀ i i').1 ⟨hi, hi'⟩).2
  · exact s5_rowsProp_mono hT ((s5_block_Z ρ₀ hρ₀ i i').2 ⟨hi, hi'⟩)
  · rcases Finset.card_le_one_iff_subset_singleton.mp hT with ⟨k, hk⟩
    refine s5_rowsProp_mono hk ⟨petCoefZ ρ₀ i' k / petCoefZ ρ₀ i k, fun k' hk' => ?_⟩
    rw [Finset.mem_singleton] at hk'
    subst hk'
    rw [div_mul_cancel₀ _ (s5_petCoefZ_ne ρ₀ hρ₀ i k')]

end PetCoef

private theorem s5_r_ne {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : r ≠ 0 := by
  rintro rfl; norm_num at hr

private theorem s5_norm_ι_r {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : ‖ι r‖ = 1 := by
  have h3 : (ι r) ^ 3 = 1 := by
    rw [← map_pow, show r ^ 3 = 1 by linear_combination (r - 1) * hr, map_one]
  have := congrArg norm h3
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this

private theorem s5_pet_ne {r u : ℂ} (hr0 : r ≠ 0) (hu0 : u ≠ 0) (g k : ZMod 7) :
    petrescuMat r u g k ≠ 0 := by
  fin_cases g <;> fin_cases k <;> simp [petrescuMat, hr0, hu0]

private theorem s5_val_pet {r u : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu0 : u ≠ 0) (g k : ZMod 7) :
    val (ι (petrescuMat r u g k)) = val (ι u) * petrescuPattern g k := by
  have hr0 := s5_r_ne hr
  have hn := s5_norm_ι_r hr
  have hr' : ι r ≠ 0 := (map_ne_zero ι).mpr hr0
  have hu' : ι u ≠ 0 := (map_ne_zero ι).mpr hu0
  have hv : val (ι r) = 0 := (val_eq_zero_iff hr').mpr hn
  have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by revert g; decide
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by revert k; decide
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show petrescuMat r u 0 0 = -1 from rfl, show petrescuPattern 0 0 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 0 1 = r from rfl, show petrescuPattern 0 1 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 0 2 = 1 from rfl, show petrescuPattern 0 2 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 0 3 = r from rfl, show petrescuPattern 0 3 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 0 4 = r from rfl, show petrescuPattern 0 4 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 0 5 = 1 from rfl, show petrescuPattern 0 5 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 0 6 = 1 from rfl, show petrescuPattern 0 6 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 1 0 = r from rfl, show petrescuPattern 1 0 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 1 1 = -r from rfl, show petrescuPattern 1 1 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 1 2 = r ^ 2 from rfl, show petrescuPattern 1 2 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 1 3 = r ^ 2 from rfl, show petrescuPattern 1 3 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 1 4 = r ^ 2 from rfl, show petrescuPattern 1 4 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 1 5 = 1 from rfl, show petrescuPattern 1 5 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 1 6 = 1 from rfl, show petrescuPattern 1 6 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 2 0 = 1 from rfl, show petrescuPattern 2 0 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 2 1 = r ^ 2 from rfl, show petrescuPattern 2 1 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 2 2 = -r ^ 2 from rfl, show petrescuPattern 2 2 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 2 3 = 1 from rfl, show petrescuPattern 2 3 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 2 4 = 1 from rfl, show petrescuPattern 2 4 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 2 5 = 1 from rfl, show petrescuPattern 2 5 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 2 6 = 1 from rfl, show petrescuPattern 2 6 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 3 0 = r from rfl, show petrescuPattern 3 0 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 3 1 = r ^ 2 from rfl, show petrescuPattern 3 1 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 3 2 = 1 from rfl, show petrescuPattern 3 2 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 3 3 = u from rfl, show petrescuPattern 3 3 = 1 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 3 4 = -u from rfl, show petrescuPattern 3 4 = 1 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 3 5 = r ^ 2 from rfl, show petrescuPattern 3 5 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 3 6 = r from rfl, show petrescuPattern 3 6 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 4 0 = r from rfl, show petrescuPattern 4 0 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 4 1 = r ^ 2 from rfl, show petrescuPattern 4 1 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 4 2 = 1 from rfl, show petrescuPattern 4 2 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 4 3 = -u from rfl, show petrescuPattern 4 3 = 1 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 4 4 = u from rfl, show petrescuPattern 4 4 = 1 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 4 5 = r from rfl, show petrescuPattern 4 5 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 4 6 = r ^ 2 from rfl, show petrescuPattern 4 6 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 5 0 = 1 from rfl, show petrescuPattern 5 0 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 5 1 = 1 from rfl, show petrescuPattern 5 1 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 5 2 = 1 from rfl, show petrescuPattern 5 2 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 5 3 = r ^ 2 from rfl, show petrescuPattern 5 3 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 5 4 = r from rfl, show petrescuPattern 5 4 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 5 5 = u⁻¹ from rfl, show petrescuPattern 5 5 = -1 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 5 6 = -u⁻¹ from rfl, show petrescuPattern 5 6 = -1 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 6 0 = 1 from rfl, show petrescuPattern 6 0 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 6 1 = 1 from rfl, show petrescuPattern 6 1 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 6 2 = 1 from rfl, show petrescuPattern 6 2 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 6 3 = r from rfl, show petrescuPattern 6 3 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 6 4 = r ^ 2 from rfl, show petrescuPattern 6 4 = 0 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 6 5 = -u⁻¹ from rfl, show petrescuPattern 6 5 = -1 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]
  · rw [show petrescuMat r u 6 6 = u⁻¹ from rfl, show petrescuPattern 6 6 = -1 from rfl]
    simp [map_neg, map_pow, map_inv₀, val_neg, val_inv, val_pow hr', hv, val_one]

/-- A Petrescu row family: `row i k = b_k · ι(H_r(u)(σ i, τ k))` with `v(u) > 0`.
The block of a row index `i` is determined by `σ i`, and that of a column index `k` by `τ k`. -/
structure PetData where
  r : ℂ
  u : ℂ
  σ : Equiv.Perm (ZMod 7)
  τ : Equiv.Perm (ZMod 7)
  b : ZMod 7 → ℂ_[7]
  hr : r ^ 2 + r + 1 = 0
  hu : ‖u‖ = 1
  hval : 0 < val (ι u)
  hb : ∀ k, b k ≠ 0

/-- Multiplying by an entrywise unit multiplies the low-end leading term by the reduction of that
unit (up to a nonzero constant). -/
private theorem s5_lowVec_mul_unit (x q : ZMod 7 → ℂ_[7]) (hx : ∀ k, x k ≠ 0)
    (hq : ∀ k, ‖q k‖ = 1) : ∃ e : k7, e ≠ 0 ∧
      ∀ k, lowVec (fun k => x k * q k) k = e * lowVec x k * red (q k) := by
  have hq0 : ∀ k, q k ≠ 0 := fun k h => by
    have := hq k; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = lowIdx (fun k => x k * q k) := ⟨_, rfl⟩
  have h1 : ‖x k₁‖ = ‖x (lowIdx x)‖ := by
    refine le_antisymm (s5_lowIdx_spec x _) ?_
    have := s5_lowIdx_spec (fun k => x k * q k) (lowIdx x)
    simp only [norm_mul, hq, mul_one] at this
    rw [hk₁]; exact this
  have hu : ‖x (lowIdx x) / x k₁‖ = 1 := by
    rw [norm_div, h1, div_self (norm_pos_iff.mpr (hx _)).ne']
  refine ⟨red (x (lowIdx x) / x k₁) * (red (q k₁))⁻¹,
    mul_ne_zero (red_ne_zero_of_norm_eq_one hu) (inv_ne_zero (red_ne_zero_of_norm_eq_one (hq k₁))),
    fun k => ?_⟩
  have e : x k * q k / (x k₁ * q k₁) =
      x (lowIdx x) / x k₁ * (q k₁)⁻¹ * (x k / x (lowIdx x)) * q k := by
    field_simp [hx k, hx k₁, hx (lowIdx x), hq0 k, hq0 k₁]
  show red ((fun k => x k * q k) k / (fun k => x k * q k) (lowIdx fun k => x k * q k)) = _
  rw [← hk₁]
  simp only
  rw [e]
  have n1 : ‖x (lowIdx x) / x k₁ * (q k₁)⁻¹‖ ≤ 1 := by
    rw [norm_mul, hu, norm_inv, hq, inv_one, one_mul]
  have n2 : ‖x (lowIdx x) / x k₁ * (q k₁)⁻¹ * (x k / x (lowIdx x))‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖x (lowIdx x) / x k₁ * (q k₁)⁻¹‖ * ‖x k / x (lowIdx x)‖ ≤ 1 * 1 :=
          mul_le_mul n1 (s5_ratio_le hx k) (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  rw [red_mul n2 (hq k).le, red_mul n1 (s5_ratio_le hx k),
    red_mul hu.le (by rw [norm_inv, hq, inv_one]), red_inv (hq k₁)]
  rfl

private theorem s5_patZ_vals : ∀ g k : ZMod 7, patZ g k = 0 ∨ patZ g k = 1 ∨ patZ g k = -1 := by
  decide

private theorem s5_prop_iff_of_factor {L : Finset (ZMod 7)} {v v' w C C' : ZMod 7 → k7}
    {e e' : k7} (he : e ≠ 0) (he' : e' ≠ 0) (hw : ∀ k ∈ L, w k ≠ 0) (hC : ∀ k ∈ L, C k ≠ 0)
    (hv : ∀ k ∈ L, v k = e * w k * C k) (hv' : ∀ k ∈ L, v' k = e' * w k * C' k)
    (hvo : ∀ k, k ∉ L → v k = 0) (hvo' : ∀ k, k ∉ L → v' k = 0) :
    (∃ c : k7, v' = c • v) ↔ ∃ c : k7, ∀ k ∈ L, C' k = c * C k := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c * e / e', fun k hk => ?_⟩
    have := congrFun hc k
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [hv' k hk, hv k hk] at this
    have hwk := hw k hk
    have h2 : (C' k * e' - c * e * C k) * w k = 0 := by linear_combination this
    have h3 := (mul_eq_zero.mp h2).resolve_right hwk
    field_simp
    linear_combination h3
  · rintro ⟨c, hc⟩
    refine ⟨e' * c / e, funext fun k => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hk : k ∈ L
    · rw [hv' k hk, hv k hk, hc k hk]
      field_simp
    · rw [hvo k hk, hvo' k hk, mul_zero]

private theorem s5_petCoef_ne {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) (i k : ZMod 7) :
    petCoef ρ i k ≠ 0 := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5_rho_cast hρ
  rw [petCoef_cast, Matrix.map_apply, map_ne_zero]
  exact s5_petCoefZ_ne ρ₀ hρ₀ i k

private theorem s5_rowsProp_map_iff (A : Matrix (ZMod 7) (ZMod 7) k7) (τ : Equiv.Perm (ZMod 7))
    (g g' : ZMod 7) (L : Finset (ZMod 7)) :
    RowsProp A g g' (L.map τ.toEmbedding) ↔ ∃ c : k7, ∀ k ∈ L, A g' (τ k) = c * A g (τ k) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun k hk => hc (τ k) (Finset.mem_map_of_mem _ hk)⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, fun t ht => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ht
    exact hc k hk

namespace PetData

variable (P : PetData)

/-- The entries of the row family. -/
noncomputable def row (i k : ZMod 7) : ℂ_[7] := P.b k * ι (petrescuMat P.r P.u (P.σ i) (P.τ k))

/-- The parameter depth `a = v(u) > 0`. -/
noncomputable def par : ℝ := val (ι P.u)

/-- The reduction `ρ = red(ι r)` of the cube root of unity. -/
noncomputable def ρ : k7 := red (ι P.r)

/-- The rows in block `X`. -/
noncomputable def rows (X : Finset (ZMod 7)) : Finset (ZMod 7) :=
  Finset.univ.filter fun i => P.σ i ∈ X

/-- The columns in block `X`. -/
noncomputable def cols (X : Finset (ZMod 7)) : Finset (ZMod 7) :=
  Finset.univ.filter fun k => P.τ k ∈ X

/-- `h⁻ = (ρ², ρ, 1)` (`h⁻` of §2 of `notes/petrescu-deep-alignment.md`; here `h = (ρ, ρ², 1)`). -/
noncomputable def hinv (g : ZMod 7) : k7 := if g = 0 then P.ρ ^ 2 else if g = 1 then P.ρ else 1

/-- `λ = ∑_{A} l` with `l = lowVec b` (§2 of `notes/petrescu-deep-alignment.md`). -/
noncomputable def lam : k7 := ∑ k ∈ P.cols petA, lowVec P.b k

/-- `μ = ∑_{D} l`. -/
noncomputable def mu : k7 := ∑ k ∈ P.cols petD, lowVec P.b k

/-- The zero sums of leading terms coming from the deep edge (§1 of
`notes/petrescu-deep-alignment.md`): the low-end and high-end leading-term vectors of every row
lie in `1^⊥`. -/
def ZeroSums : Prop := ∀ f, ∑ k, lowVec (P.row f) k = 0 ∧ ∑ k, highVec (P.row f) k = 0

/-- Equation (1) of §2 of `notes/petrescu-deep-alignment.md`: the column potential (after
subtracting its minimum) is `(s 1_G, 0_A, a 1_D)` with `s ≥ 0`. -/
def IsShape (s : ℝ) : Prop :=
  ∀ k, val (P.b k) - vmin P.b =
    if P.τ k ∈ petG then s else if P.τ k ∈ petA then 0 else P.par

theorem hu0 : P.u ≠ 0 := fun h => by have := P.hu; rw [h, norm_zero] at this; norm_num at this

theorem row_ne (i k : ZMod 7) : P.row i k ≠ 0 :=
  mul_ne_zero (P.hb k) ((map_ne_zero ι).mpr (s5_pet_ne (s5_r_ne P.hr) P.hu0 _ _))

theorem par_pos : 0 < P.par := P.hval

theorem card_rows (X : Finset (ZMod 7)) : (P.rows X).card = X.card := by
  have : P.rows X = X.map P.σ.symm.toEmbedding := by
    ext i; simp [rows, Finset.mem_map_equiv]
  rw [this, Finset.card_map]

theorem card_cols (X : Finset (ZMod 7)) : (P.cols X).card = X.card := by
  have : P.cols X = X.map P.τ.symm.toEmbedding := by
    ext i; simp [cols, Finset.mem_map_equiv]
  rw [this, Finset.card_map]

theorem ρ_cube : P.ρ ^ 2 + P.ρ + 1 = 0 := by
  have h7 : (7 : k7) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
  rcases cube_root_red P.hr with h | h <;> rw [ρ, h]
  · linear_combination h7
  · linear_combination 3 * h7

theorem cols_disjoint {X Y : Finset (ZMod 7)} (h : Disjoint X Y) :
    Disjoint (P.cols X) (P.cols Y) := by
  rw [Finset.disjoint_left]
  intro k hX hY
  simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY
  exact Finset.disjoint_left.mp h hX hY

/-- Splitting a count according to the block of the row. -/
theorem card_filter_split (E : ZMod 7 → Prop) :
    (Finset.univ.filter E).card = ((P.rows petG).filter E).card +
      ((P.rows petA).filter E).card + ((P.rows petD).filter E).card := by
  classical
  have hcover : Finset.univ = P.rows petG ∪ P.rows petA ∪ P.rows petD := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, rows, Finset.mem_filter, true_and, true_iff]
    exact or_assoc.mpr (pet_groups (P.σ i))
  have dGA : Disjoint (P.rows petG) (P.rows petA) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (pet_excl (P.σ i)).1 ⟨h1, h2⟩
  have dGD : Disjoint (P.rows petG) (P.rows petD) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (pet_excl (P.σ i)).2.1 ⟨h1, h2⟩
  have dAD : Disjoint (P.rows petA) (P.rows petD) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (pet_excl (P.σ i)).2.2 ⟨h1, h2⟩
  rw [hcover, Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter_filter dGD, Finset.disjoint_filter_filter dAD⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter dGA)]

/-! ### 2.1 The valuation table -/

/-- Valuations of a Petrescu row: `v(row i k) = v(b_k) + a σ(σ i, τ k)` (`p_i(k) = v(b_k) + a σ_ik`
of §1 of `notes/petrescu-unit-rank.md`; `petrescuPattern` is one on `A×A` and minus one on
`D×D`). -/
theorem val_row (i k : ZMod 7) :
    val (P.row i k) = val (P.b k) + P.par * petrescuPattern (P.σ i) (P.τ k) := by
  unfold row par
  rw [val_mul (P.hb k) ((map_ne_zero ι).mpr (s5_pet_ne (s5_r_ne P.hr) P.hu0 _ _)),
    s5_val_pet P.hr P.hu0]

private theorem s5_patZ_G : ∀ g ∈ petG, ∀ k : ZMod 7, patZ g k = 0 := by decide

private theorem s5_pattern_G {g : ZMod 7} (hg : g ∈ petG) (k : ZMod 7) :
    petrescuPattern g k = 0 := by
  rw [petrescuPattern_eq_patZ, s5_patZ_G g hg k]; simp

private theorem s5_pattern_same : ∀ g g' : ZMod 7,
    ((g ∈ petG ∧ g' ∈ petG) ∨ (g ∈ petA ∧ g' ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD)) →
    ∀ k, patZ g k = patZ g' k := by
  decide

/-- Rows in `G` contain no parameter: `p_i = L`. -/
theorem val_row_G {i : ZMod 7} (hi : P.σ i ∈ petG) (k : ZMod 7) :
    val (P.row i k) = val (P.b k) := by
  rw [val_row, s5_pattern_G hi, mul_zero, add_zero]

/-- Two rows of the same block have the same valuations. -/
theorem val_row_same {i i' : ZMod 7}
    (h : (P.σ i ∈ petG ∧ P.σ i' ∈ petG) ∨ (P.σ i ∈ petA ∧ P.σ i' ∈ petA) ∨
      (P.σ i ∈ petD ∧ P.σ i' ∈ petD)) (k : ZMod 7) :
    val (P.row i k) = val (P.row i' k) := by
  rw [val_row, val_row, petrescuPattern_eq_patZ, petrescuPattern_eq_patZ,
    s5_pattern_same _ _ h]

private theorem s5_patZ_A : ∀ g ∈ petA, ∀ k : ZMod 7, patZ g k = if k ∈ petA then 1 else 0 := by
  decide

private theorem s5_patZ_D : ∀ g ∈ petD, ∀ k : ZMod 7, patZ g k = if k ∈ petD then -1 else 0 := by
  decide

theorem val_row_A {i : ZMod 7} (hi : P.σ i ∈ petA) (k : ZMod 7) :
    val (P.row i k) = val (P.b k) + (if P.τ k ∈ petA then P.par else 0) := by
  rw [val_row, petrescuPattern_eq_patZ, s5_patZ_A _ hi]; split_ifs <;> simp

theorem val_row_D {i : ZMod 7} (hi : P.σ i ∈ petD) (k : ZMod 7) :
    val (P.row i k) = val (P.b k) - (if P.τ k ∈ petD then P.par else 0) := by
  rw [val_row, petrescuPattern_eq_patZ, s5_patZ_D _ hi]; split_ifs <;> simp; ring

theorem mem_cols {X : Finset (ZMod 7)} {k : ZMod 7} : k ∈ P.cols X ↔ P.τ k ∈ X := by
  simp [cols]

theorem cols_eq_pair (x y : ZMod 7) (X : Finset (ZMod 7)) (hX : X = {x, y}) :
    P.cols X = {P.τ.symm x, P.τ.symm y} := by
  ext k; rw [P.mem_cols, hX]; simp [Equiv.eq_symm_apply]

theorem mem_lowSet_iff {k : ZMod 7} : k ∈ lowSet P.b ↔ val (P.b k) = vmin P.b := by
  simp [lowSet]

theorem mem_highSet_iff {k : ZMod 7} : k ∈ highSet P.b ↔ val (P.b k) = vmax P.b := by
  simp [highSet]

theorem lowVec_ne_iff (k : ZMod 7) : lowVec P.b k ≠ 0 ↔ k ∈ lowSet P.b := by
  rw [← vsupp_lowVec P.hb]; simp [vsupp]

theorem highVec_ne_iff (k : ZMod 7) : highVec P.b k ≠ 0 ↔ k ∈ highSet P.b := by
  rw [← vsupp_highVec P.hb]; simp [vsupp]

theorem cols_nonempty_A : ∃ k, P.τ k ∈ petA := ⟨P.τ.symm 3, by simp [petA]⟩
theorem cols_nonempty_D : ∃ k, P.τ k ∈ petD := ⟨P.τ.symm 5, by simp [petD]⟩
theorem cols_nonempty_G : ∃ k, P.τ k ∈ petG := ⟨P.τ.symm 0, by simp [petG]⟩

/-- §4 of `notes/petrescu-unit-rank.md`: if the highest layer of `L` meets `A`, then the highest
layer of `L + a 1_A` is contained in `A`. -/
theorem highSet_row_A_sub {i : ZMod 7} (hi : P.σ i ∈ petA)
    (h : ¬ Disjoint (highSet P.b) (P.cols petA)) : highSet (P.row i) ⊆ P.cols petA := by
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨k₀, hk₀h, hk₀A⟩ := h
  rw [s5_mem_highSet] at hk₀h
  rw [P.mem_cols] at hk₀A
  intro k hk
  rw [s5_mem_highSet] at hk
  rw [P.mem_cols]
  by_contra hkA
  have e1 := hk k₀
  rw [P.val_row_A hi, P.val_row_A hi, if_pos hk₀A, if_neg hkA, add_zero] at e1
  have e2 := hk₀h k
  have := P.par_pos
  linarith

/-- §4 of `notes/petrescu-unit-rank.md`: if `L + a 1_A` is constant, then the lowest layer of `L`
is `A`. -/
theorem lowSet_b_of_const_A {i : ZMod 7} (hi : P.σ i ∈ petA)
    (h : lowSet (P.row i) = Finset.univ) : lowSet P.b = P.cols petA := by
  have hc : ∀ k k', val (P.row i k) = val (P.row i k') := by
    intro k k'
    have h1 : k ∈ lowSet (P.row i) := by rw [h]; exact Finset.mem_univ _
    have h2 : k' ∈ lowSet (P.row i) := by rw [h]; exact Finset.mem_univ _
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2]
  have hpar := P.par_pos
  obtain ⟨kA, hkA⟩ := P.cols_nonempty_A
  ext k
  rw [s5_mem_lowSet, P.mem_cols]
  constructor
  · intro hk
    by_contra hkn
    have e1 := hk kA
    have e2 := hc k kA
    rw [P.val_row_A hi, P.val_row_A hi, if_neg hkn, if_pos hkA, add_zero] at e2
    linarith
  · intro hkA' k'
    have e2 := hc k k'
    rw [P.val_row_A hi, P.val_row_A hi, if_pos hkA'] at e2
    split_ifs at e2 <;> linarith

/-- §4 of `notes/petrescu-unit-rank.md`: if `L - a 1_D` is constant, then the highest layer of `L`
is `D`. -/
theorem highSet_b_of_const_D {i : ZMod 7} (hi : P.σ i ∈ petD)
    (h : lowSet (P.row i) = Finset.univ) : highSet P.b = P.cols petD := by
  have hc : ∀ k k', val (P.row i k) = val (P.row i k') := by
    intro k k'
    have h1 : k ∈ lowSet (P.row i) := by rw [h]; exact Finset.mem_univ _
    have h2 : k' ∈ lowSet (P.row i) := by rw [h]; exact Finset.mem_univ _
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2]
  have hpar := P.par_pos
  obtain ⟨kD, hkD⟩ := P.cols_nonempty_D
  ext k
  rw [s5_mem_highSet, P.mem_cols]
  constructor
  · intro hk
    by_contra hkn
    have e1 := hk kD
    have e2 := hc k kD
    rw [P.val_row_D hi, P.val_row_D hi, if_neg hkn, if_pos hkD, sub_zero] at e2
    linarith
  · intro hkD' k'
    have e2 := hc k k'
    rw [P.val_row_D hi, P.val_row_D hi, if_pos hkD'] at e2
    split_ifs at e2 <;> linarith

/-- Last paragraph of §4 of `notes/petrescu-unit-rank.md`: if the valuations of a row of a pair are
uniformly high on `G` and uniformly low on `A ∪ D`, then, whether `p = L + a 1_A` or
`p = L - a 1_D`, the lowest layer of `L` is exactly `A`. -/
theorem lowSet_b_of_shape {i : ZMod 7} (hi : P.σ i ∈ petA ∨ P.σ i ∈ petD)
    (hh : highSet (P.row i) = P.cols petG)
    (hl : lowSet (P.row i) = P.cols petA ∪ P.cols petD) : lowSet P.b = P.cols petA := by
  have hpar := P.par_pos
  obtain ⟨kG, hkG⟩ := P.cols_nonempty_G
  obtain ⟨kA, hkA⟩ := P.cols_nonempty_A
  obtain ⟨kD, hkD⟩ := P.cols_nonempty_D
  -- the row is maximal on `G` and minimal on `A ∪ D`
  have hG : ∀ k, P.τ k ∈ petG → val (P.row i k) = vmax (P.row i) := by
    intro k hk
    have : k ∈ highSet (P.row i) := by rw [hh, P.mem_cols]; exact hk
    simpa [highSet] using this
  have hAD : ∀ k, (P.τ k ∈ petA ∨ P.τ k ∈ petD) → val (P.row i k) = vmin (P.row i) := by
    intro k hk
    have : k ∈ lowSet (P.row i) := by
      rw [hl, Finset.mem_union, P.mem_cols, P.mem_cols]; exact hk
    simpa [lowSet] using this
  have hlt : vmin (P.row i) < vmax (P.row i) := by
    rcases lt_or_eq_of_le (vmin_le_vmax (P.row i)) with h | h
    · exact h
    · exfalso
      have : kA ∈ highSet (P.row i) := by
        simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hAD kA (Or.inl hkA), h]
      rw [hh, P.mem_cols] at this
      exact (pet_excl _).1 ⟨this, hkA⟩
  have hblock : ∀ k, P.τ k ∈ petG ∨ P.τ k ∈ petA ∨ P.τ k ∈ petD := fun k => pet_groups _
  ext k
  rw [s5_mem_lowSet, P.mem_cols]
  rcases hi with hiA | hiD
  · -- `b = row - a 1_A`
    have hb : ∀ k, val (P.b k) = val (P.row i k) - (if P.τ k ∈ petA then P.par else 0) := by
      intro k; rw [P.val_row_A hiA]; ring
    constructor
    · intro hk
      by_contra hkn
      have e := hk kA
      rw [hb, hb, if_neg hkn, if_pos hkA, hAD kA (Or.inl hkA)] at e
      rcases hblock k with h1 | h1 | h1
      · rw [hG k h1] at e; linarith
      · exact hkn h1
      · rw [hAD k (Or.inr h1)] at e; linarith
    · intro hk k'
      rw [hb, hb, if_pos hk, hAD k (Or.inl hk)]
      rcases hblock k' with h1 | h1 | h1
      · rw [hG k' h1, if_neg (fun h => (pet_excl _).1 ⟨h1, h⟩)]; linarith
      · rw [hAD k' (Or.inl h1), if_pos h1]
      · rw [hAD k' (Or.inr h1), if_neg (fun h => (pet_excl _).2.2 ⟨h, h1⟩)]; linarith
  · -- `b = row + a 1_D`
    have hb : ∀ k, val (P.b k) = val (P.row i k) + (if P.τ k ∈ petD then P.par else 0) := by
      intro k; rw [P.val_row_D hiD]; ring
    constructor
    · intro hk
      by_contra hkn
      have e := hk kA
      rw [hb, hb, if_neg (fun h => (pet_excl _).2.2 ⟨hkA, h⟩), hAD kA (Or.inl hkA)] at e
      rcases hblock k with h1 | h1 | h1
      · rw [hG k h1, if_neg (fun h => (pet_excl _).2.1 ⟨h1, h⟩)] at e; linarith
      · exact hkn h1
      · rw [hAD k (Or.inr h1), if_pos h1] at e; linarith
    · intro hk k'
      rw [hb, hb, if_neg (fun h => (pet_excl _).2.2 ⟨hk, h⟩), hAD k (Or.inl hk)]
      rcases hblock k' with h1 | h1 | h1
      · rw [hG k' h1]; split_ifs <;> linarith
      · rw [hAD k' (Or.inl h1)]; split_ifs <;> linarith
      · rw [hAD k' (Or.inr h1), if_pos h1]; linarith

/-! ### 2.2 Coefficient decomposition: `row = strip · (unit)`, the unit reducing to `petCoef` -/

/-- The row with the sixth-root coefficients removed and the parameter powers kept:
`strip f k = b_k u^{patZ}`. -/
noncomputable def strip (f : ZMod 7) : ZMod 7 → ℂ_[7] :=
  fun k => P.b k * ι P.u ^ patZ (P.σ f) (P.τ k)

/-- Entrywise: `ι(H_r(u)_ik) / ι(u)^{patZ}` is a unit with reduction `petCoef ρ` (checked case by
case). -/
theorem red_coef (i k : ZMod 7) :
    ‖ι (petrescuMat P.r P.u i k) / ι P.u ^ patZ i k‖ = 1 ∧
      red (ι (petrescuMat P.r P.u i k) / ι P.u ^ patZ i k) = petCoef P.ρ i k := by
  have hn := s5_norm_ι_r P.hr
  have hu' : ι P.u ≠ 0 := (map_ne_zero ι).mpr P.hu0
  have r1 : red (ι P.r) = P.ρ := rfl
  have r2 : red (-ι P.r) = -P.ρ := by rw [red_neg hn.le]; rfl
  have r3 : red (ι P.r ^ 2) = P.ρ ^ 2 := by rw [red_pow hn.le]; rfl
  have r4 : red (-ι P.r ^ 2) = -P.ρ ^ 2 := by
    rw [red_neg (by rw [norm_pow, hn]; norm_num), red_pow hn.le]; rfl
  have r5 : red (-1 : ℂ_[7]) = -1 := by rw [red_neg (by simp), red_one]
  have hg : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by revert i; decide
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by revert k; decide
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show petrescuMat P.r P.u 0 0 = -1 from rfl, show patZ 0 0 = 0 from rfl,
      show petCoef P.ρ 0 0 = -1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 0 1 = P.r from rfl, show patZ 0 1 = 0 from rfl,
      show petCoef P.ρ 0 1 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 0 2 = 1 from rfl, show patZ 0 2 = 0 from rfl,
      show petCoef P.ρ 0 2 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 0 3 = P.r from rfl, show patZ 0 3 = 0 from rfl,
      show petCoef P.ρ 0 3 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 0 4 = P.r from rfl, show patZ 0 4 = 0 from rfl,
      show petCoef P.ρ 0 4 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 0 5 = 1 from rfl, show patZ 0 5 = 0 from rfl,
      show petCoef P.ρ 0 5 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 0 6 = 1 from rfl, show patZ 0 6 = 0 from rfl,
      show petCoef P.ρ 0 6 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 1 0 = P.r from rfl, show patZ 1 0 = 0 from rfl,
      show petCoef P.ρ 1 0 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 1 1 = -P.r from rfl, show patZ 1 1 = 0 from rfl,
      show petCoef P.ρ 1 1 = -P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 1 2 = P.r ^ 2 from rfl, show patZ 1 2 = 0 from rfl,
      show petCoef P.ρ 1 2 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 1 3 = P.r ^ 2 from rfl, show patZ 1 3 = 0 from rfl,
      show petCoef P.ρ 1 3 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 1 4 = P.r ^ 2 from rfl, show patZ 1 4 = 0 from rfl,
      show petCoef P.ρ 1 4 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 1 5 = 1 from rfl, show patZ 1 5 = 0 from rfl,
      show petCoef P.ρ 1 5 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 1 6 = 1 from rfl, show patZ 1 6 = 0 from rfl,
      show petCoef P.ρ 1 6 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 2 0 = 1 from rfl, show patZ 2 0 = 0 from rfl,
      show petCoef P.ρ 2 0 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 2 1 = P.r ^ 2 from rfl, show patZ 2 1 = 0 from rfl,
      show petCoef P.ρ 2 1 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 2 2 = -P.r ^ 2 from rfl, show patZ 2 2 = 0 from rfl,
      show petCoef P.ρ 2 2 = -P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 2 3 = 1 from rfl, show patZ 2 3 = 0 from rfl,
      show petCoef P.ρ 2 3 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 2 4 = 1 from rfl, show patZ 2 4 = 0 from rfl,
      show petCoef P.ρ 2 4 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 2 5 = 1 from rfl, show patZ 2 5 = 0 from rfl,
      show petCoef P.ρ 2 5 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 2 6 = 1 from rfl, show patZ 2 6 = 0 from rfl,
      show petCoef P.ρ 2 6 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 3 0 = P.r from rfl, show patZ 3 0 = 0 from rfl,
      show petCoef P.ρ 3 0 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 3 1 = P.r ^ 2 from rfl, show patZ 3 1 = 0 from rfl,
      show petCoef P.ρ 3 1 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 3 2 = 1 from rfl, show patZ 3 2 = 0 from rfl,
      show petCoef P.ρ 3 2 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 3 3 = P.u from rfl, show patZ 3 3 = 1 from rfl,
      show petCoef P.ρ 3 3 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 3 4 = -P.u from rfl, show patZ 3 4 = 1 from rfl,
      show petCoef P.ρ 3 4 = -1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 3 5 = P.r ^ 2 from rfl, show patZ 3 5 = 0 from rfl,
      show petCoef P.ρ 3 5 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 3 6 = P.r from rfl, show patZ 3 6 = 0 from rfl,
      show petCoef P.ρ 3 6 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 4 0 = P.r from rfl, show patZ 4 0 = 0 from rfl,
      show petCoef P.ρ 4 0 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 4 1 = P.r ^ 2 from rfl, show patZ 4 1 = 0 from rfl,
      show petCoef P.ρ 4 1 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 4 2 = 1 from rfl, show patZ 4 2 = 0 from rfl,
      show petCoef P.ρ 4 2 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 4 3 = -P.u from rfl, show patZ 4 3 = 1 from rfl,
      show petCoef P.ρ 4 3 = -1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 4 4 = P.u from rfl, show patZ 4 4 = 1 from rfl,
      show petCoef P.ρ 4 4 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 4 5 = P.r from rfl, show patZ 4 5 = 0 from rfl,
      show petCoef P.ρ 4 5 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 4 6 = P.r ^ 2 from rfl, show patZ 4 6 = 0 from rfl,
      show petCoef P.ρ 4 6 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 5 0 = 1 from rfl, show patZ 5 0 = 0 from rfl,
      show petCoef P.ρ 5 0 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 5 1 = 1 from rfl, show patZ 5 1 = 0 from rfl,
      show petCoef P.ρ 5 1 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 5 2 = 1 from rfl, show patZ 5 2 = 0 from rfl,
      show petCoef P.ρ 5 2 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 5 3 = P.r ^ 2 from rfl, show patZ 5 3 = 0 from rfl,
      show petCoef P.ρ 5 3 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 5 4 = P.r from rfl, show patZ 5 4 = 0 from rfl,
      show petCoef P.ρ 5 4 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 5 5 = P.u⁻¹ from rfl, show patZ 5 5 = -1 from rfl,
      show petCoef P.ρ 5 5 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 5 6 = -P.u⁻¹ from rfl, show patZ 5 6 = -1 from rfl,
      show petCoef P.ρ 5 6 = -1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 6 0 = 1 from rfl, show patZ 6 0 = 0 from rfl,
      show petCoef P.ρ 6 0 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 6 1 = 1 from rfl, show patZ 6 1 = 0 from rfl,
      show petCoef P.ρ 6 1 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 6 2 = 1 from rfl, show patZ 6 2 = 0 from rfl,
      show petCoef P.ρ 6 2 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 6 3 = P.r from rfl, show patZ 6 3 = 0 from rfl,
      show petCoef P.ρ 6 3 = P.ρ from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 6 4 = P.r ^ 2 from rfl, show patZ 6 4 = 0 from rfl,
      show petCoef P.ρ 6 4 = P.ρ ^ 2 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 6 5 = -P.u⁻¹ from rfl, show patZ 6 5 = -1 from rfl,
      show petCoef P.ρ 6 5 = -1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩
  · rw [show petrescuMat P.r P.u 6 6 = P.u⁻¹ from rfl, show patZ 6 6 = -1 from rfl,
      show petCoef P.ρ 6 6 = 1 from rfl]
    simp only [zpow_one, _root_.zpow_neg, zpow_zero, div_one, map_neg, map_pow, map_one,
      map_inv₀, neg_div, div_self hu', div_self (inv_ne_zero hu')]
    exact ⟨by simp [norm_neg, norm_pow, hn], by simp only [r1, r2, r3, r4, r5, red_one]⟩

theorem hu' : ι P.u ≠ 0 := (map_ne_zero ι).mpr P.hu0

theorem val_strip (f k : ZMod 7) : val (P.strip f k) = val (P.row f k) := by
  rw [val_row, petrescuPattern_eq_patZ]
  unfold strip
  rw [val_mul (P.hb k) (zpow_ne_zero _ P.hu')]
  rcases s5_patZ_vals (P.σ f) (P.τ k) with h | h | h <;> rw [h]
  · simp [val_one]
  · simp [par]
  · rw [_root_.zpow_neg_one, val_inv]; simp [par]

theorem strip_G {f : ZMod 7} (hf : P.σ f ∈ petG) : P.strip f = P.b := by
  funext k; simp [strip, s5_patZ_G _ hf]

theorem strip_ne (f k : ZMod 7) : P.strip f k ≠ 0 :=
  mul_ne_zero (P.hb k) (zpow_ne_zero _ P.hu')

/-- `row = strip · Q` with `Q` an entrywise unit. -/
theorem row_eq_strip_mul (f k : ZMod 7) :
    P.row f k = P.strip f k *
      (ι (petrescuMat P.r P.u (P.σ f) (P.τ k)) / ι P.u ^ patZ (P.σ f) (P.τ k)) := by
  unfold row strip
  have := zpow_ne_zero (patZ (P.σ f) (P.τ k)) P.hu'
  field_simp

theorem lowSet_strip (f : ZMod 7) : lowSet (P.strip f) = lowSet (P.row f) :=
  lowSet_of_val_eq (P.val_strip f)

theorem highSet_strip (f : ZMod 7) : highSet (P.strip f) = highSet (P.row f) :=
  highSet_of_val_eq (P.val_strip f)

/-- Coefficient decomposition of the low-end leading term: the low-end leading term of `row f`
equals that of `strip f` times the residual coefficients (up to a constant). -/
theorem lowVec_row_eq (f : ZMod 7) : ∃ e : k7, e ≠ 0 ∧
    ∀ k, lowVec (P.row f) k = e * lowVec (P.strip f) k * petCoef P.ρ (P.σ f) (P.τ k) := by
  obtain ⟨e, he, hk⟩ := s5_lowVec_mul_unit (P.strip f)
    (fun k => ι (petrescuMat P.r P.u (P.σ f) (P.τ k)) / ι P.u ^ patZ (P.σ f) (P.τ k))
    (P.strip_ne f) (fun k => (P.red_coef _ _).1)
  refine ⟨e, he, fun k => ?_⟩
  have hrow : P.row f = fun k => P.strip f k *
      (ι (petrescuMat P.r P.u (P.σ f) (P.τ k)) / ι P.u ^ patZ (P.σ f) (P.τ k)) :=
    funext (P.row_eq_strip_mul f)
  rw [hrow, hk k, (P.red_coef _ _).2]

/-- Coefficient decomposition of the high-end leading term. -/
theorem highVec_row_eq (f : ZMod 7) : ∃ e : k7, e ≠ 0 ∧
    ∀ k, highVec (P.row f) k = e * highVec (P.strip f) k * (petCoef P.ρ (P.σ f) (P.τ k))⁻¹ := by
  have hn := fun k => (P.red_coef (P.σ f) (P.τ k)).1
  obtain ⟨e, he, hk⟩ := s5_lowVec_mul_unit (fun k => (P.strip f k)⁻¹)
    (fun k => (ι (petrescuMat P.r P.u (P.σ f) (P.τ k)) / ι P.u ^ patZ (P.σ f) (P.τ k))⁻¹)
    (fun k => inv_ne_zero (P.strip_ne f k)) (fun k => by rw [norm_inv, hn k, inv_one])
  refine ⟨e, he, fun k => ?_⟩
  have hrow : (fun k => (P.row f k)⁻¹) = fun k => (P.strip f k)⁻¹ *
      (ι (petrescuMat P.r P.u (P.σ f) (P.τ k)) / ι P.u ^ patZ (P.σ f) (P.τ k))⁻¹ := by
    funext k; rw [P.row_eq_strip_mul f, mul_inv]
  unfold highVec
  rw [hrow, hk k, red_inv (hn k), (P.red_coef _ _).2]

/-- Coefficient form of the low-end zero sum:
`∑ (row f)_- = 0 ↔ ∑_k (strip f)_-(k) · petCoef(σ f, τ k) = 0`. -/
theorem zs_low_iff (f : ZMod 7) :
    ∑ k, lowVec (P.row f) k = 0 ↔
      ∑ k, lowVec (P.strip f) k * petCoef P.ρ (P.σ f) (P.τ k) = 0 := by
  obtain ⟨e, he, hk⟩ := P.lowVec_row_eq f
  simp_rw [hk, mul_assoc, ← Finset.mul_sum]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left he, fun h => by rw [h, mul_zero]⟩

/-- Coefficient form of the high-end zero sum. -/
theorem zs_high_iff (f : ZMod 7) :
    ∑ k, highVec (P.row f) k = 0 ↔
      ∑ k, highVec (P.strip f) k * (petCoef P.ρ (P.σ f) (P.τ k))⁻¹ = 0 := by
  obtain ⟨e, he, hk⟩ := P.highVec_row_eq f
  simp_rw [hk, mul_assoc, ← Finset.mul_sum]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left he, fun h => by rw [h, mul_zero]⟩

/-- On a common layer the difference of parameter powers is constant: `strip i' = u^d · strip i`. -/
private theorem s5_strip_agree {i i' : ZMod 7} {L : Finset (ZMod 7)}
    (hval : ∀ k ∈ L, ∀ k' ∈ L, val (P.row i' k) - val (P.row i k) =
      val (P.row i' k') - val (P.row i k')) (k₀ : ZMod 7) (hk₀ : k₀ ∈ L) :
    ∀ k ∈ L, P.strip i' k = ι P.u ^ (patZ (P.σ i') (P.τ k₀) - patZ (P.σ i) (P.τ k₀)) *
      P.strip i k := by
  intro k hk
  have e := hval k hk k₀ hk₀
  rw [val_row, val_row, val_row, val_row, petrescuPattern_eq_patZ, petrescuPattern_eq_patZ,
    petrescuPattern_eq_patZ, petrescuPattern_eq_patZ] at e
  have hpar := P.par_pos
  have hz : patZ (P.σ i') (P.τ k) - patZ (P.σ i) (P.τ k) =
      patZ (P.σ i') (P.τ k₀) - patZ (P.σ i) (P.τ k₀) := by
    have : P.par * (((patZ (P.σ i') (P.τ k) - patZ (P.σ i) (P.τ k) : ℤ) : ℝ)) =
        P.par * (((patZ (P.σ i') (P.τ k₀) - patZ (P.σ i) (P.τ k₀) : ℤ) : ℝ)) := by
      push_cast; linarith
    exact_mod_cast mul_left_cancel₀ hpar.ne' this
  unfold strip
  rw [← hz, mul_left_comm, ← zpow_add₀ P.hu', sub_add_cancel]

/-- The common factor needed for the bridge: if two rows have the same lowest layer, the
difference of parameter powers is constant on this layer, and the low-end leading terms of the two
rows on this layer are a common vector `w` times their respective residual coefficients (up to
constants). -/
theorem lowVec_common_factor {i i' : ZMod 7} (h : lowSet (P.row i) = lowSet (P.row i')) :
    ∃ (w : ZMod 7 → k7) (e e' : k7), e ≠ 0 ∧ e' ≠ 0 ∧
      (∀ k ∈ lowSet (P.row i), w k ≠ 0) ∧ ∀ k ∈ lowSet (P.row i),
        lowVec (P.row i) k = e * w k * petCoef P.ρ (P.σ i) (P.τ k) ∧
        lowVec (P.row i') k = e' * w k * petCoef P.ρ (P.σ i') (P.τ k) := by
  obtain ⟨e1, he1, hk1⟩ := P.lowVec_row_eq i
  obtain ⟨e2, he2, hk2⟩ := P.lowVec_row_eq i'
  have hmem : ∀ k ∈ lowSet (P.row i), val (P.row i k) = vmin (P.row i) ∧
      val (P.row i' k) = vmin (P.row i') := by
    intro k hk
    have hk' : k ∈ lowSet (P.row i') := h ▸ hk
    exact ⟨by simpa [lowSet] using hk, by simpa [lowSet] using hk'⟩
  have hval : ∀ k ∈ lowSet (P.row i), ∀ k' ∈ lowSet (P.row i),
      val (P.row i' k) - val (P.row i k) = val (P.row i' k') - val (P.row i k') := by
    intro k hk k' hk'
    rw [(hmem k hk).1, (hmem k hk).2, (hmem k' hk').1, (hmem k' hk').2]
  have hk₀ := s5_lowIdx_mem (P.row_ne i)
  have hagree := P.s5_strip_agree hval _ hk₀
  have hsub : lowSet (P.strip i') ⊆ lowSet (P.strip i) := by
    rw [P.lowSet_strip, P.lowSet_strip, h]
  obtain ⟨e3, he3, hk3⟩ := lowVec_eq_smul_of_agree (P.strip_ne i) (P.strip_ne i') hsub
    (fun k hk => hagree k (by rw [P.lowSet_strip, ← h] at hk; exact hk))
  refine ⟨lowVec (P.strip i), e1, e2 * e3, he1, mul_ne_zero he2 he3, fun k hk => ?_,
    fun k hk => ⟨hk1 k, ?_⟩⟩
  · have : k ∈ vsupp (lowVec (P.strip i)) := by
      rw [vsupp_lowVec (P.strip_ne i), P.lowSet_strip]; exact hk
    simpa [vsupp] using this
  · rw [hk2 k, hk3 k (by rw [P.lowSet_strip, ← h]; exact hk)]; ring

/-- The high-end version. -/
theorem highVec_common_factor {i i' : ZMod 7} (h : highSet (P.row i) = highSet (P.row i')) :
    ∃ (w : ZMod 7 → k7) (e e' : k7), e ≠ 0 ∧ e' ≠ 0 ∧
      (∀ k ∈ highSet (P.row i), w k ≠ 0) ∧ ∀ k ∈ highSet (P.row i),
        highVec (P.row i) k = e * w k * (petCoef P.ρ (P.σ i) (P.τ k))⁻¹ ∧
        highVec (P.row i') k = e' * w k * (petCoef P.ρ (P.σ i') (P.τ k))⁻¹ := by
  obtain ⟨e1, he1, hk1⟩ := P.highVec_row_eq i
  obtain ⟨e2, he2, hk2⟩ := P.highVec_row_eq i'
  have hmem : ∀ k ∈ highSet (P.row i), val (P.row i k) = vmax (P.row i) ∧
      val (P.row i' k) = vmax (P.row i') := by
    intro k hk
    have hk' : k ∈ highSet (P.row i') := h ▸ hk
    exact ⟨by simpa [highSet] using hk, by simpa [highSet] using hk'⟩
  have hval : ∀ k ∈ highSet (P.row i), ∀ k' ∈ highSet (P.row i),
      val (P.row i' k) - val (P.row i k) = val (P.row i' k') - val (P.row i k') := by
    intro k hk k' hk'
    rw [(hmem k hk).1, (hmem k hk).2, (hmem k' hk').1, (hmem k' hk').2]
  have hk₀ : lowIdx (fun k => (P.row i k)⁻¹) ∈ highSet (P.row i) := by
    rw [← s5_lowSet_inv]; exact s5_lowIdx_mem (s5_inv_ne (P.row_ne i))
  have hagree := P.s5_strip_agree hval _ hk₀
  have hsub : highSet (P.strip i') ⊆ highSet (P.strip i) := by
    rw [P.highSet_strip, P.highSet_strip, h]
  obtain ⟨e3, he3, hk3⟩ := highVec_eq_smul_of_agree (P.strip_ne i) (P.strip_ne i') hsub
    (fun k hk => hagree k (by rw [P.highSet_strip, ← h] at hk; exact hk))
  refine ⟨highVec (P.strip i), e1, e2 * e3, he1, mul_ne_zero he2 he3, fun k hk => ?_,
    fun k hk => ⟨hk1 k, ?_⟩⟩
  · have : k ∈ vsupp (highVec (P.strip i)) := by
      rw [vsupp_highVec (P.strip_ne i), P.highSet_strip]; exact hk
    simpa [vsupp] using this
  · rw [hk2 k, hk3 k (by rw [P.highSet_strip, ← h]; exact hk)]; ring

/-! ### 2.3 Proportionality of extremal vectors (last paragraph of §3 of
`notes/petrescu-unit-rank.md`) -/

/-- Bridge: if two rows have the same lowest layer, the difference of parameter powers is constant
on it, so the low-end leading-term vectors are proportional if and only if the rows of residual
coefficients are proportional on this layer (mapped to the Petrescu labelling by `τ`); this
follows from `lowVec_common_factor`. -/
theorem lowVec_prop_iff {i i' : ZMod 7} (h : lowSet (P.row i) = lowSet (P.row i')) :
    (∃ c : k7, lowVec (P.row i') = c • lowVec (P.row i)) ↔
      RowsProp (petCoef P.ρ) (P.σ i) (P.σ i') ((lowSet (P.row i)).map P.τ.toEmbedding) := by
  obtain ⟨w, e, e', he, he', hw, hk⟩ := P.lowVec_common_factor h
  rw [s5_rowsProp_map_iff]
  refine s5_prop_iff_of_factor he he' hw (fun k _ => s5_petCoef_ne P.ρ_cube _ _)
    (fun k hk' => (hk k hk').1) (fun k hk' => (hk k hk').2) ?_ ?_
  · intro k hk'
    by_contra hne
    apply hk'
    rw [← vsupp_lowVec (P.row_ne i)]; simp [vsupp, hne]
  · intro k hk'
    by_contra hne
    apply hk'
    rw [h, ← vsupp_lowVec (P.row_ne i')]; simp [vsupp, hne]

/-- Likewise, the high-end version (taking inverses does not affect proportionality). -/
theorem highVec_prop_iff {i i' : ZMod 7} (h : highSet (P.row i) = highSet (P.row i')) :
    (∃ c : k7, highVec (P.row i') = c • highVec (P.row i)) ↔
      RowsProp (petCoef P.ρ) (P.σ i) (P.σ i') ((highSet (P.row i)).map P.τ.toEmbedding) := by
  obtain ⟨w, e, e', he, he', hw, hk⟩ := P.highVec_common_factor h
  rw [s5_rowsProp_map_iff]
  have hne := s5_petCoef_ne P.ρ_cube
  rw [s5_prop_iff_of_factor he he' hw (fun k _ => inv_ne_zero (hne _ _))
    (fun k hk' => (hk k hk').1) (fun k hk' => (hk k hk').2) ?_ ?_]
  · constructor
    · rintro ⟨c, hc⟩
      refine ⟨c⁻¹, fun k hk' => ?_⟩
      have := hc k hk'
      have h1 := hne (P.σ i) (P.τ k)
      have h2 := hne (P.σ i') (P.τ k)
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, zero_mul] at this; exact inv_ne_zero h2 this
      field_simp at this ⊢
      linear_combination -this
    · rintro ⟨c, hc⟩
      refine ⟨c⁻¹, fun k hk' => ?_⟩
      rw [hc k hk', mul_inv]
  · intro k hk'
    by_contra hne'
    apply hk'
    rw [← vsupp_highVec (P.row_ne i)]; simp [vsupp, hne']
  · intro k hk'
    by_contra hne'
    apply hk'
    rw [h, ← vsupp_highVec (P.row_ne i')]; simp [vsupp, hne']

/-- If the low-end leading-term vectors of two rows are proportional, their common support has at
most three points. -/
theorem low_prop_card {i i' : ZMod 7} (hii' : i ≠ i') {c : k7}
    (hc : lowVec (P.row i') = c • lowVec (P.row i)) : (lowSet (P.row i)).card ≤ 3 := by
  have hL := lowSet_eq_of_lowVec_eq_smul (P.row_ne i) (P.row_ne i') hc
  have hp := (P.lowVec_prop_iff hL.symm).mp ⟨c, hc⟩
  have := petCoef_prop_card_le_three P.ρ_cube (P.σ.injective.ne hii') hp
  rwa [Finset.card_map] at this

theorem high_prop_card {i i' : ZMod 7} (hii' : i ≠ i') {c : k7}
    (hc : highVec (P.row i') = c • highVec (P.row i)) : (highSet (P.row i)).card ≤ 3 := by
  have hL := highSet_eq_of_highVec_eq_smul (P.row_ne i) (P.row_ne i') hc
  have hp := (P.highVec_prop_iff hL.symm).mp ⟨c, hc⟩
  have := petCoef_prop_card_le_three P.ρ_cube (P.σ.injective.ne hii') hp
  rwa [Finset.card_map] at this

/-- If the leading-term vectors of two rows in `G` are proportional, their common support has at
most two points. -/
theorem G_low_prop_card {i i' : ZMod 7} (hi : P.σ i ∈ petG) (hi' : P.σ i' ∈ petG)
    (hii' : i ≠ i') {c : k7} (hc : lowVec (P.row i') = c • lowVec (P.row i)) :
    (lowSet (P.row i)).card ≤ 2 := by
  have hL := lowSet_eq_of_lowVec_eq_smul (P.row_ne i) (P.row_ne i') hc
  have hp := (P.lowVec_prop_iff hL.symm).mp ⟨c, hc⟩
  have := petCoef_G_prop_card_le_two P.ρ_cube hi hi' (P.σ.injective.ne hii') hp
  rwa [Finset.card_map] at this

theorem G_high_prop_card {i i' : ZMod 7} (hi : P.σ i ∈ petG) (hi' : P.σ i' ∈ petG)
    (hii' : i ≠ i') {c : k7} (hc : highVec (P.row i') = c • highVec (P.row i)) :
    (highSet (P.row i)).card ≤ 2 := by
  have hL := highSet_eq_of_highVec_eq_smul (P.row_ne i) (P.row_ne i') hc
  have hp := (P.highVec_prop_iff hL.symm).mp ⟨c, hc⟩
  have := petCoef_G_prop_card_le_two P.ρ_cube hi hi' (P.σ.injective.ne hii') hp
  rwa [Finset.card_map] at this

/-- If the leading-term vectors of three rows are pairwise proportional, their common support has
at most two points. -/
theorem three_low_prop_card {i i' i'' : ZMod 7} (h1 : i ≠ i') (h2 : i ≠ i'') (h3 : i' ≠ i'')
    {c c' : k7} (hc : lowVec (P.row i') = c • lowVec (P.row i))
    (hc' : lowVec (P.row i'') = c' • lowVec (P.row i)) : (lowSet (P.row i)).card ≤ 2 := by
  have hL := lowSet_eq_of_lowVec_eq_smul (P.row_ne i) (P.row_ne i') hc
  have hL' := lowSet_eq_of_lowVec_eq_smul (P.row_ne i) (P.row_ne i'') hc'
  have hp := (P.lowVec_prop_iff hL.symm).mp ⟨c, hc⟩
  have hp' := (P.lowVec_prop_iff hL'.symm).mp ⟨c', hc'⟩
  have := petCoef_three_prop_card_le_two P.ρ_cube (P.σ.injective.ne h1) (P.σ.injective.ne h2)
    (P.σ.injective.ne h3) hp hp'
  rwa [Finset.card_map] at this

theorem three_high_prop_card {i i' i'' : ZMod 7} (h1 : i ≠ i') (h2 : i ≠ i'') (h3 : i' ≠ i'')
    {c c' : k7} (hc : highVec (P.row i') = c • highVec (P.row i))
    (hc' : highVec (P.row i'') = c' • highVec (P.row i)) :
    (highSet (P.row i)).card ≤ 2 := by
  have hL := highSet_eq_of_highVec_eq_smul (P.row_ne i) (P.row_ne i') hc
  have hL' := highSet_eq_of_highVec_eq_smul (P.row_ne i) (P.row_ne i'') hc'
  have hp := (P.highVec_prop_iff hL.symm).mp ⟨c, hc⟩
  have hp' := (P.highVec_prop_iff hL'.symm).mp ⟨c', hc'⟩
  have := petCoef_three_prop_card_le_two P.ρ_cube (P.σ.injective.ne h1) (P.σ.injective.ne h2)
    (P.σ.injective.ne h3) hp hp'
  rwa [Finset.card_map] at this

/-- If the high-end leading-term vectors of two rows of the same pair are proportional on three
points, these three points are exactly the `G` columns. -/
theorem pair_high_prop_eq {i i' : ZMod 7}
    (hX : (P.σ i ∈ petA ∧ P.σ i' ∈ petA) ∨ (P.σ i ∈ petD ∧ P.σ i' ∈ petD)) (hii' : i ≠ i')
    {c : k7} (hc : highVec (P.row i') = c • highVec (P.row i))
    (h3 : (highSet (P.row i)).card = 3) : highSet (P.row i) = P.cols petG := by
  have hL := highSet_eq_of_highVec_eq_smul (P.row_ne i) (P.row_ne i') hc
  have hp := (P.highVec_prop_iff hL.symm).mp ⟨c, hc⟩
  have hT := petCoef_pair_prop_eq_G P.ρ_cube hX (P.σ.injective.ne hii') hp
    (by rw [Finset.card_map]; exact h3)
  ext k
  rw [P.mem_cols, ← hT, Finset.mem_map_equiv]
  simp

/-- §4 of `notes/petrescu-unit-rank.md`: if the low-end support of `L` is a single point, or is
contained in `A`, or in `D`, then the low-end leading-term vectors of the rows in `G` are
proportional (the blocks `G × A`, `G × D` have rank one). -/
theorem G_rows_low_prop {i i' : ZMod 7} (hi : P.σ i ∈ petG) (hi' : P.σ i' ∈ petG)
    (h : (lowSet P.b).card ≤ 1 ∨ lowSet P.b ⊆ P.cols petA ∨ lowSet P.b ⊆ P.cols petD) :
    ∃ c : k7, lowVec (P.row i') = c • lowVec (P.row i) := by
  have hLi : lowSet (P.row i) = lowSet P.b := lowSet_of_val_eq (P.val_row_G hi)
  have hLi' : lowSet (P.row i') = lowSet P.b := lowSet_of_val_eq (P.val_row_G hi')
  rw [P.lowVec_prop_iff (hLi.trans hLi'.symm), hLi]
  refine petCoef_block_prop P.ρ_cube ?_
  have hsub : ∀ X, lowSet P.b ⊆ P.cols X → (lowSet P.b).map P.τ.toEmbedding ⊆ X := by
    intro X hX t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ht
    exact P.mem_cols.mp (hX hk)
  rcases h with h | h | h
  · right; right; rwa [Finset.card_map]
  · left; exact ⟨hi, hi', Or.inl (hsub _ h)⟩
  · left; exact ⟨hi, hi', Or.inr (hsub _ h)⟩

theorem G_rows_high_prop {i i' : ZMod 7} (hi : P.σ i ∈ petG) (hi' : P.σ i' ∈ petG)
    (h : (highSet P.b).card ≤ 1 ∨ highSet P.b ⊆ P.cols petA ∨ highSet P.b ⊆ P.cols petD) :
    ∃ c : k7, highVec (P.row i') = c • highVec (P.row i) := by
  have hLi : highSet (P.row i) = highSet P.b := highSet_of_val_eq (P.val_row_G hi)
  have hLi' : highSet (P.row i') = highSet P.b := highSet_of_val_eq (P.val_row_G hi')
  rw [P.highVec_prop_iff (hLi.trans hLi'.symm), hLi]
  refine petCoef_block_prop P.ρ_cube ?_
  have hsub : ∀ X, highSet P.b ⊆ P.cols X → (highSet P.b).map P.τ.toEmbedding ⊆ X := by
    intro X hX t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ht
    exact P.mem_cols.mp (hX hk)
  rcases h with h | h | h
  · right; right; rwa [Finset.card_map]
  · left; exact ⟨hi, hi', Or.inl (hsub _ h)⟩
  · left; exact ⟨hi, hi', Or.inr (hsub _ h)⟩

/-- §4 of `notes/petrescu-unit-rank.md`: the block `A × A` has rank one, so the high-end
leading-term vectors of the two rows in `A` are proportional if they are supported in `A`. -/
theorem A_rows_high_prop {i i' : ZMod 7} (hi : P.σ i ∈ petA) (hi' : P.σ i' ∈ petA)
    (h : highSet (P.row i) ⊆ P.cols petA) :
    ∃ c : k7, highVec (P.row i') = c • highVec (P.row i) := by
  have hH : highSet (P.row i) = highSet (P.row i') :=
    highSet_of_val_eq (P.val_row_same (Or.inr (Or.inl ⟨hi, hi'⟩)))
  rw [P.highVec_prop_iff hH]
  refine petCoef_block_prop P.ρ_cube (Or.inr (Or.inl ⟨hi, hi', ?_⟩))
  intro t ht
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ht
  exact P.mem_cols.mp (h hk)

end PetData

/-! ## 3. `P,P,U`: fourteen identically vanishing terms against at most twelve
(`notes/petrescu-unit-rank.md`, §1 of `notes/ppd-leading-terms.md`)

The triangle product is `T_{ikℓ} = z_i (b_k H_ik) M_kℓ (c_ℓ K_iℓ)` (equation (2) of
`notes/petrescu-unit-rank.md`), where `H, K` are two Petrescu tables (with row index the common
basis) and `M` is the dephased matrix of the outer unit edge, whose reduction `R` has rank four
and `R⁻` rank three. Summing `T` and `T⁻¹` over `k` or over `ℓ` gives `-g` and `g` respectively
(equation (1)). -/

/-- Abstract data of a `P,P,U` triangle (equations (1), (2) of §1 of
`notes/petrescu-unit-rank.md`). -/
structure PPUConfig where
  z : ZMod 7 → ℂ_[7]
  H : PetData
  K : PetData
  M : Matrix (ZMod 7) (ZMod 7) ℂ
  hz : ∀ i, z i ≠ 0
  hM : CHad M
  hMu : ∀ k l, ‖ι (M k l)‖ = 1
  rank4 : (redMat M).rank = 4
  rank3 : (einv (redMat M)).rank = 3
  sum_k : ∀ i l, ∑ k, z i * H.row i k * ι (M k l) * K.row i l = -ι gC
  sum_l : ∀ i k, ∑ l, z i * H.row i k * ι (M k l) * K.row i l = -ι gC
  sum_k_inv : ∀ i l, ∑ k, (z i * H.row i k * ι (M k l) * K.row i l)⁻¹ = ι gC
  sum_l_inv : ∀ i k, ∑ l, (z i * H.row i k * ι (M k l) * K.row i l)⁻¹ = ι gC

namespace PPUConfig

variable (C : PPUConfig)

/-- Swapping the two sides: `(z, H, K, M) ↦ (z, K, H, Mᵀ)`. "The `K` side is analogous" in
`notes/petrescu-unit-rank.md` means applying the conclusions for the `H` side to the swapped
data. -/
noncomputable def swap : PPUConfig where
  z := C.z
  H := C.K
  K := C.H
  M := C.Mᵀ
  hz := C.hz
  hM := C.hM.transpose
  hMu := fun k l => C.hMu l k
  rank4 := by
    rw [redMat_transpose, Matrix.rank_transpose]
    exact C.rank4
  rank3 := by
    rw [redMat_transpose, einv_transpose, Matrix.rank_transpose]
    exact C.rank3
  sum_k := fun i l => by
    rw [← C.sum_l i l]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  sum_l := fun i k => by
    rw [← C.sum_k i k]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  sum_k_inv := fun i l => by
    rw [← C.sum_l_inv i l]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [Matrix.transpose_apply]
    ring
  sum_l_inv := fun i k => by
    rw [← C.sum_k_inv i k]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    simp only [Matrix.transpose_apply]
    ring

/-- First term of equation (3): `h_{i,-} R = 0`. -/
def E1 (i : ZMod 7) : Prop := Matrix.vecMul (lowVec (C.H.row i)) (redMat C.M) = 0

/-- Second term of equation (3): `h_{i,+} R⁻ = 0`. -/
def E2 (i : ZMod 7) : Prop := Matrix.vecMul (highVec (C.H.row i)) (einv (redMat C.M)) = 0

/-- Third term of equation (3): `f_{i,-} Rᵀ = 0` (defined as the first term of the swapped
data). -/
def E3 (i : ZMod 7) : Prop := C.swap.E1 i

/-- Fourth term of equation (3): `f_{i,+} (R⁻)ᵀ = 0` (defined as the second term of the swapped
data). -/
def E4 (i : ZMod 7) : Prop := C.swap.E2 i

/-- The reduction of the outer unit edge satisfies the hypotheses of the projection bound (the
seven rows and seven columns are pairwise distinct by `CHad.unit_pair'`). -/
theorem unit43 : Unit43 (redMat C.M) := by
  have hR := C.hM.resHad C.hMu
  rcases C.hM.unit_pair' C.hMu with hJ | ⟨-, hr, hc⟩
  · exfalso
    have h1 : (redMat C.M).rank ≤ 1 := hR.rank_le_one_iff.2 hJ
    rw [C.rank4] at h1
    omega
  · exact ⟨hR, C.rank4, C.rank3, hr, hc⟩

/-! ### 3.1 The lowest layers of the triangle products in both directions
(§2 of `notes/petrescu-unit-rank.md`, the table in §1 of `notes/ppd-leading-terms.md`) -/

/-- Taking the lowest layer of `∑ T = -g` over `k`: for every `ℓ`,
`v(z_i) + min p_i + q_i(ℓ) ≤ 3`, with equality if and only if `(h_{i,-} R)_ℓ ≠ 0`. -/
private theorem s5_val_eq_zero_or_pos {x : ℂ_[7]} (hx : x ≠ 0) (h : ‖x‖ ≤ 1) :
    (red x ≠ 0 ↔ val x = 0) := by
  rw [ld_red_ne_zero_iff h, val_eq_zero_iff hx]

/-- Core of the lowest layer: `X_l = (-g/(z_i K_il)) / H_{i k₀}`. -/
private theorem s5_low_core (i l : ZMod 7) :
    ‖(-ι gC / (C.z i * C.K.row i l)) / C.H.row i (lowIdx (C.H.row i))‖ ≤ 1 ∧
      red ((-ι gC / (C.z i * C.K.row i l)) / C.H.row i (lowIdx (C.H.row i))) =
        Matrix.vecMul (lowVec (C.H.row i)) (redMat C.M) l := by
  have hzK : C.z i * C.K.row i l ≠ 0 := mul_ne_zero (C.hz i) (C.K.row_ne i l)
  have hsum : ∑ k, C.H.row i k * ι (C.M k l) = -ι gC / (C.z i * C.K.row i l) := by
    rw [eq_div_iff hzK, ← C.sum_k i l, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hm : ∀ k, ‖ι (C.M k l)‖ ≤ 1 := fun k => (C.hMu k l).le
  have := sum_div_lowIdx (C.H.row i) (fun k => ι (C.M k l)) (C.H.row_ne i) hm
  rw [hsum] at this
  exact ⟨this.1, this.2⟩

private theorem s5_val_low_core (i l : ZMod 7) :
    val ((-ι gC / (C.z i * C.K.row i l)) / C.H.row i (lowIdx (C.H.row i))) =
      3 - (val (C.z i) + vmin (C.H.row i) + val (C.K.row i l)) := by
  have hg : ι gC ≠ 0 := (map_ne_zero ι).mpr gC_ne_zero
  rw [val_div (div_ne_zero (neg_ne_zero.mpr hg) (mul_ne_zero (C.hz i) (C.K.row_ne i l)))
      (C.H.row_ne i _), val_div (neg_ne_zero.mpr hg) (mul_ne_zero (C.hz i) (C.K.row_ne i l)),
    val_neg, val_ι_gC, val_mul (C.hz i) (C.K.row_ne i l), val_lowIdx (C.H.row_ne i)]
  ring

theorem low_layer (i l : ZMod 7) :
    val (C.z i) + vmin (C.H.row i) + val (C.K.row i l) ≤ 3 ∧
      (val (C.z i) + vmin (C.H.row i) + val (C.K.row i l) = 3 ↔
        Matrix.vecMul (lowVec (C.H.row i)) (redMat C.M) l ≠ 0) := by
  obtain ⟨hn, hr⟩ := C.s5_low_core i l
  have hg : ι gC ≠ 0 := (map_ne_zero ι).mpr gC_ne_zero
  have hX : (-ι gC / (C.z i * C.K.row i l)) / C.H.row i (lowIdx (C.H.row i)) ≠ 0 :=
    div_ne_zero (div_ne_zero (neg_ne_zero.mpr hg) (mul_ne_zero (C.hz i) (C.K.row_ne i l)))
      (C.H.row_ne i _)
  have hv := C.s5_val_low_core i l
  have h0 := (val_nonneg_iff hX).mpr hn
  refine ⟨by linarith, ?_⟩
  rw [← hr, s5_val_eq_zero_or_pos hX hn, hv]
  constructor <;> intro h <;> linarith

/-- First half of equation (4): if `h_{i,-} R ≠ 0`, then `v(z_i) + min p_i + max q_i = 3`. -/
theorem val_of_not_E1 (i : ZMod 7) (h : ¬ C.E1 i) :
    val (C.z i) + vmin (C.H.row i) + vmax (C.K.row i) = 3 := by
  unfold E1 at h
  obtain ⟨l, hl⟩ : ∃ l, Matrix.vecMul (lowVec (C.H.row i)) (redMat C.M) l ≠ 0 := by
    by_contra hc; push Not at hc; exact h (funext hc)
  have heq := ((C.low_layer i l).2).mpr hl
  have hle : ∀ l', val (C.K.row i l') ≤ val (C.K.row i l) := fun l' => by
    have := (C.low_layer i l').1; linarith
  have hmax : vmax (C.K.row i) = val (C.K.row i l) :=
    le_antisymm (Finset.sup'_le _ _ (fun l' _ => hle l')) (val_le_vmax _ l)
  rw [hmax]; exact heq

/-- Second half of equation (4): `h_{i,-} R` is a nonzero multiple of `f_{i,+}` (from the leading
coefficient of the lowest layer being that of `-g`). -/
theorem prop_of_not_E1 (i : ZMod 7) (h : ¬ C.E1 i) :
    ∃ c : k7, c ≠ 0 ∧
      Matrix.vecMul (lowVec (C.H.row i)) (redMat C.M) = c • highVec (C.K.row i) := by
  have hv := C.val_of_not_E1 i h
  have hg : ι gC ≠ 0 := (map_ne_zero ι).mpr gC_ne_zero
  set l₁ := lowIdx (fun l => (C.K.row i l)⁻¹) with hl₁
  set k₀ := lowIdx (C.H.row i) with hk₀
  have hK1 : val (C.K.row i l₁) = vmax (C.K.row i) := by
    have := val_lowIdx (s5_inv_ne (C.K.row_ne i))
    rw [vmin_inv (C.K.row_ne i), val_inv] at this
    linarith
  set Y : ℂ_[7] := -ι gC / (C.z i * C.H.row i k₀ * C.K.row i l₁) with hY
  have hY0 : Y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg)
    (mul_ne_zero (mul_ne_zero (C.hz i) (C.H.row_ne i _)) (C.K.row_ne i _))
  have hYv : val Y = 0 := by
    rw [hY, val_div (neg_ne_zero.mpr hg) (mul_ne_zero (mul_ne_zero (C.hz i) (C.H.row_ne i _))
      (C.K.row_ne i _)), val_neg, val_ι_gC, val_mul (mul_ne_zero (C.hz i) (C.H.row_ne i _))
      (C.K.row_ne i _), val_mul (C.hz i) (C.H.row_ne i _), hk₀, val_lowIdx (C.H.row_ne i), hK1]
    linarith
  have hYn : ‖Y‖ = 1 := (val_eq_zero_iff hY0).mp hYv
  refine ⟨red Y, red_ne_zero_of_norm_eq_one hYn, funext fun l => ?_⟩
  rw [← (C.s5_low_core i l).2]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hratio : ‖(C.K.row i l)⁻¹ / (C.K.row i l₁)⁻¹‖ ≤ 1 := s5_ratio_le (s5_inv_ne (C.K.row_ne i)) l
  have e : (-ι gC / (C.z i * C.K.row i l)) / C.H.row i k₀ = Y * ((C.K.row i l)⁻¹ / (C.K.row i l₁)⁻¹) := by
    rw [hY]
    have := C.hz i; have := C.H.row_ne i k₀; have := C.K.row_ne i l; have := C.K.row_ne i l₁
    field_simp
  rw [e, red_mul hYn.le hratio]
  rfl

private theorem s5_high_core (i l : ZMod 7) :
    ‖(ι gC * (C.z i * C.K.row i l)) / (C.H.row i (lowIdx fun k => (C.H.row i k)⁻¹))⁻¹‖ ≤ 1 ∧
      red ((ι gC * (C.z i * C.K.row i l)) / (C.H.row i (lowIdx fun k => (C.H.row i k)⁻¹))⁻¹) =
        Matrix.vecMul (highVec (C.H.row i)) (einv (redMat C.M)) l := by
  have hzK : C.z i * C.K.row i l ≠ 0 := mul_ne_zero (C.hz i) (C.K.row_ne i l)
  have hsum : ∑ k, (C.H.row i k)⁻¹ * (ι (C.M k l))⁻¹ = ι gC * (C.z i * C.K.row i l) := by
    rw [← C.sum_k_inv i l, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hM0 : ι (C.M k l) ≠ 0 := fun h0 => by
      have := C.hMu k l; rw [h0, norm_zero] at this; norm_num at this
    have := C.H.row_ne i k
    have := C.hz i
    have := C.K.row_ne i l
    rw [mul_inv, mul_inv, mul_inv]
    field_simp
  have hm : ∀ k, ‖(ι (C.M k l))⁻¹‖ ≤ 1 := fun k => by rw [norm_inv, C.hMu k l, inv_one]
  have := sum_div_lowIdx (fun k => (C.H.row i k)⁻¹) (fun k => (ι (C.M k l))⁻¹)
    (s5_inv_ne (C.H.row_ne i)) hm
  rw [hsum] at this
  refine ⟨this.1, ?_⟩
  rw [this.2]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [red_inv (C.hMu k l)]
  rfl

theorem high_layer (i l : ZMod 7) :
    -val (C.z i) - vmax (C.H.row i) - val (C.K.row i l) ≤ 3 ∧
      (-val (C.z i) - vmax (C.H.row i) - val (C.K.row i l) = 3 ↔
        Matrix.vecMul (highVec (C.H.row i)) (einv (redMat C.M)) l ≠ 0) := by
  obtain ⟨hn, hr⟩ := C.s5_high_core i l
  have hg : ι gC ≠ 0 := (map_ne_zero ι).mpr gC_ne_zero
  have hH := s5_inv_ne (C.H.row_ne i)
  have hX : (ι gC * (C.z i * C.K.row i l)) / (C.H.row i (lowIdx fun k => (C.H.row i k)⁻¹))⁻¹ ≠ 0 :=
    div_ne_zero (mul_ne_zero hg (mul_ne_zero (C.hz i) (C.K.row_ne i l))) (hH _)
  have hv : val ((ι gC * (C.z i * C.K.row i l)) / (C.H.row i (lowIdx fun k => (C.H.row i k)⁻¹))⁻¹) =
      3 + (val (C.z i) + vmax (C.H.row i) + val (C.K.row i l)) := by
    have hlow := val_lowIdx hH
    rw [vmin_inv (C.H.row_ne i)] at hlow
    rw [val_div (mul_ne_zero hg (mul_ne_zero (C.hz i) (C.K.row_ne i l))) (hH _), hlow,
      val_mul hg (mul_ne_zero (C.hz i) (C.K.row_ne i l)), val_mul (C.hz i) (C.K.row_ne i l),
      val_ι_gC]
    ring
  have h0 := (val_nonneg_iff hX).mpr hn
  refine ⟨by linarith, ?_⟩
  rw [← hr, s5_val_eq_zero_or_pos hX hn, hv]
  constructor <;> intro h <;> linarith

/-- Third row of the table in §1 of `notes/ppd-leading-terms.md`: if `h_{i,+} R⁻ ≠ 0`, then
`v(z_i) + max p_i + min q_i = -3`. -/
theorem val_of_not_E2 (i : ZMod 7) (h : ¬ C.E2 i) :
    val (C.z i) + vmax (C.H.row i) + vmin (C.K.row i) = -3 := by
  unfold E2 at h
  obtain ⟨l, hl⟩ : ∃ l, Matrix.vecMul (highVec (C.H.row i)) (einv (redMat C.M)) l ≠ 0 := by
    by_contra hc; push Not at hc; exact h (funext hc)
  have heq := ((C.high_layer i l).2).mpr hl
  have hle : ∀ l', val (C.K.row i l) ≤ val (C.K.row i l') := fun l' => by
    have := (C.high_layer i l').1; linarith
  have hmin : vmin (C.K.row i) = val (C.K.row i l) :=
    le_antisymm (vmin_le_val _ l) (Finset.le_inf' _ _ (fun l' _ => hle l'))
  rw [hmin]; linarith

/-- Equation (5): `h_{i,+} R⁻` is a nonzero multiple of `f_{i,-}`. -/
theorem prop_of_not_E2 (i : ZMod 7) (h : ¬ C.E2 i) :
    ∃ c : k7, c ≠ 0 ∧
      Matrix.vecMul (highVec (C.H.row i)) (einv (redMat C.M)) = c • lowVec (C.K.row i) := by
  have hv := C.val_of_not_E2 i h
  have hg : ι gC ≠ 0 := (map_ne_zero ι).mpr gC_ne_zero
  have hH := s5_inv_ne (C.H.row_ne i)
  set k₀ := lowIdx (fun k => (C.H.row i k)⁻¹) with hk₀
  set l₁ := lowIdx (C.K.row i) with hl₁
  have hH0 : val (C.H.row i k₀) = vmax (C.H.row i) := by
    have := val_lowIdx hH
    rw [vmin_inv (C.H.row_ne i), val_inv] at this
    linarith
  set Y : ℂ_[7] := ι gC * C.z i * C.K.row i l₁ * C.H.row i k₀ with hY
  have hY0 : Y ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hg (C.hz i)) (C.K.row_ne i _))
    (C.H.row_ne i _)
  have hYv : val Y = 0 := by
    rw [hY, val_mul (mul_ne_zero (mul_ne_zero hg (C.hz i)) (C.K.row_ne i _)) (C.H.row_ne i _),
      val_mul (mul_ne_zero hg (C.hz i)) (C.K.row_ne i _), val_mul hg (C.hz i), val_ι_gC, hH0,
      hl₁, val_lowIdx (C.K.row_ne i)]
    linarith
  have hYn : ‖Y‖ = 1 := (val_eq_zero_iff hY0).mp hYv
  refine ⟨red Y, red_ne_zero_of_norm_eq_one hYn, funext fun l => ?_⟩
  rw [← (C.s5_high_core i l).2]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hratio : ‖C.K.row i l / C.K.row i l₁‖ ≤ 1 := s5_ratio_le (C.K.row_ne i) l
  have e : (ι gC * (C.z i * C.K.row i l)) / (C.H.row i k₀)⁻¹ = Y * (C.K.row i l / C.K.row i l₁) := by
    rw [hY]
    have := C.hz i; have := C.H.row_ne i k₀; have := C.K.row_ne i l; have := C.K.row_ne i l₁
    field_simp
  rw [e, red_mul hYn.le hratio]
  rfl

/-- §2 of `notes/petrescu-unit-rank.md`: for each `i`, at least one of the first and fourth terms
vanishes identically, and at least one of the second and third terms does (otherwise the same sum
of valuations would equal both `3` and `-3`). -/
theorem events (i : ZMod 7) : (C.E1 i ∨ C.E4 i) ∧ (C.E2 i ∨ C.E3 i) := by
  constructor
  · by_contra h
    rw [not_or] at h
    have h1 := C.val_of_not_E1 i h.1
    have h4 := C.swap.val_of_not_E2 i h.2
    change val (C.z i) + vmax (C.K.row i) + vmin (C.H.row i) = -3 at h4
    linarith
  · by_contra h
    rw [not_or] at h
    have h2 := C.val_of_not_E2 i h.1
    have h3 := C.swap.val_of_not_E1 i h.2
    change val (C.z i) + vmin (C.K.row i) + vmax (C.H.row i) = 3 at h3
    linarith

/-- §2 of `notes/petrescu-unit-rank.md`: in total at least fourteen terms vanish identically. -/
theorem card_events_ge :
    14 ≤ (Finset.univ.filter C.E1).card + (Finset.univ.filter C.E2).card +
      (Finset.univ.filter C.E3).card + (Finset.univ.filter C.E4).card := by
  have huniv : (Finset.univ : Finset (ZMod 7)).card = 7 := by simp
  have hA : 7 ≤ (Finset.univ.filter C.E1).card + (Finset.univ.filter C.E4).card := by
    have hsub : (Finset.univ : Finset (ZMod 7)) ⊆
        Finset.univ.filter C.E1 ∪ Finset.univ.filter C.E4 := by
      intro i _
      rcases (C.events i).1 with h | h <;> simp [h]
    calc 7 = (Finset.univ : Finset (ZMod 7)).card := huniv.symm
      _ ≤ (Finset.univ.filter C.E1 ∪ Finset.univ.filter C.E4).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  have hB : 7 ≤ (Finset.univ.filter C.E2).card + (Finset.univ.filter C.E3).card := by
    have hsub : (Finset.univ : Finset (ZMod 7)) ⊆
        Finset.univ.filter C.E2 ∪ Finset.univ.filter C.E3 := by
      intro i _
      rcases (C.events i).2 with h | h <;> simp [h]
    calc 7 = (Finset.univ : Finset (ZMod 7)).card := huniv.symm
      _ ≤ (Finset.univ.filter C.E2 ∪ Finset.univ.filter C.E3).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  omega

/-! ### 3.2 At most six on the `H` side (§4 of `notes/petrescu-unit-rank.md`, second half of §1 of
`notes/ppd-leading-terms.md`) -/

/-- Contradiction if the low-end leading-term vectors of three rows are pairwise proportional with
common support of at most three points: they do not lie in `V`, so (4) forces the high-end
leading-term vectors of three rows of `K` to be proportional, while the output of (4) has support
of size at least three. -/
theorem three_low_prop_false {i i' i'' : ZMod 7} (h1 : i ≠ i') (h2 : i ≠ i'') (h3 : i' ≠ i'')
    {c c' : k7} (hc : lowVec (C.H.row i') = c • lowVec (C.H.row i))
    (hc' : lowVec (C.H.row i'') = c' • lowVec (C.H.row i))
    (hcard : (lowSet (C.H.row i)).card ≤ 3) : False := by
  have hU := C.unit43
  have hH : ∀ j k, C.H.row j k ≠ 0 := C.H.row_ne
  have hK : ∀ j k, C.K.row j k ≠ 0 := C.K.row_ne
  have hs' := lowSet_eq_of_lowVec_eq_smul (hH i) (hH i') hc
  have hs'' := lowSet_eq_of_lowVec_eq_smul (hH i) (hH i'') hc'
  have hnE : ∀ j, lowSet (C.H.row j) = lowSet (C.H.row i) → ¬ C.E1 j := by
    intro j hj hE
    have h4 := hU.four_le_vsupp (v := lowVec (C.H.row j)) hE (lowVec_ne_zero (hH j))
    rw [vsupp_lowVec (hH j), hj] at h4
    omega
  obtain ⟨d, hd, hdv⟩ := C.prop_of_not_E1 i (hnE i rfl)
  obtain ⟨d', hd', hdv'⟩ := C.prop_of_not_E1 i' (hnE i' hs')
  obtain ⟨d'', hd'', hdv''⟩ := C.prop_of_not_E1 i'' (hnE i'' hs'')
  have hK' : highVec (C.K.row i') = (c * d / d') • highVec (C.K.row i) := by
    refine eq_smul_of_smul_eq hd' ?_
    rw [← hdv', hc, Matrix.smul_vecMul, hdv, smul_smul]
  have hK'' : highVec (C.K.row i'') = (c' * d / d'') • highVec (C.K.row i) := by
    refine eq_smul_of_smul_eq hd'' ?_
    rw [← hdv'', hc', Matrix.smul_vecMul, hdv, smul_smul]
  have hle := C.K.three_high_prop_card h1 h2 h3 hK' hK''
  have hne : Matrix.vecMul (lowVec (C.H.row i)) (redMat C.M) ≠ 0 := hnE i rfl
  have hge := hU.three_le_vsupp_vecMul _ hne
  rw [hdv, vsupp_smul hd, vsupp_highVec (hK i)] at hge
  omega

/-- Contradiction if the high-end leading-term vectors of two rows are proportional with common
support of at most two points: they do not lie in `U`, so (5) forces the low-end leading-term
vectors of two rows of `K` to be proportional, while the output of (5) has support of size at
least four. -/
theorem two_high_prop_false {i i' : ZMod 7} (h1 : i ≠ i') {c : k7}
    (hc : highVec (C.H.row i') = c • highVec (C.H.row i))
    (hcard : (highSet (C.H.row i)).card ≤ 2) : False := by
  have hU := C.unit43
  have hH : ∀ j k, C.H.row j k ≠ 0 := C.H.row_ne
  have hK : ∀ j k, C.K.row j k ≠ 0 := C.K.row_ne
  have hs' := highSet_eq_of_highVec_eq_smul (hH i) (hH i') hc
  have hnE : ∀ j, highSet (C.H.row j) = highSet (C.H.row i) → ¬ C.E2 j := by
    intro j hj hE
    have h3 := hU.three_le_vsupp (v := highVec (C.H.row j)) hE (highVec_ne_zero (hH j))
    rw [vsupp_highVec (hH j), hj] at h3
    omega
  obtain ⟨d, hd, hdv⟩ := C.prop_of_not_E2 i (hnE i rfl)
  obtain ⟨d', hd', hdv'⟩ := C.prop_of_not_E2 i' (hnE i' hs')
  have hK' : lowVec (C.K.row i') = (c * d / d') • lowVec (C.K.row i) := by
    refine eq_smul_of_smul_eq hd' ?_
    rw [← hdv', hc, Matrix.smul_vecMul, hdv, smul_smul]
  have hle := C.K.low_prop_card h1 hK'
  have hne : Matrix.vecMul (highVec (C.H.row i)) (einv (redMat C.M)) ≠ 0 := hnE i rfl
  have hge := hU.four_le_vsupp_vecMul_einv _ hne
  rw [hdv, vsupp_smul hd, vsupp_lowVec (hK i)] at hge
  omega

/-- §4 of `notes/petrescu-unit-rank.md`: the lowest layer of `L` is not a single point and is not
contained in `A` or `D`. -/
theorem G_low :
    2 ≤ (lowSet C.H.b).card ∧ ¬ lowSet C.H.b ⊆ C.H.cols petA ∧
      ¬ lowSet C.H.b ⊆ C.H.cols petD := by
  have g0 : C.H.σ (C.H.σ.symm 0) ∈ petG := by simp [petG]
  have g1 : C.H.σ (C.H.σ.symm 1) ∈ petG := by simp [petG]
  have g2 : C.H.σ (C.H.σ.symm 2) ∈ petG := by simp [petG]
  have hL : lowSet (C.H.row (C.H.σ.symm 0)) = lowSet C.H.b :=
    lowSet_of_val_eq (C.H.val_row_G g0)
  have key : ((lowSet C.H.b).card ≤ 1 ∨ lowSet C.H.b ⊆ C.H.cols petA ∨
      lowSet C.H.b ⊆ C.H.cols petD) → False := by
    intro h
    obtain ⟨c, hc⟩ := C.H.G_rows_low_prop g0 g1 h
    obtain ⟨c', hc'⟩ := C.H.G_rows_low_prop g0 g2 h
    have hcard : (lowSet C.H.b).card ≤ 2 := by
      rcases h with h | h | h
      · omega
      · exact (Finset.card_le_card h).trans (by rw [C.H.card_cols]; decide)
      · exact (Finset.card_le_card h).trans (by rw [C.H.card_cols]; decide)
    exact C.three_low_prop_false
      (fun h => absurd (C.H.σ.symm.injective h) (by decide))
      (fun h => absurd (C.H.σ.symm.injective h) (by decide))
      (fun h => absurd (C.H.σ.symm.injective h) (by decide)) hc hc' (by rw [hL]; omega)
  refine ⟨?_, fun h => key (Or.inr (Or.inl h)), fun h => key (Or.inr (Or.inr h))⟩
  by_contra h
  exact key (Or.inl (by omega))

/-- §4 of `notes/petrescu-unit-rank.md`: the highest layer of `L` is not a single point and is not
contained in `A` or `D`. -/
theorem G_high :
    2 ≤ (highSet C.H.b).card ∧ ¬ highSet C.H.b ⊆ C.H.cols petA ∧
      ¬ highSet C.H.b ⊆ C.H.cols petD := by
  have g0 : C.H.σ (C.H.σ.symm 0) ∈ petG := by simp [petG]
  have g1 : C.H.σ (C.H.σ.symm 1) ∈ petG := by simp [petG]
  have hL : highSet (C.H.row (C.H.σ.symm 0)) = highSet C.H.b :=
    highSet_of_val_eq (C.H.val_row_G g0)
  have key : ((highSet C.H.b).card ≤ 1 ∨ highSet C.H.b ⊆ C.H.cols petA ∨
      highSet C.H.b ⊆ C.H.cols petD) → False := by
    intro h
    obtain ⟨c, hc⟩ := C.H.G_rows_high_prop g0 g1 h
    have hcard : (highSet C.H.b).card ≤ 2 := by
      rcases h with h | h | h
      · omega
      · exact (Finset.card_le_card h).trans (by rw [C.H.card_cols]; decide)
      · exact (Finset.card_le_card h).trans (by rw [C.H.card_cols]; decide)
    exact C.two_high_prop_false (fun h => absurd (C.H.σ.symm.injective h) (by decide)) hc
      (by rw [hL]; omega)
  refine ⟨?_, fun h => key (Or.inr (Or.inl h)), fun h => key (Or.inr (Or.inr h))⟩
  by_contra h
  exact key (Or.inl (by omega))

/-- §4 of `notes/petrescu-unit-rank.md`: the highest layer of `L` does not meet `A`. -/
theorem high_disj_A : Disjoint (highSet C.H.b) (C.H.cols petA) := by
  by_contra h
  have a0 : C.H.σ (C.H.σ.symm 3) ∈ petA := by simp [petA]
  have a1 : C.H.σ (C.H.σ.symm 4) ∈ petA := by simp [petA]
  have hsub := C.H.highSet_row_A_sub a0 h
  obtain ⟨c, hc⟩ := C.H.A_rows_high_prop a0 a1 hsub
  exact C.two_high_prop_false (fun h => absurd (C.H.σ.symm.injective h) (by decide)) hc
    ((Finset.card_le_card hsub).trans (by rw [C.H.card_cols]; decide))

/-- §4 of `notes/petrescu-unit-rank.md`: `L` is not constant, and its lowest and highest layers
have at most five and four points respectively. -/
theorem L_sets :
    Disjoint (lowSet C.H.b) (highSet C.H.b) ∧ (lowSet C.H.b).card ≤ 5 ∧
      (highSet C.H.b).card ≤ 4 := by
  have hA := C.high_disj_A
  obtain ⟨-, hlA, -⟩ := C.G_low
  obtain ⟨hh2, -, -⟩ := C.G_high
  have hdisj : Disjoint (lowSet C.H.b) (highSet C.H.b) := by
    by_contra h
    obtain ⟨-, hu⟩ := lowSet_eq_univ_of_not_disjoint h
    have hk : C.H.τ.symm 3 ∈ C.H.cols petA := by simp [PetData.cols, petA]
    exact Finset.disjoint_left.1 hA (by rw [hu]; exact Finset.mem_univ _) hk
  have h7 : (lowSet C.H.b ∪ highSet C.H.b).card ≤ 7 :=
    (Finset.card_le_univ _).trans (by simp)
  rw [Finset.card_union_of_disjoint hdisj] at h7
  have hHA : (highSet C.H.b ∪ C.H.cols petA).card = (highSet C.H.b).card + 2 := by
    rw [Finset.card_union_of_disjoint hA, C.H.card_cols]
    rfl
  have h7' : (highSet C.H.b ∪ C.H.cols petA).card ≤ 7 :=
    (Finset.card_le_univ _).trans (by simp)
  refine ⟨hdisj, by omega, ?_⟩
  by_contra h5
  have huniv : highSet C.H.b ∪ C.H.cols petA = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hHA]; simp; omega)
  apply hlA
  intro k hk
  have hk' : k ∈ highSet C.H.b ∪ C.H.cols petA := by rw [huniv]; exact Finset.mem_univ k
  rcases Finset.mem_union.1 hk' with h | h
  · exact absurd h (Finset.disjoint_left.1 hdisj hk)
  · exact h

/-- At most one row in `G` has an identical vanishing of the first kind (if two rows did, they
would be proportional in the at most one-dimensional subspace of `V` with that support, with
support of size at least four, contradicting the fact that no two rows in `G` are proportional on
three columns). -/
theorem card_G_E1 : ((C.H.rows petG).filter C.E1).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi i' hi'
  by_contra hii'
  simp only [Finset.mem_filter, PetData.rows, Finset.mem_univ, true_and] at hi hi'
  have hU := C.unit43
  have hH : ∀ j k, C.H.row j k ≠ 0 := C.H.row_ne
  have hLi : lowSet (C.H.row i) = lowSet C.H.b := lowSet_of_val_eq (C.H.val_row_G hi.1)
  have hLi' : lowSet (C.H.row i') = lowSet C.H.b := lowSet_of_val_eq (C.H.val_row_G hi'.1)
  obtain ⟨-, h5, -⟩ := C.L_sets
  obtain ⟨c, hc⟩ := hU.ker_line (v := lowVec (C.H.row i)) (w := lowVec (C.H.row i'))
    (T := lowSet C.H.b) h5 hi.2 hi'.2 (by rw [vsupp_lowVec (hH i), hLi])
    (by rw [vsupp_lowVec (hH i'), hLi']) (lowVec_ne_zero (hH i))
  have h2 := C.H.G_low_prop_card hi.1 hi'.1 hii' hc
  have h4 := hU.four_le_vsupp (v := lowVec (C.H.row i)) hi.2 (lowVec_ne_zero (hH i))
  rw [vsupp_lowVec (hH i)] at h4
  omega

/-- At most one row in `G` has an identical vanishing of the second kind. -/
theorem card_G_E2 : ((C.H.rows petG).filter C.E2).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi i' hi'
  by_contra hii'
  simp only [Finset.mem_filter, PetData.rows, Finset.mem_univ, true_and] at hi hi'
  have hU := C.unit43
  have hH : ∀ j k, C.H.row j k ≠ 0 := C.H.row_ne
  have hLi : highSet (C.H.row i) = highSet C.H.b := highSet_of_val_eq (C.H.val_row_G hi.1)
  have hLi' : highSet (C.H.row i') = highSet C.H.b := highSet_of_val_eq (C.H.val_row_G hi'.1)
  obtain ⟨-, -, h4⟩ := C.L_sets
  obtain ⟨c, hc⟩ := hU.einv_ker_line (v := highVec (C.H.row i)) (w := highVec (C.H.row i'))
    (T := highSet C.H.b) h4 hi.2 hi'.2 (by rw [vsupp_highVec (hH i), hLi])
    (by rw [vsupp_highVec (hH i'), hLi']) (highVec_ne_zero (hH i))
  have h2 := C.H.G_high_prop_card hi.1 hi'.1 hii' hc
  have h3 := hU.three_le_vsupp (v := highVec (C.H.row i)) hi.2 (highVec_ne_zero (hH i))
  rw [vsupp_highVec (hH i)] at h3
  omega

/-- If both kinds of identical vanishing occur in a pair, `p_i` is not constant and its two layers
are disjoint, of sizes exactly four and three. -/
theorem pair_sets {X : Finset (ZMod 7)} (hX : X = petA ∨ X = petD) {i i' : ZMod 7}
    (hi : C.H.σ i ∈ X) (hi' : C.H.σ i' ∈ X) (h1 : C.E1 i) (h2 : C.E2 i') :
    Disjoint (lowSet (C.H.row i)) (highSet (C.H.row i)) ∧
      (lowSet (C.H.row i)).card = 4 ∧ (highSet (C.H.row i)).card = 3 := by
  have hU := C.unit43
  have hH : ∀ j k, C.H.row j k ≠ 0 := C.H.row_ne
  have hsame : ∀ k, val (C.H.row i' k) = val (C.H.row i k) := by
    refine C.H.val_row_same ?_
    rcases hX with rfl | rfl
    · exact Or.inr (Or.inl ⟨hi', hi⟩)
    · exact Or.inr (Or.inr ⟨hi', hi⟩)
  have hhs : highSet (C.H.row i') = highSet (C.H.row i) := highSet_of_val_eq hsame
  have h4 := hU.four_le_vsupp (v := lowVec (C.H.row i)) h1 (lowVec_ne_zero (hH i))
  rw [vsupp_lowVec (hH i)] at h4
  have h3 := hU.three_le_vsupp (v := highVec (C.H.row i')) h2 (highVec_ne_zero (hH i'))
  rw [vsupp_highVec (hH i'), hhs] at h3
  have hdisj : Disjoint (lowSet (C.H.row i)) (highSet (C.H.row i)) := by
    by_contra h
    obtain ⟨hl, -⟩ := lowSet_eq_univ_of_not_disjoint h
    rcases hX with rfl | rfl
    · exact C.G_low.2.1 fun k hk => by rwa [C.H.lowSet_b_of_const_A hi hl] at hk
    · exact C.G_high.2.2 fun k hk => by rwa [C.H.highSet_b_of_const_D hi hl] at hk
  have h7 : (lowSet (C.H.row i) ∪ highSet (C.H.row i)).card ≤ 7 :=
    (Finset.card_le_univ _).trans (by simp)
  rw [Finset.card_union_of_disjoint hdisj] at h7
  exact ⟨hdisj, by omega, by omega⟩

/-- The two rows of a pair cannot both have an identical vanishing of the first kind, provided the
lowest layer has at most five points (otherwise they would be proportional on four or more
points). -/
theorem pair_E1_false {X : Finset (ZMod 7)} (hX : X = petA ∨ X = petD) {i i' : ZMod 7}
    (hi : C.H.σ i ∈ X) (hi' : C.H.σ i' ∈ X) (hii' : i ≠ i') (h1 : C.E1 i) (h1' : C.E1 i')
    (hcard : (lowSet (C.H.row i)).card ≤ 5) : False := by
  have hU := C.unit43
  have hH : ∀ j k, C.H.row j k ≠ 0 := C.H.row_ne
  have hsame : ∀ k, val (C.H.row i' k) = val (C.H.row i k) := by
    refine C.H.val_row_same ?_
    rcases hX with rfl | rfl
    · exact Or.inr (Or.inl ⟨hi', hi⟩)
    · exact Or.inr (Or.inr ⟨hi', hi⟩)
  have hls : lowSet (C.H.row i') = lowSet (C.H.row i) := lowSet_of_val_eq hsame
  obtain ⟨c, hc⟩ := hU.ker_line (v := lowVec (C.H.row i)) (w := lowVec (C.H.row i'))
    (T := lowSet (C.H.row i)) hcard h1 h1' (by rw [vsupp_lowVec (hH i)])
    (by rw [vsupp_lowVec (hH i'), hls]) (lowVec_ne_zero (hH i))
  have h3 := C.H.low_prop_card hii' hc
  have h4 := hU.four_le_vsupp (v := lowVec (C.H.row i)) h1 (lowVec_ne_zero (hH i))
  rw [vsupp_lowVec (hH i)] at h4
  omega

/-- The two rows of a pair cannot both have an identical vanishing of the second kind when the two
layers have sizes four and three (otherwise the highest layer would be `G` and the lowest layer of
`L` exactly `A`). -/
theorem pair_E2_false {X : Finset (ZMod 7)} (hX : X = petA ∨ X = petD) {i i' : ZMod 7}
    (hi : C.H.σ i ∈ X) (hi' : C.H.σ i' ∈ X) (hii' : i ≠ i') (h2 : C.E2 i) (h2' : C.E2 i')
    (hdisj : Disjoint (lowSet (C.H.row i)) (highSet (C.H.row i)))
    (hl : (lowSet (C.H.row i)).card = 4) (hh : (highSet (C.H.row i)).card = 3) : False := by
  have hU := C.unit43
  have hH : ∀ j k, C.H.row j k ≠ 0 := C.H.row_ne
  have hsame : ∀ k, val (C.H.row i' k) = val (C.H.row i k) := by
    refine C.H.val_row_same ?_
    rcases hX with rfl | rfl
    · exact Or.inr (Or.inl ⟨hi', hi⟩)
    · exact Or.inr (Or.inr ⟨hi', hi⟩)
  have hhs : highSet (C.H.row i') = highSet (C.H.row i) := highSet_of_val_eq hsame
  obtain ⟨c, hc⟩ := hU.einv_ker_line (v := highVec (C.H.row i)) (w := highVec (C.H.row i'))
    (T := highSet (C.H.row i)) (by omega) h2 h2' (by rw [vsupp_highVec (hH i)])
    (by rw [vsupp_highVec (hH i'), hhs]) (highVec_ne_zero (hH i))
  have hX' : (C.H.σ i ∈ petA ∧ C.H.σ i' ∈ petA) ∨ (C.H.σ i ∈ petD ∧ C.H.σ i' ∈ petD) := by
    rcases hX with rfl | rfl
    · exact Or.inl ⟨hi, hi'⟩
    · exact Or.inr ⟨hi, hi'⟩
  have hG := C.H.pair_high_prop_eq hX' hii' hc hh
  have hAD : Disjoint (C.H.cols petA) (C.H.cols petD) := C.H.cols_disjoint petA_disj_petD
  have hlow : lowSet (C.H.row i) = C.H.cols petA ∪ C.H.cols petD := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      have hkG : C.H.τ k ∉ petG := fun h =>
        Finset.disjoint_left.1 hdisj hk (by rw [hG]; simp [PetData.cols, h])
      rcases pet_groups (C.H.τ k) with h | h | h
      · exact absurd h hkG
      · exact Finset.mem_union_left _ (by simp [PetData.cols, h])
      · exact Finset.mem_union_right _ (by simp [PetData.cols, h])
    · rw [hl, Finset.card_union_of_disjoint hAD, C.H.card_cols, C.H.card_cols]
      rfl
  have hiAD : C.H.σ i ∈ petA ∨ C.H.σ i ∈ petD := by
    rcases hX with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr hi
  have hb := C.H.lowSet_b_of_shape hiAD hG hlow
  exact C.G_low.2.1 fun k hk => by rwa [hb] at hk

/-- Each pair contributes at most two in total. -/
theorem card_pair {X : Finset (ZMod 7)} (hX : X = petA ∨ X = petD) :
    ((C.H.rows X).filter C.E1).card + ((C.H.rows X).filter C.E2).card ≤ 2 := by
  have hX2 : (C.H.rows X).card = 2 := by
    rw [C.H.card_rows]
    rcases hX with rfl | rfl <;> rfl
  have hle1 : ((C.H.rows X).filter C.E1).card ≤ 2 := (Finset.card_filter_le _ _).trans hX2.le
  have hle2 : ((C.H.rows X).filter C.E2).card ≤ 2 := (Finset.card_filter_le _ _).trans hX2.le
  have hsg : ∀ j j', C.H.σ j ∈ X → C.H.σ j' ∈ X → ∀ k, val (C.H.row j k) = val (C.H.row j' k) := by
    intro j j' hj hj'
    refine C.H.val_row_same ?_
    rcases hX with rfl | rfl
    · exact Or.inr (Or.inl ⟨hj, hj'⟩)
    · exact Or.inr (Or.inr ⟨hj, hj'⟩)
  by_cases hA : ((C.H.rows X).filter C.E1).card = 0
  · omega
  by_cases hB : ((C.H.rows X).filter C.E2).card = 0
  · omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hA)
  obtain ⟨i', hi'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hB)
  simp only [Finset.mem_filter, PetData.rows, Finset.mem_univ, true_and] at hi hi'
  obtain ⟨hdisj, hl, hh⟩ := C.pair_sets hX hi.1 hi'.1 hi.2 hi'.2
  have h1 : ((C.H.rows X).filter C.E1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j hj j' hj'
    by_contra hjj'
    simp only [Finset.mem_filter, PetData.rows, Finset.mem_univ, true_and] at hj hj'
    have hlj : lowSet (C.H.row j) = lowSet (C.H.row i) := lowSet_of_val_eq (hsg j i hj.1 hi.1)
    exact C.pair_E1_false hX hj.1 hj'.1 hjj' hj.2 hj'.2 (by rw [hlj, hl]; norm_num)
  have h2 : ((C.H.rows X).filter C.E2).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j hj j' hj'
    by_contra hjj'
    simp only [Finset.mem_filter, PetData.rows, Finset.mem_univ, true_and] at hj hj'
    have hlj : lowSet (C.H.row j) = lowSet (C.H.row i) := lowSet_of_val_eq (hsg j i hj.1 hi.1)
    have hhj : highSet (C.H.row j) = highSet (C.H.row i) :=
      highSet_of_val_eq (hsg j i hj.1 hi.1)
    exact C.pair_E2_false hX hj.1 hj'.1 hjj' hj.2 hj'.2 (by rw [hlj, hhj]; exact hdisj)
      (by rw [hlj, hl]) (by rw [hhj, hh])
  omega

/-- §4 of `notes/petrescu-unit-rank.md`: the `H` side contributes at most `2 + 2 + 2 = 6`. -/
theorem card_H_le_six :
    (Finset.univ.filter C.E1).card + (Finset.univ.filter C.E2).card ≤ 6 := by
  have hG1 := C.card_G_E1
  have hG2 := C.card_G_E2
  have hA := C.card_pair (Or.inl rfl)
  have hD := C.card_pair (Or.inr rfl)
  rw [C.H.card_filter_split C.E1, C.H.card_filter_split C.E2]
  omega

/-- The `K` side likewise (the `H` side of the swapped data). -/
theorem card_K_le_six :
    (Finset.univ.filter C.E3).card + (Finset.univ.filter C.E4).card ≤ 6 :=
  C.swap.card_H_le_six

/-- Conclusion of `notes/petrescu-unit-rank.md`: the contradiction `14 ≤ 12`. -/
theorem contra (C : PPUConfig) : False := by
  have h1 := C.card_events_ge
  have h2 := C.card_H_le_six
  have h3 := C.card_K_le_six
  omega

end PPUConfig

/-! ### 3.3 Extracting `P,P,U` data from a complete set -/

/-- Sums of the triangle product over the middle index `k` and the last index `ℓ` (two cyclic
rotations of `sum_tri`). -/
theorem ppu_tri_sum (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (i l k : ZMod 7) :
    ∑ k', uu S b a i k' * uu S a c k' l * uu S c b l i = -ι gC ∧
      ∑ l', uu S b a i k * uu S a c k l' * uu S c b l' i = -ι gC := by
  constructor
  · rw [← sum_tri S hac (Ne.symm hbc) (Ne.symm hab) l i]
    exact Finset.sum_congr rfl (fun k' _ => by ring)
  · rw [← sum_tri S (Ne.symm hbc) (Ne.symm hab) hac i k]
    exact Finset.sum_congr rfl (fun l' _ => by ring)

/-- The reversed triangle product: `T⁻¹ = -(uu_ab uu_bc uu_ca)` (`uu_swap` three times). -/
theorem ppu_tri_inv (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (i k l : ZMod 7) :
    (uu S b a i k * uu S a c k l * uu S c b l i)⁻¹ =
      -(uu S a b k i * uu S b c i l * uu S c a l k) := by
  have h1 := uu_ne_zero S hab k i
  have h2 := uu_ne_zero S hbc i l
  have h3 := uu_ne_zero S (Ne.symm hac) l k
  rw [uu_swap S hab k i, uu_swap S (Ne.symm hac) l k, uu_swap S hbc i l]
  field_simp

/-- The sums of the inverse triangle product over `k` and over `ℓ` equal `g` (second part of
equation (1) of `notes/petrescu-unit-rank.md`). -/
theorem ppu_tri_inv_sum (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (i l k : ZMod 7) :
    ∑ k', (uu S b a i k' * uu S a c k' l * uu S c b l i)⁻¹ = ι gC ∧
      ∑ l', (uu S b a i k * uu S a c k l' * uu S c b l' i)⁻¹ = ι gC := by
  constructor
  · simp_rw [ppu_tri_inv S hab hbc hac]
    rw [Finset.sum_neg_distrib, ← neg_neg (ι gC), ← sum_tri S hab hbc (Ne.symm hac) i l]
  · simp_rw [ppu_tri_inv S hab hbc hac]
    rw [Finset.sum_neg_distrib, ← neg_neg (ι gC), ← sum_tri S (Ne.symm hac) hab hbc k i]
    congr 1
    exact Finset.sum_congr rfl (fun l' _ => by ring)

/-- Equation (2) of `notes/petrescu-unit-rank.md`: collect the row and column factors of the two
Petrescu tables (including the complex phases of Theorem P, which need not be units in `ℂ₇`) into
`z_i, b_k, c_ℓ`. The table on the side `c → b` is folded back to the common endpoint by
symmetry. -/
theorem ppu_factor (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {r u r' u' : ℂ} {σ τ σ' τ' : Equiv.Perm (ZMod 7)} {d₁ d₂ e₁ e₂ : ZMod 7 → ℂ}
    (hd₁ : ∀ i, ‖d₁ i‖ = 1) (hd₂ : ∀ k, ‖d₂ k‖ = 1) (he₁ : ∀ l, ‖e₁ l‖ = 1)
    (he₂ : ∀ i, ‖e₂ i‖ = 1)
    (hH : ∀ i k, cross S b a i k = d₁ i * petrescuMat r u (σ i) (τ k) * d₂ k)
    (hK : ∀ l i, cross S c b l i = e₁ l * petrescuMat r' u' (σ' l) (τ' i) * e₂ i) :
    ∃ z bH bK : ZMod 7 → ℂ_[7], (∀ i, z i ≠ 0) ∧ (∀ k, bH k ≠ 0) ∧ (∀ l, bK l ≠ 0) ∧
      ∀ i k l, uu S b a i k * uu S a c k l * uu S c b l i =
        z i * (bH k * ι (petrescuMat r u (σ i) (τ k))) * ι (cross S a c k l) *
          (bK l * ι (petrescuMat r' u' (τ' i) (σ' l))) := by
  have hn : ∀ {x : ℂ}, ‖x‖ = 1 → ι x ≠ 0 := fun hx => by
    rw [map_ne_zero]; intro h0; rw [h0, norm_zero] at hx; norm_num at hx
  refine ⟨fun i => αf S b a i * ι (d₁ i) * βf S c b i * ι (e₂ i),
    fun k => βf S b a k * ι (d₂ k) * αf S a c k,
    fun l => βf S a c l * αf S c b l * ι (e₁ l), fun i => ?_, fun k => ?_, fun l => ?_,
    fun i k l => ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (tri_alphaf_ne_zero S (Ne.symm hab) i)
      (hn (hd₁ i))) (tri_betaf_ne_zero S (Ne.symm hbc) i)) (hn (he₂ i))
  · exact mul_ne_zero (mul_ne_zero (tri_betaf_ne_zero S (Ne.symm hab) k) (hn (hd₂ k)))
      (tri_alphaf_ne_zero S hac k)
  · exact mul_ne_zero (mul_ne_zero (tri_betaf_ne_zero S hac l)
      (tri_alphaf_ne_zero S (Ne.symm hbc) l)) (hn (he₁ l))
  · rw [uu_cross_factor S (Ne.symm hab) i k, uu_cross_factor S hac k l,
      uu_cross_factor S (Ne.symm hbc) l i, hH i k, hK l i, petrescuMat_symm r' u' (σ' l) (τ' i)]
    simp only [map_mul]
    ring

/-- Assemble `PPUConfig` from Theorem P (for the two edges `b a` and `c b`) and the triangle
product identities, with `M` the dephased matrix of the outer unit edge `a c`. -/
theorem exists_ppuConfig (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (h1 : label S b a = .P) (h2 : label S c b = .P)
    (hu : ∀ k l, ‖ι (cross S a c k l)‖ = 1)
    (h4 : (redMat (Matrix.of (cross S a c))).rank = 4)
    (h3 : (einv (redMat (Matrix.of (cross S a c)))).rank = 3) : Nonempty PPUConfig := by
  obtain ⟨r, u, σ, τ, d₁, d₂, hr, hu1, hv, hd₁, hd₂, hH⟩ :=
    (cross_chad S hab.symm).petrescu ((label_eq_P_iff S hab.symm).1 h1)
  obtain ⟨r', u', σ', τ', e₁, e₂, hr', hu1', hv', he₁, he₂, hK⟩ :=
    (cross_chad S hbc.symm).petrescu ((label_eq_P_iff S hbc.symm).1 h2)
  obtain ⟨z, bH, bK, hz, hbH, hbK, hT⟩ := ppu_factor S hab hbc hac hd₁ hd₂ he₁ he₂ hH hK
  let H : PetData := ⟨r, u, σ, τ, bH, hr, hu1, hv, hbH⟩
  let K : PetData := ⟨r', u', τ', σ', bK, hr', hu1', hv', hbK⟩
  refine ⟨⟨z, H, K, Matrix.of (cross S a c), hz, cross_chad S hac, hu, h4, h3,
    fun i l => ?_, fun i k => ?_, fun i l => ?_, fun i k => ?_⟩⟩
  · calc _ = ∑ k, uu S b a i k * uu S a c k l * uu S c b l i :=
          Finset.sum_congr rfl fun k _ => (hT i k l).symm
      _ = -ι gC := (ppu_tri_sum S hab hbc hac i l 0).1
  · calc _ = ∑ l, uu S b a i k * uu S a c k l * uu S c b l i :=
          Finset.sum_congr rfl fun l _ => (hT i k l).symm
      _ = -ι gC := (ppu_tri_sum S hab hbc hac i 0 k).2
  · calc _ = ∑ k, (uu S b a i k * uu S a c k l * uu S c b l i)⁻¹ :=
          Finset.sum_congr rfl fun k _ => congrArg Inv.inv (hT i k l).symm
      _ = ι gC := (ppu_tri_inv_sum S hab hbc hac i l 0).1
  · calc _ = ∑ l, (uu S b a i k * uu S a c k l * uu S c b l i)⁻¹ :=
          Finset.sum_congr rfl fun l _ => congrArg Inv.inv (hT i k l).symm
      _ = ι gC := (ppu_tri_inv_sum S hab hbc hac i 0 k).2

/-- Core of `P,P,U`: a contradiction once the outer unit edge is oriented to have rank four (§1 of
`notes/petrescu-unit-rank.md`, "fix the orientation of the triangle"). -/
theorem ppu_core (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : label S b a = .P) (h2 : label S c b = .P) (hu : ∀ k l, ‖ι (cross S a c k l)‖ = 1)
    (h4 : (redMat (Matrix.of (cross S a c))).rank = 4)
    (h3 : (einv (redMat (Matrix.of (cross S a c)))).rank = 3) : False :=
  (exists_ppuConfig S hab hbc hac h1 h2 hu h4 h3).elim fun C => C.contra

/-- Cross-ratios remain units after swapping (`cross_swap`). -/
theorem norm_cross_swap (S : CompleteMUB) {a c : Fin 8} (hac : a ≠ c)
    (hu : ∀ k l, ‖ι (cross S a c k l)‖ = 1) : ∀ k l, ‖ι (cross S c a k l)‖ = 1 := by
  intro k l
  rw [cross_swap S hac k l, map_inv₀, norm_inv, hu, inv_one]

/-- Swapping exchanges the ranks of the two directions:
`redMat(cross c a) = (einv (redMat (cross a c)))ᵀ`. -/
theorem rank_cross_swap (S : CompleteMUB) {a c : Fin 8} (hac : a ≠ c)
    (hu : ∀ k l, ‖ι (cross S a c k l)‖ = 1) :
    (redMat (Matrix.of (cross S c a))).rank = (einv (redMat (Matrix.of (cross S a c)))).rank ∧
      (einv (redMat (Matrix.of (cross S c a)))).rank =
        (redMat (Matrix.of (cross S a c))).rank := by
  have h1 : redMat (Matrix.of (cross S c a)) = (einv (redMat (Matrix.of (cross S a c))))ᵀ := by
    ext k l
    simp only [redMat, einv, Matrix.of_apply, Matrix.transpose_apply]
    rw [cross_swap S hac k l, map_inv₀]
    exact red_inv (hu l k)
  have h2 : einv (redMat (Matrix.of (cross S c a))) = (redMat (Matrix.of (cross S a c)))ᵀ := by
    rw [h1]
    ext k l
    simp only [einv, Matrix.of_apply, Matrix.transpose_apply, inv_inv]
  rw [h2, h1, Matrix.rank_transpose, Matrix.rank_transpose]
  exact ⟨rfl, rfl⟩

/-! ## 4. Coordinates on a deep edge (§1 of `notes/petrescu-deep-alignment.md`, first half of §2
of `notes/ppd-leading-terms.md`, last section of `notes/depth-unit-anchor.md`)

Let `ab` be a deep edge and `F` a third basis. For a ray `f` of `F`, let `x, y` be its coordinates
at the ends `a`, `b` (normalized by dephasing along the deep edge). The four relations of the
notes, `√7 y = (H⁻)ᵀ x`, `√7 x = H y`, `√7 y⁻ = Hᵀ x⁻`, `√7 x⁻ = H⁻ y⁻`, are written here in
terms of `g = ι(i√7)`. -/

/-- The four change-of-basis relations satisfied by a pair of coordinate vectors at the two ends
of a deep edge, with `H ≡ 1 (mod g)`. -/
def DeepPair (x y : ZMod 7 → ℂ_[7]) : Prop :=
  (∀ i, x i ≠ 0) ∧ (∀ j, y j ≠ 0) ∧ ∃ H : Matrix (ZMod 7) (ZMod 7) ℂ_[7],
    (∀ i j, ‖H i j - 1‖ ≤ ‖ι gC‖) ∧
    (∀ i, ι gC * x i = ∑ j, H i j * y j) ∧
    (∀ j, ι gC * y j = -∑ i, (H i j)⁻¹ * x i) ∧
    (∀ i, ι gC * (x i)⁻¹ = -∑ j, (H i j)⁻¹ * (y j)⁻¹) ∧
    (∀ j, ι gC * (y j)⁻¹ = ∑ i, H i j * (x i)⁻¹)

/-- Decomposition of the relation `g x = c A w`: `x_i = c S/g + c R_i` with
`‖R_i‖ ≤ max ‖w‖`. -/
private theorem s5_rel_decomp {x w : ZMod 7 → ℂ_[7]} (hx : ∀ i, x i ≠ 0) (hw : ∀ j, w j ≠ 0)
    (A : Matrix (ZMod 7) (ZMod 7) ℂ_[7]) (hA : ∀ i j, ‖A i j - 1‖ ≤ ‖ι gC‖)
    {c : ℂ_[7]} (hc : ‖c‖ = 1) (hrel : ∀ i, ι gC * x i = c * ∑ j, A i j * w j) :
    ∃ R : ZMod 7 → ℂ_[7], (∀ i, ‖R i‖ ≤ ‖w (lowIdx w)‖) ∧
      ∀ i, x i = c * (∑ j, w j) / ι gC + c * R i := by
  have hg0 : ι gC ≠ 0 := (map_ne_zero ι).mpr gC_ne_zero
  have hgpos := norm_pos_iff.mpr hg0
  refine ⟨fun i => ∑ j, (A i j - 1) / ι gC * w j, fun i => ?_, fun i => ?_⟩
  · have hpos := norm_pos_iff.mpr (hw (lowIdx w))
    have : ‖(∑ j, (A i j - 1) / ι gC * w j) / w (lowIdx w)‖ ≤ 1 := by
      rw [Finset.sum_div]
      refine ld_norm_sum_le_one _ _ (fun j _ => ?_)
      rw [mul_div_assoc, norm_mul]
      calc ‖(A i j - 1) / ι gC‖ * ‖w j / w (lowIdx w)‖ ≤ 1 * 1 := by
            refine mul_le_mul ?_ (s5_ratio_le hw j) (norm_nonneg _) zero_le_one
            rw [norm_div]; exact (div_le_one hgpos).mpr (hA i j)
        _ = 1 := by norm_num
    rw [norm_div, div_le_one hpos] at this
    exact this
  · have h := hrel i
    have e : ∑ j, A i j * w j = ∑ j, w j + ι gC * ∑ j, (A i j - 1) / ι gC * w j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      field_simp
      ring
    rw [e] at h
    show x i = c * (∑ j, w j) / ι gC + c * ∑ j, (A i j - 1) / ι gC * w j
    generalize (∑ j, (A i j - 1) / ι gC * w j) = Rv at h ⊢
    generalize (∑ j, w j) = Sv at h ⊢
    field_simp
    linear_combination h

/-- §1 of `notes/petrescu-deep-alignment.md`: if `g x = c A w` (`A ≡ 1 mod g`, `c` a unit) and
`min v(x) < min v(w)`, then the seven positions of `x` have the same nonzero leading term. -/
theorem lowVec_eq_one_of_rel {x w : ZMod 7 → ℂ_[7]} (hx : ∀ i, x i ≠ 0) (hw : ∀ j, w j ≠ 0)
    (A : Matrix (ZMod 7) (ZMod 7) ℂ_[7]) (hA : ∀ i j, ‖A i j - 1‖ ≤ ‖ι gC‖)
    {c : ℂ_[7]} (hc : ‖c‖ = 1) (hrel : ∀ i, ι gC * x i = c * ∑ j, A i j * w j)
    (hlt : vmin x < vmin w) : ∀ i, lowVec x i = 1 := by
  obtain ⟨R, hRn, hxR⟩ := s5_rel_decomp hx hw A hA hc hrel
  have hMw : ‖w (lowIdx w)‖ < ‖x (lowIdx x)‖ := by
    rw [← val_lowIdx hx, ← val_lowIdx hw] at hlt
    exact lt_of_not_ge (fun hge => absurd ((val_le_val_iff (hw _) (hx _)).mpr hge) (not_le.mpr hlt))
  intro i
  have hdiff : ‖x i - x (lowIdx x)‖ < ‖x (lowIdx x)‖ := by
    have e : x i - x (lowIdx x) = c * (R i - R (lowIdx x)) := by
      rw [hxR i, hxR (lowIdx x)]; ring
    rw [e, norm_mul, hc, one_mul]
    exact lt_of_le_of_lt (ld_norm_sub_le.trans (max_le (hRn i) (hRn _))) hMw
  have hpos := norm_pos_iff.mpr (hx (lowIdx x))
  have : ‖x i / x (lowIdx x) - 1‖ < 1 := by
    rw [show x i / x (lowIdx x) - 1 = (x i - x (lowIdx x)) / x (lowIdx x) by
      field_simp [hx (lowIdx x)], norm_div, div_lt_one hpos]
    exact hdiff
  exact ld_red_eq_one this

/-- §1 of `notes/petrescu-deep-alignment.md`: if `g x = c A w` and `min v(w) ≤ min v(x)`, then the
low-end leading terms of `w` have zero sum (divide by the lowest power of `w` and reduce; the
left-hand side has valuation at least three). -/
theorem sum_lowVec_eq_zero_of_rel {x w : ZMod 7 → ℂ_[7]} (hx : ∀ i, x i ≠ 0)
    (hw : ∀ j, w j ≠ 0) (A : Matrix (ZMod 7) (ZMod 7) ℂ_[7])
    (hA : ∀ i j, ‖A i j - 1‖ ≤ ‖ι gC‖) {c : ℂ_[7]} (hc : ‖c‖ = 1)
    (hrel : ∀ i, ι gC * x i = c * ∑ j, A i j * w j) (hle : vmin w ≤ vmin x) :
    ∑ j, lowVec w j = 0 := by
  obtain ⟨R, hRn, hxR⟩ := s5_rel_decomp hx hw A hA hc hrel
  have hg0 : ι gC ≠ 0 := (map_ne_zero ι).mpr gC_ne_zero
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; norm_num at hc
  have hMx : ‖x (lowIdx x)‖ ≤ ‖w (lowIdx w)‖ := by
    rw [← val_lowIdx hx, ← val_lowIdx hw] at hle
    exact (val_le_val_iff (hw _) (hx _)).mp hle
  have hS : ∑ j, w j = ι gC * (x 0 / c - R 0) := by
    have := hxR 0
    rw [this]
    field_simp
    ring
  have hpos := norm_pos_iff.mpr (hw (lowIdx w))
  have hn : ‖(∑ j, w j) / w (lowIdx w)‖ < 1 := by
    rw [hS, norm_div, norm_mul, div_lt_one hpos]
    have h1 : ‖x 0 / c - R 0‖ ≤ ‖w (lowIdx w)‖ := by
      refine ld_norm_sub_le.trans (max_le ?_ (hRn 0))
      rw [norm_div, hc, div_one]
      exact (s5_lowIdx_spec x 0).trans hMx
    calc ‖ι gC‖ * ‖x 0 / c - R 0‖ ≤ ‖ι gC‖ * ‖w (lowIdx w)‖ :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < 1 * ‖w (lowIdx w)‖ := mul_lt_mul_of_pos_right norm_g7_lt_one hpos
      _ = ‖w (lowIdx w)‖ := one_mul _
  have h0 := (red_eq_zero_iff hn.le).mpr hn
  rw [Finset.sum_div, red_sum _ _ (fun j _ => s5_ratio_le hw j)] at h0
  exact h0

/-- If `A ≡ 1 (mod g)`, so is its entrywise inverse. -/
theorem norm_inv_sub_one_le {h : ℂ_[7]} (hh : ‖h - 1‖ ≤ ‖ι gC‖) : ‖h⁻¹ - 1‖ ≤ ‖ι gC‖ := by
  rw [ld_norm_inv_sub_one (hh.trans_lt norm_g7_lt_one)]; exact hh

namespace DeepPair

variable {x y : ZMod 7 → ℂ_[7]}

/-- `min v(x) < min v(y)` forces `x` to have constant leading term (second relation). -/
theorem low_x (h : DeepPair x y) (hlt : vmin x < vmin y) : ∀ i, lowVec x i = 1 := by
  obtain ⟨H, hH, h1, -, -, -⟩ := h.2.2
  exact lowVec_eq_one_of_rel h.1 h.2.1 H hH (c := 1) (by simp)
    (fun i => by simp only [h1 i, one_mul]) hlt

/-- `min v(y) < min v(x)` forces `y` to have constant leading term (first relation). -/
theorem low_y (h : DeepPair x y) (hlt : vmin y < vmin x) : ∀ j, lowVec y j = 1 := by
  obtain ⟨H, hH, -, h2, -, -⟩ := h.2.2
  exact lowVec_eq_one_of_rel h.2.1 h.1 (fun j i => (H i j)⁻¹)
    (fun j i => norm_inv_sub_one_le (hH i j)) (c := -1) (by simp)
    (fun j => by simp only [h2 j, neg_one_mul]) hlt

/-- `max v(y) < max v(x)` forces `x⁻` to have constant leading term (fourth relation). -/
theorem high_x (h : DeepPair x y) (hlt : vmax y < vmax x) : ∀ i, highVec x i = 1 := by
  obtain ⟨H, hH, -, -, h3, -⟩ := h.2.2
  exact lowVec_eq_one_of_rel (x := fun i => (x i)⁻¹) (w := fun j => (y j)⁻¹)
    (fun i => inv_ne_zero (h.1 i)) (fun j => inv_ne_zero (h.2.1 j)) (fun i j => (H i j)⁻¹)
    (fun i j => norm_inv_sub_one_le (hH i j)) (c := -1) (by simp)
    (fun i => by simp only [h3 i, neg_one_mul])
    (by rw [vmin_inv h.1, vmin_inv h.2.1]; linarith)

/-- `max v(x) < max v(y)` forces `y⁻` to have constant leading term (third relation). -/
theorem high_y (h : DeepPair x y) (hlt : vmax x < vmax y) : ∀ j, highVec y j = 1 := by
  obtain ⟨H, hH, -, -, -, h4⟩ := h.2.2
  exact lowVec_eq_one_of_rel (x := fun j => (y j)⁻¹) (w := fun i => (x i)⁻¹)
    (fun j => inv_ne_zero (h.2.1 j)) (fun i => inv_ne_zero (h.1 i)) (fun j i => H i j)
    (fun j i => hH i j) (c := 1) (by simp)
    (fun j => by simp only [h4 j, one_mul])
    (by rw [vmin_inv h.1, vmin_inv h.2.1]; linarith)

/-- §1 of `notes/petrescu-deep-alignment.md`: the widths at the two ends are equal (including the
case of width zero). -/
theorem width_eq (h : DeepPair x y) : width x = width y := by
  have hx := h.1
  have hy := h.2.1
  unfold width
  rcases lt_trichotomy (vmin x) (vmin y) with hlt | heq | hgt
  · have hcx := vmax_eq_vmin_of_lowVec_eq_one hx (h.low_x hlt)
    have hy' : vmax x < vmax y := by linarith [vmin_le_vmax y]
    have hcy := vmax_eq_vmin_of_lowVec_eq_one hy
      (lowVec_eq_one_of_highVec_eq_one hy (h.high_y hy'))
    linarith
  · rcases lt_trichotomy (vmax x) (vmax y) with h2 | h2 | h2
    · have hcy := vmax_eq_vmin_of_lowVec_eq_one hy
        (lowVec_eq_one_of_highVec_eq_one hy (h.high_y h2))
      linarith [vmin_le_vmax x]
    · linarith
    · have hcx := vmax_eq_vmin_of_lowVec_eq_one hx
        (lowVec_eq_one_of_highVec_eq_one hx (h.high_x h2))
      linarith [vmin_le_vmax y]
  · have hcy := vmax_eq_vmin_of_lowVec_eq_one hy (h.low_y hgt)
    have hx' : vmax y < vmax x := by linarith [vmin_le_vmax x]
    have hcx := vmax_eq_vmin_of_lowVec_eq_one hx
      (lowVec_eq_one_of_highVec_eq_one hx (h.high_x hx'))
    linarith

/-- §1 of `notes/petrescu-deep-alignment.md`: `y_-` lies in `1^⊥` (when the minima at the two ends
differ, a constant leading term also has zero sum; for the case of width zero see the last
section of `notes/depth-unit-anchor.md`). -/
theorem sum_low_y (h : DeepPair x y) : ∑ j, lowVec y j = 0 := by
  obtain ⟨H, hH, h1, -, -, -⟩ := h.2.2
  rcases le_or_gt (vmin y) (vmin x) with hle | hlt
  · exact sum_lowVec_eq_zero_of_rel h.1 h.2.1 H hH (c := 1) (by simp)
      (fun i => by simp only [h1 i, one_mul]) hle
  · have hcx := vmax_eq_vmin_of_lowVec_eq_one h.1 (h.low_x hlt)
    have h' : vmax x < vmax y := by linarith [vmin_le_vmax y]
    have hone := lowVec_eq_one_of_highVec_eq_one h.2.1 (h.high_y h')
    simp only [hone]
    exact sum_one_k7

/-- §1 of `notes/petrescu-deep-alignment.md`: `y_+` lies in `1^⊥`. -/
theorem sum_high_y (h : DeepPair x y) : ∑ j, highVec y j = 0 := by
  obtain ⟨H, hH, -, -, h3, -⟩ := h.2.2
  rcases le_or_gt (vmax x) (vmax y) with hle | hlt
  · exact sum_lowVec_eq_zero_of_rel (x := fun i => (x i)⁻¹) (w := fun j => (y j)⁻¹)
      (fun i => inv_ne_zero (h.1 i)) (fun j => inv_ne_zero (h.2.1 j)) (fun i j => (H i j)⁻¹)
      (fun i j => norm_inv_sub_one_le (hH i j)) (c := -1) (by simp)
      (fun i => by simp only [h3 i, neg_one_mul])
      (by rw [vmin_inv h.1, vmin_inv h.2.1]; linarith)
  · have hcx := vmax_eq_vmin_of_lowVec_eq_one h.1
      (lowVec_eq_one_of_highVec_eq_one h.1 (h.high_x hlt))
    have h' : vmin y < vmin x := by linarith [vmin_le_vmax y]
    have hone := highVec_eq_one_of_lowVec_eq_one h.2.1 (h.low_y h')
    simp only [hone]
    exact sum_one_k7

end DeepPair

theorem αf_ne_zero (S : CompleteMUB) {a b : Fin 8} (hab : a ≠ b) (i : ZMod 7) :
    αf S a b i ≠ 0 := tri_alphaf_ne_zero S hab i

theorem βf_ne_zero (S : CompleteMUB) {a b : Fin 8} (hab : a ≠ b) (j : ZMod 7) :
    βf S a b j ≠ 0 := tri_betaf_ne_zero S hab j

/-- The coordinates at the end `a` of the ray `f` (the `f`-th vector of `c`), normalized by the
deep edge `ab`: `u_ac(i, f) / α^{ab}_i`. -/
noncomputable def xa (S : CompleteMUB) (a b c : Fin 8) (f : ZMod 7) : ZMod 7 → ℂ_[7] :=
  fun i => uu S a c i f / αf S a b i

/-- The coordinates at the end `b` of the ray `f`, normalized by the deep edge `ab`:
`β^{ab}_j u_bc(j, f)`. -/
noncomputable def yb (S : CompleteMUB) (a b c : Fin 8) (f : ZMod 7) : ZMod 7 → ℂ_[7] :=
  fun j => βf S a b j * uu S b c j f

/-- The first change-of-basis relation (`sum_uu_mul S a b c`): `g x = H y` with
`H = ι(cross a b)`. -/
theorem dpu_rel1 (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (f i : ZMod 7) :
    ι gC * xa S a b c f i = ∑ j, ι (cross S a b i j) * yb S a b c f j := by
  have hs := sum_uu_mul S a b c i f
  have hα := αf_ne_zero S hab i
  unfold xa yb
  calc ι gC * (uu S a c i f / αf S a b i) = (ι gC * uu S a c i f) / αf S a b i := by ring
    _ = (∑ j, uu S a b i j * uu S b c j f) / αf S a b i := by rw [hs]
    _ = _ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [uu_cross_factor S hab i j]
      field_simp

/-- The second change-of-basis relation (`sum_uu_mul S b a c`): `g y = -(H⁻)ᵀ x`. -/
theorem dpu_rel2 (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (f j : ZMod 7) :
    ι gC * yb S a b c f j = -∑ i, (ι (cross S a b i j))⁻¹ * xa S a b c f i := by
  have hs := sum_uu_mul S b a c j f
  have hβ := βf_ne_zero S hab j
  unfold xa yb
  calc ι gC * (βf S a b j * uu S b c j f) = βf S a b j * (ι gC * uu S b c j f) := by ring
    _ = βf S a b j * ∑ i, uu S b a j i * uu S a c i f := by rw [hs]
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hα := αf_ne_zero S hab i
      have hc : ι (cross S a b i j) ≠ 0 := (map_ne_zero ι).mpr (cross_ne_zero S hab i j)
      rw [uu_swap S hab i j, uu_cross_factor S hab i j]
      field_simp

/-- The third change-of-basis relation (`sum_uu_mul S c b a`): `g x⁻ = -H⁻ y⁻`. -/
theorem dpu_rel3 (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (f i : ZMod 7) :
    ι gC * (xa S a b c f i)⁻¹ = -∑ j, (ι (cross S a b i j))⁻¹ * (yb S a b c f j)⁻¹ := by
  have hs := sum_uu_mul S c b a f i
  have hα := αf_ne_zero S hab i
  have hac0 := uu_ne_zero S hac i f
  unfold xa yb
  have e1 : (uu S a c i f / αf S a b i)⁻¹ = -(αf S a b i * uu S c a f i) := by
    rw [uu_swap S hac i f]; field_simp
  rw [e1]
  calc ι gC * -(αf S a b i * uu S c a f i) = -(αf S a b i * (ι gC * uu S c a f i)) := by ring
    _ = -(αf S a b i * ∑ j, uu S c b f j * uu S b a j i) := by rw [hs]
    _ = _ := by
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hβ := βf_ne_zero S hab j
      have hc : ι (cross S a b i j) ≠ 0 := (map_ne_zero ι).mpr (cross_ne_zero S hab i j)
      have hbc0 := uu_ne_zero S hbc j f
      rw [uu_swap S hab i j, uu_cross_factor S hab i j, uu_swap S hbc j f]
      field_simp

/-- The fourth change-of-basis relation (`sum_uu_mul S c a b`): `g y⁻ = Hᵀ x⁻`. -/
theorem dpu_rel4 (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (f j : ZMod 7) :
    ι gC * (yb S a b c f j)⁻¹ = ∑ i, ι (cross S a b i j) * (xa S a b c f i)⁻¹ := by
  have hs := sum_uu_mul S c a b f j
  have hβ := βf_ne_zero S hab j
  have hbc0 := uu_ne_zero S hbc j f
  unfold xa yb
  have e1 : (βf S a b j * uu S b c j f)⁻¹ = -((βf S a b j)⁻¹ * uu S c b f j) := by
    rw [uu_swap S hbc j f]; field_simp
  rw [e1]
  calc ι gC * -((βf S a b j)⁻¹ * uu S c b f j) =
        -((βf S a b j)⁻¹ * (ι gC * uu S c b f j)) := by ring
    _ = -((βf S a b j)⁻¹ * ∑ i, uu S c a f i * uu S a b i j) := by rw [hs]
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hα := αf_ne_zero S hab i
      have hac0 := uu_ne_zero S hac i f
      rw [uu_cross_factor S hab i j, uu_swap S hac i f]
      field_simp

/-- The coordinates at the two ends of any outer ray on a deep edge `ab` form a `DeepPair`. -/
theorem deepPair_of_isDeep (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hD : IsDeep S a b) (f : ZMod 7) : DeepPair (xa S a b c f) (yb S a b c f) :=
  ⟨fun i => div_ne_zero (uu_ne_zero S hac i f) (αf_ne_zero S hab i),
    fun j => mul_ne_zero (βf_ne_zero S hab j) (uu_ne_zero S hbc j f),
    fun i j => ι (cross S a b i j), fun i j => hD i j,
    fun i => dpu_rel1 S hab hbc hac f i, fun j => dpu_rel2 S hab hbc hac f j,
    fun i => dpu_rel3 S hab hbc hac f i, fun j => dpu_rel4 S hab hbc hac f j⟩

private theorem s5_E_coef (ρ : k7) {X : Finset (ZMod 7)} (hX : X = petA ∨ X = petD)
    {g t t' : ZMod 7} (hg : g ∈ X) (ht : t ∈ X) (ht' : t' ∈ X) (hne : t ≠ t') :
    petCoef ρ g t' = -petCoef ρ g t := by
  rcases hX with rfl | rfl <;>
    simp only [petA, petD, Finset.mem_insert, Finset.mem_singleton] at hg ht ht' <;>
    rcases hg with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
    first | exact absurd rfl hne | rfl | exact (neg_neg (1 : k7)).symm

private theorem s5_rho_facts {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) :
    ρ ≠ 0 ∧ ρ - 1 ≠ 0 ∧ ρ + 1 ≠ 0 := by
  have h7 : (7 : k7) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
  have h3 : (3 : k7) ≠ 0 := by
    intro h; have := (CharP.cast_eq_zero_iff k7 7 3).mp (by exact_mod_cast h); omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at hρ; norm_num at hρ
  · have : ρ = 1 := by linear_combination h
    rw [this] at hρ; exact h3 (by linear_combination hρ)
  · have : ρ = -1 := by linear_combination h
    rw [this] at hρ; norm_num at hρ

/-- The block `N` is invertible: `ρ⁴ - ρ² ≠ 0`. -/
private theorem s5_N_det {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) : ρ ^ 2 * ρ ^ 2 - ρ * ρ ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := s5_rho_facts hρ
  have : ρ ^ 2 * ρ ^ 2 - ρ * ρ = ρ * ρ * ((ρ - 1) * (ρ + 1)) := by ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero h0 h0) (mul_ne_zero h1 h2)

private theorem s5_solve2 {ρ a b : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) (h1 : a * ρ ^ 2 + b * ρ = 0)
    (h2 : a * ρ + b * ρ ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have hd := s5_N_det hρ
  obtain ⟨h0, -, -⟩ := s5_rho_facts hρ
  have ha : a * (ρ ^ 2 * ρ ^ 2 - ρ * ρ) = 0 := by linear_combination ρ ^ 2 * h1 - ρ * h2
  have ha0 := (mul_eq_zero.mp ha).resolve_right hd
  refine ⟨ha0, ?_⟩
  rw [ha0, zero_mul, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_right h0

private theorem s5_solve2_inv {ρ a b : k7} (hρ : ρ ^ 2 + ρ + 1 = 0)
    (h1 : a * (ρ ^ 2)⁻¹ + b * ρ⁻¹ = 0) (h2 : a * ρ⁻¹ + b * (ρ ^ 2)⁻¹ = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h0, hm, hp⟩ := s5_rho_facts hρ
  have e1 : a + b * ρ = 0 := by
    have := congrArg (· * ρ ^ 2) h1; field_simp at this; linear_combination this
  have e2 : a * ρ + b = 0 := by
    have := congrArg (· * ρ ^ 2) h2; field_simp at this; linear_combination this
  have ha : a * ((ρ - 1) * (ρ + 1)) = 0 := by linear_combination ρ * e2 - e1
  have ha0 := (mul_eq_zero.mp ha).resolve_right (mul_ne_zero hm hp)
  refine ⟨ha0, ?_⟩
  rw [ha0, zero_add] at e1
  exact (mul_eq_zero.mp e1).resolve_right h0

/-- Valuations constant on the blocks of `τ`: maxima and minima. -/
private theorem s5_blocks (x : ZMod 7 → ℂ_[7]) (τ : Equiv.Perm (ZMod 7)) (vG vA vD : ℝ)
    (h : ∀ k, val (x k) = if τ k ∈ petG then vG else if τ k ∈ petA then vA else vD) :
    vmax x = max vG (max vA vD) ∧ vmin x = min vG (min vA vD) := by
  have hG : val (x (τ.symm 0)) = vG := by
    rw [h, Equiv.apply_symm_apply, if_pos (by decide)]
  have hA : val (x (τ.symm 3)) = vA := by
    rw [h, Equiv.apply_symm_apply, if_neg (by decide), if_pos (by decide)]
  have hD : val (x (τ.symm 5)) = vD := by
    rw [h, Equiv.apply_symm_apply, if_neg (by decide), if_neg (by decide)]
  have hle : ∀ k, min vG (min vA vD) ≤ val (x k) ∧ val (x k) ≤ max vG (max vA vD) := by
    intro k; rw [h]
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (min_le_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
  constructor
  · refine le_antisymm (Finset.sup'_le _ _ (fun k _ => (hle k).2)) ?_
    refine max_le ?_ (max_le ?_ ?_)
    · rw [← hG]; exact val_le_vmax x _
    · rw [← hA]; exact val_le_vmax x _
    · rw [← hD]; exact val_le_vmax x _
  · refine le_antisymm ?_ (Finset.le_inf' _ _ (fun k _ => (hle k).1))
    refine le_min ?_ (le_min ?_ ?_)
    · rw [← hG]; exact vmin_le_val x _
    · rw [← hA]; exact vmin_le_val x _
    · rw [← hD]; exact vmin_le_val x _

/-- A global shift of the valuations does not change the width. -/
private theorem s5_width_shift {x y : ZMod 7 → ℂ_[7]} (c : ℝ)
    (h : ∀ k, val (x k) = c + val (y k)) : width x = width y := by
  unfold width vmax vmin
  simp only [h]
  rw [s5_sup'_add (fun k => val (y k)) c, s5_inf'_add (fun k => val (y k)) c]
  ring

private theorem s5_sum_tau (τ : Equiv.Perm (ZMod 7)) (F : ZMod 7 → k7) :
    ∑ k, F k = F (τ.symm 0) + F (τ.symm 1) + F (τ.symm 2) + F (τ.symm 3) + F (τ.symm 4) +
      F (τ.symm 5) + F (τ.symm 6) := by
  rw [← Equiv.sum_comp τ.symm F]
  show ∑ t : Fin 7, F (τ.symm t) = _
  rw [Fin.sum_univ_seven]; rfl

private theorem s5_k7_ne (n : ℕ) (h : ¬ 7 ∣ n) : (n : k7) ≠ 0 := fun h0 =>
  h ((CharP.cast_eq_zero_iff k7 7 n).mp h0)

/-! ## 5. Widths of a single Petrescu table at the endpoint of a deep edge
(§2 of `notes/petrescu-deep-alignment.md`, §2 of `notes/ppd-leading-terms.md`)

The rows of `PetData` are the seven rays of `F` (blocks given by `σ`) and the columns are the
coordinates at the endpoint of the deep edge (blocks given by `τ`); `U_k = v(b_k)` and `a = par`.
Assume the zero sums of leading terms `ZeroSums`. We first prove, in the normalization `ρ = 4`,
that the column potential is of one of the two types of equation (1); the case `ρ = 2` is reduced
to it by taking the entrywise inverse of the whole table (beginning of §2 of
`notes/petrescu-deep-alignment.md`). -/

namespace PetData

variable (P : PetData)

theorem hinv_ne (t : ZMod 7) : P.hinv t ≠ 0 := by
  obtain ⟨h0, -, -⟩ := s5_rho_facts P.ρ_cube
  unfold hinv; split_ifs
  · exact pow_ne_zero 2 h0
  · exact h0
  · exact one_ne_zero

theorem hinv_inj {t t' : ZMod 7} (ht : t ∈ petG) (ht' : t' ∈ petG) (h : P.hinv t = P.hinv t') :
    t = t' := by
  obtain ⟨h0, h1, h2⟩ := s5_rho_facts P.ρ_cube
  have d01 : P.ρ ^ 2 ≠ P.ρ := fun h => h0 ((mul_eq_zero.mp
    (show P.ρ * (P.ρ - 1) = 0 by linear_combination h)).resolve_right h1)
  have d02 : P.ρ ^ 2 ≠ 1 := fun h => (mul_eq_zero.mp
    (show (P.ρ - 1) * (P.ρ + 1) = 0 by linear_combination h)).elim h1 h2
  have d12 : P.ρ ≠ 1 := fun h => h1 (by linear_combination h)
  simp only [petG, Finset.mem_insert, Finset.mem_singleton] at ht ht'
  rcases ht with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
    simp only [show P.hinv 0 = P.ρ ^ 2 from rfl, show P.hinv 1 = P.ρ from rfl,
      show P.hinv 2 = 1 from rfl] at h <;>
    first | rfl | exact absurd h d01 | exact absurd h.symm d01 | exact absurd h d02 |
      exact absurd h.symm d02 | exact absurd h d12 | exact absurd h.symm d12

/-! ### 5.1 Block tools: direct consequences of the zero sums on the individual blocks -/

/-- Rows in `G` contain no parameter, so their low-end zero sums are linear equations in
`l = lowVec b`: `∑_k l_k · petCoef(g, τ k) = 0` for `g ∈ G` (from `strip_G`, `zs_low_iff`). -/
theorem zs_G_eq_low (hZ : P.ZeroSums) :
    ∀ g ∈ petG, ∑ k, lowVec P.b k * petCoef P.ρ g (P.τ k) = 0 := by
  intro g hg
  have hf : P.σ (P.σ.symm g) ∈ petG := by simpa using hg
  have := (P.zs_low_iff (P.σ.symm g)).mp (hZ (P.σ.symm g)).1
  rwa [P.strip_G hf, Equiv.apply_symm_apply] at this

/-- High-end zero sums of the rows in `G`: `∑_k n_k · petCoef(g, τ k)⁻¹ = 0` with `n = highVec b`,
`g ∈ G`. -/
theorem zs_G_eq_high (hZ : P.ZeroSums) :
    ∀ g ∈ petG, ∑ k, highVec P.b k * (petCoef P.ρ g (P.τ k))⁻¹ = 0 := by
  intro g hg
  have hf : P.σ (P.σ.symm g) ∈ petG := by simpa using hg
  have := (P.zs_high_iff (P.σ.symm g)).mp (hZ (P.σ.symm g)).2
  rwa [P.strip_G hf, Equiv.apply_symm_apply] at this

/-- The block `E` (`A × A` or `D × D`, coefficients `±1` times parameter powers): if the lowest
layer of a row of a pair is contained in the columns of the same pair, it is exactly these two
columns, and `b` has the same leading term at both (`red (b_k' / b_k) = 1`). -/
theorem zs_E_low {X : Finset (ZMod 7)} (hZ : P.ZeroSums) (hX : X = petA ∨ X = petD)
    {f : ZMod 7} (hf : P.σ f ∈ X) (hsub : lowSet (P.row f) ⊆ P.cols X) :
    lowSet (P.row f) = P.cols X ∧
      ∀ k ∈ P.cols X, ∀ k' ∈ P.cols X, red (P.b k' / P.b k) = 1 := by
  have hcX : (P.cols X).card = 2 := by
    rw [P.card_cols]; rcases hX with rfl | rfl <;> decide
  have h2 := two_le_card_lowSet (P.row_ne f) (hZ f).1
  have hL : lowSet (P.row f) = P.cols X := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hL, fun k hk k' hk' => ?_⟩
  by_cases hkk : k = k'
  · rw [hkk, div_self (P.hb k'), red_one]
  have hsum := (P.zs_low_iff f).mp (hZ f).1
  have hLs : lowSet (P.strip f) = P.cols X := by rw [P.lowSet_strip, hL]
  have hout : ∀ j, j ∉ P.cols X → lowVec (P.strip f) j = 0 := fun j hj => by
    by_contra hne; apply hj; rw [← hLs, ← vsupp_lowVec (P.strip_ne f)]; simp [vsupp, hne]
  have hpair : P.cols X = {k, k'} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> assumption
    · rw [hcX, Finset.card_pair hkk]
  rw [← Finset.sum_subset (Finset.subset_univ (P.cols X)) (fun j _ hj => by
    rw [hout j hj, zero_mul]), hpair, Finset.sum_pair hkk] at hsum
  have hτ : P.τ k ≠ P.τ k' := P.τ.injective.ne hkk
  rw [s5_E_coef P.ρ hX hf (P.mem_cols.mp hk) (P.mem_cols.mp hk') hτ] at hsum
  have hC := s5_petCoef_ne P.ρ_cube (P.σ f) (P.τ k)
  have heq : lowVec (P.strip f) k' = lowVec (P.strip f) k := by
    have : (lowVec (P.strip f) k - lowVec (P.strip f) k') * petCoef P.ρ (P.σ f) (P.τ k) = 0 := by
      linear_combination hsum
    exact ((sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hC))).symm
  have hk0 : lowVec (P.strip f) k ≠ 0 := by
    have : k ∈ vsupp (lowVec (P.strip f)) := by
      rw [vsupp_lowVec (P.strip_ne f), hLs]; exact hk
    simpa [vsupp] using this
  have hr := lowVec_ratio (P.strip_ne f) (hLs ▸ hk) (hLs ▸ hk')
  have hred : red (P.strip f k' / P.strip f k) = 1 := by
    have : lowVec (P.strip f) k * 1 = lowVec (P.strip f) k * red (P.strip f k' / P.strip f k) := by
      rw [mul_one, ← hr, heq]
    exact (mul_left_cancel₀ hk0 this).symm
  have hz : patZ (P.σ f) (P.τ k') = patZ (P.σ f) (P.τ k) := by
    have hk1 := P.mem_cols.mp hk; have hk2 := P.mem_cols.mp hk'
    rcases hX with rfl | rfl
    · rw [s5_patZ_A _ hf, s5_patZ_A _ hf, if_pos hk1, if_pos hk2]
    · rw [s5_patZ_D _ hf, s5_patZ_D _ hf, if_pos hk1, if_pos hk2]
  have e : P.strip f k' / P.strip f k = P.b k' / P.b k := by
    unfold strip; rw [hz]; have := zpow_ne_zero (patZ (P.σ f) (P.τ k)) P.hu'
    have := P.hb k; field_simp
  rwa [e] at hred

/-- The high-end version for the block `E`. -/
theorem zs_E_high {X : Finset (ZMod 7)} (hZ : P.ZeroSums) (hX : X = petA ∨ X = petD)
    {f : ZMod 7} (hf : P.σ f ∈ X) (hsub : highSet (P.row f) ⊆ P.cols X) :
    highSet (P.row f) = P.cols X ∧
      ∀ k ∈ P.cols X, ∀ k' ∈ P.cols X, red (P.b k' / P.b k) = 1 := by
  have hcX : (P.cols X).card = 2 := by
    rw [P.card_cols]; rcases hX with rfl | rfl <;> decide
  have h2 := two_le_card_highSet (P.row_ne f) (hZ f).2
  have hL : highSet (P.row f) = P.cols X := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hL, fun k hk k' hk' => ?_⟩
  by_cases hkk : k = k'
  · rw [hkk, div_self (P.hb k'), red_one]
  have hsum := (P.zs_high_iff f).mp (hZ f).2
  have hLs : highSet (P.strip f) = P.cols X := by rw [P.highSet_strip, hL]
  have hout : ∀ j, j ∉ P.cols X → highVec (P.strip f) j = 0 := fun j hj => by
    by_contra hne; apply hj; rw [← hLs, ← vsupp_highVec (P.strip_ne f)]; simp [vsupp, hne]
  have hpair : P.cols X = {k, k'} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> assumption
    · rw [hcX, Finset.card_pair hkk]
  rw [← Finset.sum_subset (Finset.subset_univ (P.cols X)) (fun j _ hj => by
    rw [hout j hj, zero_mul]), hpair, Finset.sum_pair hkk] at hsum
  have hτ : P.τ k ≠ P.τ k' := P.τ.injective.ne hkk
  rw [s5_E_coef P.ρ hX hf (P.mem_cols.mp hk) (P.mem_cols.mp hk') hτ, inv_neg] at hsum
  have hC := inv_ne_zero (s5_petCoef_ne P.ρ_cube (P.σ f) (P.τ k))
  have heq : highVec (P.strip f) k = highVec (P.strip f) k' := by
    have : (highVec (P.strip f) k - highVec (P.strip f) k') *
        (petCoef P.ρ (P.σ f) (P.τ k))⁻¹ = 0 := by linear_combination hsum
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hC)
  have hLi : lowSet (fun j => (P.strip f j)⁻¹) = P.cols X := by rw [s5_lowSet_inv, hLs]
  have hk0 : highVec (P.strip f) k' ≠ 0 := by
    have : k' ∈ vsupp (highVec (P.strip f)) := by
      rw [vsupp_highVec (P.strip_ne f), hLs]; exact hk'
    simpa [vsupp] using this
  have hr := lowVec_ratio (s5_inv_ne (P.strip_ne f)) (hLi ▸ hk') (hLi ▸ hk)
  have hred : red ((P.strip f k)⁻¹ / (P.strip f k')⁻¹) = 1 := by
    have : highVec (P.strip f) k' * 1 =
        highVec (P.strip f) k' * red ((P.strip f k)⁻¹ / (P.strip f k')⁻¹) := by
      rw [mul_one]; unfold highVec; rw [← hr]; exact heq.symm
    exact (mul_left_cancel₀ hk0 this).symm
  have hz : patZ (P.σ f) (P.τ k') = patZ (P.σ f) (P.τ k) := by
    have hk1 := P.mem_cols.mp hk; have hk2 := P.mem_cols.mp hk'
    rcases hX with rfl | rfl
    · rw [s5_patZ_A _ hf, s5_patZ_A _ hf, if_pos hk1, if_pos hk2]
    · rw [s5_patZ_D _ hf, s5_patZ_D _ hf, if_pos hk1, if_pos hk2]
  have e : (P.strip f k)⁻¹ / (P.strip f k')⁻¹ = P.b k' / P.b k := by
    unfold strip; rw [hz]; have := zpow_ne_zero (patZ (P.σ f) (P.τ k)) P.hu'
    have := P.hb k; have := P.hb k'; field_simp
  rwa [e] at hred

/-- The block `N` (`A × D` and `D × A`, with `N` and `N⁻` both invertible): if the lowest layers of
both rows of a pair are contained in the columns of the other pair, we get a contradiction. -/
theorem zs_N_low {X Y : Finset (ZMod 7)} (hZ : P.ZeroSums)
    (hXY : (X = petA ∧ Y = petD) ∨ (X = petD ∧ Y = petA))
    (hsub : ∀ f, P.σ f ∈ X → lowSet (P.row f) ⊆ P.cols Y) : False := by
  obtain ⟨x₁, x₂, y₁, y₂, hY, hx1, hsame, hy12, c11, c12, c21, c22⟩ :
      ∃ x₁ x₂ y₁ y₂ : ZMod 7, Y = {y₁, y₂} ∧ x₁ ∈ X ∧
        (∀ k, patZ x₂ k = patZ x₁ k) ∧ y₁ ≠ y₂ ∧
        petCoef P.ρ x₁ y₁ = P.ρ ^ 2 ∧ petCoef P.ρ x₁ y₂ = P.ρ ∧
        petCoef P.ρ x₂ y₁ = P.ρ ∧ petCoef P.ρ x₂ y₂ = P.ρ ^ 2 := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨3, 4, 5, 6, rfl, by decide, fun k => by revert k; decide, by decide,
        rfl, rfl, rfl, rfl⟩
    · exact ⟨5, 6, 3, 4, rfl, by decide, fun k => by revert k; decide, by decide,
        rfl, rfl, rfl, rfl⟩
  set f₁ := P.σ.symm x₁
  set f₂ := P.σ.symm x₂
  have hf₁ : P.σ f₁ = x₁ := by simp [f₁]
  have hf₂ : P.σ f₂ = x₂ := by simp [f₂]
  have hstrip : P.strip f₂ = P.strip f₁ := by
    funext k; unfold strip; rw [hf₁, hf₂, hsame]
  have hL := hsub f₁ (by rw [hf₁]; exact hx1)
  have hLs : lowSet (P.strip f₁) ⊆ P.cols Y := by rw [P.lowSet_strip]; exact hL
  have hout : ∀ j, j ∉ P.cols Y → lowVec (P.strip f₁) j = 0 := fun j hj => by
    by_contra hne; apply hj; apply hLs
    rw [← vsupp_lowVec (P.strip_ne f₁)]; simp [vsupp, hne]
  have hcolsY : P.cols Y = {P.τ.symm y₁, P.τ.symm y₂} := by
    ext k; rw [P.mem_cols, hY]; simp [Equiv.eq_symm_apply]
  have hne : P.τ.symm y₁ ≠ P.τ.symm y₂ := P.τ.symm.injective.ne hy12
  have hsum : ∀ g, ∑ k, lowVec (P.strip f₁) k * petCoef P.ρ g (P.τ k) =
      lowVec (P.strip f₁) (P.τ.symm y₁) * petCoef P.ρ g y₁ +
        lowVec (P.strip f₁) (P.τ.symm y₂) * petCoef P.ρ g y₂ := by
    intro g
    rw [← Finset.sum_subset (Finset.subset_univ (P.cols Y)) (fun j _ hj => by
      rw [hout j hj, zero_mul]), hcolsY, Finset.sum_pair hne]
    simp
  have e1 := (P.zs_low_iff f₁).mp (hZ f₁).1
  have e2 := (P.zs_low_iff f₂).mp (hZ f₂).1
  rw [hf₁, hsum, c11, c12] at e1
  rw [hf₂, hstrip, hsum, c21, c22] at e2
  obtain ⟨ha, hb⟩ := s5_solve2 P.ρ_cube e1 e2
  apply lowVec_ne_zero (P.strip_ne f₁)
  funext k
  by_cases hk : k ∈ P.cols Y
  · rw [hcolsY] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ha
    · exact hb
  · exact hout k hk

/-- The high-end version for the block `N`. -/
theorem zs_N_high {X Y : Finset (ZMod 7)} (hZ : P.ZeroSums)
    (hXY : (X = petA ∧ Y = petD) ∨ (X = petD ∧ Y = petA))
    (hsub : ∀ f, P.σ f ∈ X → highSet (P.row f) ⊆ P.cols Y) : False := by
  obtain ⟨x₁, x₂, y₁, y₂, hY, hx1, hsame, hy12, c11, c12, c21, c22⟩ :
      ∃ x₁ x₂ y₁ y₂ : ZMod 7, Y = {y₁, y₂} ∧ x₁ ∈ X ∧
        (∀ k, patZ x₂ k = patZ x₁ k) ∧ y₁ ≠ y₂ ∧
        petCoef P.ρ x₁ y₁ = P.ρ ^ 2 ∧ petCoef P.ρ x₁ y₂ = P.ρ ∧
        petCoef P.ρ x₂ y₁ = P.ρ ∧ petCoef P.ρ x₂ y₂ = P.ρ ^ 2 := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨3, 4, 5, 6, rfl, by decide, fun k => by revert k; decide, by decide,
        rfl, rfl, rfl, rfl⟩
    · exact ⟨5, 6, 3, 4, rfl, by decide, fun k => by revert k; decide, by decide,
        rfl, rfl, rfl, rfl⟩
  set f₁ := P.σ.symm x₁
  set f₂ := P.σ.symm x₂
  have hf₁ : P.σ f₁ = x₁ := by simp [f₁]
  have hf₂ : P.σ f₂ = x₂ := by simp [f₂]
  have hstrip : P.strip f₂ = P.strip f₁ := by
    funext k; unfold strip; rw [hf₁, hf₂, hsame]
  have hL := hsub f₁ (by rw [hf₁]; exact hx1)
  have hLs : highSet (P.strip f₁) ⊆ P.cols Y := by rw [P.highSet_strip]; exact hL
  have hout : ∀ j, j ∉ P.cols Y → highVec (P.strip f₁) j = 0 := fun j hj => by
    by_contra hne; apply hj; apply hLs
    rw [← vsupp_highVec (P.strip_ne f₁)]; simp [vsupp, hne]
  have hcolsY : P.cols Y = {P.τ.symm y₁, P.τ.symm y₂} := by
    ext k; rw [P.mem_cols, hY]; simp [Equiv.eq_symm_apply]
  have hne : P.τ.symm y₁ ≠ P.τ.symm y₂ := P.τ.symm.injective.ne hy12
  have hsum : ∀ g, ∑ k, highVec (P.strip f₁) k * (petCoef P.ρ g (P.τ k))⁻¹ =
      highVec (P.strip f₁) (P.τ.symm y₁) * (petCoef P.ρ g y₁)⁻¹ +
        highVec (P.strip f₁) (P.τ.symm y₂) * (petCoef P.ρ g y₂)⁻¹ := by
    intro g
    rw [← Finset.sum_subset (Finset.subset_univ (P.cols Y)) (fun j _ hj => by
      rw [hout j hj, zero_mul]), hcolsY, Finset.sum_pair hne]
    simp
  have e1 := (P.zs_high_iff f₁).mp (hZ f₁).2
  have e2 := (P.zs_high_iff f₂).mp (hZ f₂).2
  rw [hf₁, hsum, c11, c12] at e1
  rw [hf₂, hstrip, hsum, c21, c22] at e2
  obtain ⟨ha, hb⟩ := s5_solve2_inv P.ρ_cube e1 e2
  apply highVec_ne_zero (P.strip_ne f₁)
  funext k
  by_cases hk : k ∈ P.cols Y
  · rw [hcolsY] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ha
    · exact hb
  · exact hout k hk

/-- "Difference of two rows": if two rows of the same block have the same lowest layer `S`, and
their residual coefficients agree on `S` except at one point `k₀`, where they differ, then
subtracting the two zero-sum equations gives a contradiction (§2.1 of
`notes/petrescu-deep-alignment.md`, the paragraph on `u + a = X`; §2.2, the paragraph on
`X > a`). -/
theorem zs_diff_low (hZ : P.ZeroSums) {f f' : ZMod 7}
    (hS : lowSet (P.row f) = lowSet (P.row f')) {k₀ : ZMod 7} (hk₀ : k₀ ∈ lowSet (P.row f))
    (hagree : ∀ k ∈ lowSet (P.row f), k ≠ k₀ →
      petCoef P.ρ (P.σ f) (P.τ k) = petCoef P.ρ (P.σ f') (P.τ k))
    (hdiff : petCoef P.ρ (P.σ f) (P.τ k₀) ≠ petCoef P.ρ (P.σ f') (P.τ k₀)) : False := by
  obtain ⟨w, e, e', he, he', hw, hk⟩ := P.lowVec_common_factor hS
  set L := lowSet (P.row f)
  have hout : ∀ g j, j ∉ lowSet (P.row g) → lowVec (P.row g) j = 0 := fun g j hj => by
    by_contra hne; apply hj; rw [← vsupp_lowVec (P.row_ne g)]; simp [vsupp, hne]
  have s1 : e * ∑ j ∈ L, w j * petCoef P.ρ (P.σ f) (P.τ j) = 0 := by
    rw [← (hZ f).1, ← Finset.sum_subset (Finset.subset_univ L) (fun j _ hj => hout f j hj),
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => by rw [(hk j hj).1]; ring)
  have s2 : e' * ∑ j ∈ L, w j * petCoef P.ρ (P.σ f') (P.τ j) = 0 := by
    rw [← (hZ f').1, ← Finset.sum_subset (Finset.subset_univ L) (fun j _ hj => hout f' j
      (by rw [← hS]; exact hj)), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => by rw [(hk j hj).2]; ring)
  have t1 := (mul_eq_zero.mp s1).resolve_left he
  have t2 := (mul_eq_zero.mp s2).resolve_left he'
  have hd : ∑ j ∈ L, w j * (petCoef P.ρ (P.σ f) (P.τ j) - petCoef P.ρ (P.σ f') (P.τ j)) =
      w k₀ * (petCoef P.ρ (P.σ f) (P.τ k₀) - petCoef P.ρ (P.σ f') (P.τ k₀)) := by
    refine Finset.sum_eq_single_of_mem k₀ hk₀ (fun j hj hne => ?_)
    rw [hagree j hj hne, sub_self, mul_zero]
  have : w k₀ * (petCoef P.ρ (P.σ f) (P.τ k₀) - petCoef P.ρ (P.σ f') (P.τ k₀)) = 0 := by
    rw [← hd]; simp only [mul_sub, Finset.sum_sub_distrib, t1, t2, sub_zero]
  rcases mul_eq_zero.mp this with h | h
  · exact hw k₀ hk₀ h
  · exact hdiff (sub_eq_zero.mp h)

/-- The high-end version of the "difference of two rows". -/
theorem zs_diff_high (hZ : P.ZeroSums) {f f' : ZMod 7}
    (hS : highSet (P.row f) = highSet (P.row f')) {k₀ : ZMod 7} (hk₀ : k₀ ∈ highSet (P.row f))
    (hagree : ∀ k ∈ highSet (P.row f), k ≠ k₀ →
      petCoef P.ρ (P.σ f) (P.τ k) = petCoef P.ρ (P.σ f') (P.τ k))
    (hdiff : petCoef P.ρ (P.σ f) (P.τ k₀) ≠ petCoef P.ρ (P.σ f') (P.τ k₀)) : False := by
  obtain ⟨w, e, e', he, he', hw, hk⟩ := P.highVec_common_factor hS
  set L := highSet (P.row f)
  have hout : ∀ g j, j ∉ highSet (P.row g) → highVec (P.row g) j = 0 := fun g j hj => by
    by_contra hne; apply hj; rw [← vsupp_highVec (P.row_ne g)]; simp [vsupp, hne]
  have s1 : e * ∑ j ∈ L, w j * (petCoef P.ρ (P.σ f) (P.τ j))⁻¹ = 0 := by
    rw [← (hZ f).2, ← Finset.sum_subset (Finset.subset_univ L) (fun j _ hj => hout f j hj),
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => by rw [(hk j hj).1]; ring)
  have s2 : e' * ∑ j ∈ L, w j * (petCoef P.ρ (P.σ f') (P.τ j))⁻¹ = 0 := by
    rw [← (hZ f').2, ← Finset.sum_subset (Finset.subset_univ L) (fun j _ hj => hout f' j
      (by rw [← hS]; exact hj)), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => by rw [(hk j hj).2]; ring)
  have t1 := (mul_eq_zero.mp s1).resolve_left he
  have t2 := (mul_eq_zero.mp s2).resolve_left he'
  have hd : ∑ j ∈ L, w j * ((petCoef P.ρ (P.σ f) (P.τ j))⁻¹ - (petCoef P.ρ (P.σ f') (P.τ j))⁻¹) =
      w k₀ * ((petCoef P.ρ (P.σ f) (P.τ k₀))⁻¹ - (petCoef P.ρ (P.σ f') (P.τ k₀))⁻¹) := by
    refine Finset.sum_eq_single_of_mem k₀ hk₀ (fun j hj hne => ?_)
    rw [hagree j hj hne, sub_self, mul_zero]
  have : w k₀ * ((petCoef P.ρ (P.σ f) (P.τ k₀))⁻¹ - (petCoef P.ρ (P.σ f') (P.τ k₀))⁻¹) = 0 := by
    rw [← hd]; simp only [mul_sub, Finset.sum_sub_distrib, t1, t2, sub_zero]
  rcases mul_eq_zero.mp this with h | h
  · exact hw k₀ hk₀ h
  · exact hdiff (inv_injective (sub_eq_zero.mp h))

/-! ### 5.2 Classification of column potentials (equation (1) of §2 of
`notes/petrescu-deep-alignment.md`) -/

/-- First part of equation (2): from `zs_G_eq_low` and `M 1 = h`, `M h⁻ = 1` we get
`l_G = -λ 1 - μ h⁻`. This needs `M` to be invertible: `det M ≡ 6 (mod 7)` when `ρ = 4`, whereas
`det M ≡ 0` when `ρ = 2`; this is one reason why §2 of `notes/petrescu-deep-alignment.md` first
normalizes to `r ≡ 4`. -/
theorem zs_G_low (hZ : P.ZeroSums) (hρ : P.ρ = 4) :
    ∀ k ∈ P.cols petG, lowVec P.b k = -P.lam - P.mu * P.hinv (P.τ k) := by
  have h7 : (7 : k7) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
  have hG := P.zs_G_eq_low hZ
  have hexp : ∀ g, ∑ k, lowVec P.b k * petCoef P.ρ g (P.τ k) =
      lowVec P.b (P.τ.symm 0) * petCoef P.ρ g 0 + lowVec P.b (P.τ.symm 1) * petCoef P.ρ g 1 +
      lowVec P.b (P.τ.symm 2) * petCoef P.ρ g 2 + lowVec P.b (P.τ.symm 3) * petCoef P.ρ g 3 +
      lowVec P.b (P.τ.symm 4) * petCoef P.ρ g 4 + lowVec P.b (P.τ.symm 5) * petCoef P.ρ g 5 +
      lowVec P.b (P.τ.symm 6) * petCoef P.ρ g 6 := fun g => by
    rw [s5_sum_tau P.τ]; simp only [Equiv.apply_symm_apply]
  have E0 := hG 0 (by decide)
  have E1 := hG 1 (by decide)
  have E2 := hG 2 (by decide)
  rw [hexp] at E0 E1 E2
  simp only [show petCoef P.ρ 0 0 = -1 from rfl, show petCoef P.ρ 0 1 = P.ρ from rfl, show petCoef P.ρ 0 2 = 1 from rfl, show petCoef P.ρ 0 3 = P.ρ from rfl, show petCoef P.ρ 0 4 = P.ρ from rfl, show petCoef P.ρ 0 5 = 1 from rfl, show petCoef P.ρ 0 6 = 1 from rfl, show petCoef P.ρ 1 0 = P.ρ from rfl, show petCoef P.ρ 1 1 = -P.ρ from rfl, show petCoef P.ρ 1 2 = P.ρ ^ 2 from rfl, show petCoef P.ρ 1 3 = P.ρ ^ 2 from rfl, show petCoef P.ρ 1 4 = P.ρ ^ 2 from rfl, show petCoef P.ρ 1 5 = 1 from rfl, show petCoef P.ρ 1 6 = 1 from rfl, show petCoef P.ρ 2 0 = 1 from rfl, show petCoef P.ρ 2 1 = P.ρ ^ 2 from rfl, show petCoef P.ρ 2 2 = -P.ρ ^ 2 from rfl, show petCoef P.ρ 2 3 = 1 from rfl, show petCoef P.ρ 2 4 = 1 from rfl, show petCoef P.ρ 2 5 = 1 from rfl, show petCoef P.ρ 2 6 = 1 from rfl] at E0 E1 E2
  rw [hρ] at E0 E1 E2
  have hlam : P.lam = lowVec P.b (P.τ.symm 3) + lowVec P.b (P.τ.symm 4) := by
    rw [lam, P.cols_eq_pair 3 4 petA rfl, Finset.sum_pair (P.τ.symm.injective.ne (by decide))]
  have hmu : P.mu = lowVec P.b (P.τ.symm 5) + lowVec P.b (P.τ.symm 6) := by
    rw [mu, P.cols_eq_pair 5 6 petD rfl, Finset.sum_pair (P.τ.symm.injective.ne (by decide))]
  intro k hk
  rw [P.mem_cols] at hk
  have hkt : k = P.τ.symm (P.τ k) := by simp
  rw [hlam, hmu]
  have ht : P.τ k = 0 ∨ P.τ k = 1 ∨ P.τ k = 2 := by
    simpa [petG] using hk
  rcases ht with ht | ht | ht <;> rw [hkt, ht] <;> simp only [Equiv.apply_symm_apply]
  · rw [show P.hinv 0 = P.ρ ^ 2 from rfl, hρ]
    linear_combination 3 * E0 + 4 * E1 + 2 * E2 + ((-2) * lowVec P.b (P.τ.symm 0) + (-4) * lowVec P.b (P.τ.symm 1) + (-5) * lowVec P.b (P.τ.symm 2) + (-11) * lowVec P.b (P.τ.symm 3) + (-11) * lowVec P.b (P.τ.symm 4) + (1) * lowVec P.b (P.τ.symm 5) + (1) * lowVec P.b (P.τ.symm 6)) * h7
  · rw [show P.hinv 1 = P.ρ from rfl, hρ]
    linear_combination 4 * E0 + 6 * E1 + 1 * E2 + ((-3) * lowVec P.b (P.τ.symm 0) + (-1) * lowVec P.b (P.τ.symm 1) + (-12) * lowVec P.b (P.τ.symm 2) + (-16) * lowVec P.b (P.τ.symm 3) + (-16) * lowVec P.b (P.τ.symm 4) + (-1) * lowVec P.b (P.τ.symm 5) + (-1) * lowVec P.b (P.τ.symm 6)) * h7
  · rw [show P.hinv 2 = 1 from rfl]
    linear_combination 2 * E0 + 1 * E1 + 5 * E2 + ((-1) * lowVec P.b (P.τ.symm 0) + (-12) * lowVec P.b (P.τ.symm 1) + (9) * lowVec P.b (P.τ.symm 2) + (-4) * lowVec P.b (P.τ.symm 3) + (-4) * lowVec P.b (P.τ.symm 4) + (-1) * lowVec P.b (P.τ.symm 5) + (-1) * lowVec P.b (P.τ.symm 6)) * h7

/-- Last two parts of equation (2): from `zs_G_eq_high` and `(M⁻)_ij = (h_i⁻¹ + h_j⁻¹)/3` (valid
only for `ρ = 4`) we get `∑ n_G = -3 ∑ n_A` and `∑ h⁻ n_G = -3 ∑ n_D`. -/
theorem zs_G_high (hZ : P.ZeroSums) (hρ : P.ρ = 4) :
    ∑ k ∈ P.cols petG, highVec P.b k = -3 * ∑ k ∈ P.cols petA, highVec P.b k ∧
      ∑ k ∈ P.cols petG, P.hinv (P.τ k) * highVec P.b k =
        -3 * ∑ k ∈ P.cols petD, highVec P.b k := by
  have h7 : (7 : k7) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
  have hG := P.zs_G_eq_high hZ
  have hexp : ∀ g, ∑ k, highVec P.b k * (petCoef P.ρ g (P.τ k))⁻¹ =
      highVec P.b (P.τ.symm 0) * (petCoef P.ρ g 0)⁻¹ +
      highVec P.b (P.τ.symm 1) * (petCoef P.ρ g 1)⁻¹ +
      highVec P.b (P.τ.symm 2) * (petCoef P.ρ g 2)⁻¹ +
      highVec P.b (P.τ.symm 3) * (petCoef P.ρ g 3)⁻¹ +
      highVec P.b (P.τ.symm 4) * (petCoef P.ρ g 4)⁻¹ +
      highVec P.b (P.τ.symm 5) * (petCoef P.ρ g 5)⁻¹ +
      highVec P.b (P.τ.symm 6) * (petCoef P.ρ g 6)⁻¹ := fun g => by
    rw [s5_sum_tau P.τ]; simp only [Equiv.apply_symm_apply]
  have i00 : (petCoef P.ρ 0 0)⁻¹ = (-1 : k7) := by
    rw [show petCoef P.ρ 0 0 = -1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i01 : (petCoef P.ρ 0 1)⁻¹ = (2 : k7) := by
    rw [show petCoef P.ρ 0 1 = P.ρ from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (1 : k7) * h7)
  have i02 : (petCoef P.ρ 0 2)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 0 2 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i03 : (petCoef P.ρ 0 3)⁻¹ = (2 : k7) := by
    rw [show petCoef P.ρ 0 3 = P.ρ from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (1 : k7) * h7)
  have i04 : (petCoef P.ρ 0 4)⁻¹ = (2 : k7) := by
    rw [show petCoef P.ρ 0 4 = P.ρ from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (1 : k7) * h7)
  have i05 : (petCoef P.ρ 0 5)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 0 5 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i06 : (petCoef P.ρ 0 6)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 0 6 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i10 : (petCoef P.ρ 1 0)⁻¹ = (2 : k7) := by
    rw [show petCoef P.ρ 1 0 = P.ρ from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (1 : k7) * h7)
  have i11 : (petCoef P.ρ 1 1)⁻¹ = (-2 : k7) := by
    rw [show petCoef P.ρ 1 1 = -P.ρ from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (1 : k7) * h7)
  have i12 : (petCoef P.ρ 1 2)⁻¹ = (-3 : k7) := by
    rw [show petCoef P.ρ 1 2 = P.ρ ^ 2 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (-7 : k7) * h7)
  have i13 : (petCoef P.ρ 1 3)⁻¹ = (-3 : k7) := by
    rw [show petCoef P.ρ 1 3 = P.ρ ^ 2 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (-7 : k7) * h7)
  have i14 : (petCoef P.ρ 1 4)⁻¹ = (-3 : k7) := by
    rw [show petCoef P.ρ 1 4 = P.ρ ^ 2 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (-7 : k7) * h7)
  have i15 : (petCoef P.ρ 1 5)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 1 5 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i16 : (petCoef P.ρ 1 6)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 1 6 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i20 : (petCoef P.ρ 2 0)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 2 0 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i21 : (petCoef P.ρ 2 1)⁻¹ = (-3 : k7) := by
    rw [show petCoef P.ρ 2 1 = P.ρ ^ 2 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (-7 : k7) * h7)
  have i22 : (petCoef P.ρ 2 2)⁻¹ = (3 : k7) := by
    rw [show petCoef P.ρ 2 2 = -P.ρ ^ 2 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (-7 : k7) * h7)
  have i23 : (petCoef P.ρ 2 3)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 2 3 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i24 : (petCoef P.ρ 2 4)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 2 4 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i25 : (petCoef P.ρ 2 5)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 2 5 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have i26 : (petCoef P.ρ 2 6)⁻¹ = (1 : k7) := by
    rw [show petCoef P.ρ 2 6 = 1 from rfl]
    try rw [hρ]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (0 : k7) * h7)
  have E0 := hG 0 (by decide)
  have E1 := hG 1 (by decide)
  have E2 := hG 2 (by decide)
  rw [hexp, i00, i01, i02, i03, i04, i05, i06] at E0
  rw [hexp, i10, i11, i12, i13, i14, i15, i16] at E1
  rw [hexp, i20, i21, i22, i23, i24, i25, i26] at E2
  have hGs : ∀ F : ZMod 7 → k7, ∑ k ∈ P.cols petG, F k =
      F (P.τ.symm 0) + F (P.τ.symm 1) + F (P.τ.symm 2) := by
    intro F
    have : P.cols petG = {P.τ.symm 0, P.τ.symm 1, P.τ.symm 2} := by
      ext k; rw [P.mem_cols]; simp [petG, Equiv.eq_symm_apply]
    rw [this, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton,
      EmbeddingLike.apply_eq_iff_eq]; decide),
      Finset.sum_pair (P.τ.symm.injective.ne (by decide))]
    ring
  rw [hGs, hGs, P.cols_eq_pair 3 4 petA rfl, Finset.sum_pair (P.τ.symm.injective.ne (by decide)),
    P.cols_eq_pair 5 6 petD rfl, Finset.sum_pair (P.τ.symm.injective.ne (by decide))]
  simp only [Equiv.apply_symm_apply, show P.hinv 0 = P.ρ ^ 2 from rfl,
    show P.hinv 1 = P.ρ from rfl, show P.hinv 2 = 1 from rfl, hρ]
  constructor
  · linear_combination 0 * E0 + 1 * E1 + 6 * E2 + ((-1) * highVec P.b (P.τ.symm 0) + (3) * highVec P.b (P.τ.symm 1) + (-2) * highVec P.b (P.τ.symm 2) + (0) * highVec P.b (P.τ.symm 3) + (0) * highVec P.b (P.τ.symm 4) + (-1) * highVec P.b (P.τ.symm 5) + (-1) * highVec P.b (P.τ.symm 6)) * h7
  · linear_combination 0 * E0 + 6 * E1 + 4 * E2 + ((0) * highVec P.b (P.τ.symm 0) + (4) * highVec P.b (P.τ.symm 1) + (1) * highVec P.b (P.τ.symm 2) + (2) * highVec P.b (P.τ.symm 3) + (2) * highVec P.b (P.τ.symm 4) + (-1) * highVec P.b (P.τ.symm 5) + (-1) * highVec P.b (P.τ.symm 6)) * h7

/-- "If the lowest layer meets `D`, then the lowest layers of the two `D` rows lie only in `D`; by
the block `E` both points belong to it and the two values of `l_D` are equal, so `μ ≠ 0`." -/
theorem zs_bot_D (hZ : P.ZeroSums) (h : ¬ Disjoint (lowSet P.b) (P.cols petD)) :
    P.cols petD ⊆ lowSet P.b ∧ P.mu ≠ 0 := by
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨k₀, hk₀L, hk₀D⟩ := h
  have hpar := P.par_pos
  set f := P.σ.symm 5
  have hf : P.σ f ∈ petD := by simp [f, petD]
  have hk0v := P.mem_lowSet_iff.mp hk₀L
  have hsub : lowSet (P.row f) ⊆ P.cols petD := by
    intro k hk
    rw [s5_mem_lowSet] at hk
    rw [P.mem_cols]
    by_contra hkD
    have e := hk k₀
    rw [P.val_row_D hf, P.val_row_D hf, if_neg hkD, if_pos (P.mem_cols.mp hk₀D), hk0v] at e
    have := vmin_le_val P.b k
    linarith
  obtain ⟨hL, hred⟩ := P.zs_E_low hZ (Or.inr rfl) hf hsub
  have hDsub : P.cols petD ⊆ lowSet P.b := by
    intro k hk
    rw [P.mem_lowSet_iff]
    have hkL : k ∈ lowSet (P.row f) := by rw [hL]; exact hk
    have hk0L : k₀ ∈ lowSet (P.row f) := by rw [hL]; exact hk₀D
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hkL hk0L
    rw [P.val_row_D hf, if_pos (P.mem_cols.mp hk)] at hkL
    rw [P.val_row_D hf, if_pos (P.mem_cols.mp hk₀D), hk0v] at hk0L
    linarith
  refine ⟨hDsub, ?_⟩
  have hne : P.τ.symm 5 ≠ P.τ.symm 6 := P.τ.symm.injective.ne (by decide)
  have h5 : P.τ.symm 5 ∈ P.cols petD := by rw [P.mem_cols]; simp [petD]
  have h6 : P.τ.symm 6 ∈ P.cols petD := by rw [P.mem_cols]; simp [petD]
  have hmu : P.mu = lowVec P.b (P.τ.symm 5) + lowVec P.b (P.τ.symm 6) := by
    rw [mu, P.cols_eq_pair 5 6 petD rfl, Finset.sum_pair hne]
  have hr := lowVec_ratio P.hb (hDsub h5) (hDsub h6)
  rw [hred _ h5 _ h6, mul_one] at hr
  rw [hmu, hr, ← two_mul]
  exact mul_ne_zero ld_two_ne_zero ((P.lowVec_ne_iff _).mpr (hDsub h5))

/-- Dually: if the highest layer meets `A`, it contains all of `A` and the two values of `n_A` are
equal (with nonzero sum). -/
theorem zs_top_A (hZ : P.ZeroSums) (h : ¬ Disjoint (highSet P.b) (P.cols petA)) :
    P.cols petA ⊆ highSet P.b ∧ ∑ k ∈ P.cols petA, highVec P.b k ≠ 0 := by
  set f := P.σ.symm 3
  have hf : P.σ f ∈ petA := by simp [f, petA]
  have hsub := P.highSet_row_A_sub hf h
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨k₀, hk₀H, hk₀A⟩ := h
  have hk0v := P.mem_highSet_iff.mp hk₀H
  obtain ⟨hL, hred⟩ := P.zs_E_high hZ (Or.inl rfl) hf hsub
  have hAsub : P.cols petA ⊆ highSet P.b := by
    intro k hk
    rw [P.mem_highSet_iff]
    have hkL : k ∈ highSet (P.row f) := by rw [hL]; exact hk
    have hk0L : k₀ ∈ highSet (P.row f) := by rw [hL]; exact hk₀A
    simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and] at hkL hk0L
    rw [P.val_row_A hf, if_pos (P.mem_cols.mp hk)] at hkL
    rw [P.val_row_A hf, if_pos (P.mem_cols.mp hk₀A), hk0v] at hk0L
    linarith
  refine ⟨hAsub, ?_⟩
  have hne : P.τ.symm 3 ≠ P.τ.symm 4 := P.τ.symm.injective.ne (by decide)
  have h3 : P.τ.symm 3 ∈ P.cols petA := by rw [P.mem_cols]; simp [petA]
  have h4 : P.τ.symm 4 ∈ P.cols petA := by rw [P.mem_cols]; simp [petA]
  rw [P.cols_eq_pair 3 4 petA rfl, Finset.sum_pair hne]
  have hLi : ∀ k ∈ P.cols petA, k ∈ lowSet (fun j => (P.b j)⁻¹) := fun k hk => by
    rw [s5_lowSet_inv]; exact hAsub hk
  have hr := lowVec_ratio (s5_inv_ne P.hb) (hLi _ h3) (hLi _ h4)
  have e : (P.b (P.τ.symm 4))⁻¹ / (P.b (P.τ.symm 3))⁻¹ = P.b (P.τ.symm 3) / P.b (P.τ.symm 4) := by
    have := P.hb (P.τ.symm 3); have := P.hb (P.τ.symm 4); field_simp
  rw [e, hred _ h4 _ h3, mul_one] at hr
  change highVec P.b (P.τ.symm 4) = highVec P.b (P.τ.symm 3) at hr
  rw [hr, ← two_mul]
  exact mul_ne_zero ld_two_ne_zero ((P.highVec_ne_iff _).mpr (hAsub h3))

/-- The valuations of the rows in `G` are exactly `U`, and their zero sums of leading terms force
the lowest and highest layers to have at least two points each. -/
theorem zs_card_two (hZ : P.ZeroSums) :
    2 ≤ (lowSet P.b).card ∧ 2 ≤ (highSet P.b).card := by
  set f := P.σ.symm 0
  have hf : P.σ f ∈ petG := by simp [f, petG]
  have hL : lowSet (P.row f) = lowSet P.b := lowSet_of_val_eq (P.val_row_G hf)
  have hH : highSet (P.row f) = highSet P.b := highSet_of_val_eq (P.val_row_G hf)
  exact ⟨hL ▸ two_le_card_lowSet (P.row_ne f) (hZ f).1,
    hH ▸ two_le_card_highSet (P.row_ne f) (hZ f).2⟩

/-- "Hence the highest layer avoids `A`" (§2 of `notes/ppd-leading-terms.md` supplies the case
`μ = 0`). -/
theorem zs_top_avoid_A (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b) :
    Disjoint (highSet P.b) (P.cols petA) := by
  by_contra h
  obtain ⟨hAsub, hsumA⟩ := P.zs_top_A hZ h
  have hdisj := disjoint_lowSet_highSet hX
  have hlA : ∀ k ∈ P.cols petA, lowVec P.b k = 0 := fun k hk => by
    by_contra hne
    exact Finset.disjoint_left.mp hdisj ((P.lowVec_ne_iff k).mp hne) (hAsub hk)
  have hlam : P.lam = 0 := Finset.sum_eq_zero hlA
  have hGl := P.zs_G_low hZ hρ
  by_cases hμ : P.mu = 0
  · have hsubD : lowSet P.b ⊆ P.cols petD := by
      intro k hk
      have hl := (P.lowVec_ne_iff k).mpr hk
      rw [P.mem_cols]
      rcases pet_groups (P.τ k) with h1 | h1 | h1
      · exfalso; apply hl; rw [hGl k (P.mem_cols.mpr h1), hlam, hμ]; ring
      · exfalso; exact hl (hlA k (P.mem_cols.mpr h1))
      · exact h1
    obtain ⟨k, hk⟩ : (lowSet P.b).Nonempty := by
      have := (P.zs_card_two hZ).1; exact Finset.card_pos.mp (by omega)
    exact (P.zs_bot_D hZ (Finset.not_disjoint_iff.mpr ⟨k, hk, hsubD hk⟩)).2 hμ
  · have hnG : ∑ k ∈ P.cols petG, highVec P.b k = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      by_contra hne
      have hkH := (P.highVec_ne_iff k).mp hne
      have hl : lowVec P.b k ≠ 0 := by
        rw [hGl k hk, hlam, neg_zero, zero_sub, neg_ne_zero]
        exact mul_ne_zero hμ (P.hinv_ne _)
      exact Finset.disjoint_left.mp hdisj ((P.lowVec_ne_iff k).mp hl) hkH
    have h1 := (P.zs_G_high hZ hρ).1
    rw [hnG] at h1
    have h3 : (3 : k7) ≠ 0 := by exact_mod_cast s5_k7_ne 3 (by decide)
    exact hsumA (by
      have : (3 : k7) * ∑ k ∈ P.cols petA, highVec P.b k = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left h3)

/-- "Hence the lowest layer also avoids `D`" (when `μ ≠ 0`, `l_G` is nonzero in at least two
places, leaving at most one point for the highest layer). -/
theorem zs_bot_avoid_D (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b) :
    Disjoint (lowSet P.b) (P.cols petD) := by
  by_contra h
  obtain ⟨hDsub, hμ⟩ := P.zs_bot_D hZ h
  have hdisj := disjoint_lowSet_highSet hX
  have htopA := P.zs_top_avoid_A hZ hρ hX
  have hGl := P.zs_G_low hZ hρ
  have hsub : highSet P.b ⊆ P.cols petG \ lowSet P.b := by
    intro k hk
    rw [Finset.mem_sdiff, P.mem_cols]
    refine ⟨?_, fun hL => Finset.disjoint_left.mp hdisj hL hk⟩
    rcases pet_groups (P.τ k) with h1 | h1 | h1
    · exact h1
    · exact absurd (P.mem_cols.mpr h1) (Finset.disjoint_left.mp htopA hk)
    · exact absurd (hDsub (P.mem_cols.mpr h1)) (fun hL => Finset.disjoint_left.mp hdisj hL hk)
  have hle : (P.cols petG \ lowSet P.b).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk k' hk'
    rw [Finset.mem_sdiff] at hk hk'
    have e1 : lowVec P.b k = 0 := by by_contra hne; exact hk.2 ((P.lowVec_ne_iff k).mp hne)
    have e2 : lowVec P.b k' = 0 := by by_contra hne; exact hk'.2 ((P.lowVec_ne_iff k').mp hne)
    rw [hGl k hk.1] at e1
    rw [hGl k' hk'.1] at e2
    have : P.mu * (P.hinv (P.τ k) - P.hinv (P.τ k')) = 0 := by linear_combination e2 - e1
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hμ)
    exact P.τ.injective (P.hinv_inj (P.mem_cols.mp hk.1) (P.mem_cols.mp hk'.1) hh)
  have := (P.zs_card_two hZ).2
  have := Finset.card_le_card hsub
  omega

/-- §2.1 (`λ ≠ 0`): all of `G` lies in the lowest layer, the highest layer is exactly the two
points of `D`, and `∑ n_D = 0`. -/
theorem zs_lam_ne_sets (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam ≠ 0) :
    P.cols petG ⊆ lowSet P.b ∧ highSet P.b = P.cols petD ∧
      ∑ k ∈ P.cols petD, highVec P.b k = 0 := by
  have hdisj := disjoint_lowSet_highSet hX
  have hbotD := P.zs_bot_avoid_D hZ hρ hX
  have htopA := P.zs_top_avoid_A hZ hρ hX
  have hμ : P.mu = 0 := Finset.sum_eq_zero (fun k hk => by
    by_contra hne; exact Finset.disjoint_left.mp hbotD ((P.lowVec_ne_iff k).mp hne) hk)
  have hGl := P.zs_G_low hZ hρ
  have hG : P.cols petG ⊆ lowSet P.b := fun k hk => by
    rw [← P.lowVec_ne_iff, hGl k hk, hμ, zero_mul, sub_zero, neg_ne_zero]; exact hl
  have hHD : highSet P.b ⊆ P.cols petD := by
    intro k hk
    rw [P.mem_cols]
    rcases pet_groups (P.τ k) with h1 | h1 | h1
    · exact absurd (hG (P.mem_cols.mpr h1)) (fun hL => Finset.disjoint_left.mp hdisj hL hk)
    · exact absurd (P.mem_cols.mpr h1) (Finset.disjoint_left.mp htopA hk)
    · exact h1
  have hH : highSet P.b = P.cols petD := by
    apply Finset.eq_of_subset_of_card_le hHD
    rw [P.card_cols, show petD.card = 2 by decide]
    exact (P.zs_card_two hZ).2
  refine ⟨hG, hH, ?_⟩
  have hnG : ∑ k ∈ P.cols petG, P.hinv (P.τ k) * highVec P.b k = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have : highVec P.b k = 0 := by
      by_contra hne
      exact Finset.disjoint_left.mp hdisj (hG hk) ((P.highVec_ne_iff k).mp hne)
    rw [this, mul_zero]
  have h2 := (P.zs_G_high hZ hρ).2
  rw [hnG] at h2
  have h3 : (3 : k7) ≠ 0 := by exact_mod_cast s5_k7_ne 3 (by decide)
  have : (3 : k7) * ∑ k ∈ P.cols petD, highVec P.b k = 0 := by linear_combination h2
  exact (mul_eq_zero.mp this).resolve_left h3

/-- §2.1: `u + a < X` is impossible (the highest layer lies only in `D`, forcing `N⁻ n_D = 0`). -/
theorem zs_lam_ne_not_lt (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam ≠ 0) : ∃ k ∈ P.cols petA, vmax P.b ≤ val (P.b k) + P.par := by
  by_contra h
  push Not at h
  obtain ⟨hG, hH, -⟩ := P.zs_lam_ne_sets hZ hρ hX hl
  have hkD : P.τ.symm 5 ∈ P.cols petD := by rw [P.mem_cols]; simp [petD]
  have hXD : val (P.b (P.τ.symm 5)) = vmax P.b := P.mem_highSet_iff.mp (hH ▸ hkD)
  refine P.zs_N_high hZ (Or.inl ⟨rfl, rfl⟩) (fun f hf => ?_)
  intro k hk
  rw [s5_mem_highSet] at hk
  have e := hk (P.τ.symm 5)
  rw [P.val_row_A hf, P.val_row_A hf, if_neg (fun h' => (pet_excl _).2.2 ⟨h', P.mem_cols.mp hkD⟩),
    add_zero, hXD] at e
  rw [P.mem_cols]
  rcases pet_groups (P.τ k) with h1 | h1 | h1
  · exfalso
    rw [if_neg (fun h' => (pet_excl _).1 ⟨h1, h'⟩), add_zero,
      P.mem_lowSet_iff.mp (hG (P.mem_cols.mpr h1))] at e
    linarith
  · exfalso
    rw [if_pos h1] at e
    linarith [h k (P.mem_cols.mpr h1)]
  · exact h1

/-- §2.1: `u + a > X` is impossible (both points of `A` have `u = 0`, `X < a`, and the lowest layer
of the `D` rows consists only of the two points of `D`, with equal leading terms, contradicting
`∑ n_D = 0`). -/
theorem zs_lam_ne_not_gt (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam ≠ 0) : ∀ k ∈ P.cols petA, val (P.b k) + P.par ≤ vmax P.b := by
  intro k₀ hk₀
  by_contra hgt
  push Not at hgt
  obtain ⟨hG, hH, hsumD⟩ := P.zs_lam_ne_sets hZ hρ hX hl
  have hpar := P.par_pos
  set f := P.σ.symm 3
  have hf : P.σ f ∈ petA := by simp [f, petA]
  have hsub : highSet (P.row f) ⊆ P.cols petA := by
    intro k hk
    rw [s5_mem_highSet] at hk
    rw [P.mem_cols]
    by_contra hkA
    have e := hk k₀
    rw [P.val_row_A hf, P.val_row_A hf, if_neg hkA, if_pos (P.mem_cols.mp hk₀), add_zero] at e
    linarith [val_le_vmax P.b k]
  obtain ⟨hHA, hredA⟩ := P.zs_E_high hZ (Or.inl rfl) hf hsub
  -- the two points of `A` have the same valuation, and one of them is in the lowest layer
  have hAeq : ∀ k ∈ P.cols petA, val (P.b k) = val (P.b k₀) := by
    intro k hk
    have h1 : k ∈ highSet (P.row f) := hHA ▸ hk
    have h2 : k₀ ∈ highSet (P.row f) := hHA ▸ hk₀
    simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [P.val_row_A hf, if_pos (P.mem_cols.mp hk)] at h1
    rw [P.val_row_A hf, if_pos (P.mem_cols.mp hk₀)] at h2
    linarith
  obtain ⟨k₁, hk₁A, hk₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  have hk₁L := (P.lowVec_ne_iff k₁).mp hk₁
  have hm : val (P.b k₀) = vmin P.b := by rw [← hAeq k₁ hk₁A]; exact P.mem_lowSet_iff.mp hk₁L
  -- the lowest layer of the `D` rows lies only in `D`
  set g := P.σ.symm 5
  have hg : P.σ g ∈ petD := by simp [g, petD]
  have hsubD : lowSet (P.row g) ⊆ P.cols petD := by
    intro k hk
    rw [s5_mem_lowSet] at hk
    rw [P.mem_cols]
    by_contra hkD
    have hkD5 : P.τ.symm 5 ∈ P.cols petD := by rw [P.mem_cols]; simp [petD]
    have e := hk (P.τ.symm 5)
    have v1 : val (P.row g k) = val (P.b k) := by rw [P.val_row_D hg, if_neg hkD, sub_zero]
    have v2 : val (P.row g (P.τ.symm 5)) = vmax P.b - P.par := by
      rw [P.val_row_D hg, if_pos (P.mem_cols.mp hkD5),
        P.mem_highSet_iff.mp (by rw [hH]; exact hkD5)]
    rw [v1, v2] at e
    linarith [vmin_le_val P.b k]
  obtain ⟨-, hredD⟩ := P.zs_E_low hZ (Or.inr rfl) hg hsubD
  have h5 : P.τ.symm 5 ∈ P.cols petD := by rw [P.mem_cols]; simp [petD]
  have h6 : P.τ.symm 6 ∈ P.cols petD := by rw [P.mem_cols]; simp [petD]
  have hne : P.τ.symm 5 ≠ P.τ.symm 6 := P.τ.symm.injective.ne (by decide)
  rw [P.cols_eq_pair 5 6 petD rfl, Finset.sum_pair hne] at hsumD
  have hLi : ∀ k ∈ P.cols petD, k ∈ lowSet (fun j => (P.b j)⁻¹) := fun k hk => by
    rw [s5_lowSet_inv, hH]; exact hk
  have hr := lowVec_ratio (s5_inv_ne P.hb) (hLi _ h5) (hLi _ h6)
  have e : (P.b (P.τ.symm 6))⁻¹ / (P.b (P.τ.symm 5))⁻¹ = P.b (P.τ.symm 5) / P.b (P.τ.symm 6) := by
    have := P.hb (P.τ.symm 5); have := P.hb (P.τ.symm 6); field_simp
  rw [e, hredD _ h6 _ h5, mul_one] at hr
  change highVec P.b (P.τ.symm 6) = highVec P.b (P.τ.symm 5) at hr
  rw [hr, ← two_mul] at hsumD
  exact (mul_ne_zero ld_two_ne_zero ((P.highVec_ne_iff _).mpr (hH ▸ h5))) hsumD

set_option maxHeartbeats 1000000 in
/-- §2.1: `u + a = X` with `u > 0` is impossible (the lowest layer of the `D` rows is exactly `G`
together with one position of `A`, and the difference of two rows gives a contradiction). -/
theorem zs_lam_ne_not_eq_pos (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam ≠ 0) :
    ∀ k ∈ P.cols petA, val (P.b k) + P.par = vmax P.b → val (P.b k) = vmin P.b := by
  intro k hk heq
  by_contra hne
  have hgt : vmin P.b < val (P.b k) := lt_of_le_of_ne (vmin_le_val P.b k) (Ne.symm hne)
  obtain ⟨hG, hH, -⟩ := P.zs_lam_ne_sets hZ hρ hX hl
  obtain ⟨k', hk'A, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  have hk'L := (P.lowVec_ne_iff k').mp hk'
  have hk'm := P.mem_lowSet_iff.mp hk'L
  have hkk' : k ≠ k' := fun h => by rw [h] at hgt; linarith
  set f := P.σ.symm 5
  set f' := P.σ.symm 6
  have hf : P.σ f ∈ petD := by simp [f, petD]
  have hf' : P.σ f' ∈ petD := by simp [f', petD]
  have hS : lowSet (P.row f) = lowSet (P.row f') :=
    lowSet_of_val_eq (P.val_row_same (Or.inr (Or.inr ⟨hf, hf'⟩)))
  -- the value of the `D` columns in the `D` rows is `X - a = v(b_k) > m`
  have hDval : ∀ j ∈ P.cols petD, val (P.row f j) = val (P.b k) := by
    intro j hj
    rw [P.val_row_D hf, if_pos (P.mem_cols.mp hj), P.mem_highSet_iff.mp (hH ▸ hj), ← heq]; ring
  have hval : ∀ j, P.τ j ∉ petD → val (P.row f j) = val (P.b j) := fun j hj => by
    rw [P.val_row_D hf, if_neg hj, sub_zero]
  have hk'f : k' ∈ lowSet (P.row f) := by
    rw [s5_mem_lowSet]
    intro j
    rw [hval k' (fun h => (pet_excl _).2.2 ⟨P.mem_cols.mp hk'A, h⟩), hk'm]
    by_cases hj : P.τ j ∈ petD
    · rw [hDval j (P.mem_cols.mpr hj)]; exact hgt.le
    · rw [hval j hj]; exact vmin_le_val P.b j
  have hsubL : ∀ j ∈ lowSet (P.row f), j ≠ k' → P.τ j ∈ petG := by
    intro j hj hjk'
    rw [s5_mem_lowSet] at hj
    have e := hj k'
    rw [hval k' (fun h => (pet_excl _).2.2 ⟨P.mem_cols.mp hk'A, h⟩), hk'm] at e
    rcases pet_groups (P.τ j) with h1 | h1 | h1
    · exact h1
    · exfalso
      rw [hval j (fun h => (pet_excl _).2.2 ⟨h1, h⟩)] at e
      have hjm : val (P.b j) = vmin P.b := le_antisymm e (vmin_le_val P.b j)
      have hpair : P.cols petA = {k, k'} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [P.card_cols, Finset.card_pair hkk']; decide
      have hjA : j ∈ P.cols petA := P.mem_cols.mpr h1
      rw [hpair] at hjA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjA
      rcases hjA with rfl | rfl
      · linarith
      · exact hjk' rfl
    · exfalso
      rw [hDval j (P.mem_cols.mpr h1)] at e
      linarith
  obtain ⟨h0, h1, h2⟩ := s5_rho_facts P.ρ_cube
  have hrr : P.ρ ^ 2 ≠ P.ρ := fun h => h0 ((mul_eq_zero.mp
    (show P.ρ * (P.ρ - 1) = 0 by linear_combination h)).resolve_right h1)
  have hσ5 : P.σ f = 5 := by simp [f]
  have hσ6 : P.σ f' = 6 := by simp [f']
  refine P.zs_diff_low hZ hS hk'f (fun j hj hjk' => ?_) ?_
  · have hjG := hsubL j hj hjk'
    rw [hσ5, hσ6]
    simp only [petG, Finset.mem_insert, Finset.mem_singleton] at hjG
    rcases hjG with h | h | h <;> rw [h] <;> rfl
  · rw [hσ5, hσ6]
    have hA := P.mem_cols.mp hk'A
    simp only [petA, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with h | h <;> rw [h]
    · exact hrr
    · exact fun e => hrr e.symm

/-- Conclusion of §2.1: `s = 0` in equation (1). -/
theorem zs_lam_ne_shape (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam ≠ 0) : P.IsShape 0 := by
  obtain ⟨hG, htop, -⟩ := P.zs_lam_ne_sets hZ hρ hX hl
  obtain ⟨k, hk, hk1⟩ := P.zs_lam_ne_not_lt hZ hρ hX hl
  have hk2 := P.zs_lam_ne_not_gt hZ hρ hX hl k hk
  have hk3 := P.zs_lam_ne_not_eq_pos hZ hρ hX hl k hk (le_antisymm hk2 hk1)
  intro j
  obtain ⟨eGA, eGD, eAD⟩ := pet_excl (P.τ j)
  rcases pet_groups (P.τ j) with h | h | h
  · have hj : j ∈ lowSet P.b := hG (by simp [PetData.cols, h])
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [ite_eq_left h, hj, sub_self]
  · have h1 := P.zs_lam_ne_not_gt hZ hρ hX hl j (by simp [PetData.cols, h])
    have h2 := vmin_le_val P.b j
    rw [ite_eq_right (fun h' => eGA ⟨h', h⟩), ite_eq_left h]
    linarith
  · have hj : j ∈ highSet P.b := by rw [htop]; simp [PetData.cols, h]
    simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [ite_eq_right (fun h' => eGD ⟨h', h⟩), ite_eq_right (fun h' => eAD ⟨h', h⟩), hj]
    linarith

/-- §2.2 (`λ = 0`): the lowest layer is exactly `A`, and the leading coefficients at its two
points have opposite signs. -/
theorem zs_lam_zero_bot (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam = 0) :
    lowSet P.b = P.cols petA ∧
      ∀ k ∈ P.cols petA, ∀ k' ∈ P.cols petA, k ≠ k' → lowVec P.b k' = -lowVec P.b k := by
  have hbotD := P.zs_bot_avoid_D hZ hρ hX
  have hμ : P.mu = 0 := Finset.sum_eq_zero (fun k hk => by
    by_contra hne; exact Finset.disjoint_left.mp hbotD ((P.lowVec_ne_iff k).mp hne) hk)
  have hGl := P.zs_G_low hZ hρ
  have hsub : lowSet P.b ⊆ P.cols petA := by
    intro k hk
    rw [P.mem_cols]
    rcases pet_groups (P.τ k) with h1 | h1 | h1
    · exfalso
      apply (P.lowVec_ne_iff k).mpr hk
      rw [hGl k (P.mem_cols.mpr h1), hl, hμ]; ring
    · exact h1
    · exact absurd (P.mem_cols.mpr h1) (Finset.disjoint_left.mp hbotD hk)
  have hL : lowSet P.b = P.cols petA := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [P.card_cols, show petA.card = 2 by decide]
    exact (P.zs_card_two hZ).1
  refine ⟨hL, fun k hk k' hk' hkk => ?_⟩
  have hlam : lowVec P.b k + lowVec P.b k' = 0 := by
    have hpair : P.cols petA = {k, k'} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      · rw [P.card_cols, Finset.card_pair hkk]; decide
    have := hl
    rw [lam, hpair, Finset.sum_pair hkk] at this
    exact this
  linear_combination hlam

/-- §2.2: `a ≤ X` (otherwise the highest layer of the `A` rows lies only in `A`, which requires
equal leading coefficients at its two points). -/
theorem zs_lam_zero_le (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam = 0) : vmin P.b + P.par ≤ vmax P.b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hL, hneg⟩ := P.zs_lam_zero_bot hZ hρ hX hl
  set f := P.σ.symm 3
  have hf : P.σ f ∈ petA := by simp [f, petA]
  have h3 : P.τ.symm 3 ∈ P.cols petA := by rw [P.mem_cols]; simp [petA]
  have h4 : P.τ.symm 4 ∈ P.cols petA := by rw [P.mem_cols]; simp [petA]
  have hm : ∀ k ∈ P.cols petA, val (P.b k) = vmin P.b := fun k hk =>
    P.mem_lowSet_iff.mp (hL ▸ hk)
  have hsub : highSet (P.row f) ⊆ P.cols petA := by
    intro k hk
    rw [s5_mem_highSet] at hk
    rw [P.mem_cols]
    by_contra hkA
    have e := hk (P.τ.symm 3)
    rw [P.val_row_A hf, P.val_row_A hf, if_neg hkA, if_pos (P.mem_cols.mp h3), add_zero,
      hm _ h3] at e
    linarith [val_le_vmax P.b k]
  obtain ⟨-, hred⟩ := P.zs_E_high hZ (Or.inl rfl) hf hsub
  have hr := lowVec_ratio P.hb (hL ▸ h3) (hL ▸ h4)
  rw [hred _ h3 _ h4, mul_one] at hr
  have hn := hneg _ h3 _ h4 (P.τ.symm.injective.ne (by decide))
  rw [hr] at hn
  have h0 : (2 : k7) * lowVec P.b (P.τ.symm 3) = 0 := by linear_combination hn
  exact (P.lowVec_ne_iff _).mpr (hL ▸ h3) ((mul_eq_zero.mp h0).resolve_left ld_two_ne_zero)

/-- §2.2: `d > a` is impossible (the lowest layer of the `D` rows consists only of `A`,
contradicting the invertibility of `N`). -/
theorem zs_lam_zero_D_le (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam = 0) : ∃ k ∈ P.cols petD, val (P.b k) ≤ vmin P.b + P.par := by
  by_contra h
  push Not at h
  obtain ⟨hL, -⟩ := P.zs_lam_zero_bot hZ hρ hX hl
  have h3 : P.τ.symm 3 ∈ P.cols petA := by rw [P.mem_cols]; simp [petA]
  refine P.zs_N_low hZ (Or.inr ⟨rfl, rfl⟩) (fun g hg => ?_)
  intro k hk
  rw [s5_mem_lowSet] at hk
  have e := hk (P.τ.symm 3)
  have v3 : val (P.row g (P.τ.symm 3)) = vmin P.b := by
    rw [P.val_row_D hg, if_neg (fun h' => (pet_excl _).2.2 ⟨P.mem_cols.mp h3, h'⟩), sub_zero]
    exact P.mem_lowSet_iff.mp (hL ▸ h3)
  rw [v3] at e
  rw [P.mem_cols]
  rcases pet_groups (P.τ k) with h1 | h1 | h1
  · exfalso
    rw [P.val_row_D hg, if_neg (fun h' => (pet_excl _).2.1 ⟨h1, h'⟩), sub_zero] at e
    have hkL : k ∈ lowSet P.b := P.mem_lowSet_iff.mpr (le_antisymm e (vmin_le_val P.b k))
    rw [hL, P.mem_cols] at hkL
    exact (pet_excl _).1 ⟨h1, hkL⟩
  · exact h1
  · exfalso
    rw [P.val_row_D hg, if_pos h1] at e
    linarith [h k (P.mem_cols.mpr h1)]

/-- "The lowest layers of the two `D` rows lie only in `D`, so both points of `D` have depth `d`":
if some `D` coordinate satisfies `U_k < min U + a`, then the lowest layer of the `D` rows is
contained in the `D` columns, and by `zs_E_low` the two `D` coordinates have the same
valuation. -/
theorem zs_D_both_of_low (hZ : P.ZeroSums)
    (hd : ∃ k ∈ P.cols petD, val (P.b k) < vmin P.b + P.par) :
    ∀ k ∈ P.cols petD, ∀ k' ∈ P.cols petD, val (P.b k) = val (P.b k') := by
  obtain ⟨k₀, hk₀D, hk₀v⟩ := hd
  set f := P.σ.symm 5
  have hf : P.σ f ∈ petD := by simp [f, petD]
  have hsub : lowSet (P.row f) ⊆ P.cols petD := by
    intro k hk
    rw [s5_mem_lowSet] at hk
    rw [P.mem_cols]
    by_contra hkD
    have e := hk k₀
    rw [P.val_row_D hf, P.val_row_D hf, if_neg hkD, if_pos (P.mem_cols.mp hk₀D)] at e
    have := vmin_le_val P.b k
    linarith
  obtain ⟨hL, -⟩ := P.zs_E_low hZ (Or.inr rfl) hf hsub
  intro k hk k' hk'
  have h1 : k ∈ lowSet (P.row f) := by rw [hL]; exact hk
  have h2 : k' ∈ lowSet (P.row f) := by rw [hL]; exact hk'
  simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rw [P.val_row_D hf, if_pos (P.mem_cols.mp hk)] at h1
  rw [P.val_row_D hf, if_pos (P.mem_cols.mp hk')] at h2
  linarith

/-- If the highest layer is contained in `G`, then by (2) `n_G` is orthogonal to both `1` and
`h⁻`, so all three positions are nonzero, and hence `U_G = X`. -/
theorem zs_top_G_all (hZ : P.ZeroSums) (hρ : P.ρ = 4) (htop : highSet P.b ⊆ P.cols petG) :
    P.cols petG ⊆ highSet P.b := by
  have hout : ∀ k, P.τ k ∉ petG → highVec P.b k = 0 := fun k hk => by
    by_contra hne; exact hk (P.mem_cols.mp (htop ((P.highVec_ne_iff k).mp hne)))
  have hA : ∑ k ∈ P.cols petA, highVec P.b k = 0 := Finset.sum_eq_zero (fun k hk =>
    hout k (fun h => (pet_excl _).1 ⟨h, P.mem_cols.mp hk⟩))
  have hD : ∑ k ∈ P.cols petD, highVec P.b k = 0 := Finset.sum_eq_zero (fun k hk =>
    hout k (fun h => (pet_excl _).2.1 ⟨h, P.mem_cols.mp hk⟩))
  obtain ⟨E1, E2⟩ := P.zs_G_high hZ hρ
  rw [hA, mul_zero] at E1
  rw [hD, mul_zero] at E2
  have hGs : ∀ F : ZMod 7 → k7, ∑ k ∈ P.cols petG, F k =
      F (P.τ.symm 0) + F (P.τ.symm 1) + F (P.τ.symm 2) := by
    intro F
    have : P.cols petG = {P.τ.symm 0, P.τ.symm 1, P.τ.symm 2} := by
      ext k; rw [P.mem_cols]; simp [petG, Equiv.eq_symm_apply]
    rw [this, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton,
      EmbeddingLike.apply_eq_iff_eq]; decide), Finset.sum_pair (P.τ.symm.injective.ne (by decide))]
    ring
  rw [hGs] at E1 E2
  simp only [Equiv.apply_symm_apply, show P.hinv 0 = P.ρ ^ 2 from rfl,
    show P.hinv 1 = P.ρ from rfl, show P.hinv 2 = 1 from rfl, hρ] at E2
  set n0 := highVec P.b (P.τ.symm 0)
  set n1 := highVec P.b (P.τ.symm 1)
  set n2 := highVec P.b (P.τ.symm 2)
  have h7 : (7 : k7) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff k7 7 7).mpr dvd_rfl
  have c3 : (3 : k7) ≠ 0 := by exact_mod_cast s5_k7_ne 3 (by decide)
  have c5 : (5 : k7) ≠ 0 := by exact_mod_cast s5_k7_ne 5 (by decide)
  -- if one of them is zero, all are zero
  have hall : n0 = 0 ∨ n1 = 0 ∨ n2 = 0 → n0 = 0 ∧ n1 = 0 ∧ n2 = 0 := by
    rintro (h | h | h)
    · have : (3 : k7) * n1 = 0 := by linear_combination E2 - E1 - 15 * h
      have h1 := (mul_eq_zero.mp this).resolve_left c3
      exact ⟨h, h1, by linear_combination E1 - h - h1⟩
    · have h0 : n0 = 0 := by linear_combination E2 - E1 - 3 * h - (2 * n0) * h7
      exact ⟨h0, h, by linear_combination E1 - h0 - h⟩
    · have : (5 : k7) * n0 = 0 := by linear_combination E2 - 4 * E1 + 3 * h - n0 * h7
      have h0 := (mul_eq_zero.mp this).resolve_left c5
      exact ⟨h0, by linear_combination E1 - h0 - h, h⟩
  have hnz : ¬ (n0 = 0 ∧ n1 = 0 ∧ n2 = 0) := by
    rintro ⟨a0, a1, a2⟩
    apply highVec_ne_zero P.hb
    funext k
    by_cases hk : P.τ k ∈ petG
    · have hk' : k = P.τ.symm (P.τ k) := by simp
      simp only [petG, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with h | h | h <;> rw [hk', h]
      · exact a0
      · exact a1
      · exact a2
    · exact hout k hk
  intro k hk
  rw [← P.highVec_ne_iff]
  have hk' : k = P.τ.symm (P.τ k) := by simp
  have hkG := P.mem_cols.mp hk
  simp only [petG, Finset.mem_insert, Finset.mem_singleton] at hkG
  rcases hkG with h | h | h <;> rw [hk', h] <;> intro h0 <;> exact hnz (hall (by tauto))

/-- §2.2: `d < a` is impossible. Proof: `zs_D_both_of_low` puts both points of `D` at depth `d`;
the highest layer avoids `A` (`zs_top_avoid_A`) and `D` (`d < a ≤ X`), so it is contained in `G`,
and `zs_top_G_all` gives `U_G = X`; then the lowest layer of the `A` rows consists only of `D`,
contradicting `zs_N_low`. -/
theorem zs_lam_zero_D_ge (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam = 0) : ∀ k ∈ P.cols petD, vmin P.b + P.par ≤ val (P.b k) := by
  intro k₀ hk₀
  by_contra hlt
  push Not at hlt
  have hboth := P.zs_D_both_of_low hZ ⟨k₀, hk₀, hlt⟩
  obtain ⟨hL, -⟩ := P.zs_lam_zero_bot hZ hρ hX hl
  have hle := P.zs_lam_zero_le hZ hρ hX hl
  have htopA := P.zs_top_avoid_A hZ hρ hX
  have htop : highSet P.b ⊆ P.cols petG := by
    intro k hk
    rw [P.mem_cols]
    rcases pet_groups (P.τ k) with h1 | h1 | h1
    · exact h1
    · exact absurd (P.mem_cols.mpr h1) (Finset.disjoint_left.mp htopA hk)
    · exfalso
      have := P.mem_highSet_iff.mp hk
      rw [hboth k (P.mem_cols.mpr h1) k₀ hk₀] at this
      linarith
  have hGtop := P.zs_top_G_all hZ hρ htop
  refine P.zs_N_low hZ (Or.inl ⟨rfl, rfl⟩) (fun g hg => ?_)
  intro k hk
  rw [s5_mem_lowSet] at hk
  have e := hk k₀
  have v0 : val (P.row g k₀) = val (P.b k₀) := by
    rw [P.val_row_A hg, if_neg (fun h' => (pet_excl _).2.2 ⟨h', P.mem_cols.mp hk₀⟩), add_zero]
  rw [v0] at e
  rw [P.mem_cols]
  rcases pet_groups (P.τ k) with h1 | h1 | h1
  · exfalso
    rw [P.val_row_A hg, if_neg (fun h' => (pet_excl _).1 ⟨h1, h'⟩), add_zero,
      P.mem_highSet_iff.mp (hGtop (P.mem_cols.mpr h1))] at e
    linarith
  · exfalso
    rw [P.val_row_A hg, if_pos h1, P.mem_lowSet_iff.mp (hL ▸ P.mem_cols.mpr h1)] at e
    linarith
  · exact h1

set_option maxHeartbeats 1000000 in
/-- §2.2, `X > a`: the highest layer does not meet `D` (otherwise only one `D` coordinate lies in
this layer, and the difference of the two `A` rows gives a contradiction). -/
theorem zs_lam_zero_top_G (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam = 0) (hgt : vmin P.b + P.par < vmax P.b) : highSet P.b ⊆ P.cols petG := by
  intro k₁ hk₁
  rw [P.mem_cols]
  have htopA := P.zs_top_avoid_A hZ hρ hX
  rcases pet_groups (P.τ k₁) with h1 | h1 | h1
  · exact h1
  · exact absurd (P.mem_cols.mpr h1) (Finset.disjoint_left.mp htopA hk₁)
  exfalso
  have hDge := P.zs_lam_zero_D_ge hZ hρ hX hl
  obtain ⟨k₂, hk₂D, hk₂le⟩ := P.zs_lam_zero_D_le hZ hρ hX hl
  have hk₁v := P.mem_highSet_iff.mp hk₁
  have hk12 : k₂ ≠ k₁ := fun h => by rw [h, hk₁v] at hk₂le; linarith
  -- the highest layer of the `A` rows is the highest layer of `b`, and it is contained in
  -- `G ∪ {k₁}`
  set f := P.σ.symm 3
  set f' := P.σ.symm 4
  have hf : P.σ f ∈ petA := by simp [f, petA]
  have hf' : P.σ f' ∈ petA := by simp [f', petA]
  have hσ3 : P.σ f = 3 := by simp [f]
  have hσ4 : P.σ f' = 4 := by simp [f']
  have hS : highSet (P.row f) = highSet (P.row f') :=
    highSet_of_val_eq (P.val_row_same (Or.inr (Or.inl ⟨hf, hf'⟩)))
  obtain ⟨hL, -⟩ := P.zs_lam_zero_bot hZ hρ hX hl
  have hvalA : ∀ j, val (P.row f j) = val (P.b j) + if P.τ j ∈ petA then P.par else 0 :=
    P.val_row_A hf
  have hAval : ∀ j ∈ P.cols petA, val (P.row f j) = vmin P.b + P.par := fun j hj => by
    rw [hvalA, if_pos (P.mem_cols.mp hj), P.mem_lowSet_iff.mp (hL ▸ hj)]
  have hk₁f : k₁ ∈ highSet (P.row f) := by
    rw [s5_mem_highSet]
    intro j
    rw [hvalA k₁, if_neg (fun h' => (pet_excl _).2.2 ⟨h', h1⟩), add_zero, hk₁v]
    by_cases hj : P.τ j ∈ petA
    · rw [hAval j (P.mem_cols.mpr hj)]; exact hgt.le
    · rw [hvalA, if_neg hj, add_zero]; exact val_le_vmax P.b j
  have hsubH : ∀ j ∈ highSet (P.row f), j ≠ k₁ → P.τ j ∈ petG := by
    intro j hj hjk
    rw [s5_mem_highSet] at hj
    have e := hj k₁
    rw [hvalA k₁, if_neg (fun h' => (pet_excl _).2.2 ⟨h', h1⟩), add_zero, hk₁v] at e
    rcases pet_groups (P.τ j) with h2 | h2 | h2
    · exact h2
    · exfalso; rw [hAval j (P.mem_cols.mpr h2)] at e; linarith
    · exfalso
      rw [hvalA, if_neg (fun h' => (pet_excl _).2.2 ⟨h', h2⟩), add_zero] at e
      have hjv : val (P.b j) = vmax P.b := le_antisymm (val_le_vmax P.b j) e
      have hD2 : P.cols petD = {k₁, k₂} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact P.mem_cols.mpr h1
          · exact hk₂D
        · rw [P.card_cols, Finset.card_pair (Ne.symm hk12)]; decide
      have hjD : j ∈ P.cols petD := P.mem_cols.mpr h2
      rw [hD2] at hjD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjD
      rcases hjD with rfl | rfl
      · exact hjk rfl
      · rw [hjv] at hk₂le; linarith
  obtain ⟨h0, hr1, -⟩ := s5_rho_facts P.ρ_cube
  have hrr : P.ρ ^ 2 ≠ P.ρ := fun h => h0 ((mul_eq_zero.mp
    (show P.ρ * (P.ρ - 1) = 0 by linear_combination h)).resolve_right hr1)
  refine P.zs_diff_high hZ hS hk₁f (fun j hj hjk => ?_) ?_
  · have hjG := hsubH j hj hjk
    rw [hσ3, hσ4]
    simp only [petG, Finset.mem_insert, Finset.mem_singleton] at hjG
    rcases hjG with h | h | h <;> rw [h] <;> rfl
  · rw [hσ3, hσ4]
    simp only [petD, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h <;> rw [h]
    · rw [show petCoef P.ρ 3 5 = P.ρ ^ 2 from rfl, show petCoef P.ρ 4 5 = P.ρ from rfl]
      exact hrr
    · rw [show petCoef P.ρ 3 6 = P.ρ from rfl, show petCoef P.ρ 4 6 = P.ρ ^ 2 from rfl]
      exact fun e => hrr e.symm

set_option maxHeartbeats 1000000 in
/-- §2.2, `X > a`: adding the two `A` rows cancels the block `E`, and each column of `N` sums to
minus one, so both `D` positions have depth `a`. -/
theorem zs_lam_zero_D_eq (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam = 0) (hgt : vmin P.b + P.par < vmax P.b) :
    ∀ k ∈ P.cols petD, val (P.b k) = vmin P.b + P.par := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k₂, hk₂D, hk₂ne⟩ := hcon
  have hDge := P.zs_lam_zero_D_ge hZ hρ hX hl
  have hk₂gt : vmin P.b + P.par < val (P.b k₂) := lt_of_le_of_ne (hDge k₂ hk₂D) (Ne.symm hk₂ne)
  obtain ⟨k₁, hk₁D, hk₁le⟩ := P.zs_lam_zero_D_le hZ hρ hX hl
  have hk₁v : val (P.b k₁) = vmin P.b + P.par := le_antisymm hk₁le (hDge k₁ hk₁D)
  have hGtop := P.zs_top_G_all hZ hρ (P.zs_lam_zero_top_G hZ hρ hX hl hgt)
  obtain ⟨hL, -⟩ := P.zs_lam_zero_bot hZ hρ hX hl
  set f := P.σ.symm 3
  set f' := P.σ.symm 4
  have hf : P.σ f ∈ petA := by simp [f, petA]
  have hf' : P.σ f' ∈ petA := by simp [f', petA]
  have hσ3 : P.σ f = 3 := by simp [f]
  have hσ4 : P.σ f' = 4 := by simp [f']
  have hS : lowSet (P.row f) = lowSet (P.row f') :=
    lowSet_of_val_eq (P.val_row_same (Or.inr (Or.inl ⟨hf, hf'⟩)))
  have hvalA : ∀ j, val (P.row f j) = val (P.b j) + if P.τ j ∈ petA then P.par else 0 :=
    P.val_row_A hf
  have hk₁D' := P.mem_cols.mp hk₁D
  have hk₁L : k₁ ∈ lowSet (P.row f) := by
    rw [s5_mem_lowSet]
    intro j
    rw [hvalA k₁, if_neg (fun h' => (pet_excl _).2.2 ⟨h', hk₁D'⟩), add_zero, hk₁v, hvalA]
    rcases pet_groups (P.τ j) with h1 | h1 | h1
    · rw [if_neg (fun h' => (pet_excl _).1 ⟨h1, h'⟩), add_zero,
        P.mem_highSet_iff.mp (hGtop (P.mem_cols.mpr h1))]; exact hgt.le
    · rw [if_pos h1, P.mem_lowSet_iff.mp (hL ▸ P.mem_cols.mpr h1)]
    · rw [if_neg (fun h' => (pet_excl _).2.2 ⟨h', h1⟩), add_zero]
      exact hDge j (P.mem_cols.mpr h1)
  have hLsub : ∀ j ∈ lowSet (P.row f), j ≠ k₁ → P.τ j ∈ petA := by
    intro j hj hjk
    rw [s5_mem_lowSet] at hj
    have e := hj k₁
    rw [hvalA k₁, if_neg (fun h' => (pet_excl _).2.2 ⟨h', hk₁D'⟩), add_zero, hk₁v, hvalA] at e
    rcases pet_groups (P.τ j) with h1 | h1 | h1
    · exfalso
      rw [if_neg (fun h' => (pet_excl _).1 ⟨h1, h'⟩), add_zero,
        P.mem_highSet_iff.mp (hGtop (P.mem_cols.mpr h1))] at e
      linarith
    · exact h1
    · exfalso
      rw [if_neg (fun h' => (pet_excl _).2.2 ⟨h', h1⟩), add_zero] at e
      have hjv : val (P.b j) = vmin P.b + P.par := le_antisymm e (hDge j (P.mem_cols.mpr h1))
      have hD2 : P.cols petD = {k₁, k₂} := by
        have hk12 : k₁ ≠ k₂ := fun h => by rw [h] at hk₁v; exact hk₂ne hk₁v
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [P.card_cols, Finset.card_pair hk12]; decide
      have hjD : j ∈ P.cols petD := P.mem_cols.mpr h1
      rw [hD2] at hjD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjD
      rcases hjD with rfl | rfl
      · exact hjk rfl
      · exact hk₂ne hjv
  -- add the zero sums of the two rows
  obtain ⟨w, e, e', he, he', hw, hk⟩ := P.lowVec_common_factor hS
  set L := lowSet (P.row f)
  have hout : ∀ g j, j ∉ lowSet (P.row g) → lowVec (P.row g) j = 0 := fun g j hj => by
    by_contra hne; apply hj; rw [← vsupp_lowVec (P.row_ne g)]; simp [vsupp, hne]
  have s1 : e * ∑ j ∈ L, w j * petCoef P.ρ (P.σ f) (P.τ j) = 0 := by
    rw [← (hZ f).1, ← Finset.sum_subset (Finset.subset_univ L) (fun j _ hj => hout f j hj),
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => by rw [(hk j hj).1]; ring)
  have s2 : e' * ∑ j ∈ L, w j * petCoef P.ρ (P.σ f') (P.τ j) = 0 := by
    rw [← (hZ f').1, ← Finset.sum_subset (Finset.subset_univ L) (fun j _ hj => hout f' j
      (by rw [← hS]; exact hj)), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => by rw [(hk j hj).2]; ring)
  have t1 := (mul_eq_zero.mp s1).resolve_left he
  have t2 := (mul_eq_zero.mp s2).resolve_left he'
  rw [hσ3] at t1
  rw [hσ4] at t2
  have hsum : ∑ j ∈ L, w j * (petCoef P.ρ 3 (P.τ j) + petCoef P.ρ 4 (P.τ j)) =
      w k₁ * (petCoef P.ρ 3 (P.τ k₁) + petCoef P.ρ 4 (P.τ k₁)) := by
    refine Finset.sum_eq_single_of_mem k₁ hk₁L (fun j hj hjk => ?_)
    have hA := hLsub j hj hjk
    simp only [petA, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with h | h <;> rw [h]
    · rw [show petCoef P.ρ 3 3 = 1 from rfl, show petCoef P.ρ 4 3 = -1 from rfl]; ring
    · rw [show petCoef P.ρ 3 4 = -1 from rfl, show petCoef P.ρ 4 4 = 1 from rfl]; ring
  have hcol : petCoef P.ρ 3 (P.τ k₁) + petCoef P.ρ 4 (P.τ k₁) = -1 := by
    simp only [petD, Finset.mem_insert, Finset.mem_singleton] at hk₁D'
    rcases hk₁D' with h | h <;> rw [h]
    · rw [show petCoef P.ρ 3 5 = P.ρ ^ 2 from rfl, show petCoef P.ρ 4 5 = P.ρ from rfl]
      linear_combination P.ρ_cube
    · rw [show petCoef P.ρ 3 6 = P.ρ from rfl, show petCoef P.ρ 4 6 = P.ρ ^ 2 from rfl]
      linear_combination P.ρ_cube
  have : w k₁ * (petCoef P.ρ 3 (P.τ k₁) + petCoef P.ρ 4 (P.τ k₁)) = 0 := by
    rw [← hsum]; simp only [mul_add, Finset.sum_add_distrib, t1, t2, add_zero]
  rw [hcol, mul_neg_one, neg_eq_zero] at this
  exact hw k₁ hk₁L this

/-- §2.2, `X = a`: the minimum and the maximum of `U_G` each occur at least twice, so the three
positions have the same value. -/
theorem zs_lam_zero_X_eq (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam = 0) (heq : vmax P.b = vmin P.b + P.par) :
    ∀ k ∈ P.cols petG, ∀ k' ∈ P.cols petG, val (P.b k) = val (P.b k') := by
  have hpar := P.par_pos
  obtain ⟨hL, -⟩ := P.zs_lam_zero_bot hZ hρ hX hl
  have hDge := P.zs_lam_zero_D_ge hZ hρ hX hl
  have hDv : ∀ j ∈ P.cols petD, val (P.b j) = vmax P.b := fun j hj =>
    le_antisymm (val_le_vmax P.b j) (by rw [heq]; exact hDge j hj)
  have hGgt : ∀ j ∈ P.cols petG, vmin P.b < val (P.b j) := fun j hj => by
    refine lt_of_le_of_ne (vmin_le_val P.b j) (fun h => ?_)
    have : j ∈ lowSet P.b := P.mem_lowSet_iff.mpr h.symm
    rw [hL, P.mem_cols] at this
    exact (pet_excl _).1 ⟨P.mem_cols.mp hj, this⟩
  by_cases hall : ∀ g ∈ P.cols petG, val (P.b g) = vmax P.b
  · intro k hk k' hk'; rw [hall k hk, hall k' hk']
  push Not at hall
  obtain ⟨g₀, hg₀G, hg₀⟩ := hall
  have hg₀lt : val (P.b g₀) < vmax P.b := lt_of_le_of_ne (val_le_vmax P.b g₀) hg₀
  set f := P.σ.symm 3
  set f₅ := P.σ.symm 5
  have hf : P.σ f ∈ petA := by simp [f, petA]
  have hf₅ : P.σ f₅ ∈ petD := by simp [f₅, petD]
  have hvA : ∀ j, P.τ j ∈ petG → val (P.row f j) = val (P.b j) := fun j h => by
    rw [P.val_row_A hf, if_neg (fun h' => (pet_excl _).1 ⟨h, h'⟩), add_zero]
  have hvD : ∀ j, P.τ j ∈ petG → val (P.row f₅ j) = val (P.b j) := fun j h => by
    rw [P.val_row_D hf₅, if_neg (fun h' => (pet_excl _).2.1 ⟨h, h'⟩), sub_zero]
  have hLG : lowSet (P.row f) ⊆ P.cols petG := by
    intro j hj
    rw [s5_mem_lowSet] at hj
    have e := hj g₀
    rw [hvA g₀ (P.mem_cols.mp hg₀G)] at e
    rw [P.mem_cols]
    rcases pet_groups (P.τ j) with h1 | h1 | h1
    · exact h1
    · exfalso
      rw [P.val_row_A hf, if_pos h1, P.mem_lowSet_iff.mp (hL ▸ P.mem_cols.mpr h1)] at e
      linarith
    · exfalso
      rw [P.val_row_A hf, if_neg (fun h' => (pet_excl _).2.2 ⟨h', h1⟩), add_zero,
        hDv j (P.mem_cols.mpr h1)] at e
      linarith
  have hHG : highSet (P.row f₅) ⊆ P.cols petG := by
    intro j hj
    rw [s5_mem_highSet] at hj
    have e := hj g₀
    rw [hvD g₀ (P.mem_cols.mp hg₀G)] at e
    have hg₀m := hGgt g₀ hg₀G
    rw [P.mem_cols]
    rcases pet_groups (P.τ j) with h1 | h1 | h1
    · exact h1
    · exfalso
      rw [P.val_row_D hf₅, if_neg (fun h' => (pet_excl _).2.2 ⟨h1, h'⟩), sub_zero,
        P.mem_lowSet_iff.mp (show j ∈ lowSet P.b by rw [hL]; exact P.mem_cols.mpr h1)] at e
      linarith
    · exfalso
      rw [P.val_row_D hf₅, if_pos h1, hDv j (P.mem_cols.mpr h1), heq] at e
      linarith
  have c1 := two_le_card_lowSet (P.row_ne f) (hZ f).1
  have c2 := two_le_card_highSet (P.row_ne f₅) (hZ f₅).2
  have hcG : (P.cols petG).card = 3 := by rw [P.card_cols]; decide
  have hnd : ¬ Disjoint (lowSet (P.row f)) (highSet (P.row f₅)) := by
    intro hd
    have := Finset.card_le_card (Finset.union_subset hLG hHG)
    rw [Finset.card_union_of_disjoint hd] at this
    omega
  obtain ⟨k₀, hk₀L, hk₀H⟩ := Finset.not_disjoint_iff.mp hnd
  have hk₀G := P.mem_cols.mp (hLG hk₀L)
  rw [s5_mem_lowSet] at hk₀L
  rw [s5_mem_highSet] at hk₀H
  have hc : ∀ k ∈ P.cols petG, val (P.b k) = val (P.b k₀) := by
    intro k hk
    have e1 := hk₀L k
    have e2 := hk₀H k
    rw [hvA k₀ hk₀G, hvA k (P.mem_cols.mp hk)] at e1
    rw [hvD k₀ hk₀G, hvD k (P.mem_cols.mp hk)] at e2
    linarith
  intro k hk k' hk'
  rw [hc k hk, hc k' hk']

/-- Conclusion of §2.2: equation (1) with `s ≥ 0`. -/
theorem zs_lam_zero_shape (hZ : P.ZeroSums) (hρ : P.ρ = 4) (hX : vmin P.b < vmax P.b)
    (hl : P.lam = 0) : ∃ s, 0 ≤ s ∧ P.IsShape s := by
  obtain ⟨hbot, -⟩ := P.zs_lam_zero_bot hZ hρ hX hl
  have hle := P.zs_lam_zero_le hZ hρ hX hl
  have hDge := P.zs_lam_zero_D_ge hZ hρ hX hl
  have hA : ∀ j, P.τ j ∈ petA → val (P.b j) = vmin P.b := by
    intro j h
    have hj : j ∈ lowSet P.b := by rw [hbot]; simp [PetData.cols, h]
    simpa only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] using hj
  rcases lt_or_eq_of_le hle with hgt | heq
  · have hGtop := P.zs_top_G_all hZ hρ (P.zs_lam_zero_top_G hZ hρ hX hl hgt)
    have hD := P.zs_lam_zero_D_eq hZ hρ hX hl hgt
    refine ⟨vmax P.b - vmin P.b, by linarith [vmin_le_vmax P.b], fun j => ?_⟩
    obtain ⟨eGA, eGD, eAD⟩ := pet_excl (P.τ j)
    rcases pet_groups (P.τ j) with h | h | h
    · have hj : j ∈ highSet P.b := hGtop (by simp [PetData.cols, h])
      simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [ite_eq_left h, hj]
    · rw [ite_eq_right (fun h' => eGA ⟨h', h⟩), ite_eq_left h, hA j h, sub_self]
    · rw [ite_eq_right (fun h' => eGD ⟨h', h⟩), ite_eq_right (fun h' => eAD ⟨h', h⟩),
        hD j (by simp [PetData.cols, h])]
      ring
  · have hGeq := P.zs_lam_zero_X_eq hZ hρ hX hl heq.symm
    have hk0 : P.τ.symm 0 ∈ P.cols petG := by simp [PetData.cols, petG]
    refine ⟨val (P.b (P.τ.symm 0)) - vmin P.b, by linarith [vmin_le_val P.b (P.τ.symm 0)],
      fun j => ?_⟩
    obtain ⟨eGA, eGD, eAD⟩ := pet_excl (P.τ j)
    rcases pet_groups (P.τ j) with h | h | h
    · rw [ite_eq_left h, hGeq j (by simp [PetData.cols, h]) _ hk0]
    · rw [ite_eq_right (fun h' => eGA ⟨h', h⟩), ite_eq_left h, hA j h, sub_self]
    · have h1 := hDge j (by simp [PetData.cols, h])
      have h2 := val_le_vmax P.b j
      rw [ite_eq_right (fun h' => eGD ⟨h', h⟩), ite_eq_right (fun h' => eAD ⟨h', h⟩)]
      linarith

/-- Equation (1) of §2 of `notes/petrescu-deep-alignment.md` (normalization `ρ = 4`): `U = 0`, or
`U = (s 1_G, 0_A, a 1_D)` with `s ≥ 0`. -/
theorem zs_shape (hZ : P.ZeroSums) (hρ : P.ρ = 4) :
    (∀ k, val (P.b k) = vmin P.b) ∨ ∃ s, 0 ≤ s ∧ P.IsShape s := by
  rcases lt_or_eq_of_le (vmin_le_vmax P.b) with hX | hX
  · by_cases hl : P.lam = 0
    · exact Or.inr (P.zs_lam_zero_shape hZ hρ hX hl)
    · exact Or.inr ⟨0, le_refl 0, P.zs_lam_ne_shape hZ hρ hX hl⟩
  · left
    intro k
    have h1 := vmin_le_val P.b k
    have h2 := val_le_vmax P.b k
    linarith

/-- First type of §3 of `notes/petrescu-deep-alignment.md`: if `U = 0`, the widths of the three
blocks are `0, a, a`. -/
theorem widths_const (hc : ∀ k, val (P.b k) = vmin P.b) (f : ZMod 7) :
    width (P.row f) = if P.σ f ∈ petG then 0 else P.par := by
  have hpar := P.par_pos
  have grp := fun k => pet_excl (P.τ k)
  rcases pet_groups (P.σ f) with hf | hf | hf
  · rw [if_pos hf]
    obtain ⟨h1, h2⟩ := s5_blocks (P.row f) P.τ (vmin P.b) (vmin P.b) (vmin P.b)
      (fun k => by rw [P.val_row_G hf, hc]; split_ifs <;> rfl)
    unfold width; rw [h1, h2]; simp
  · rw [if_neg (fun h => (pet_excl _).1 ⟨h, hf⟩)]
    obtain ⟨h1, h2⟩ := s5_blocks (P.row f) P.τ (vmin P.b) (vmin P.b + P.par) (vmin P.b)
      (fun k => by
        rw [P.val_row_A hf, hc]
        rcases pet_groups (P.τ k) with h | h | h
        · have hn : P.τ k ∉ petA := fun h' => (grp k).1 ⟨h, h'⟩
          simp [h, hn]
        · have hn : P.τ k ∉ petG := fun h' => (grp k).1 ⟨h', h⟩
          simp [h, hn]
        · have hn1 : P.τ k ∉ petG := fun h' => (grp k).2.1 ⟨h', h⟩
          have hn2 : P.τ k ∉ petA := fun h' => (grp k).2.2 ⟨h', h⟩
          simp [hn1, hn2])
    unfold width; rw [h1, h2]
    simp only [max_def, min_def]; split_ifs <;> linarith
  · rw [if_neg (fun h => (pet_excl _).2.1 ⟨h, hf⟩)]
    obtain ⟨h1, h2⟩ := s5_blocks (P.row f) P.τ (vmin P.b) (vmin P.b) (vmin P.b - P.par)
      (fun k => by
        rw [P.val_row_D hf, hc]
        rcases pet_groups (P.τ k) with h | h | h
        · have hn : P.τ k ∉ petD := fun h' => (grp k).2.1 ⟨h, h'⟩
          simp [h, hn]
        · have hn1 : P.τ k ∉ petG := fun h' => (grp k).1 ⟨h', h⟩
          have hn2 : P.τ k ∉ petD := fun h' => (grp k).2.2 ⟨h, h'⟩
          simp [h, hn1, hn2]
        · have hn1 : P.τ k ∉ petG := fun h' => (grp k).2.1 ⟨h', h⟩
          have hn2 : P.τ k ∉ petA := fun h' => (grp k).2.2 ⟨h', h⟩
          simp [h, hn1, hn2])
    unfold width; rw [h1, h2]
    simp only [max_def, min_def]; split_ifs <;> linarith

/-- Second type of §3 of `notes/petrescu-deep-alignment.md`: the widths of the three blocks are
`max(s, a)`, `|s - a|`, `s`. -/
theorem widths_shape {s : ℝ} (hs : 0 ≤ s) (hsh : P.IsShape s) (f : ZMod 7) :
    width (P.row f) =
      if P.σ f ∈ petG then max s P.par else if P.σ f ∈ petA then |s - P.par| else s := by
  have hpar := P.par_pos
  have grp := fun k => pet_excl (P.τ k)
  set m := vmin P.b
  have hb : ∀ k, val (P.b k) = m + if P.τ k ∈ petG then s else if P.τ k ∈ petA then 0 else P.par :=
    fun k => by rw [← hsh k]; ring
  have cases3 : ∀ (F : ZMod 7 → ℝ) (vG vA vD : ℝ),
      (∀ k, P.τ k ∈ petG → F k = vG) → (∀ k, P.τ k ∈ petA → F k = vA) →
      (∀ k, P.τ k ∈ petD → F k = vD) →
      ∀ k, F k = if P.τ k ∈ petG then vG else if P.τ k ∈ petA then vA else vD := by
    intro F vG vA vD hG hA hD k
    rcases pet_groups (P.τ k) with h | h | h
    · rw [if_pos h, hG k h]
    · rw [if_neg (fun h' => (grp k).1 ⟨h', h⟩), if_pos h, hA k h]
    · rw [if_neg (fun h' => (grp k).2.1 ⟨h', h⟩), if_neg (fun h' => (grp k).2.2 ⟨h', h⟩),
        hD k h]
  have bG : ∀ k, P.τ k ∈ petG → val (P.b k) = m + s := fun k h => by rw [hb, if_pos h]
  have bA : ∀ k, P.τ k ∈ petA → val (P.b k) = m := fun k h => by
    rw [hb, if_neg (fun h' => (grp k).1 ⟨h', h⟩), if_pos h, add_zero]
  have bD : ∀ k, P.τ k ∈ petD → val (P.b k) = m + P.par := fun k h => by
    rw [hb, if_neg (fun h' => (grp k).2.1 ⟨h', h⟩), if_neg (fun h' => (grp k).2.2 ⟨h', h⟩)]
  rcases pet_groups (P.σ f) with hf | hf | hf
  · rw [if_pos hf]
    obtain ⟨h1, h2⟩ := s5_blocks (P.row f) P.τ (m + s) m (m + P.par)
      (cases3 (fun k => val (P.row f k)) _ _ _
        (fun k h => by rw [P.val_row_G hf, bG k h]) (fun k h => by rw [P.val_row_G hf, bA k h])
        (fun k h => by rw [P.val_row_G hf, bD k h]))
    unfold width; rw [h1, h2]
    simp only [max_def, min_def]; split_ifs <;> linarith
  · rw [if_neg (fun h => (pet_excl _).1 ⟨h, hf⟩), if_pos hf]
    obtain ⟨h1, h2⟩ := s5_blocks (P.row f) P.τ (m + s) (m + P.par) (m + P.par)
      (cases3 (fun k => val (P.row f k)) _ _ _
        (fun k h => by rw [P.val_row_A hf, bG k h, if_neg (fun h' => (grp k).1 ⟨h, h'⟩), add_zero])
        (fun k h => by rw [P.val_row_A hf, bA k h, if_pos h])
        (fun k h => by rw [P.val_row_A hf, bD k h, if_neg (fun h' => (grp k).2.2 ⟨h', h⟩),
          add_zero]))
    unfold width; rw [h1, h2, abs_eq_max_neg]
    simp only [max_def, min_def]; split_ifs <;> linarith
  · rw [if_neg (fun h => (pet_excl _).2.1 ⟨h, hf⟩), if_neg (fun h => (pet_excl _).2.2 ⟨h, hf⟩)]
    obtain ⟨h1, h2⟩ := s5_blocks (P.row f) P.τ (m + s) m m
      (cases3 (fun k => val (P.row f k)) _ _ _
        (fun k h => by rw [P.val_row_D hf, bG k h, if_neg (fun h' => (grp k).2.1 ⟨h, h'⟩),
          sub_zero])
        (fun k h => by rw [P.val_row_D hf, bA k h, if_neg (fun h' => (grp k).2.2 ⟨h, h'⟩),
          sub_zero])
        (fun k h => by rw [P.val_row_D hf, bD k h, if_pos h]; ring))
    unfold width; rw [h1, h2]
    simp only [max_def, min_def]; split_ifs <;> linarith

/-- Beginning of §3 of `notes/ppd-leading-terms.md` (`ρ = 4`): the three widths, counted with
multiplicities `3, 2, 2`, cannot all be equal. -/
theorem widths_not_const_of_four (hZ : P.ZeroSums) (hρ : P.ρ = 4) :
    ¬ ∃ w, ∀ f, width (P.row f) = w := by
  rintro ⟨w, hw⟩
  have hpar := P.par_pos
  have fG : P.σ (P.σ.symm 0) ∈ petG := by simp [petG]
  have fA : P.σ (P.σ.symm 3) ∈ petA := by simp [petA]
  have fAG : P.σ (P.σ.symm 3) ∉ petG := by rw [Equiv.apply_symm_apply]; decide
  have fDG : P.σ (P.σ.symm 5) ∉ petG := by rw [Equiv.apply_symm_apply]; decide
  have fDA : P.σ (P.σ.symm 5) ∉ petA := by rw [Equiv.apply_symm_apply]; decide
  rcases P.zs_shape hZ hρ with hc | ⟨s, hs, hsh⟩
  · have h1 := P.widths_const hc (P.σ.symm 0)
    have h2 := P.widths_const hc (P.σ.symm 3)
    rw [ite_eq_left fG, hw] at h1
    rw [ite_eq_right fAG, hw] at h2
    linarith
  · have h1 := P.widths_shape hs hsh (P.σ.symm 0)
    have h2 := P.widths_shape hs hsh (P.σ.symm 3)
    have h3 := P.widths_shape hs hsh (P.σ.symm 5)
    rw [ite_eq_left fG, hw] at h1
    rw [ite_eq_right fAG, ite_eq_left fA, hw] at h2
    rw [ite_eq_right fDG, ite_eq_right fDA, hw] at h3
    rcases le_total s P.par with hsa | hsa
    · rw [max_eq_right hsa] at h1
      rw [abs_of_nonpos (by linarith)] at h2
      linarith
    · rw [max_eq_left hsa] at h1
      rw [abs_of_nonneg (by linarith)] at h2
      linarith

/-- Beginning of §2 of `notes/petrescu-deep-alignment.md`: taking the entrywise inverse gives a
Petrescu row family with `ρ' = ρ²` (the parameter depth is still positive, and the rows change
only by nonzero scalars). -/
theorem exists_inv : ∃ P' : PetData, P'.ρ = P.ρ ^ 2 ∧ ∃ e : ZMod 7 → ℂ_[7],
    (∀ f, e f ≠ 0) ∧ ∀ f k, (P.row f k)⁻¹ = e f * P'.row f k := by
  obtain ⟨π, sv, hs3, hinv⟩ := petrescuMat_inv_perm P.hr P.hu0
  have hs0 : ∀ i, sv i ≠ 0 := fun i h => by have := hs3 i; rw [h] at this; norm_num at this
  have hιs : ∀ i, ι (sv i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hs0 i)
  have hr' : (P.r ^ 2) ^ 2 + P.r ^ 2 + 1 = 0 := by linear_combination (P.r ^ 2 - P.r + 1) * P.hr
  let P' : PetData := ⟨P.r ^ 2, P.u, P.σ.trans π, P.τ.trans π,
    fun k => (P.b k)⁻¹ * ι (sv (P.τ k)), hr', P.hu, P.hval,
    fun k => mul_ne_zero (inv_ne_zero (P.hb k)) (hιs _)⟩
  refine ⟨P', ?_, fun f => ι (sv (P.σ f)), fun f => hιs _, fun f k => ?_⟩
  · show red (ι (P.r ^ 2)) = red (ι P.r) ^ 2
    rw [map_pow, red_pow (s5_norm_ι_r P.hr).le]
  · show (P.b k * ι (petrescuMat P.r P.u (P.σ f) (P.τ k)))⁻¹ =
      ι (sv (P.σ f)) * ((P.b k)⁻¹ * ι (sv (P.τ k)) *
        ι (petrescuMat (P.r ^ 2) P.u (π (P.σ f)) (π (P.τ k))))
    rw [mul_inv, ← map_inv₀, hinv]
    simp only [map_mul]
    ring

/-- The zero-sum condition is preserved under the entrywise inverse (and multiplication of rows by
scalars). -/
theorem zeroSums_of_inv (hZ : P.ZeroSums) {P' : PetData} {e : ZMod 7 → ℂ_[7]}
    (he : ∀ f, e f ≠ 0) (hrel : ∀ f k, (P.row f k)⁻¹ = e f * P'.row f k) : P'.ZeroSums := by
  intro f
  have h1 : P'.row f = fun k => (e f)⁻¹ * (P.row f k)⁻¹ := funext fun k => by
    rw [hrel f k, ← mul_assoc, inv_mul_cancel₀ (he f), one_mul]
  obtain ⟨hs1, hs2⟩ := hZ f
  have hx : ∀ k, (P.row f k)⁻¹ ≠ 0 := fun k => inv_ne_zero (P.row_ne f k)
  constructor
  · obtain ⟨e1, -, hl⟩ := lowVec_mul_left hx (inv_ne_zero (he f))
    rw [h1, hl]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    change e1 * ∑ k, highVec (P.row f) k = 0
    rw [hs2, mul_zero]
  · obtain ⟨e2, -, hh⟩ := highVec_mul_left hx (inv_ne_zero (he f))
    rw [h1, hh]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, highVec_inv]
    rw [hs1, mul_zero]

/-- The width is preserved under the entrywise inverse (and multiplication of rows by scalars). -/
theorem width_of_inv {P' : PetData} {e : ZMod 7 → ℂ_[7]} (he : ∀ f, e f ≠ 0)
    (hrel : ∀ f k, (P.row f k)⁻¹ = e f * P'.row f k) (f : ZMod 7) :
    width (P'.row f) = width (P.row f) := by
  have h1 : P'.row f = fun k => (e f)⁻¹ * (P.row f k)⁻¹ := funext fun k => by
    rw [hrel f k, ← mul_assoc, inv_mul_cancel₀ (he f), one_mul]
  rw [h1, width_mul_left (fun k => inv_ne_zero (P.row_ne f k)) (inv_ne_zero (he f)),
    width_inv (P.row_ne f)]

/-- **Widths of a non-unit table** (§§1–3 of `notes/petrescu-deep-alignment.md`, third item of §1
of `notes/four-petrescu-reduction.md`): the seven widths of a Petrescu table at the endpoint of a
deep edge cannot all be equal. -/
theorem widths_not_const (hZ : P.ZeroSums) : ¬ ∃ w, ∀ f, width (P.row f) = w := by
  rintro ⟨w, hw⟩
  rcases cube_root_red P.hr with h2 | h4
  · obtain ⟨P', hρ', e, he, hrel⟩ := P.exists_inv
    have hZ' : P'.ZeroSums := P.zeroSums_of_inv hZ he hrel
    have hρ4 : P'.ρ = 4 := by
      rw [hρ']
      change red (ι P.r) ^ 2 = 4
      rw [h2]
      norm_num
    exact P'.widths_not_const_of_four hZ' hρ4
      ⟨w, fun f => by rw [P.width_of_inv he hrel f, hw f]⟩
  · exact P.widths_not_const_of_four hZ h4 ⟨w, hw⟩

end PetData

/-! ## 6. `D,P,U`: assembly -/

/-- The valuation table of the outer unit edge `ac` is a row potential plus a column potential, so
the seven rays have the same width at the end `a` (§1 of `notes/four-petrescu-reduction.md`: on a
unit edge the seven ranges are constant). -/
theorem unit_width_const (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hu : ∀ i f, ‖ι (cross S a c i f)‖ = 1) (f f' : ZMod 7) :
    width (xa S a b c f) = width (xa S a b c f') := by
  have key : ∀ f, width (xa S a b c f) = width (fun i => αf S a c i / αf S a b i) := by
    intro f
    refine s5_width_shift (val (βf S a c f)) (fun i => ?_)
    have hc0 : ι (cross S a c i f) ≠ 0 := (map_ne_zero ι).mpr (cross_ne_zero S hac i f)
    have hcv : val (ι (cross S a c i f)) = 0 := (val_eq_zero_iff hc0).mpr (hu i f)
    have h1 := αf_ne_zero S hac i
    have h2 := βf_ne_zero S hac f
    have h3 := αf_ne_zero S hab i
    unfold xa
    rw [uu_cross_factor S hac i f, val_div (mul_ne_zero (mul_ne_zero h1 h2) hc0) h3,
      val_mul (mul_ne_zero h1 h2) hc0, val_mul h1 h2, hcv, val_div h1 h3]
    ring
  rw [key f, key f']

/-- If `bc` is a `P` edge, the coordinates of the rays at the end `b` form a Petrescu row family
(up to row scalars): apply Theorem P to `cross S b c`, absorb the complex phases into the row and
column factors, and use symmetry to take the rays as rows. -/
theorem dpu_petData (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hP : label S b c = .P) :
    ∃ (Q : PetData) (e : ZMod 7 → ℂ_[7]), (∀ f, e f ≠ 0) ∧
      ∀ f j, yb S a b c f j = e f * Q.row f j := by
  obtain ⟨r, u, σ, τ, d₁, d₂, hr, hu1, hv, hd₁, hd₂, hH⟩ :=
    (cross_chad S hbc).petrescu ((label_eq_P_iff S hbc).1 hP)
  have hn : ∀ {x : ℂ}, ‖x‖ = 1 → ι x ≠ 0 := fun hx => by
    rw [map_ne_zero]; intro h0; rw [h0, norm_zero] at hx; norm_num at hx
  let Q : PetData := ⟨r, u, τ, σ, fun j => βf S a b j * αf S b c j * ι (d₁ j), hr, hu1, hv,
    fun j => mul_ne_zero (mul_ne_zero (βf_ne_zero S hab j) (αf_ne_zero S hbc j)) (hn (hd₁ j))⟩
  refine ⟨Q, fun f => βf S b c f * ι (d₂ f),
    fun f => mul_ne_zero (βf_ne_zero S hbc f) (hn (hd₂ f)), fun f j => ?_⟩
  show βf S a b j * uu S b c j f = βf S b c f * ι (d₂ f) *
    ((βf S a b j * αf S b c j * ι (d₁ j)) * ι (petrescuMat r u (τ f) (σ j)))
  have h' : cross S b c j f = d₁ j * petrescuMat r u (σ j) (τ f) * d₂ f := hH j f
  rw [uu_cross_factor S hbc j f, h', petrescuMat_symm r u (σ j) (τ f)]
  simp only [map_mul]
  ring

/-- The zero-sum condition is preserved under multiplication of rows by scalars. -/
theorem zeroSums_of_scaled {Q : PetData} {y : ZMod 7 → ZMod 7 → ℂ_[7]} {e : ZMod 7 → ℂ_[7]}
    (he : ∀ f, e f ≠ 0) (hy : ∀ f j, y f j = e f * Q.row f j)
    (hs : ∀ f, ∑ j, lowVec (y f) j = 0 ∧ ∑ j, highVec (y f) j = 0) : Q.ZeroSums := by
  intro f
  have hyf : y f = fun j => e f * Q.row f j := funext (hy f)
  obtain ⟨e1, he1, hl⟩ := lowVec_mul_left (Q.row_ne f) (he f)
  obtain ⟨e2, he2, hh⟩ := highVec_mul_left (Q.row_ne f) (he f)
  obtain ⟨hs1, hs2⟩ := hs f
  rw [hyf, hl] at hs1
  rw [hyf, hh] at hs2
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hs1 hs2
  exact ⟨(mul_eq_zero.1 hs1).resolve_left he1, (mul_eq_zero.1 hs2).resolve_left he2⟩

/-- Core of `D,P,U` (deep-edge version): a contradiction if `ab` is deep, `bc` is `P` and `ac` is
`U` (second item of §5.1 of `notes/main-proof.md`). -/
theorem dpu_core (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hD : IsDeep S a b) (hP : label S b c = .P) : label S a c ≠ .U := by
  intro hU
  obtain ⟨hu, -⟩ := (label_eq_U_iff S hac).1 hU
  obtain ⟨Q, e, he, hy⟩ := dpu_petData S hab hbc hac hP
  have hDP : ∀ f, DeepPair (xa S a b c f) (yb S a b c f) :=
    fun f => deepPair_of_isDeep S hab hbc hac hD f
  have hZ : Q.ZeroSums :=
    zeroSums_of_scaled he hy fun f => ⟨(hDP f).sum_low_y, (hDP f).sum_high_y⟩
  apply Q.widths_not_const hZ
  refine ⟨width (xa S a b c 0), fun f => ?_⟩
  have h1 : width (Q.row f) = width (yb S a b c f) := by
    rw [show yb S a b c f = fun j => e f * Q.row f j from funext (hy f),
      width_mul_left (Q.row_ne f) (he f)]
  rw [h1, ← (hDP f).width_eq, unit_width_const S hab hbc hac hu f 0]

end Sec5A

/-! ## Final theorems (with the same statements as `no_PPU`, `no_DPU` in `MUB7Main.lean`) -/

set_option linter.unusedVariables false in
/-- §5.1 of the main proof (`notes/petrescu-unit-rank.md`): there is no `P,P,U` triangle. -/
theorem no_PPU' (S : CompleteMUB) (hS : ¬ IsStandard S) {a b c : Fin 8}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : label S a b = .P) (h2 : label S b c = .P) : label S a c ≠ .U := by
  intro hU
  obtain ⟨hu, hJ⟩ := (label_eq_U_iff S hac).1 hU
  rcases (cross_chad S hac).unit_pair' hu with hJ' | ⟨hr, -, -⟩
  · exact hJ hJ'
  · rcases hr with ⟨h3, h4⟩ | ⟨h4, h3⟩
    · obtain ⟨hr1, hr2⟩ := Sec5A.rank_cross_swap S hac hu
      exact Sec5A.ppu_core S hbc.symm hab.symm hac.symm h2 h1
        (Sec5A.norm_cross_swap S hac hu) (by rw [hr1]; exact h4) (by rw [hr2]; exact h3)
    · exact Sec5A.ppu_core S hab hbc hac (by rw [label_symm]; exact h1)
        (by rw [label_symm]; exact h2) hu h4 h3

/-- §5.1 of the main proof (`notes/petrescu-deep-alignment.md`): there is no `D,P,U` triangle.
The `D` edge is first turned into a deep edge by `D_isDeep` (§§3.1–3.2 of the main proof). -/
theorem no_DPU' (S : CompleteMUB) (hS : ¬ IsStandard S) {a b c : Fin 8}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : label S a b = .D) (h2 : label S b c = .P) : label S a c ≠ .U :=
  Sec5A.dpu_core S hab hbc hac (D_isDeep S hS hab h1) h2

end MUB7
