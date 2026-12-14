import MUB7Sec5A

/-!
# The third item of §5.1 of the main proof: there is no `P,P,D` triangle

Corresponds to the third item of §5.1 of `notes/main-proof.md` in its corrected form (the product
identity is `(X⁻)ᵀ Y = √7 H⁻`), together with `notes/petrescu-deep-alignment.md` §§1–3 and §5,
`notes/ppd-leading-terms.md` §§2–4, the last section of `notes/depth-unit-anchor.md` (balance in
the case of zero width), and `notes/petrescu-character.md` (the three-point character lemma, with
the complex absolute-value bound `7 ≤ 9|x|² ≤ 9/2`).

Auxiliary lemmas are `private`, with names prefixed by `s5b`. The file reuses from `MUB7Sec5A`
the definitions and lemmas `lowVec`, `highVec`, `width`, `vmin`, `vmax`, `PetData` (with `row`,
`rows`, `cols`, `ZeroSums`, `IsShape`, `zs_shape`, `widths_const`, `widths_shape`, `row_ne`,
`card_rows`), `DeepPair` (with `width_eq`, `low_x`, `low_y`, `sum_low_y`, `sum_high_y`),
`deepPair_of_isDeep`, `xa`, `yb`, `dpu_rel1`–`dpu_rel4`, `zeroSums_of_scaled`, `lowVec_mul_left`,
`width_inv`, `vmin_inv`, `petrescuMat_symm`, `cube_root_red`, `petCoef`, etc. The final theorem
`MUB7.no_PPD'` has exactly the statement of `no_PPD` in `MUB7Main.lean`.

## Proof outline

Let `ab`, `bc` be `P` edges and `ac` a `D` edge; the common endpoint is `b` and the deep edge is
`ac`. `MUB7Deep.D_isDeep` turns `ac` into a deep edge. The coordinates of the seven rays `f` of `b`
at the two ends of the deep edge (`Sec5A.xa`, `Sec5A.yb`), after taking entrywise inverses, are the
Petrescu row families (up to row scalars) given by Theorem P (`CHad.petrescu`) for `cross S b a`
and `cross S b c`. After abstracting to `DeepRays` and `PPDConfig`:

1. (§2) The deep edge preserves widths and minimal valuations (width zero uses the last section of
   `notes/depth-unit-anchor.md`), and preserves proportionality of leading terms in
   `W = 1^⊥/k1`: `DeepRays.transfer_low`, `transfer_high` (§1 of
   `notes/petrescu-deep-alignment.md`).
2. (§3) The column potential of a single table normalized to `ρ = 4` is of one of two types
   (`Sec5A.PetData.zs_shape`); the widths come from `Sec5A`, and the proportionality classes of
   leading terms are given by fourteen lemmas (the table in §3 of `notes/ppd-leading-terms.md`).
3. (§4) Alignment of the two tables: if one side is inverted (`Cross`), the `G` rows coincide and
   equation (4) `b + b' = w` holds (`Cross.align`); in the same orientation (`Direct`), the three
   blocks of rows coincide block by block and the `G` column potentials agree (`Direct.align`).
4. (§§5–6) Different orientations: `Case1Data.false`; the contribution of the three common `G`
   rows reduces to rank three and that of the other four rows to rank at most two, while the
   right-hand side `g H⁻` reduces to zero (§5 of `notes/petrescu-deep-alignment.md`, first
   paragraph of §4 of `notes/ppd-leading-terms.md`).
5. (§7) Equal orientations: the residual equation `(M⁻)ᵀ diag(λ) Π M + α h⁻hᵀ + δ J = 0` forces
   the relative permutation of the three common points to be cyclic (`PPDConfig.case2`, second
   paragraph of §4 of `notes/ppd-leading-terms.md`).
6. (§8) Reduction of the four orientations `(ρ_P, ρ_Q)`: `PPDConfig.main`.
7. (§§9–10) Extract the configuration from the complete set; once the cube roots agree and the
   blocks are aligned, take the complex conjugate of the whole product and conclude with the
   three-point character lemma (§1).

## On `r ≡ 4` and `r ≡ 2`

The classification of column potentials in `Sec5A` holds only for `ρ = red(ι r) = 4` (for `ρ = 2`,
`det M ≡ 0`). This is handled by the explicit entrywise inversion `exists_invPerm` (relabelling
`petInvPerm = (0 1)(3 5)(4 6)`): `(2, 4)` and `(4, 2)` reduce to `Case1Data`, `(2, 2)` reduces to
`(4, 4)` by a global inversion, and the alignment conclusion is transported back to the original
tables by `aligned_of_inv`. The two tables given by Theorem P are used directly as the two tables
of `PPDConfig`; no prior normalization is needed.
-/

open Matrix

set_option linter.unusedVariables false

namespace MUB7

namespace Sec5B

open Classical
open Sec5A

/-! ## 0. Notation -/

/-- The three indices of `G = {0, 1, 2}` (row and column labels of the `3 × 3` block). -/
def g3 : Fin 3 → ZMod 7 := ![0, 1, 2]

/-- `g3` takes values in `petG`. -/
theorem g3_mem (m : Fin 3) : g3 m ∈ petG := by
  fin_cases m <;> decide

/-- `g3` is injective. -/
theorem g3_injective : Function.Injective g3 := by
  decide

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` on `G`, fixing the other indices. Last section of
  `notes/petrescu-character.md`: a cyclic relabelling of the triple multiplies `h, M` by `r`,
  which can be absorbed into the parameter and the phases. -/
def cyc3 (g : ZMod 7) : ZMod 7 :=
  if g = 0 then 1 else if g = 1 then 2 else if g = 2 then 0 else g

/-- The relabelling `(0 1)(3 5)(4 6)` after entrywise inversion: it reverses `G` (`h ↦ h⁻`) and
  swaps `A, D` (last section of `notes/petrescu-character.md`: swapping the two pairs and
  reversing the triple, then multiplying the `G` positions of both axes by `h_i`, gives `Q(u⁻¹)`;
  cf. the rewriting for negative parameter depth in §2 of `notes/ppd-leading-terms.md`).
  Here `H_r(u)⁻ = H_{r²}(u⁻¹)` entrywise, and `H_R(w⁻¹)_{ij} = s_i s_j H_R(w)_{π i, π j}` with
  `s = (R, R², 1, 1, 1, 1, 1)`. -/
def petInvPerm : Equiv.Perm (ZMod 7) :=
  Equiv.swap 0 1 * Equiv.swap 3 5 * Equiv.swap 4 6

/-- Two Petrescu tables are aligned at the common endpoint (rows = rays of the common basis):
  `A` rows correspond to `A` rows, `D` rows to `D` rows, and the relative permutation of the three
  `G` rows is a power of the 3-cycle. This is the output of the second paragraph of §4 of
  `notes/ppd-leading-terms.md` (the relation in the same orientation matches `A` with `A` and `D`
  with `D`, and `Π` can only be a cyclic shift), and it is the hypothesis of the three-point
  character lemma. -/
def Aligned (σ σ' : Equiv.Perm (ZMod 7)) : Prop :=
  (∀ f, σ f ∈ petA → σ' f ∈ petA) ∧ (∀ f, σ f ∈ petD → σ' f ∈ petD) ∧
    ∃ n : ℕ, n < 3 ∧ ∀ f, σ f ∈ petG → σ' f = cyc3^[n] (σ f)

/-- Proportionality modulo constants: `w ∈ k^× v + k 1` (last paragraph of §1 of
  `notes/petrescu-deep-alignment.md`: whether leading terms are proportional in `W = 1^⊥/k1` is a
  relation shared by the two ends of a deep edge). The relation is symmetric:
  `v = c⁻¹ w - (d/c) 1`. -/
def ModProp (v w : ZMod 7 → k7) : Prop :=
  ∃ c d : k7, c ≠ 0 ∧ ∀ k, w k = c * v k + d

/-! ### 0.1 Private auxiliary lemmas -/

/-- Ultrametric: `‖h - 1‖ < 1` implies `‖h‖ = 1`. -/
private theorem s5b_norm_eq_one_of_near {h : ℂ_[7]} (hh : ‖h - 1‖ < 1) : ‖h‖ = 1 := by
  have hlt : ‖h - 1‖ < ‖(1 : ℂ_[7])‖ := by rw [norm_one]; exact hh
  have e : h = 1 + (h - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one]
  exact max_eq_left hh.le

/-- `‖ι g‖ > 0`. -/
private theorem s5b_gC_norm_pos : 0 < ‖ι gC‖ :=
  norm_pos_iff.2 ((map_ne_zero ι).2 gC_ne_zero)

/-- An element with `H ≡ 1 (mod g)` is a unit. -/
private theorem s5b_norm_near {h : ℂ_[7]} (hh : ‖h - 1‖ ≤ ‖ι gC‖) : ‖h‖ = 1 :=
  s5b_norm_eq_one_of_near (hh.trans_lt norm_ι_gC_lt_one)

private theorem s5b_ne_zero_near {h : ℂ_[7]} (hh : ‖h - 1‖ ≤ ‖ι gC‖) : h ≠ 0 := fun h0 => by
  have := s5b_norm_near hh
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- Ultrametric: the difference of two integral elements is integral. -/
private theorem s5b_norm_sub_le_one {a b : ℂ_[7]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max a (-b)).trans (max_le ha (by rwa [norm_neg]))

/-- If `H ≡ 1 (mod g)`, so is its entrywise inverse (a private proof of
`Sec5A.norm_inv_sub_one_le`). -/
private theorem s5b_norm_inv_sub_one_le {h : ℂ_[7]} (hh : ‖h - 1‖ ≤ ‖ι gC‖) :
    ‖h⁻¹ - 1‖ ≤ ‖ι gC‖ := by
  have hn := s5b_norm_near hh
  have h0 := s5b_ne_zero_near hh
  have e : h⁻¹ - 1 = -(h⁻¹ * (h - 1)) := by field_simp; ring
  rw [e, norm_neg, norm_mul, norm_inv, hn, inv_one, one_mul]
  exact hh

/-- Some coordinate attains the minimal valuation. -/
private theorem s5b_exists_vmin (x : ZMod 7 → ℂ_[7]) : ∃ k, val (x k) = vmin x := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => val (x k))
  exact ⟨k, hk.symm⟩

private theorem s5b_exists_vmax (x : ZMod 7 → ℂ_[7]) : ∃ k, val (x k) = vmax x := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => val (x k))
  exact ⟨k, hk.symm⟩

/-- Entrywise equal valuations give equal minimal valuations. -/
private theorem s5b_vmin_congr {x y : ZMod 7 → ℂ_[7]} (h : ∀ k, val (x k) = val (y k)) :
    vmin x = vmin y := by
  unfold vmin
  simp only [h]

private theorem s5b_vmax_congr {x y : ZMod 7 → ℂ_[7]} (h : ∀ k, val (x k) = val (y k)) :
    vmax x = vmax y := by
  unfold vmax
  simp only [h]

/-- The image in `ℂ₇` of a primitive cube root of unity is a unit. -/
private theorem s5b_norm_ι_cube {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : ‖ι r‖ = 1 := by
  have h3 : (ι r) ^ 3 = 1 := by
    rw [← map_pow, show r ^ 3 = 1 by linear_combination (r - 1) * hr, map_one]
  have h := congrArg norm h3
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h

/-- The 49 entries of `petrescuMat` (evaluated entrywise). -/
private theorem s5b_pm (r u : ℂ) :
    petrescuMat r u 0 0 = -1 ∧
    petrescuMat r u 0 1 = r ∧
    petrescuMat r u 0 2 = 1 ∧
    petrescuMat r u 0 3 = r ∧
    petrescuMat r u 0 4 = r ∧
    petrescuMat r u 0 5 = 1 ∧
    petrescuMat r u 0 6 = 1 ∧
    petrescuMat r u 1 0 = r ∧
    petrescuMat r u 1 1 = -r ∧
    petrescuMat r u 1 2 = r ^ 2 ∧
    petrescuMat r u 1 3 = r ^ 2 ∧
    petrescuMat r u 1 4 = r ^ 2 ∧
    petrescuMat r u 1 5 = 1 ∧
    petrescuMat r u 1 6 = 1 ∧
    petrescuMat r u 2 0 = 1 ∧
    petrescuMat r u 2 1 = r ^ 2 ∧
    petrescuMat r u 2 2 = -r ^ 2 ∧
    petrescuMat r u 2 3 = 1 ∧
    petrescuMat r u 2 4 = 1 ∧
    petrescuMat r u 2 5 = 1 ∧
    petrescuMat r u 2 6 = 1 ∧
    petrescuMat r u 3 0 = r ∧
    petrescuMat r u 3 1 = r ^ 2 ∧
    petrescuMat r u 3 2 = 1 ∧
    petrescuMat r u 3 3 = u ∧
    petrescuMat r u 3 4 = -u ∧
    petrescuMat r u 3 5 = r ^ 2 ∧
    petrescuMat r u 3 6 = r ∧
    petrescuMat r u 4 0 = r ∧
    petrescuMat r u 4 1 = r ^ 2 ∧
    petrescuMat r u 4 2 = 1 ∧
    petrescuMat r u 4 3 = -u ∧
    petrescuMat r u 4 4 = u ∧
    petrescuMat r u 4 5 = r ∧
    petrescuMat r u 4 6 = r ^ 2 ∧
    petrescuMat r u 5 0 = 1 ∧
    petrescuMat r u 5 1 = 1 ∧
    petrescuMat r u 5 2 = 1 ∧
    petrescuMat r u 5 3 = r ^ 2 ∧
    petrescuMat r u 5 4 = r ∧
    petrescuMat r u 5 5 = u⁻¹ ∧
    petrescuMat r u 5 6 = -u⁻¹ ∧
    petrescuMat r u 6 0 = 1 ∧
    petrescuMat r u 6 1 = 1 ∧
    petrescuMat r u 6 2 = 1 ∧
    petrescuMat r u 6 3 = r ∧
    petrescuMat r u 6 4 = r ^ 2 ∧
    petrescuMat r u 6 5 = -u⁻¹ ∧
    petrescuMat r u 6 6 = u⁻¹ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A sum over `ZMod 7` expanded into seven terms. -/
private theorem s5b_sum7 {M : Type*} [AddCommMonoid M] (F : ZMod 7 → M) :
    ∑ k, F k = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 :=
  Fin.sum_univ_seven F

/-- The conjugate of a primitive cube root of unity is its square. -/
private theorem s5b_conj_r {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : starRingEnd ℂ r = r ^ 2 := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have hn : ‖r‖ = 1 := by
    have h := congrArg norm h3
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg r) (by norm_num)).1 h
  have h1 : starRingEnd ℂ r * r = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  calc starRingEnd ℂ r = starRingEnd ℂ r * r ^ 3 := by rw [h3, mul_one]
    _ = (starRingEnd ℂ r * r) * r ^ 2 := by ring
    _ = r ^ 2 := by rw [h1, one_mul]

/-- Powers of a cube root of unity reduce to linear combinations of `1, r`. -/
private theorem s5b_rpow {r : ℂ} (hr : r ^ 2 + r + 1 = 0) :
    r ^ 2 = -1 - r ∧
    r ^ 3 = 1 ∧
    r ^ 4 = r ∧
    r ^ 5 = -1 - r ∧
    r ^ 6 = 1 ∧
    r ^ 7 = r ∧
    r ^ 8 = -1 - r ∧
    r ^ 9 = 1 ∧
    r ^ 10 = r ∧
    r ^ 11 = -1 - r ∧
    r ^ 12 = 1 ∧
    r ^ 13 = r ∧
    r ^ 14 = -1 - r ∧
    r ^ 15 = 1 ∧
    r ^ 16 = r := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (0) * h3 + hr
  · linear_combination (r ^ 0) * h3
  · linear_combination (r ^ 1) * h3
  · linear_combination (r ^ 2) * h3 + hr
  · linear_combination (r ^ 0 + r ^ 3) * h3
  · linear_combination (r ^ 1 + r ^ 4) * h3
  · linear_combination (r ^ 2 + r ^ 5) * h3 + hr
  · linear_combination (r ^ 0 + r ^ 3 + r ^ 6) * h3
  · linear_combination (r ^ 1 + r ^ 4 + r ^ 7) * h3
  · linear_combination (r ^ 2 + r ^ 5 + r ^ 8) * h3 + hr
  · linear_combination (r ^ 0 + r ^ 3 + r ^ 6 + r ^ 9) * h3
  · linear_combination (r ^ 1 + r ^ 4 + r ^ 7 + r ^ 10) * h3
  · linear_combination (r ^ 2 + r ^ 5 + r ^ 8 + r ^ 11) * h3 + hr
  · linear_combination (r ^ 0 + r ^ 3 + r ^ 6 + r ^ 9 + r ^ 12) * h3
  · linear_combination (r ^ 1 + r ^ 4 + r ^ 7 + r ^ 10 + r ^ 13) * h3

/-- Characteristic seven: a natural number not divisible by seven is nonzero in `k7`. -/
private theorem s5b_k7_natCast_ne_zero {n : ℕ} (h : ¬ 7 ∣ n) : (n : k7) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k7 7]
  exact h

/-! ## 1. The three-point character lemma -/

section Character

variable (r : ℂ) (Z : ZMod 7 → ℂ)

/-- The expansion of `notes/petrescu-character.md`: `Z_G = z 1 + x h + y h̄` (`h = (r, r², 1)`,
  `h̄ = (r², r, 1)`), `Z_A = (a + p, a - p)`, `Z_D = (d + q, d - q)`. This is `z`. -/
noncomputable def cz : ℂ := (Z 0 + Z 1 + Z 2) / 3
/-- `x` (the coefficient of `h`, `= ⟨Z_G, h⟩ / 3`). -/
noncomputable def cx : ℂ := (Z 0 * r ^ 2 + Z 1 * r + Z 2) / 3
/-- `y` (the coefficient of `h̄`). -/
noncomputable def cy : ℂ := (Z 0 * r + Z 1 * r ^ 2 + Z 2) / 3
/-- `a`. -/
noncomputable def ca : ℂ := (Z 3 + Z 4) / 2
/-- `p`. -/
noncomputable def cp : ℂ := (Z 3 - Z 4) / 2
/-- `d`. -/
noncomputable def cd : ℂ := (Z 5 + Z 6) / 2
/-- `q`. -/
noncomputable def cq : ℂ := (Z 5 - Z 6) / 2
/-- `notes/petrescu-character.md`: at the three positions of `G × G` with `θ = h_i`,
  `θ h̄_j = r`, we have `L = C - xθ + 2r y θ̄` with `3C = z + 6d + (z + 6a) r + 7 z r̄`
  (`r̄ = r²`). -/
noncomputable def cC : ℂ := (cz Z + 6 * cd Z + (cz Z + 6 * ca Z) * r + 7 * cz Z * r ^ 2) / 3

end Character

/-- The matrix `L = Q(u) diag(Z) conj(Q(v))` of the three-point character lemma. The matrix `Q(u)`
  of the note (`M_ij = (h_i + h_j + γ h̄_i h̄_j)/3`, `γ = 1 + 3r`) agrees entrywise with
  `petrescuMat r u`. -/
noncomputable def charL (r u v : ℂ) (Z : ZMod 7 → ℂ) : Matrix (ZMod 7) (ZMod 7) ℂ :=
  petrescuMat r u * Matrix.diagonal Z * (petrescuMat r v).map (starRingEnd ℂ)

/-- A primitive cube root of unity has absolute value one. -/
theorem norm_cube_root {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : ‖r‖ = 1 := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have h := congrArg norm h3
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg r) (by norm_num)).1 h

/-- The entries of `charL` written as sums of seven terms. -/
private theorem s5b_charL_apply (r u v : ℂ) (Z : ZMod 7 → ℂ) (i j : ZMod 7) :
    charL r u v Z i j =
      ∑ k, petrescuMat r u i k * Z k * starRingEnd ℂ (petrescuMat r v k j) := by
  rw [charL, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.map_apply]

/-- Transposition: `charL r v u (conj ∘ Z) i j = conj (charL r u v Z j i)` (`petrescuMat` is
symmetric). -/
private theorem s5b_charL_T (r u v : ℂ) (Z : ZMod 7 → ℂ) (i j : ZMod 7) :
    charL r v u (fun k => starRingEnd ℂ (Z k)) i j = starRingEnd ℂ (charL r u v Z j i) := by
  rw [s5b_charL_apply, s5b_charL_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, Complex.conj_conj, petrescuMat_symm r v i k, petrescuMat_symm r u k j]
  ring

/-- A complex number of squared modulus seven: `w w̄ = 7`. -/
private theorem s5b_nsq {w : ℂ} (h : Complex.normSq w = 7) : w * starRingEnd ℂ w = 7 := by
  rw [Complex.mul_conj, h]
  norm_num

private theorem s5b_mul_conj (w : ℂ) : (Complex.normSq w : ℂ) = w * starRingEnd ℂ w :=
  (Complex.mul_conj w).symm

set_option linter.unusedSimpArgs false in
/-- The three positions of `G × G` (`θ = h_i`, `θ h̄_j = r`): `L = C - xθ + 2ry θ̄`. -/
private theorem s5b_L_GG {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (Z : ZMod 7 → ℂ) :
    charL r u v Z 0 2 = cC r Z - cx r Z * r + 2 * r * cy r Z * r ^ 2 ∧
    charL r u v Z 1 0 = cC r Z - cx r Z * r ^ 2 + 2 * r * cy r Z * r ∧
    charL r u v Z 2 1 = cC r Z - cx r Z + 2 * r * cy r Z := by
  have hc := s5b_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5b_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5b_pm r v
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [s5b_charL_apply, s5b_sum7]
    simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66, q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66, map_neg, map_one, map_pow, map_inv₀, hc]
    simp only [cC, cz, cx, cy, ca, cp, cd, cq]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf

set_option linter.unusedSimpArgs false in
/-- The two `A` rows on the `G` columns: `L = z - d + yφ + γ̄ x φ̄ ± (2upφ + (r² - r)q)` with
  `φ = h̄_j`, `γ̄ = 1 + 3r²`. -/
private theorem s5b_L_A {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (Z : ZMod 7 → ℂ) :
    charL r u v Z 3 0 = cz Z - cd Z + cy r Z * r ^ 2 + (1 + 3 * r ^ 2) * cx r Z * r +
      (2 * u * cp Z * r ^ 2 + (r ^ 2 - r) * cq Z) ∧
    charL r u v Z 4 0 = cz Z - cd Z + cy r Z * r ^ 2 + (1 + 3 * r ^ 2) * cx r Z * r -
      (2 * u * cp Z * r ^ 2 + (r ^ 2 - r) * cq Z) ∧
    charL r u v Z 3 1 = cz Z - cd Z + cy r Z * r + (1 + 3 * r ^ 2) * cx r Z * r ^ 2 +
      (2 * u * cp Z * r + (r ^ 2 - r) * cq Z) ∧
    charL r u v Z 4 1 = cz Z - cd Z + cy r Z * r + (1 + 3 * r ^ 2) * cx r Z * r ^ 2 -
      (2 * u * cp Z * r + (r ^ 2 - r) * cq Z) ∧
    charL r u v Z 3 2 = cz Z - cd Z + cy r Z + (1 + 3 * r ^ 2) * cx r Z +
      (2 * u * cp Z + (r ^ 2 - r) * cq Z) ∧
    charL r u v Z 4 2 = cz Z - cd Z + cy r Z + (1 + 3 * r ^ 2) * cx r Z -
      (2 * u * cp Z + (r ^ 2 - r) * cq Z) := by
  have hc := s5b_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5b_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5b_pm r v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [s5b_charL_apply, s5b_sum7]
    simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66, q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66, map_neg, map_one, map_pow, map_inv₀, hc]
    simp only [cC, cz, cx, cy, ca, cp, cd, cq]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf

set_option linter.unusedSimpArgs false in
/-- The two `D` rows on the `G` columns: `L = (z - a)φ + x + γ̄ y φ̄ ± ((r² - r) p φ + 2u⁻¹ q)`. -/
private theorem s5b_L_D {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (Z : ZMod 7 → ℂ) :
    charL r u v Z 5 0 = (cz Z - ca Z) * r ^ 2 + cx r Z + (1 + 3 * r ^ 2) * cy r Z * r +
      ((r ^ 2 - r) * cp Z * r ^ 2 + 2 * u⁻¹ * cq Z) ∧
    charL r u v Z 6 0 = (cz Z - ca Z) * r ^ 2 + cx r Z + (1 + 3 * r ^ 2) * cy r Z * r -
      ((r ^ 2 - r) * cp Z * r ^ 2 + 2 * u⁻¹ * cq Z) ∧
    charL r u v Z 5 1 = (cz Z - ca Z) * r + cx r Z + (1 + 3 * r ^ 2) * cy r Z * r ^ 2 +
      ((r ^ 2 - r) * cp Z * r + 2 * u⁻¹ * cq Z) ∧
    charL r u v Z 6 1 = (cz Z - ca Z) * r + cx r Z + (1 + 3 * r ^ 2) * cy r Z * r ^ 2 -
      ((r ^ 2 - r) * cp Z * r + 2 * u⁻¹ * cq Z) ∧
    charL r u v Z 5 2 = (cz Z - ca Z) + cx r Z + (1 + 3 * r ^ 2) * cy r Z +
      ((r ^ 2 - r) * cp Z + 2 * u⁻¹ * cq Z) ∧
    charL r u v Z 6 2 = (cz Z - ca Z) + cx r Z + (1 + 3 * r ^ 2) * cy r Z -
      ((r ^ 2 - r) * cp Z + 2 * u⁻¹ * cq Z) := by
  have hc := s5b_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5b_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5b_pm r v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [s5b_charL_apply, s5b_sum7]
    simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66, q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66, map_neg, map_one, map_pow, map_inv₀, hc]
    simp only [cC, cz, cx, cy, ca, cp, cd, cq]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf

/-- First paragraph of the proof in `notes/petrescu-character.md`: `|z|² + |x|² + |y|² = 1` and
  `|a|² + |p|² = |d|² + |q|² = 1` (`1, h, h̄` are pairwise orthogonal of squared norm three). -/
theorem char_norms {r : ℂ} (hr : r ^ 2 + r + 1 = 0) {Z : ZMod 7 → ℂ} (hZ : ∀ j, ‖Z j‖ = 1) :
    Complex.normSq (cz Z) + Complex.normSq (cx r Z) + Complex.normSq (cy r Z) = 1 ∧
      Complex.normSq (ca Z) + Complex.normSq (cp Z) = 1 ∧
      Complex.normSq (cd Z) + Complex.normSq (cq Z) = 1 := by
  have hc := s5b_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  have n : ∀ j, Z j * starRingEnd ℂ (Z j) = 1 := fun j => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hZ j]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ofReal_injective <;> push_cast <;>
    simp only [s5b_mul_conj] <;> simp only [cz, cx, cy, ca, cp, cd, cq] <;>
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, hc]
  · linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 3 : ℂ) * n 0 + (1 / 3 : ℂ) * n 1 + (1 / 3 : ℂ) * n 2
  · linear_combination (1 / 2 : ℂ) * n 3 + (1 / 2 : ℂ) * n 4
  · linear_combination (1 / 2 : ℂ) * n 5 + (1 / 2 : ℂ) * n 6

/-- Equation (1): squared modulus seven at the six positions of `A × G` gives
`|z - d|² + |y|² + 7|x|² = 4|a|² + 3|d|²`. -/
private theorem s5b_eq1 {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ j, ‖Z j‖ = 1)
    (hL : ∀ i ∈ petA, ∀ j ∈ petG, Complex.normSq (charL r u v Z i j) = 7) :
    Complex.normSq (cz Z - cd Z) + Complex.normSq (cy r Z) + 7 * Complex.normSq (cx r Z) =
      4 * Complex.normSq (ca Z) + 3 * Complex.normSq (cd Z) := by
  have hc := s5b_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  obtain ⟨-, hap, hdq⟩ := char_norms hr hZ
  have hap' : ca Z * starRingEnd ℂ (ca Z) + cp Z * starRingEnd ℂ (cp Z) = 1 := by
    simp only [Complex.mul_conj]; exact_mod_cast hap
  have hdq' : cd Z * starRingEnd ℂ (cd Z) + cq Z * starRingEnd ℂ (cq Z) = 1 := by
    simp only [Complex.mul_conj]; exact_mod_cast hdq
  have hu' : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  obtain ⟨f30, f40, f31, f41, f32, f42⟩ := s5b_L_A (u := u) (v := v) hr Z
  have E30 := s5b_nsq (hL 3 (by decide) 0 (by decide))
  have E40 := s5b_nsq (hL 4 (by decide) 0 (by decide))
  have E31 := s5b_nsq (hL 3 (by decide) 1 (by decide))
  have E41 := s5b_nsq (hL 4 (by decide) 1 (by decide))
  have E32 := s5b_nsq (hL 3 (by decide) 2 (by decide))
  have E42 := s5b_nsq (hL 4 (by decide) 2 (by decide))
  rw [f30] at E30
  rw [f40] at E40
  rw [f31] at E31
  rw [f41] at E41
  rw [f32] at E32
  rw [f42] at E42
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hc]
    at E30 E40 E31 E41 E32 E42
  apply Complex.ofReal_injective
  push_cast
  simp only [s5b_mul_conj, map_sub]
  linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 6 : ℂ) * (E30 + E40 + E31 + E41 + E32 + E42) -
    4 * cp Z * starRingEnd ℂ (cp Z) * hu' - 4 * hap' - 3 * hdq'

/-- `notes/petrescu-character.md`: on the `G` columns, the `A` rows satisfy
  `L = z - d + yφ + γ̄ x φ̄ ± (2u p φ + (r² - r) q)` (`φ = h̄_j`); averaging the squared moduli of
  the two signs and then over `φ` gives equation (1), `|z - d|² + |y|² + 7|x|² = 4|a|² + 3|d|²`.
  Applying this once more to the transpose (`charL r u v Z i j = conj (charL r v u (conj ∘ Z) j i)`,
  using the positions of `G × A`) exchanges `x, y`, and subtracting gives `|x| = |y|`. -/
theorem char_xy {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ j, ‖Z j‖ = 1)
    (hL : ∀ i j, (i ∈ petA ∧ j ∈ petG) ∨ (i ∈ petG ∧ j ∈ petA) →
      Complex.normSq (charL r u v Z i j) = 7) :
    Complex.normSq (cx r Z) = Complex.normSq (cy r Z) := by
  have hc := s5b_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  have h1 := s5b_eq1 hr hu hZ fun i hi j hj => hL i j (Or.inl ⟨hi, hj⟩)
  set Z' : ZMod 7 → ℂ := fun k => starRingEnd ℂ (Z k) with hZ'
  have hZ'n : ∀ j, ‖Z' j‖ = 1 := fun j => by rw [hZ', Complex.norm_conj, hZ j]
  have h2 := s5b_eq1 (u := v) (v := u) hr hv hZ'n fun i hi j hj => by
    rw [hZ', s5b_charL_T, Complex.normSq_conj]
    exact hL j i (Or.inr ⟨hj, hi⟩)
  have ez : cz Z' = starRingEnd ℂ (cz Z) := by
    simp only [hZ', cz, map_add, map_div₀, map_ofNat]
  have ed : cd Z' = starRingEnd ℂ (cd Z) := by
    simp only [hZ', cd, map_add, map_div₀, map_ofNat]
  have ea : ca Z' = starRingEnd ℂ (ca Z) := by
    simp only [hZ', ca, map_add, map_div₀, map_ofNat]
  have ex : cx r Z' = starRingEnd ℂ (cy r Z) := by
    simp only [hZ', cx, cy, map_add, map_mul, map_div₀, map_pow, map_ofNat, hc]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf
  have ey : cy r Z' = starRingEnd ℂ (cx r Z) := by
    simp only [hZ', cx, cy, map_add, map_mul, map_div₀, map_pow, map_ofNat, hc]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf
  rw [ez, ed, ea, ex, ey, ← map_sub, Complex.normSq_conj, Complex.normSq_conj,
    Complex.normSq_conj, Complex.normSq_conj, Complex.normSq_conj] at h2
  linarith

/-- `notes/petrescu-character.md`: if `x = y = 0`, then `|2upφ + (r² - r)q|` is constant on the
  three points, so `pq = 0`. If `p = 0`, then `|a| = 1` and `4 + 3|d|² > (1 + |d|)²` violates (1);
  if `q = 0`, the `D` rows (`L = (z - a)φ + x + γ̄ y φ̄ ± ((r² - r) p φ + 2u⁻¹ q)`) give
  `|z - a|² = 4 + 3|a|²`, which is equally impossible. -/
theorem char_xy_ne {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ j, ‖Z j‖ = 1)
    (hL : ∀ i j, (i ∈ petA ∨ i ∈ petD) → j ∈ petG → Complex.normSq (charL r u v Z i j) = 7) :
    cx r Z ≠ 0 ∨ cy r Z ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨hx, hy⟩ := hcon
  have hc := s5b_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  obtain ⟨hzxy, hap, hdq⟩ := char_norms hr hZ
  rw [hx, hy, Complex.normSq_zero, add_zero, add_zero] at hzxy
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hr0 : r - r ^ 2 ≠ 0 := by
    intro h
    have h1 : r = 1 ∨ r = 0 := by
      have : r * (1 - r) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inr h'
      · exact Or.inl (by linear_combination -h')
    rcases h1 with h1 | h1 <;> rw [h1] at hr <;> norm_num at hr
  -- equation (1) (`x = y = 0`)
  have h1 := s5b_eq1 hr hu hZ fun i hi j hj => hL i j (Or.inl hi) hj
  rw [hx, hy, Complex.normSq_zero, mul_zero, add_zero, add_zero] at h1
  obtain ⟨f30, f40, f31, f41, f32, f42⟩ := s5b_L_A (u := u) (v := v) hr Z
  have E30 := s5b_nsq (hL 3 0 (Or.inl (by decide)) (by decide))
  have E40 := s5b_nsq (hL 4 0 (Or.inl (by decide)) (by decide))
  have E31 := s5b_nsq (hL 3 1 (Or.inl (by decide)) (by decide))
  have E41 := s5b_nsq (hL 4 1 (Or.inl (by decide)) (by decide))
  have E32 := s5b_nsq (hL 3 2 (Or.inl (by decide)) (by decide))
  have E42 := s5b_nsq (hL 4 2 (Or.inl (by decide)) (by decide))
  rw [f30, hx, hy] at E30
  rw [f40, hx, hy] at E40
  rw [f31, hx, hy] at E31
  rw [f41, hx, hy] at E41
  rw [f32, hx, hy] at E32
  rw [f42, hx, hy] at E42
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero, hc]
    at E30 E40 E31 E41 E32 E42
  -- `|2upφ + (r² - r)q|` is constant on the three points, so `u p (r - r²) q̄ = 0`
  have hw : u * cp Z * ((r - r ^ 2) * starRingEnd ℂ (cq Z)) = 0 := by
    linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 12 : ℂ) *
      (r * (E30 + E40) + r ^ 2 * (E31 + E41) + (E32 + E42))
  have hpq : cp Z = 0 ∨ cq Z = 0 := by
    rcases mul_eq_zero.1 hw with h | h
    · exact Or.inl ((mul_eq_zero.1 h).resolve_left hu0)
    · exact Or.inr ((map_eq_zero _).1 ((mul_eq_zero.1 h).resolve_left hr0))
  have hz1 : ‖cz Z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hzxy
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 hzxy
  rcases hpq with hp | hq
  · -- `p = 0`: `|a| = 1` and `|z - d|² = 4 + 3|d|² > (1 + |d|)²`
    rw [hp, Complex.normSq_zero, add_zero] at hap
    rw [hap] at h1
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
    have ht : ‖cz Z - cd Z‖ ≤ 1 + ‖cd Z‖ := by
      have := norm_sub_le (cz Z) (cd Z); rw [hz1] at this; exact this
    have hd0 := norm_nonneg (cd Z)
    nlinarith [norm_nonneg (cz Z - cd Z), sq_nonneg (‖cd Z‖ - 1 / 2)]
  · -- `q = 0`: the `D` rows give `|z - a|² + 3|p|² = 7`
    rw [hq, Complex.normSq_zero, add_zero] at hdq
    obtain ⟨-, -, -, -, f52, f62⟩ := s5b_L_D (u := u) (v := v) hr Z
    have E52 := s5b_nsq (hL 5 2 (Or.inr (by decide)) (by decide))
    have E62 := s5b_nsq (hL 6 2 (Or.inr (by decide)) (by decide))
    rw [f52, hx, hy, hq] at E52
    rw [f62, hx, hy, hq] at E62
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero,
      map_inv₀, hc] at E52 E62
    have h2 : Complex.normSq (cz Z - ca Z) + 3 * Complex.normSq (cp Z) = 7 := by
      apply Complex.ofReal_injective
      push_cast
      simp only [s5b_mul_conj, map_sub]
      linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 2 : ℂ) * (E52 + E62)
    have h3 : Complex.normSq (cz Z - ca Z) = 4 + 3 * Complex.normSq (ca Z) := by linarith
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h3
    have ht : ‖cz Z - ca Z‖ ≤ 1 + ‖ca Z‖ := by
      have := norm_sub_le (cz Z) (ca Z); rw [hz1] at this; exact this
    have ha0 := norm_nonneg (ca Z)
    nlinarith [norm_nonneg (cz Z - ca Z), sq_nonneg (‖ca Z‖ - 1 / 2)]

/-- `notes/petrescu-character.md`: at the three positions of `G × G`, `L = C + Uθ + Vθ̄`
  (`U = -x`, `V = 2ry`); constant squared modulus seven gives `|C|² + |x|² + 4|y|² = 7` and
  `U C̄ + C V̄ + V Ū = 0` (the coefficient of the linear term in `θ` vanishes). -/
theorem char_GG {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ j, ‖Z j‖ = 1)
    (hL : ∀ i ∈ petG, ∀ j ∈ petG, Complex.normSq (charL r u v Z i j) = 7) :
    Complex.normSq (cC r Z) + Complex.normSq (cx r Z) + 4 * Complex.normSq (cy r Z) = 7 ∧
      -cx r Z * starRingEnd ℂ (cC r Z) + cC r Z * starRingEnd ℂ (2 * r * cy r Z) +
        2 * r * cy r Z * starRingEnd ℂ (-cx r Z) = 0 := by
  have hc := s5b_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  obtain ⟨f02, f10, f21⟩ := s5b_L_GG (u := u) (v := v) hr Z
  have E02 := s5b_nsq (hL 0 (by decide) 2 (by decide))
  have E10 := s5b_nsq (hL 1 (by decide) 0 (by decide))
  have E21 := s5b_nsq (hL 2 (by decide) 1 (by decide))
  rw [f02] at E02
  rw [f10] at E10
  rw [f21] at E21
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hc] at E02 E10 E21
  refine ⟨?_, ?_⟩
  · apply Complex.ofReal_injective
    push_cast
    simp only [s5b_mul_conj]
    linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 3 : ℂ) * (E02 + E10 + E21)
  · simp only [map_mul, map_neg, map_ofNat, hc]
    linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 3 : ℂ) * (r ^ 2 * E02 + r * E10 + E21)

/-- The reverse triangle inequality of `notes/petrescu-character.md`:
  `|U C̄ + C V̄| ≥ |C|(|V| - |U|) = |C||U|`, whereas it equals `|V Ū| = 2|U|²`. -/
theorem char_bound {C U V : ℂ}
    (h : U * starRingEnd ℂ C + C * starRingEnd ℂ V + V * starRingEnd ℂ U = 0)
    (hV : ‖V‖ = 2 * ‖U‖) : ‖C‖ * ‖U‖ ≤ 2 * ‖U‖ ^ 2 := by
  have h1 : U * starRingEnd ℂ C + C * starRingEnd ℂ V = -(V * starRingEnd ℂ U) := by
    linear_combination h
  have h2 : ‖U * starRingEnd ℂ C + C * starRingEnd ℂ V‖ = 2 * ‖U‖ ^ 2 := by
    rw [h1, norm_neg, norm_mul, Complex.norm_conj, hV]; ring
  have h3 : ‖C * starRingEnd ℂ V‖ - ‖U * starRingEnd ℂ C‖ ≤
      ‖U * starRingEnd ℂ C + C * starRingEnd ℂ V‖ := by
    have := norm_sub_norm_le (C * starRingEnd ℂ V) (-(U * starRingEnd ℂ C))
    rw [norm_neg, sub_neg_eq_add, add_comm] at this
    exact this
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hV, h2] at h3
  nlinarith [h3]

/-- **Three-point character lemma** (`notes/petrescu-character.md`): for unimodular `u, v` and
  seven unimodular `Z_j`, the entries of `L = Q(u) diag(Z) conj(Q(v))` cannot all have modulus
  `√7`. Assembled from the lemmas above: `7 = |C|² + 5|x|² ≤ 9|x|² ≤ 9/2`. -/
theorem char_lemma {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (Z : ZMod 7 → ℂ) (hZ : ∀ j, ‖Z j‖ = 1) :
    ¬ ∀ i j, Complex.normSq (charL r u v Z i j) = 7 := by
  intro hL
  obtain ⟨h0, -, -⟩ := char_norms hr hZ
  have hxy := char_xy hr hu hv hZ fun i j _ => hL i j
  have hne := char_xy_ne hr hu hv hZ fun i j _ _ => hL i j
  obtain ⟨hG1, hG2⟩ := char_GG hr hu hv hZ fun i _ j _ => hL i j
  have hnx : ‖cy r Z‖ = ‖cx r Z‖ := by
    have h1 := Complex.normSq_eq_norm_sq (cx r Z)
    have h2 := Complex.normSq_eq_norm_sq (cy r Z)
    have h3 : ‖cy r Z‖ ^ 2 = ‖cx r Z‖ ^ 2 := by rw [← h1, ← h2, hxy]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
  have hV : ‖2 * r * cy r Z‖ = 2 * ‖-cx r Z‖ := by
    rw [norm_mul, norm_mul, norm_cube_root hr, hnx, norm_neg]
    norm_num
  have hb := char_bound hG2 hV
  rw [norm_neg] at hb
  have hxpos : 0 < ‖cx r Z‖ := by
    rcases hne with h | h
    · exact norm_pos_iff.2 h
    · rw [← hnx]; exact norm_pos_iff.2 h
  have hC : ‖cC r Z‖ ≤ 2 * ‖cx r Z‖ := by
    have : ‖cC r Z‖ * ‖cx r Z‖ ≤ (2 * ‖cx r Z‖) * ‖cx r Z‖ := by nlinarith
    exact le_of_mul_le_mul_right this hxpos
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hG1 h0
  rw [hnx] at hG1 h0
  have hz := sq_nonneg ‖cz Z‖
  nlinarith [norm_nonneg (cC r Z), sq_nonneg (‖cC r Z‖), norm_nonneg (cz Z)]


/-! ## 2. The seven rays on a deep edge -/

/-- Negation does not change valuations, hence not the minimal valuation. -/
theorem vmin_neg (z : ZMod 7 → ℂ_[7]) : vmin (fun k => -z k) = vmin z := by
  unfold vmin
  simp only [val_neg]

/-- Negation does not change the low-end leading-term vector (`lowIdx` depends only on norms, and
the coordinate ratios are unchanged). -/
theorem lowVec_neg (z : ZMod 7 → ℂ_[7]) : lowVec (fun k => -z k) = lowVec z := by
  have hf : (fun k => ‖-z k‖) = (fun k => ‖z k‖) := funext fun k => norm_neg _
  have hidx : lowIdx (fun k => -z k) = lowIdx z := by
    unfold lowIdx
    simp only [norm_neg]
  funext k
  unfold lowVec
  rw [hidx, neg_div_neg_eq]

/-- Negation does not change the high-end leading-term vector. -/
theorem highVec_neg (z : ZMod 7 → ℂ_[7]) : highVec (fun k => -z k) = highVec z := by
  unfold highVec
  simp only [inv_neg]
  exact lowVec_neg _

/-- Swapping the two ends of a `DeepPair`: `DeepPair x y → DeepPair y (-x)` with matrix
  `K = (H⁻)ᵀ` (the four change-of-basis relations correspond one to one; pure algebra). Used to
  obtain the zero sums of leading terms on the `x` side. -/
theorem deepPair_swap {x y : ZMod 7 → ℂ_[7]} (h : DeepPair x y) : DeepPair y (fun j => -x j) := by
  obtain ⟨hx, hy, H, hH, h1, h2, h3, h4⟩ := h
  refine ⟨hy, fun i => neg_ne_zero.2 (hx i), fun j i => (H i j)⁻¹,
    fun j i => s5b_norm_inv_sub_one_le (hH i j), fun j => ?_, fun i => ?_, fun j => ?_,
    fun i => ?_⟩
  · rw [h2 j]
    simp only [mul_neg, Finset.sum_neg_distrib]
  · simp only [inv_inv]
    rw [mul_neg, h1 i]
  · simp only [inv_inv, inv_neg, mul_neg, Finset.sum_neg_distrib, neg_neg]
    exact h4 j
  · simp only [inv_neg, mul_neg]
    rw [h3 i, neg_neg]

/-- The coordinates at the two ends of the seven rays `f` of a third basis on a deep edge (§1 of
  `notes/petrescu-deep-alignment.md`, first half of §2 of `notes/ppd-leading-terms.md`).
  `H ≡ 1 (mod g)` is the dephased matrix of the deep edge (`g = ι(i√7)`). Fields: the four
  change-of-basis relations (`√7 y = (H⁻)ᵀ x` etc. of the notes, written in terms of `g`); the
  product identity `prod : Σ_f x_f(i)⁻¹ y_f(j) = g H⁻_ij` (i.e. `(X⁻)ᵀ Y = √7 H⁻`, in its
  corrected form) and its version `prod'` after global inversion; the row and column sum
  conditions on `H` (from the orthogonality relations after dephasing, giving `Z̃ 1 = 0`); and
  equality of minimal valuations `bal` (for positive width by §1 of
  `notes/petrescu-deep-alignment.md`, for width zero by the last section of
  `notes/depth-unit-anchor.md`). -/
structure DeepRays where
  x : ZMod 7 → ZMod 7 → ℂ_[7]
  y : ZMod 7 → ZMod 7 → ℂ_[7]
  H : Matrix (ZMod 7) (ZMod 7) ℂ_[7]
  hx : ∀ f i, x f i ≠ 0
  hy : ∀ f j, y f j ≠ 0
  hH : ∀ i j, ‖H i j - 1‖ ≤ ‖ι gC‖
  rowsum : ∀ i, ‖∑ j, (H i j - 1)‖ < ‖ι gC‖
  colsum : ∀ j, ‖∑ i, (H i j - 1)‖ < ‖ι gC‖
  rel1 : ∀ f i, ι gC * x f i = ∑ j, H i j * y f j
  rel2 : ∀ f j, ι gC * y f j = -∑ i, (H i j)⁻¹ * x f i
  rel3 : ∀ f i, ι gC * (x f i)⁻¹ = -∑ j, (H i j)⁻¹ * (y f j)⁻¹
  rel4 : ∀ f j, ι gC * (y f j)⁻¹ = ∑ i, H i j * (x f i)⁻¹
  prod : ∀ i j, ∑ f, (x f i)⁻¹ * y f j = ι gC * (H i j)⁻¹
  prod' : ∀ i j, ∑ f, x f i * (y f j)⁻¹ = -(ι gC * H i j)
  bal : ∀ f, vmin (x f) = vmin (y f)

namespace DeepRays

variable (D : DeepRays)

/-- Each ray gives a `Sec5A.DeepPair`. -/
theorem deep (f : ZMod 7) : DeepPair (D.x f) (D.y f) :=
  ⟨D.hx f, D.hy f, D.H, D.hH, D.rel1 f, D.rel2 f, D.rel3 f, D.rel4 f⟩

/-- §1 of `notes/petrescu-deep-alignment.md`: the widths at the two ends are equal. -/
theorem width_eq (f : ZMod 7) : width (D.x f) = width (D.y f) := (D.deep f).width_eq

/-- Equal minimal valuations and equal widths give equal maximal valuations. -/
theorem vmax_eq (f : ZMod 7) : vmax (D.x f) = vmax (D.y f) := by
  have h1 := D.width_eq f
  have h2 := D.bal f
  unfold width at h1
  linarith

/-- `H⁻ - 1 = -(H - 1) + (H - 1)²/H`, and the last term has valuation at least `2 v(g)`, so `H⁻`
still satisfies the row sum condition. -/
theorem rowsum_inv (i : ZMod 7) : ‖∑ j, ((D.H i j)⁻¹ - 1)‖ < ‖ι gC‖ := by
  have hg := s5b_gC_norm_pos
  have hg1 := norm_ι_gC_lt_one
  have e : ∑ j, ((D.H i j)⁻¹ - 1) =
      -∑ j, (D.H i j - 1) + ∑ j, (D.H i j - 1) ^ 2 / D.H i j := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne := s5b_ne_zero_near (D.hH i j)
    field_simp
    ring
  rw [e]
  have h2 : ‖∑ j, (D.H i j - 1) ^ 2 / D.H i j‖ < ‖ι gC‖ := by
    refine lt_of_le_of_lt (norm_sum_le_of_forall_le _ _ (‖ι gC‖ ^ 2) (by positivity)
      fun j _ => ?_) ?_
    · rw [norm_div, norm_pow, s5b_norm_near (D.hH i j), div_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (D.hH i j) 2
    · nlinarith
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ h2)
  rw [norm_neg]
  exact D.rowsum i

/-- The same conclusion for column sums. -/
theorem colsum_inv (j : ZMod 7) : ‖∑ i, ((D.H i j)⁻¹ - 1)‖ < ‖ι gC‖ := by
  have hg := s5b_gC_norm_pos
  have hg1 := norm_ι_gC_lt_one
  have e : ∑ i, ((D.H i j)⁻¹ - 1) =
      -∑ i, (D.H i j - 1) + ∑ i, (D.H i j - 1) ^ 2 / D.H i j := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne := s5b_ne_zero_near (D.hH i j)
    field_simp
    ring
  rw [e]
  have h2 : ‖∑ i, (D.H i j - 1) ^ 2 / D.H i j‖ < ‖ι gC‖ := by
    refine lt_of_le_of_lt (norm_sum_le_of_forall_le _ _ (‖ι gC‖ ^ 2) (by positivity)
      fun i _ => ?_) ?_
    · rw [norm_div, norm_pow, s5b_norm_near (D.hH i j), div_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (D.hH i j) 2
    · nlinarith
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ h2)
  rw [norm_neg]
  exact D.colsum j

/-- After global inversion the minimal valuations are still equal:
`min v(x⁻) = -max v(x) = -max v(y) = min v(-y⁻)`. -/
theorem bal_inv (f : ZMod 7) :
    vmin (fun i => (D.x f i)⁻¹) = vmin (fun j => -(D.y f j)⁻¹) := by
  have h1 := vmin_neg (fun j => (D.y f j)⁻¹)
  rw [h1, vmin_inv (D.hx f), vmin_inv (D.hy f), D.vmax_eq f]

/-- Global entrywise inversion (§4 of `notes/ppd-leading-terms.md`: when inverting entrywise
  globally, replace `H` by `H⁻` at the same time): `x ↦ x⁻`, `y ↦ -y⁻`, `H ↦ H⁻`. The sign keeps
  the four change-of-basis relations in their original form. -/
noncomputable def inv : DeepRays where
  x f i := (D.x f i)⁻¹
  y f j := -(D.y f j)⁻¹
  H i j := (D.H i j)⁻¹
  hx f i := inv_ne_zero (D.hx f i)
  hy f j := neg_ne_zero.mpr (inv_ne_zero (D.hy f j))
  hH i j := s5b_norm_inv_sub_one_le (D.hH i j)
  rowsum := D.rowsum_inv
  colsum := D.colsum_inv
  rel1 f i := by
    rw [D.rel3 f i]
    simp only [mul_neg, Finset.sum_neg_distrib]
  rel2 f j := by
    simp only [inv_inv]
    rw [mul_neg, D.rel4 f j]
  rel3 f i := by
    simp only [inv_inv, inv_neg]
    rw [D.rel1 f i]
    simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]
  rel4 f j := by
    simp only [inv_inv, inv_neg]
    rw [mul_neg, D.rel2 f j, neg_neg]
  prod i j := by
    simp only [inv_inv, mul_neg, Finset.sum_neg_distrib]
    rw [D.prod' i j, neg_neg]
  prod' i j := by
    simp only [inv_inv, inv_neg, mul_neg, Finset.sum_neg_distrib]
    rw [D.prod i j]
  bal := D.bal_inv

/-- §1 of `notes/petrescu-deep-alignment.md`: `y_-, y_+ ∈ 1^⊥` (`Sec5A.DeepPair.sum_low_y`,
`sum_high_y`). -/
theorem zs_y (f : ZMod 7) : ∑ j, lowVec (D.y f) j = 0 ∧ ∑ j, highVec (D.y f) j = 0 :=
  ⟨(D.deep f).sum_low_y, (D.deep f).sum_high_y⟩

/-- `x_-, x_+ ∈ 1^⊥` (the same conclusion for the `DeepPair` with the two ends swapped). -/
theorem zs_x (f : ZMod 7) : ∑ i, lowVec (D.x f) i = 0 ∧ ∑ i, highVec (D.x f) i = 0 := by
  have h := deepPair_swap (D.deep f)
  have h1 := h.sum_low_y
  have h2 := h.sum_high_y
  rw [lowVec_neg] at h1
  rw [highVec_neg] at h2
  exact ⟨h1, h2⟩

/-- `Z̃ = red((H - 1)/g)` (`Z̃` of §1 of `notes/petrescu-deep-alignment.md`). -/
noncomputable def Zt (i j : ZMod 7) : k7 := red ((D.H i j - 1) / ι gC)

/-- §1 of `notes/petrescu-deep-alignment.md`: the row and column sums of `Z̃` vanish, directly by
the orthogonality relations after dephasing (row sums; from `rowsum`). -/
theorem Zt_row (i : ZMod 7) : ∑ j, D.Zt i j = 0 := by
  have hg := s5b_gC_norm_pos
  have hle : ∀ j ∈ Finset.univ, ‖(D.H i j - 1) / ι gC‖ ≤ 1 := fun j _ => by
    rw [norm_div]; exact div_le_one_of_le₀ (D.hH i j) (norm_nonneg _)
  unfold Zt
  rw [← red_sum _ _ hle, ← Finset.sum_div]
  have hlt : ‖(∑ j, (D.H i j - 1)) / ι gC‖ < 1 := by
    rw [norm_div]; exact (div_lt_one hg).2 (D.rowsum i)
  exact (red_eq_zero_iff hlt.le).2 hlt

/-- Likewise (column sums; from `colsum`). -/
theorem Zt_col (j : ZMod 7) : ∑ i, D.Zt i j = 0 := by
  have hg := s5b_gC_norm_pos
  have hle : ∀ i ∈ Finset.univ, ‖(D.H i j - 1) / ι gC‖ ≤ 1 := fun i _ => by
    rw [norm_div]; exact div_le_one_of_le₀ (D.hH i j) (norm_nonneg _)
  unfold Zt
  rw [← red_sum _ _ hle, ← Finset.sum_div]
  have hlt : ‖(∑ i, (D.H i j - 1)) / ι gC‖ < 1 := by
    rw [norm_div]; exact (div_lt_one hg).2 (D.colsum j)
  exact (red_eq_zero_iff hlt.le).2 hlt

/-- Last paragraph of §1 of `notes/petrescu-deep-alignment.md`: from `g x = H y` and
  `min v(x) = min v(y)`, dividing by a lowest coordinate of `y` and reducing gives
  `x_- = κ (s 1 + Z̃ y_-)` with `κ ≠ 0`. -/
theorem low_x_eq (f : ZMod 7) : ∃ κ s : k7, κ ≠ 0 ∧
    ∀ i, lowVec (D.x f) i = κ * (s + ∑ j, D.Zt i j * lowVec (D.y f) j) := by
  have hx : ∀ i, D.x f i ≠ 0 := D.hx f
  have hy : ∀ j, D.y f j ≠ 0 := D.hy f
  have hy0 : D.y f (lowIdx (D.y f)) ≠ 0 := hy _
  have hx0 : D.x f (lowIdx (D.x f)) ≠ 0 := hx _
  have hvy0 : val (D.y f (lowIdx (D.y f))) = vmin (D.y f) := val_lowIdx hy
  have hvx0 : val (D.x f (lowIdx (D.x f))) = vmin (D.x f) := val_lowIdx hx
  have hbal : vmin (D.x f) = vmin (D.y f) := D.bal f
  have hg0 : ι gC ≠ 0 := (map_ne_zero ι).2 gC_ne_zero
  have hdiv : ∀ {a : ℂ_[7]}, a ≠ 0 → vmin (D.y f) ≤ val a →
      ‖a / D.y f (lowIdx (D.y f))‖ ≤ 1 := fun {a} ha hle => by
    rw [← val_nonneg_iff (div_ne_zero ha hy0), val_div ha hy0, hvy0]; linarith
  have hyj : ∀ j, ‖D.y f j / D.y f (lowIdx (D.y f))‖ ≤ 1 := fun j =>
    hdiv (hy j) (vmin_le_val _ j)
  have hxi : ∀ i, ‖D.x f i / D.y f (lowIdx (D.y f))‖ ≤ 1 := fun i =>
    hdiv (hx i) (hbal ▸ vmin_le_val _ i)
  have hZ : ∀ i j, ‖(D.H i j - 1) / ι gC‖ ≤ 1 := fun i j => by
    rw [norm_div]; exact div_le_one_of_le₀ (D.hH i j) (norm_nonneg _)
  have hterm : ∀ i j, ‖(D.H i j - 1) / ι gC * (D.y f j / D.y f (lowIdx (D.y f)))‖ ≤ 1 :=
    fun i j => by
      rw [norm_mul]
      nlinarith [hZ i j, hyj j, norm_nonneg ((D.H i j - 1) / ι gC),
        norm_nonneg (D.y f j / D.y f (lowIdx (D.y f)))]
  have key : ∀ i, D.x f i / D.y f (lowIdx (D.y f)) =
      (∑ j, D.y f j) / (ι gC * D.y f (lowIdx (D.y f))) +
        ∑ j, (D.H i j - 1) / ι gC * (D.y f j / D.y f (lowIdx (D.y f))) := by
    intro i
    have h1 := D.rel1 f i
    have e : ∑ j, (D.H i j - 1) / ι gC * (D.y f j / D.y f (lowIdx (D.y f))) =
        (∑ j, D.H i j * D.y f j - ∑ j, D.y f j) / (ι gC * D.y f (lowIdx (D.y f))) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [e, ← h1]
    field_simp
    ring
  have hTn : ‖(∑ j, D.y f j) / (ι gC * D.y f (lowIdx (D.y f)))‖ ≤ 1 := by
    have e : (∑ j, D.y f j) / (ι gC * D.y f (lowIdx (D.y f))) =
        D.x f 0 / D.y f (lowIdx (D.y f)) -
          ∑ j, (D.H 0 j - 1) / ι gC * (D.y f j / D.y f (lowIdx (D.y f))) := by
      rw [key 0]; ring
    rw [e]
    exact s5b_norm_sub_le_one (hxi 0)
      (norm_sum_le_of_forall_le _ _ 1 zero_le_one fun j _ => hterm 0 j)
  have hκn : ‖D.y f (lowIdx (D.y f)) / D.x f (lowIdx (D.x f))‖ = 1 := by
    rw [← val_eq_zero_iff (div_ne_zero hy0 hx0), val_div hy0 hx0, hvy0, hvx0, hbal, sub_self]
  refine ⟨red (D.y f (lowIdx (D.y f)) / D.x f (lowIdx (D.x f))),
    red ((∑ j, D.y f j) / (ι gC * D.y f (lowIdx (D.y f)))),
    red_ne_zero_of_norm_eq_one hκn, fun i => ?_⟩
  have hprod : D.x f i / D.x f (lowIdx (D.x f)) = (D.x f i / D.y f (lowIdx (D.y f))) *
      (D.y f (lowIdx (D.y f)) / D.x f (lowIdx (D.x f))) := by
    field_simp
  show red (D.x f i / D.x f (lowIdx (D.x f))) = _
  rw [hprod, red_mul (hxi i) hκn.le, key i,
    red_add hTn (norm_sum_le_of_forall_le _ _ 1 zero_le_one fun j _ => hterm i j),
    red_sum _ _ fun j _ => hterm i j, mul_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [red_mul (hZ i j) (hyj j)]
  rfl

/-- Likewise, from `g y = -(H⁻)ᵀ x` and `H⁻ = 1 - gZ + O(g²)`: `y_- = κ (s 1 + Z̃ᵀ x_-)`. -/
theorem low_y_eq (f : ZMod 7) : ∃ κ s : k7, κ ≠ 0 ∧
    ∀ j, lowVec (D.y f) j = κ * (s + ∑ i, D.Zt i j * lowVec (D.x f) i) := by
  have hx : ∀ i, D.x f i ≠ 0 := D.hx f
  have hy : ∀ j, D.y f j ≠ 0 := D.hy f
  have hy0 : D.y f (lowIdx (D.y f)) ≠ 0 := hy _
  have hx0 : D.x f (lowIdx (D.x f)) ≠ 0 := hx _
  have hvy0 : val (D.y f (lowIdx (D.y f))) = vmin (D.y f) := val_lowIdx hy
  have hvx0 : val (D.x f (lowIdx (D.x f))) = vmin (D.x f) := val_lowIdx hx
  have hbal : vmin (D.x f) = vmin (D.y f) := D.bal f
  have hg0 : ι gC ≠ 0 := (map_ne_zero ι).2 gC_ne_zero
  have hdiv : ∀ {a : ℂ_[7]}, a ≠ 0 → vmin (D.x f) ≤ val a →
      ‖a / D.x f (lowIdx (D.x f))‖ ≤ 1 := fun {a} ha hle => by
    rw [← val_nonneg_iff (div_ne_zero ha hx0), val_div ha hx0, hvx0]; linarith
  have hxi : ∀ i, ‖D.x f i / D.x f (lowIdx (D.x f))‖ ≤ 1 := fun i =>
    hdiv (hx i) (vmin_le_val _ i)
  have hyj : ∀ j, ‖D.y f j / D.x f (lowIdx (D.x f))‖ ≤ 1 := fun j =>
    hdiv (hy j) (hbal.symm ▸ vmin_le_val _ j)
  have hHn : ∀ i j, ‖D.H i j‖ = 1 := fun i j => s5b_norm_near (D.hH i j)
  have hHne : ∀ i j, D.H i j ≠ 0 := fun i j => s5b_ne_zero_near (D.hH i j)
  have hZ : ∀ i j, ‖(D.H i j - 1) / ι gC‖ ≤ 1 := fun i j => by
    rw [norm_div]; exact div_le_one_of_le₀ (D.hH i j) (norm_nonneg _)
  have hZ' : ∀ i j, ‖(D.H i j - 1) / ι gC * (D.H i j)⁻¹‖ ≤ 1 := fun i j => by
    rw [norm_mul, norm_inv, hHn, inv_one, mul_one]; exact hZ i j
  have hredH : ∀ i j, red (D.H i j) = 1 := fun i j => by
    rw [← red_one, red_eq_red_iff (hHn i j).le (by rw [norm_one])]
    exact (D.hH i j).trans_lt norm_ι_gC_lt_one
  have hterm : ∀ i j, ‖(D.H i j - 1) / ι gC * (D.H i j)⁻¹ *
      (D.x f i / D.x f (lowIdx (D.x f)))‖ ≤ 1 := fun i j => by
    rw [norm_mul]
    nlinarith [hZ' i j, hxi i, norm_nonneg ((D.H i j - 1) / ι gC * (D.H i j)⁻¹),
      norm_nonneg (D.x f i / D.x f (lowIdx (D.x f)))]
  have key : ∀ j, D.y f j / D.x f (lowIdx (D.x f)) =
      -(∑ i, D.x f i) / (ι gC * D.x f (lowIdx (D.x f))) +
        ∑ i, (D.H i j - 1) / ι gC * (D.H i j)⁻¹ * (D.x f i / D.x f (lowIdx (D.x f))) := by
    intro j
    have h1 := D.rel2 f j
    have e : ∑ i, (D.H i j - 1) / ι gC * (D.H i j)⁻¹ * (D.x f i / D.x f (lowIdx (D.x f))) =
        (∑ i, D.x f i - ∑ i, (D.H i j)⁻¹ * D.x f i) / (ι gC * D.x f (lowIdx (D.x f))) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hHne i j
      field_simp
    rw [e]
    calc D.y f j / D.x f (lowIdx (D.x f)) =
        (ι gC * D.y f j) / (ι gC * D.x f (lowIdx (D.x f))) := by field_simp
      _ = _ := by rw [h1]; ring
  have hTn : ‖-(∑ i, D.x f i) / (ι gC * D.x f (lowIdx (D.x f)))‖ ≤ 1 := by
    have e : -(∑ i, D.x f i) / (ι gC * D.x f (lowIdx (D.x f))) =
        D.y f 0 / D.x f (lowIdx (D.x f)) -
          ∑ i, (D.H i 0 - 1) / ι gC * (D.H i 0)⁻¹ * (D.x f i / D.x f (lowIdx (D.x f))) := by
      rw [key 0]; ring
    rw [e]
    exact s5b_norm_sub_le_one (hyj 0)
      (norm_sum_le_of_forall_le _ _ 1 zero_le_one fun i _ => hterm i 0)
  have hκn : ‖D.x f (lowIdx (D.x f)) / D.y f (lowIdx (D.y f))‖ = 1 := by
    rw [← val_eq_zero_iff (div_ne_zero hx0 hy0), val_div hx0 hy0, hvy0, hvx0, hbal, sub_self]
  refine ⟨red (D.x f (lowIdx (D.x f)) / D.y f (lowIdx (D.y f))),
    red (-(∑ i, D.x f i) / (ι gC * D.x f (lowIdx (D.x f)))),
    red_ne_zero_of_norm_eq_one hκn, fun j => ?_⟩
  have hprod : D.y f j / D.y f (lowIdx (D.y f)) = (D.y f j / D.x f (lowIdx (D.x f))) *
      (D.x f (lowIdx (D.x f)) / D.y f (lowIdx (D.y f))) := by
    field_simp
  show red (D.y f j / D.y f (lowIdx (D.y f))) = _
  rw [hprod, red_mul (hyj j) hκn.le, key j,
    red_add hTn (norm_sum_le_of_forall_le _ _ 1 zero_le_one fun i _ => hterm i j),
    red_sum _ _ fun i _ => hterm i j, mul_comm]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [red_mul (hZ' i j) (hxi i), red_mul (hZ i j) (by rw [norm_inv, hHn, inv_one]),
    red_inv (hHn i j), hredH, inv_one, mul_one]
  rfl

end DeepRays

/-- If `u = κ (s 1 + Z v)`, `u' = κ' (s' 1 + Z v')` and `Z 1 = 0`, then proportionality of `v, v'`
  modulo constants implies proportionality of `u, u'` modulo constants (§1 of
  `notes/petrescu-deep-alignment.md`: a fixed linear map preserves proportionality in `W`). -/
theorem modProp_of_lin {Z : ZMod 7 → ZMod 7 → k7} (hZ : ∀ i, ∑ j, Z i j = 0)
    {u u' v v' : ZMod 7 → k7}
    (hu : ∃ κ s : k7, κ ≠ 0 ∧ ∀ i, u i = κ * (s + ∑ j, Z i j * v j))
    (hu' : ∃ κ s : k7, κ ≠ 0 ∧ ∀ i, u' i = κ * (s + ∑ j, Z i j * v' j))
    (hv : ModProp v v') : ModProp u u' := by
  obtain ⟨κ, s, hκ, hu⟩ := hu
  obtain ⟨κ', s', hκ', hu'⟩ := hu'
  obtain ⟨c, d, hc, hv⟩ := hv
  refine ⟨κ' * c / κ, κ' * (s' - c * s), div_ne_zero (mul_ne_zero hκ' hc) hκ, fun i => ?_⟩
  have hsum : ∑ j, Z i j * v' j = c * ∑ j, Z i j * v j := by
    have h1 : ∑ j, Z i j * v' j = ∑ j, (c * (Z i j * v j) + Z i j * d) :=
      Finset.sum_congr rfl fun j _ => by rw [hv j]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hZ i, zero_mul, add_zero, Finset.mul_sum]
  rw [hu' i, hsum, hu i]
  field_simp
  ring

/-- `ModProp` is unaffected by nonzero scalars on either side (§2 of `notes/ppd-leading-terms.md`:
row scaling affects neither widths nor the projective classes of leading vectors). -/
theorem modProp_smul_iff {v w : ZMod 7 → k7} {e e' : k7} (he : e ≠ 0) (he' : e' ≠ 0) :
    ModProp (e • v) (e' • w) ↔ ModProp v w := by
  constructor
  · rintro ⟨c, d, hc, h⟩
    refine ⟨c * e / e', d / e', div_ne_zero (mul_ne_zero hc he) he', fun k => ?_⟩
    have hk := h k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    field_simp
    linear_combination hk
  · rintro ⟨c, d, hc, h⟩
    refine ⟨c * e' / e, d * e', div_ne_zero (mul_ne_zero hc he') he, fun k => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h k]
    field_simp

namespace DeepRays

variable (D : DeepRays)

/-- **The deep edge preserves low-end proportionality** (last paragraph of §1 of
  `notes/petrescu-deep-alignment.md`; §2 of `notes/ppd-leading-terms.md`: whether the low-end
  leading vectors of some rays are proportional in the quotient is the same at both ends). From
  `low_x_eq`, `low_y_eq` and the vanishing row and column sums of `Z̃`. -/
theorem transfer_low (f f' : ZMod 7) :
    ModProp (lowVec (D.x f)) (lowVec (D.x f')) ↔ ModProp (lowVec (D.y f)) (lowVec (D.y f')) :=
  ⟨fun h => modProp_of_lin (Z := fun j i => D.Zt i j) (fun j => D.Zt_col j) (D.low_y_eq f)
      (D.low_y_eq f') h,
    fun h => modProp_of_lin (fun i => D.Zt_row i) (D.low_x_eq f) (D.low_x_eq f') h⟩

/-- The high-end version (§2 of `notes/ppd-leading-terms.md`: likewise at the high end): apply
`transfer_low` to the globally inverted data. -/
theorem transfer_high (f f' : ZMod 7) :
    ModProp (highVec (D.x f)) (highVec (D.x f')) ↔
      ModProp (highVec (D.y f)) (highVec (D.y f')) := by
  have h := D.inv.transfer_low f f'
  have e1 : ∀ g, lowVec (D.inv.x g) = highVec (D.x g) := fun g => rfl
  have e2 : ∀ g, lowVec (D.inv.y g) = highVec (D.y g) := fun g =>
    lowVec_neg (fun j => (D.y g j)⁻¹)
  rw [e1, e1, e2, e2] at h
  exact h

end DeepRays

/-! ## 3. Widths and proportionality classes of leading terms of a single normalized table
(`ρ = 4`) -/

/-- The low-end leading terms of two rows of the table `T` are proportional modulo constants. -/
def lowP (T : PetData) (f f' : ZMod 7) : Prop := ModProp (lowVec (T.row f)) (lowVec (T.row f'))

/-- The high-end leading terms of two rows of the table `T` are proportional modulo constants. -/
def highP (T : PetData) (f f' : ZMod 7) : Prop := ModProp (highVec (T.row f)) (highVec (T.row f'))

/-- The column potential of the `G` columns (relative to the minimum; zero for the first type and
`s` for the second): `b, b'` of equation (4) of §5 of `notes/petrescu-deep-alignment.md`. -/
noncomputable def sG (T : PetData) : ℝ := val (T.b (T.τ.symm 0)) - vmin T.b

/-- The width of the `G` rows: `w` of equation (4). -/
noncomputable def wG (T : PetData) : ℝ := width (T.row (T.σ.symm 0))

/-- The column potential of the first type, `U = 0` (equation (1) of §2 of
`notes/petrescu-deep-alignment.md`). -/
def IsConst (T : PetData) : Prop := ∀ k, val (T.b k) = vmin T.b

/-- Membership in `T.rows X`. -/
theorem mem_rows {T : PetData} {X : Finset (ZMod 7)} {f : ZMod 7} : f ∈ T.rows X ↔ T.σ f ∈ X := by
  simp [PetData.rows]

/-- Pigeonhole: if the blocks in `T` of all rows in `s` lie in `X`, then `|s| ≤ |X|` (`σ` is
injective). -/
theorem card_le_of_mapsTo (T : PetData) {s X : Finset (ZMod 7)} (h : ∀ f ∈ s, T.σ f ∈ X) :
    s.card ≤ X.card := by
  rw [← Finset.card_image_of_injective s T.σ.injective]
  refine Finset.card_le_card fun g hg => ?_
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
  exact h f hf

/-- If a block has at least two rows, each of its rows has another row in the same block. -/
theorem rows_partner (T : PetData) {X : Finset (ZMod 7)} (hX : 1 < X.card) {f : ZMod 7}
    (hf : T.σ f ∈ X) : ∃ f', T.σ f' ∈ X ∧ f' ≠ f := by
  obtain ⟨g, hg, hne⟩ := Finset.exists_mem_ne hX (T.σ f)
  refine ⟨T.σ.symm g, by simpa using hg, fun h => hne ?_⟩
  rw [← h, Equiv.apply_symm_apply]

/-- First type of §3 of `notes/petrescu-deep-alignment.md`: the `G` rows have width zero
(`Sec5A.PetData.widths_const`). -/
theorem width_const_G {T : PetData} (hc : IsConst T) {f : ZMod 7} (hf : T.σ f ∈ petG) :
    width (T.row f) = 0 := by
  rw [T.widths_const hc f, ite_eq_left hf]

/-- First type: the rows of the pairs have width `a`. -/
theorem width_const_nG {T : PetData} (hc : IsConst T) {f : ZMod 7} (hf : T.σ f ∉ petG) :
    width (T.row f) = T.par := by
  rw [T.widths_const hc f, ite_eq_right hf]

/-- Second type of §3 of `notes/petrescu-deep-alignment.md`: the `G` rows have width `max(s, a)`
(`Sec5A.PetData.widths_shape`). -/
theorem width_shape_G {T : PetData} {s : ℝ} (hs : 0 ≤ s) (hsh : T.IsShape s) {f : ZMod 7}
    (hf : T.σ f ∈ petG) : width (T.row f) = max s T.par := by
  rw [T.widths_shape hs hsh f, ite_eq_left hf]

/-- Second type: the `A` rows have width `|s - a|`. -/
theorem width_shape_A {T : PetData} {s : ℝ} (hs : 0 ≤ s) (hsh : T.IsShape s) {f : ZMod 7}
    (hf : T.σ f ∈ petA) : width (T.row f) = |s - T.par| := by
  rw [T.widths_shape hs hsh f, ite_eq_right (fun h => (pet_excl _).1 ⟨h, hf⟩), ite_eq_left hf]

/-- Second type: the `D` rows have width `s`. -/
theorem width_shape_D {T : PetData} {s : ℝ} (hs : 0 ≤ s) (hsh : T.IsShape s) {f : ZMod 7}
    (hf : T.σ f ∈ petD) : width (T.row f) = s := by
  rw [T.widths_shape hs hsh f, ite_eq_right (fun h => (pet_excl _).2.1 ⟨h, hf⟩),
    ite_eq_right (fun h => (pet_excl _).2.2 ⟨h, hf⟩)]

/-- Second type: every row has width at most `max(s, a)`. -/
theorem width_shape_le {T : PetData} {s : ℝ} (hs : 0 ≤ s) (hsh : T.IsShape s) (f : ZMod 7) :
    width (T.row f) ≤ max s T.par := by
  have hpar := T.par_pos
  rcases pet_groups (T.σ f) with h | h | h
  · rw [width_shape_G hs hsh h]
  · rw [width_shape_A hs hsh h]
    refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> linarith [le_max_left s T.par, le_max_right s T.par]
  · rw [width_shape_D hs hsh h]
    exact le_max_left _ _

/-- The two types of column potential are mutually exclusive (in the second type the `D` columns
have potential `a > 0`). -/
theorem not_const_shape {T : PetData} {s : ℝ} (hc : IsConst T) (hsh : T.IsShape s) : False := by
  have h := hsh (T.τ.symm 5)
  rw [Equiv.apply_symm_apply, ite_eq_right (by decide), ite_eq_right (by decide), hc, sub_self] at h
  linarith [T.par_pos]

/-- In the first type the `G` column potential is zero. -/
theorem sG_const {T : PetData} (hc : IsConst T) : sG T = 0 := by
  unfold sG
  rw [hc, sub_self]

/-- In the second type the `G` column potential is `s`. -/
theorem sG_shape {T : PetData} {s : ℝ} (hsh : T.IsShape s) : sG T = s := by
  have h := hsh (T.τ.symm 0)
  rwa [Equiv.apply_symm_apply, ite_eq_left (by decide)] at h

/-- In the first type the `G` rows have width zero. -/
theorem wG_const {T : PetData} (hc : IsConst T) : wG T = 0 :=
  width_const_G hc (by rw [Equiv.apply_symm_apply]; decide)

/-- In the second type the `G` rows have width `max(s, a)`. -/
theorem wG_shape {T : PetData} {s : ℝ} (hs : 0 ≤ s) (hsh : T.IsShape s) : wG T = max s T.par :=
  width_shape_G hs hsh (by rw [Equiv.apply_symm_apply]; decide)

/-- The `G` rows contain no parameter (`Sec5A.PetData.val_row_G`); the valuations of all three `G`
rows are `v(b)`, so they have the same width. -/
theorem width_rows_G {T : PetData} {f : ZMod 7} (hf : T.σ f ∈ petG) : width (T.row f) = wG T := by
  have h0 : T.σ (T.σ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
  have h : ∀ k, val (T.row f k) = val (T.row (T.σ.symm 0) k) := fun k => by
    rw [T.val_row_G hf, T.val_row_G h0]
  unfold wG width
  rw [s5b_vmin_congr h, s5b_vmax_congr h]

/-- §5 of `notes/petrescu-deep-alignment.md`, §4 of `notes/ppd-leading-terms.md`: the valuation of
  a `G` row on the `G` columns equals the minimal valuation of the row plus the `G` column potential
  (`U_G` is constant by `Sec5A.PetData.zs_shape`). -/
theorem val_GG {T : PetData} (hZ : T.ZeroSums) (hρ : T.ρ = 4) {f k : ZMod 7}
    (hf : T.σ f ∈ petG) (hk : T.τ k ∈ petG) : val (T.row f k) = vmin (T.row f) + sG T := by
  have hvm : vmin (T.row f) = vmin T.b := s5b_vmin_congr fun k => T.val_row_G hf k
  rw [T.val_row_G hf, hvm]
  unfold sG
  have h0 : T.τ (T.τ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
  rcases T.zs_shape hZ hρ with hc | ⟨s, hs, hsh⟩
  · rw [hc, hc]; ring
  · have h1 := hsh k
    have h2 := hsh (T.τ.symm 0)
    rw [ite_eq_left hk] at h1
    rw [ite_eq_left h0] at h2
    linarith

/-! ### 3.0 Private tools: valuation tables of rows and supports of leading terms -/

private theorem s5b_mem_G {g : ZMod 7} (h : g ∈ petG) : g ∉ petA ∧ g ∉ petD :=
  ⟨fun h' => (pet_excl g).1 ⟨h, h'⟩, fun h' => (pet_excl g).2.1 ⟨h, h'⟩⟩

private theorem s5b_mem_A {g : ZMod 7} (h : g ∈ petA) : g ∉ petG ∧ g ∉ petD :=
  ⟨fun h' => (pet_excl g).1 ⟨h', h⟩, fun h' => (pet_excl g).2.2 ⟨h, h'⟩⟩

private theorem s5b_mem_D {g : ZMod 7} (h : g ∈ petD) : g ∉ petG ∧ g ∉ petA :=
  ⟨fun h' => (pet_excl g).2.1 ⟨h', h⟩, fun h' => (pet_excl g).2.2 ⟨h', h⟩⟩

private theorem s5b_pat_eq (g h : ZMod 7) : petrescuPattern g h = (patZ g h : ℝ) := by
  unfold petrescuPattern patZ
  split_ifs <;> norm_num

private theorem s5b_patZ_mem : ∀ g h : ZMod 7, patZ g h =
    if g ∈ petA ∧ h ∈ petA then 1 else if g ∈ petD ∧ h ∈ petD then -1 else 0 := by
  decide

/-- Valuation table (second type of column potential): `s` on the `G` columns, `a [σ f ∈ A]` on
the `A` columns, `a [σ f ∉ D]` on the `D` columns. -/
private theorem s5b_val_tab {T : PetData} {s : ℝ} (hsh : T.IsShape s) (f k : ZMod 7) :
    val (T.row f k) = vmin T.b + (if T.τ k ∈ petG then s else if T.τ k ∈ petA then
      (if T.σ f ∈ petA then T.par else 0) else (if T.σ f ∈ petD then 0 else T.par)) := by
  rw [T.val_row, s5b_pat_eq, s5b_patZ_mem]
  have hk := hsh k
  rcases pet_groups (T.τ k) with h1 | h1 | h1 <;>
    rcases pet_groups (T.σ f) with h2 | h2 | h2
  all_goals first
    | (obtain ⟨h3, h4⟩ := s5b_mem_G h1)
    | (obtain ⟨h3, h4⟩ := s5b_mem_A h1)
    | (obtain ⟨h3, h4⟩ := s5b_mem_D h1)
  all_goals first
    | (obtain ⟨h5, h6⟩ := s5b_mem_G h2)
    | (obtain ⟨h5, h6⟩ := s5b_mem_A h2)
    | (obtain ⟨h5, h6⟩ := s5b_mem_D h2)
  all_goals simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false, true_and, false_and,
    and_true, and_false] at hk ⊢
  all_goals push_cast
  all_goals linarith

/-- Valuation table (first type of column potential, `U = 0`). -/
private theorem s5b_val_tab_const {T : PetData} (hc : IsConst T) (f k : ZMod 7) :
    val (T.row f k) = vmin T.b + (if T.τ k ∈ petG then 0 else if T.τ k ∈ petA then
      (if T.σ f ∈ petA then T.par else 0) else (if T.σ f ∈ petD then -T.par else 0)) := by
  rw [T.val_row, s5b_pat_eq, s5b_patZ_mem, hc k]
  rcases pet_groups (T.τ k) with h1 | h1 | h1 <;>
    rcases pet_groups (T.σ f) with h2 | h2 | h2
  all_goals first
    | (obtain ⟨h3, h4⟩ := s5b_mem_G h1)
    | (obtain ⟨h3, h4⟩ := s5b_mem_A h1)
    | (obtain ⟨h3, h4⟩ := s5b_mem_D h1)
  all_goals first
    | (obtain ⟨h5, h6⟩ := s5b_mem_G h2)
    | (obtain ⟨h5, h6⟩ := s5b_mem_A h2)
    | (obtain ⟨h5, h6⟩ := s5b_mem_D h2)
  all_goals simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false, true_and, false_and,
    and_true, and_false]
  all_goals push_cast
  all_goals ring

private theorem s5b_lowSet_of {x : ZMod 7 → ℂ_[7]} {m : ℝ} {S : Finset (ZMod 7)}
    (hS : S.Nonempty) (h1 : ∀ k ∈ S, val (x k) = m) (h2 : ∀ k ∉ S, m < val (x k)) :
    lowSet x = S := by
  have hv : vmin x = m := by
    obtain ⟨k0, hk0⟩ := hS
    apply le_antisymm
    · rw [← h1 k0 hk0]; exact vmin_le_val x k0
    · refine Finset.le_inf' _ _ fun k _ => ?_
      by_cases hk : k ∈ S
      · exact (h1 k hk).ge
      · exact (h2 k hk).le
  ext k
  simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and, hv]
  constructor
  · intro hk
    by_contra hn
    have := h2 k hn
    linarith
  · intro hk
    exact h1 k hk

private theorem s5b_highSet_of {x : ZMod 7 → ℂ_[7]} {m : ℝ} {S : Finset (ZMod 7)}
    (hS : S.Nonempty) (h1 : ∀ k ∈ S, val (x k) = m) (h2 : ∀ k ∉ S, val (x k) < m) :
    highSet x = S := by
  have hv : vmax x = m := by
    obtain ⟨k0, hk0⟩ := hS
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ => ?_
      by_cases hk : k ∈ S
      · exact (h1 k hk).le
      · exact (h2 k hk).le
    · rw [← h1 k0 hk0]; exact val_le_vmax x k0
  ext k
  simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and, hv]
  constructor
  · intro hk
    by_contra hn
    have := h2 k hn
    linarith
  · intro hk
    exact h1 k hk

private theorem s5b_mem_cols {T : PetData} {X : Finset (ZMod 7)} {k : ZMod 7} :
    k ∈ T.cols X ↔ T.τ k ∈ X := by
  simp [PetData.cols]

/-- The lowest layer computed from the block values. -/
private theorem s5b_lowSet_grp {T : PetData} {f : ZMod 7} {c m vG vA vD : ℝ}
    (hval : ∀ k, val (T.row f k) = c +
      (if T.τ k ∈ petG then vG else if T.τ k ∈ petA then vA else vD))
    {X : Finset (ZMod 7)} (hX : X.Nonempty)
    (hmem : ∀ g, g ∈ X ↔ (g ∈ petG ∧ vG = m) ∨ (g ∈ petA ∧ vA = m) ∨ (g ∈ petD ∧ vD = m))
    (hG : m ≤ vG) (hA : m ≤ vA) (hD : m ≤ vD) : lowSet (T.row f) = T.cols X := by
  refine s5b_lowSet_of (m := c + m) ?_ ?_ ?_
  · obtain ⟨g, hg⟩ := hX
    exact ⟨T.τ.symm g, by rw [s5b_mem_cols, Equiv.apply_symm_apply]; exact hg⟩
  · intro k hk
    rw [s5b_mem_cols, hmem] at hk
    rw [hval]
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, h2]
    · rw [ite_eq_right (s5b_mem_A h1).1, ite_eq_left h1, h2]
    · rw [ite_eq_right (s5b_mem_D h1).1, ite_eq_right (s5b_mem_D h1).2, h2]
  · intro k hk
    rw [s5b_mem_cols, hmem] at hk
    rw [hval]
    rcases pet_groups (T.τ k) with h1 | h1 | h1
    · rw [ite_eq_left h1]
      have : vG ≠ m := fun h => hk (Or.inl ⟨h1, h⟩)
      have := lt_of_le_of_ne hG (Ne.symm this)
      linarith
    · rw [ite_eq_right (s5b_mem_A h1).1, ite_eq_left h1]
      have : vA ≠ m := fun h => hk (Or.inr (Or.inl ⟨h1, h⟩))
      have := lt_of_le_of_ne hA (Ne.symm this)
      linarith
    · rw [ite_eq_right (s5b_mem_D h1).1, ite_eq_right (s5b_mem_D h1).2]
      have : vD ≠ m := fun h => hk (Or.inr (Or.inr ⟨h1, h⟩))
      have := lt_of_le_of_ne hD (Ne.symm this)
      linarith

/-- The highest layer computed from the block values. -/
private theorem s5b_highSet_grp {T : PetData} {f : ZMod 7} {c m vG vA vD : ℝ}
    (hval : ∀ k, val (T.row f k) = c +
      (if T.τ k ∈ petG then vG else if T.τ k ∈ petA then vA else vD))
    {X : Finset (ZMod 7)} (hX : X.Nonempty)
    (hmem : ∀ g, g ∈ X ↔ (g ∈ petG ∧ vG = m) ∨ (g ∈ petA ∧ vA = m) ∨ (g ∈ petD ∧ vD = m))
    (hG : vG ≤ m) (hA : vA ≤ m) (hD : vD ≤ m) : highSet (T.row f) = T.cols X := by
  refine s5b_highSet_of (m := c + m) ?_ ?_ ?_
  · obtain ⟨g, hg⟩ := hX
    exact ⟨T.τ.symm g, by rw [s5b_mem_cols, Equiv.apply_symm_apply]; exact hg⟩
  · intro k hk
    rw [s5b_mem_cols, hmem] at hk
    rw [hval]
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, h2]
    · rw [ite_eq_right (s5b_mem_A h1).1, ite_eq_left h1, h2]
    · rw [ite_eq_right (s5b_mem_D h1).1, ite_eq_right (s5b_mem_D h1).2, h2]
  · intro k hk
    rw [s5b_mem_cols, hmem] at hk
    rw [hval]
    rcases pet_groups (T.τ k) with h1 | h1 | h1
    · rw [ite_eq_left h1]
      have : vG ≠ m := fun h => hk (Or.inl ⟨h1, h⟩)
      have := lt_of_le_of_ne hG this
      linarith
    · rw [ite_eq_right (s5b_mem_A h1).1, ite_eq_left h1]
      have : vA ≠ m := fun h => hk (Or.inr (Or.inl ⟨h1, h⟩))
      have := lt_of_le_of_ne hA this
      linarith
    · rw [ite_eq_right (s5b_mem_D h1).1, ite_eq_right (s5b_mem_D h1).2]
      have : vD ≠ m := fun h => hk (Or.inr (Or.inr ⟨h1, h⟩))
      have := lt_of_le_of_ne hD this
      linarith

private theorem s5b_low_ne {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) (k : ZMod 7) :
    lowVec x k ≠ 0 ↔ k ∈ lowSet x := by
  rw [← vsupp_lowVec hx]
  simp [vsupp]

private theorem s5b_high_ne {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) (k : ZMod 7) :
    highVec x k ≠ 0 ↔ k ∈ highSet x := by
  rw [← vsupp_highVec hx]
  simp [vsupp]

/-- Proportionality entrywise (with a common constant) on the same lowest layer implies low-end
proportionality modulo constants. -/
private theorem s5b_low_agree {T : PetData} {f f' : ZMod 7}
    (hS : lowSet (T.row f') = lowSet (T.row f)) {c : ℂ_[7]}
    (hag : ∀ k ∈ lowSet (T.row f'), T.row f' k = c * T.row f k) : lowP T f f' := by
  obtain ⟨e, he, h⟩ := lowVec_eq_smul_of_agree (T.row_ne f) (T.row_ne f') hS.le hag
  refine ⟨e, 0, he, fun k => ?_⟩
  by_cases hk : k ∈ lowSet (T.row f')
  · rw [h k hk, add_zero]
  · have h1 : lowVec (T.row f') k = 0 := by
      by_contra hne
      exact hk ((s5b_low_ne (T.row_ne f') k).1 hne)
    have h2 : lowVec (T.row f) k = 0 := by
      by_contra hne
      exact hk (hS ▸ (s5b_low_ne (T.row_ne f) k).1 hne)
    rw [h1, h2, mul_zero, add_zero]

private theorem s5b_high_agree {T : PetData} {f f' : ZMod 7}
    (hS : highSet (T.row f') = highSet (T.row f)) {c : ℂ_[7]}
    (hag : ∀ k ∈ highSet (T.row f'), T.row f' k = c * T.row f k) : highP T f f' := by
  obtain ⟨e, he, h⟩ := highVec_eq_smul_of_agree (T.row_ne f) (T.row_ne f') hS.le hag
  refine ⟨e, 0, he, fun k => ?_⟩
  by_cases hk : k ∈ highSet (T.row f')
  · rw [h k hk, add_zero]
  · have h1 : highVec (T.row f') k = 0 := by
      by_contra hne
      exact hk ((s5b_high_ne (T.row_ne f') k).1 hne)
    have h2 : highVec (T.row f) k = 0 := by
      by_contra hne
      exact hk (hS ▸ (s5b_high_ne (T.row_ne f) k).1 hne)
    rw [h1, h2, mul_zero, add_zero]

/-- Two leading-term vectors that are proportional modulo constants and have a common zero are
genuinely proportional. -/
private theorem s5b_modProp_zero {v w : ZMod 7 → k7} (h : ModProp v w) {k0 : ZMod 7}
    (hv : v k0 = 0) (hw : w k0 = 0) : ∃ c : k7, c ≠ 0 ∧ w = c • v := by
  obtain ⟨c, d, hc, h⟩ := h
  have hd : d = 0 := by
    have := h k0
    rw [hv, hw, mul_zero, zero_add] at this
    exact this.symm
  exact ⟨c, hc, funext fun k => by rw [h k, hd, add_zero]; rfl⟩

/-- Low end: proportionality modulo constants with a common zero implies equal lowest layers and
proportionality. -/
private theorem s5b_low_zero {T : PetData} {f f' : ZMod 7} (h : lowP T f f') {k0 : ZMod 7}
    (h1 : k0 ∉ lowSet (T.row f)) (h2 : k0 ∉ lowSet (T.row f')) :
    lowSet (T.row f') = lowSet (T.row f) ∧ ∃ c : k7, lowVec (T.row f') = c • lowVec (T.row f) := by
  have hv : lowVec (T.row f) k0 = 0 := by
    by_contra hne; exact h1 ((s5b_low_ne (T.row_ne f) k0).1 hne)
  have hw : lowVec (T.row f') k0 = 0 := by
    by_contra hne; exact h2 ((s5b_low_ne (T.row_ne f') k0).1 hne)
  obtain ⟨c, hc, he⟩ := s5b_modProp_zero h hv hw
  refine ⟨?_, c, he⟩
  rw [← vsupp_lowVec (T.row_ne f), ← vsupp_lowVec (T.row_ne f'), he, vsupp_smul hc]

private theorem s5b_high_zero {T : PetData} {f f' : ZMod 7} (h : highP T f f') {k0 : ZMod 7}
    (h1 : k0 ∉ highSet (T.row f)) (h2 : k0 ∉ highSet (T.row f')) :
    highSet (T.row f') = highSet (T.row f) ∧
      ∃ c : k7, highVec (T.row f') = c • highVec (T.row f) := by
  have hv : highVec (T.row f) k0 = 0 := by
    by_contra hne; exact h1 ((s5b_high_ne (T.row_ne f) k0).1 hne)
  have hw : highVec (T.row f') k0 = 0 := by
    by_contra hne; exact h2 ((s5b_high_ne (T.row_ne f') k0).1 hne)
  obtain ⟨c, hc, he⟩ := s5b_modProp_zero h hv hw
  refine ⟨?_, c, he⟩
  rw [← vsupp_highVec (T.row_ne f), ← vsupp_highVec (T.row_ne f'), he, vsupp_smul hc]

/-- Complementary supports with proportionality modulo constants: `w` is constantly `d` on its
support, and the zero sum forces `|S'| d = 0`. -/
private theorem s5b_supp_false {v w : ZMod 7 → k7} {S' : Finset (ZMod 7)} (h : ModProp v w)
    (hv : ∀ k ∈ S', v k = 0) (hw0 : ∀ k ∉ S', w k = 0) {k1 : ZMod 7} (hk1 : k1 ∈ S')
    (hw1 : w k1 ≠ 0) (hsum : ∑ k, w k = 0) (hcard : ¬ 7 ∣ S'.card) : False := by
  obtain ⟨c, d, hc, h⟩ := h
  have hwd : ∀ k ∈ S', w k = d := fun k hk => by rw [h k, hv k hk, mul_zero, zero_add]
  have hd : d ≠ 0 := by rw [← hwd k1 hk1]; exact hw1
  have hs : ∑ k, w k = S'.card • d := by
    rw [← Finset.sum_subset (Finset.subset_univ S') (fun k _ hk => hw0 k hk),
      Finset.sum_congr rfl hwd, Finset.sum_const]
  rw [hs, nsmul_eq_mul] at hsum
  exact s5b_k7_natCast_ne_zero hcard ((mul_eq_zero.1 hsum).resolve_right hd)

/-- The case of complementary supports at the low end. -/
private theorem s5b_low_compl {T : PetData} (hZ : T.ZeroSums) {f f' : ZMod 7} (h : lowP T f f')
    (hdisj : ∀ k ∈ lowSet (T.row f'), k ∉ lowSet (T.row f))
    (hcard : ¬ 7 ∣ (lowSet (T.row f')).card) : False := by
  obtain ⟨k1, hk1⟩ : (lowSet (T.row f')).Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (lowVec_ne_zero (T.row_ne f'))
    exact ⟨k, (s5b_low_ne (T.row_ne f') k).1 (by simpa using hk)⟩
  refine s5b_supp_false h (S' := lowSet (T.row f')) (fun k hk => ?_) (fun k hk => ?_) hk1
    ((s5b_low_ne (T.row_ne f') k1).2 hk1) (hZ f').1 hcard
  · by_contra hne; exact hdisj k hk ((s5b_low_ne (T.row_ne f) k).1 hne)
  · by_contra hne; exact hk ((s5b_low_ne (T.row_ne f') k).1 hne)

private theorem s5b_high_compl {T : PetData} (hZ : T.ZeroSums) {f f' : ZMod 7} (h : highP T f f')
    (hdisj : ∀ k ∈ highSet (T.row f'), k ∉ highSet (T.row f))
    (hcard : ¬ 7 ∣ (highSet (T.row f')).card) : False := by
  obtain ⟨k1, hk1⟩ : (highSet (T.row f')).Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (highVec_ne_zero (T.row_ne f'))
    exact ⟨k, (s5b_high_ne (T.row_ne f') k).1 (by simpa using hk)⟩
  refine s5b_supp_false h (S' := highSet (T.row f')) (fun k hk => ?_) (fun k hk => ?_) hk1
    ((s5b_high_ne (T.row_ne f') k1).2 hk1) (hZ f').2 hcard
  · by_contra hne; exact hdisj k hk ((s5b_high_ne (T.row_ne f) k).1 hne)
  · by_contra hne; exact hk ((s5b_high_ne (T.row_ne f') k).1 hne)

/-- Distinct column sets: `g ∈ X \ Y` gives `cols X ≠ cols Y`. -/
private theorem s5b_cols_ne {T : PetData} {X Y : Finset (ZMod 7)} {g : ZMod 7} (hX : g ∈ X)
    (hY : g ∉ Y) : T.cols X ≠ T.cols Y := fun h => by
  have : T.τ.symm g ∈ T.cols X := by rw [s5b_mem_cols, Equiv.apply_symm_apply]; exact hX
  rw [h, s5b_mem_cols, Equiv.apply_symm_apply] at this
  exact hY this

/-! #### Lowest and highest layers of the rows of each block -/

private theorem s5b_K1_high_A {T : PetData} (hc : IsConst T) {f : ZMod 7} (hf : T.σ f ∈ petA) :
    highSet (T.row f) = T.cols petA := by
  have hp := T.par_pos
  have hfD := (s5b_mem_A hf).2
  refine s5b_highSet_grp (c := vmin T.b) (m := T.par) (vG := 0) (vA := T.par) (vD := 0)
    (fun k => by rw [s5b_val_tab_const hc, ite_eq_left hf, ite_eq_right hfD]) ⟨3, by decide⟩
    (fun g => ?_) hp.le le_rfl hp.le
  rcases pet_groups g with h | h | h
  · simp [h, (s5b_mem_G h).1, hp.ne]
  · simp [h, (s5b_mem_A h).1]
  · simp [h, (s5b_mem_D h).2, hp.ne]

private theorem s5b_K1_high_D {T : PetData} (hc : IsConst T) {f : ZMod 7} (hf : T.σ f ∈ petD) :
    highSet (T.row f) = T.cols (petG ∪ petA) := by
  have hp := T.par_pos
  have hfA := (s5b_mem_D hf).2
  refine s5b_highSet_grp (c := vmin T.b) (m := 0) (vG := 0) (vA := 0) (vD := -T.par)
    (fun k => by rw [s5b_val_tab_const hc, ite_eq_right hfA, ite_eq_left hf]) ⟨0, by decide⟩
    (fun g => ?_) le_rfl le_rfl (by linarith)
  rcases pet_groups g with h | h | h
  · simp [h]
  · simp [h]
  · simp [h, (s5b_mem_D h).1, (s5b_mem_D h).2, hp.ne']

private theorem s5b_sh_low_A {T : PetData} {s : ℝ} (hsh : T.IsShape s) (hsa : s < T.par)
    {f : ZMod 7} (hf : T.σ f ∈ petA) : lowSet (T.row f) = T.cols petG := by
  have hfD := (s5b_mem_A hf).2
  have hne : T.par ≠ s := hsa.ne'
  refine s5b_lowSet_grp (c := vmin T.b) (m := s) (vG := s) (vA := T.par) (vD := T.par)
    (fun k => by rw [s5b_val_tab hsh, ite_eq_left hf, ite_eq_right hfD]) ⟨0, by decide⟩
    (fun g => ?_) le_rfl hsa.le hsa.le
  rcases pet_groups g with h | h | h
  · simp [h]
  · simp [h, (s5b_mem_A h).1, hne]
  · simp [h, (s5b_mem_D h).1, (s5b_mem_D h).2, hne]

private theorem s5b_sh_high_A {T : PetData} {s : ℝ} (hsh : T.IsShape s) (hsa : s < T.par)
    {f : ZMod 7} (hf : T.σ f ∈ petA) : highSet (T.row f) = T.cols (petA ∪ petD) := by
  have hfD := (s5b_mem_A hf).2
  have hne : s ≠ T.par := hsa.ne
  refine s5b_highSet_grp (c := vmin T.b) (m := T.par) (vG := s) (vA := T.par) (vD := T.par)
    (fun k => by rw [s5b_val_tab hsh, ite_eq_left hf, ite_eq_right hfD]) ⟨3, by decide⟩
    (fun g => ?_) hsa.le le_rfl le_rfl
  rcases pet_groups g with h | h | h
  · simp [h, (s5b_mem_G h).1, (s5b_mem_G h).2, hne]
  · simp [h]
  · simp [h]

private theorem s5b_sh_low_D {T : PetData} {s : ℝ} (hsh : T.IsShape s) (hs : 0 < s)
    {f : ZMod 7} (hf : T.σ f ∈ petD) : lowSet (T.row f) = T.cols (petA ∪ petD) := by
  have hfA := (s5b_mem_D hf).2
  have hne : s ≠ 0 := hs.ne'
  refine s5b_lowSet_grp (c := vmin T.b) (m := 0) (vG := s) (vA := 0) (vD := 0)
    (fun k => by rw [s5b_val_tab hsh, ite_eq_right hfA, ite_eq_left hf]) ⟨3, by decide⟩
    (fun g => ?_) hs.le le_rfl le_rfl
  rcases pet_groups g with h | h | h
  · simp [h, (s5b_mem_G h).1, (s5b_mem_G h).2, hne]
  · simp [h]
  · simp [h]

private theorem s5b_sh_high_D {T : PetData} {s : ℝ} (hsh : T.IsShape s) (hs : 0 < s)
    {f : ZMod 7} (hf : T.σ f ∈ petD) : highSet (T.row f) = T.cols petG := by
  have hfA := (s5b_mem_D hf).2
  have hne : (0 : ℝ) ≠ s := hs.ne
  refine s5b_highSet_grp (c := vmin T.b) (m := s) (vG := s) (vA := 0) (vD := 0)
    (fun k => by rw [s5b_val_tab hsh, ite_eq_right hfA, ite_eq_left hf]) ⟨0, by decide⟩
    (fun g => ?_) le_rfl hs.le hs.le
  rcases pet_groups g with h | h | h
  · simp [h]
  · simp [h, (s5b_mem_A h).1, hne]
  · simp [h, (s5b_mem_D h).1, (s5b_mem_D h).2, hne]

private theorem s5b_sh0_low_G {T : PetData} (hsh : T.IsShape 0) {f : ZMod 7}
    (hf : T.σ f ∈ petG) : lowSet (T.row f) = T.cols (petG ∪ petA) := by
  have hp := T.par_pos
  obtain ⟨hfA, hfD⟩ := s5b_mem_G hf
  have hne : T.par ≠ 0 := hp.ne'
  refine s5b_lowSet_grp (c := vmin T.b) (m := 0) (vG := 0) (vA := 0) (vD := T.par)
    (fun k => by rw [s5b_val_tab hsh, ite_eq_right hfA, ite_eq_right hfD]) ⟨0, by decide⟩
    (fun g => ?_) le_rfl le_rfl hp.le
  rcases pet_groups g with h | h | h
  · simp [h]
  · simp [h]
  · simp [h, (s5b_mem_D h).1, (s5b_mem_D h).2, hne]

private theorem s5b_sh0_high_G {T : PetData} (hsh : T.IsShape 0) {f : ZMod 7}
    (hf : T.σ f ∈ petG) : highSet (T.row f) = T.cols petD := by
  have hp := T.par_pos
  obtain ⟨hfA, hfD⟩ := s5b_mem_G hf
  have hne : (0 : ℝ) ≠ T.par := hp.ne
  refine s5b_highSet_grp (c := vmin T.b) (m := T.par) (vG := 0) (vA := 0) (vD := T.par)
    (fun k => by rw [s5b_val_tab hsh, ite_eq_right hfA, ite_eq_right hfD]) ⟨5, by decide⟩
    (fun g => ?_) hp.le hp.le le_rfl
  rcases pet_groups g with h | h | h
  · simp [h, (s5b_mem_G h).1, (s5b_mem_G h).2, hne]
  · simp [h, (s5b_mem_A h).1, (s5b_mem_A h).2, hne]
  · simp [h]

private theorem s5b_sh_low_G {T : PetData} {s : ℝ} (hsh : T.IsShape s) (hs : 0 < s)
    {f : ZMod 7} (hf : T.σ f ∈ petG) : lowSet (T.row f) = T.cols petA := by
  have hp := T.par_pos
  obtain ⟨hfA, hfD⟩ := s5b_mem_G hf
  have hne : s ≠ 0 := hs.ne'
  have hne' : T.par ≠ 0 := hp.ne'
  refine s5b_lowSet_grp (c := vmin T.b) (m := 0) (vG := s) (vA := 0) (vD := T.par)
    (fun k => by rw [s5b_val_tab hsh, ite_eq_right hfA, ite_eq_right hfD]) ⟨3, by decide⟩
    (fun g => ?_) hs.le le_rfl hp.le
  rcases pet_groups g with h | h | h
  · simp [h, (s5b_mem_G h).1, (s5b_mem_G h).2, hne, hne']
  · simp [h, (s5b_mem_A h).1, (s5b_mem_A h).2]
  · simp [h, (s5b_mem_D h).1, (s5b_mem_D h).2, hne']

private theorem s5b_sh_high_G_gt {T : PetData} {s : ℝ} (hsh : T.IsShape s) (hsa : T.par < s)
    {f : ZMod 7} (hf : T.σ f ∈ petG) : highSet (T.row f) = T.cols petG := by
  have hp := T.par_pos
  obtain ⟨hfA, hfD⟩ := s5b_mem_G hf
  have hne : (0 : ℝ) ≠ s := by linarith
  have hne' : T.par ≠ s := hsa.ne
  refine s5b_highSet_grp (c := vmin T.b) (m := s) (vG := s) (vA := 0) (vD := T.par)
    (fun k => by rw [s5b_val_tab hsh, ite_eq_right hfA, ite_eq_right hfD]) ⟨0, by decide⟩
    (fun g => ?_) le_rfl (by linarith) hsa.le
  rcases pet_groups g with h | h | h
  · simp [h, (s5b_mem_G h).1, (s5b_mem_G h).2]
  · simp [h, (s5b_mem_A h).1, (s5b_mem_A h).2, hne, hne']
  · simp [h, (s5b_mem_D h).1, (s5b_mem_D h).2, hne']

private theorem s5b_sh_high_G_eq {T : PetData} {s : ℝ} (hsh : T.IsShape s) (hsa : T.par = s)
    {f : ZMod 7} (hf : T.σ f ∈ petG) : highSet (T.row f) = T.cols (petG ∪ petD) := by
  have hp := T.par_pos
  obtain ⟨hfA, hfD⟩ := s5b_mem_G hf
  have hne : (0 : ℝ) ≠ s := by linarith
  refine s5b_highSet_grp (c := vmin T.b) (m := s) (vG := s) (vA := 0) (vD := T.par)
    (fun k => by rw [s5b_val_tab hsh, ite_eq_right hfA, ite_eq_right hfD]) ⟨0, by decide⟩
    (fun g => ?_) le_rfl (by linarith) hsa.le
  rcases pet_groups g with h | h | h
  · simp [h]
  · simp [h, (s5b_mem_A h).1, (s5b_mem_A h).2, hne]
  · simp [h, hsa]

/-! #### Block identities of the Petrescu matrix -/

/-- On the `G` columns the `A` rows equal `h = (r, r², 1)` (independent of the parameter). -/
private theorem s5b_pet_A_G {r u : ℂ} {g : ZMod 7} (hg : g ∈ petA) (k : Fin 3) :
    petrescuMat r u g (g3 k) = ![r, r ^ 2, 1] k := by
  simp only [petA, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> fin_cases k <;> rfl

/-- On the `G` columns the `D` rows equal one. -/
private theorem s5b_pet_D_G {r u : ℂ} {g : ZMod 7} (hg : g ∈ petD) (k : Fin 3) :
    petrescuMat r u g (g3 k) = 1 := by
  simp only [petD, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> fin_cases k <;> rfl

private theorem s5b_g3_surj : ∀ h ∈ petG, ∃ k : Fin 3, g3 k = h := by decide

private theorem s5b_petAG {r u : ℂ} {g g' h : ZMod 7} (hg : g ∈ petA) (hg' : g' ∈ petA)
    (hh : h ∈ petG) : petrescuMat r u g' h = petrescuMat r u g h := by
  obtain ⟨k, rfl⟩ := s5b_g3_surj h hh
  rw [s5b_pet_A_G hg', s5b_pet_A_G hg]

private theorem s5b_petDG {r u : ℂ} {g g' h : ZMod 7} (hg : g ∈ petD) (hg' : g' ∈ petD)
    (hh : h ∈ petG) : petrescuMat r u g' h = petrescuMat r u g h := by
  obtain ⟨k, rfl⟩ := s5b_g3_surj h hh
  rw [s5b_pet_D_G hg', s5b_pet_D_G hg]

private theorem s5b_petGD1 {r u : ℂ} {g h : ZMod 7} (hg : g ∈ petG) (hh : h ∈ petD) :
    petrescuMat r u g h = 1 := by
  simp only [petD, petG, Finset.mem_insert, Finset.mem_singleton] at hg hh
  rcases hg with rfl | rfl | rfl <;> rcases hh with rfl | rfl <;> rfl

private theorem s5b_petGA {r u : ℂ} (k : Fin 3) {h : ZMod 7} (hh : h ∈ petA) :
    petrescuMat r u (g3 k) h = ![r, r ^ 2, 1] k := by
  simp only [petA, Finset.mem_insert, Finset.mem_singleton] at hh
  fin_cases k <;> rcases hh with rfl | rfl <;> rfl

private theorem s5b_hv_ne {r : ℂ} (hr : r ^ 2 + r + 1 = 0) (k : Fin 3) : ![r, r ^ 2, 1] k ≠ 0 := by
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  fin_cases k
  · exact hr0
  · exact pow_ne_zero 2 hr0
  · exact one_ne_zero

/-- A `G` row and a `D` row are not proportional on the `G` columns (`ρ = 4`). -/
private theorem s5b_rowsProp_GD {g d : ZMod 7} (hg : g ∈ petG) (hd : d ∈ petD) :
    ¬ RowsProp (petCoef 4) g d petG ∧ ¬ RowsProp (petCoef 4) d g petG := by
  have h7 : (7 : k7) = 0 := by exact_mod_cast CharP.cast_eq_zero k7 7
  have h1k : (1 : k7) ≠ 0 := one_ne_zero
  have h5 : (5 : k7) ≠ 0 := by exact_mod_cast s5b_k7_natCast_ne_zero (n := 5) (by decide)
  have hd0 : petCoef 4 d 0 = 1 := by
    simp only [petD, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> rfl
  have hd1 : petCoef 4 d 1 = 1 := by
    simp only [petD, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> rfl
  have hg01 : petCoef 4 g 0 ≠ petCoef 4 g 1 := by
    simp only [petG, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · intro h
      exact h5 (by
        have e : petCoef 4 0 0 = -1 := rfl
        have e' : petCoef 4 0 1 = 4 := rfl
        rw [e, e'] at h
        linear_combination -h)
    · intro h
      exact h1k (by
        have e : petCoef 4 1 0 = 4 := rfl
        have e' : petCoef 4 1 1 = -4 := rfl
        rw [e, e'] at h
        linear_combination h - h7)
    · intro h
      exact h1k (by
        have e : petCoef 4 2 0 = 1 := rfl
        have e' : petCoef 4 2 1 = 4 ^ 2 := rfl
        rw [e, e'] at h
        linear_combination -h - 2 * h7)
  have m0 : (0 : ZMod 7) ∈ petG := by decide
  have m1 : (1 : ZMod 7) ∈ petG := by decide
  constructor
  · rintro ⟨c, hc⟩
    have a0 := hc 0 m0
    have a1 := hc 1 m1
    rw [hd0] at a0
    rw [hd1] at a1
    apply hg01
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at a0; exact h1k a0
    exact mul_left_cancel₀ hc0 (a0.symm.trans a1)
  · rintro ⟨c, hc⟩
    have a0 := hc 0 m0
    have a1 := hc 1 m1
    rw [hd0, mul_one] at a0
    rw [hd1, mul_one] at a1
    exact hg01 (a0.trans a1.symm)

/-! ### 3.1 Proportionality classes of leading terms (the table in §3 of
`notes/ppd-leading-terms.md`)

| column potential | rows of maximal width | comparison range | low end | high end |
|---|---|---|---|---|
| `U = 0` | `A ∪ D` | `A ∪ D` | `D` | `A` |
| `0 < s < a` | `G` | `A ∪ D` | `A` | `D` |
| `s = 0` | `G ∪ A` | `G ∪ A` | `A` | `G` |
| `s ≥ a` | `G ∪ D` | `G ∪ D` | `G` | `D` |

Each cell is split into two lemmas: "the rows of this block are proportional" (positive part) and
"two distinct proportional rows within the comparison range must belong to this block" (negative
part). Cells that are not used (the low end for `U = 0`, and the positive parts outside
`0 < s < a`) are omitted. Everything is in the normalization `ρ = 4`. -/

private theorem s5b_notG {g : ZMod 7} (h : g ∉ petG) : g ∈ petA ∨ g ∈ petD := by
  rcases pet_groups g with h' | h' | h'
  · exact absurd h' h
  · exact Or.inl h'
  · exact Or.inr h'

private theorem s5b_notA {g : ZMod 7} (h : g ∉ petA) : g ∈ petG ∨ g ∈ petD := by
  rcases pet_groups g with h' | h' | h'
  · exact Or.inl h'
  · exact absurd h' h
  · exact Or.inr h'

private theorem s5b_notD {g : ZMod 7} (h : g ∉ petD) : g ∈ petG ∨ g ∈ petA := by
  rcases pet_groups g with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd h' h

private theorem s5b_nmem_cols {T : PetData} {X : Finset (ZMod 7)} {g : ZMod 7} (h : g ∉ X) :
    T.τ.symm g ∉ T.cols X := by
  rw [s5b_mem_cols, Equiv.apply_symm_apply]; exact h

section Classify

variable {T : PetData} (hZ : T.ZeroSums) (hρ : T.ρ = 4)
include hZ hρ

/-- First row of the table in §3 of `notes/ppd-leading-terms.md` (`U = 0`, high end `A`): the
high-end support of the two `A` rows is `A`, and the residual coefficients `(1, -1)`, `(-1, 1)` are
proportional. -/
theorem K1_high_A (hc : IsConst T) {f f' : ZMod 7} (hf : T.σ f ∈ petA) (hf' : T.σ f' ∈ petA) :
    highP T f f' := by
  obtain ⟨c, hc'⟩ := T.A_rows_high_prop hf hf' (s5b_K1_high_A hc hf).le
  have hcne : c ≠ 0 := by
    rintro rfl
    apply highVec_ne_zero (T.row_ne f')
    rw [hc', zero_smul]
  exact ⟨c, 0, hcne, fun k => by rw [hc', add_zero]; rfl⟩

/-- First row of the table: within the comparison range `A ∪ D`, two distinct rows whose high ends
  are proportional modulo constants must be the two `A` rows (the high-end support of the `D` rows
  is `G ∪ A`, and on `A` the two rows are the two rows of `N⁻`, which are not proportional; for a
  mixed pair of an `A` row and a `D` row both miss the `D` columns, so `ModProp` means genuine
  proportionality, while the supports differ). -/
theorem K1_high_neg (hc : IsConst T) {f f' : ZMod 7} (hne : f ≠ f') (hf : T.σ f ∉ petG)
    (hf' : T.σ f' ∉ petG) (h : highP T f f') : T.σ f ∈ petA ∧ T.σ f' ∈ petA := by
  have n5 : (5 : ZMod 7) ∉ petG ∪ petA := by decide
  have n5' : (5 : ZMod 7) ∉ petA := by decide
  rcases s5b_notG hf with hfA | hfD <;> rcases s5b_notG hf' with hfA' | hfD'
  · exact ⟨hfA, hfA'⟩
  · exfalso
    have h1 := s5b_K1_high_A hc hfA
    have h2 := s5b_K1_high_D hc hfD'
    obtain ⟨hS, -⟩ := s5b_high_zero h (k0 := T.τ.symm 5) (h1 ▸ s5b_nmem_cols n5')
      (h2 ▸ s5b_nmem_cols n5)
    rw [h1, h2] at hS
    exact s5b_cols_ne (g := 0) (by decide) (by decide) hS
  · exfalso
    have h1 := s5b_K1_high_D hc hfD
    have h2 := s5b_K1_high_A hc hfA'
    obtain ⟨hS, -⟩ := s5b_high_zero h (k0 := T.τ.symm 5) (h1 ▸ s5b_nmem_cols n5)
      (h2 ▸ s5b_nmem_cols n5')
    rw [h1, h2] at hS
    exact s5b_cols_ne (g := 0) (by decide) (by decide) hS.symm
  · exfalso
    have h1 := s5b_K1_high_D hc hfD
    have h2 := s5b_K1_high_D hc hfD'
    obtain ⟨-, c, hc'⟩ := s5b_high_zero h (k0 := T.τ.symm 5) (h1 ▸ s5b_nmem_cols n5)
      (h2 ▸ s5b_nmem_cols n5)
    have := T.high_prop_card hne hc'
    rw [h1, T.card_cols] at this
    exact absurd this (by decide)

/-- Second row of the table (`0 < s < a`, low end `A`): the low-end support of the two `A` rows is
exactly `G`, and both residual coefficient rows equal `h = (ρ, ρ², 1)`. -/
theorem Kmid_low_A {s : ℝ} (hsh : T.IsShape s) (hs : 0 < s) (hsa : s < T.par) {f f' : ZMod 7}
    (hf : T.σ f ∈ petA) (hf' : T.σ f' ∈ petA) : lowP T f f' := by
  have h1 := s5b_sh_low_A hsh hsa hf
  have h2 := s5b_sh_low_A hsh hsa hf'
  refine s5b_low_agree (c := 1) (by rw [h1, h2]) fun k hk => ?_
  rw [h2, s5b_mem_cols] at hk
  rw [one_mul, PetData.row, PetData.row, s5b_petAG hf hf' hk]

/-- Second row of the table: within the comparison range `A ∪ D`, two distinct rows whose low ends
  are proportional modulo constants must be the two `A` rows (on `A ∪ D` the two `D` rows contain
  the block `N`; an `A` row and a `D` row have the complementary supports `G` and `A ∪ D`, and two
  nonzero zero-sum vectors with complementary supports that are proportional modulo constants
  would be constant on their supports, contradicting that the support sizes three and four are
  nonzero in characteristic seven; this uses `ZeroSums`). -/
theorem Kmid_low_neg {s : ℝ} (hsh : T.IsShape s) (hs : 0 < s) (hsa : s < T.par) {f f' : ZMod 7}
    (hne : f ≠ f') (hf : T.σ f ∉ petG) (hf' : T.σ f' ∉ petG) (h : lowP T f f') :
    T.σ f ∈ petA ∧ T.σ f' ∈ petA := by
  have n0 : (0 : ZMod 7) ∉ petA ∪ petD := by decide
  have hcG : ¬ 7 ∣ (T.cols petG).card := by rw [T.card_cols]; decide
  have hcAD : ¬ 7 ∣ (T.cols (petA ∪ petD)).card := by rw [T.card_cols]; decide
  rcases s5b_notG hf with hfA | hfD <;> rcases s5b_notG hf' with hfA' | hfD'
  · exact ⟨hfA, hfA'⟩
  · exfalso
    have h1 := s5b_sh_low_A hsh hsa hfA
    have h2 := s5b_sh_low_D hsh hs hfD'
    refine s5b_low_compl hZ h (fun k hk => ?_) (h2 ▸ hcAD)
    rw [h2, s5b_mem_cols] at hk
    rw [h1, s5b_mem_cols]
    intro hk'
    rcases Finset.mem_union.1 hk with hk | hk
    · exact (s5b_mem_A hk).1 hk'
    · exact (s5b_mem_D hk).1 hk'
  · exfalso
    have h1 := s5b_sh_low_D hsh hs hfD
    have h2 := s5b_sh_low_A hsh hsa hfA'
    refine s5b_low_compl hZ h (fun k hk => ?_) (h2 ▸ hcG)
    rw [h2, s5b_mem_cols] at hk
    rw [h1, s5b_mem_cols]
    intro hk'
    rcases Finset.mem_union.1 hk' with hk' | hk'
    · exact (s5b_mem_A hk').1 hk
    · exact (s5b_mem_D hk').1 hk
  · exfalso
    have h1 := s5b_sh_low_D hsh hs hfD
    have h2 := s5b_sh_low_D hsh hs hfD'
    obtain ⟨-, c, hc'⟩ := s5b_low_zero h (k0 := T.τ.symm 0) (h1 ▸ s5b_nmem_cols n0)
      (h2 ▸ s5b_nmem_cols n0)
    have := T.low_prop_card hne hc'
    rw [h1, T.card_cols] at this
    exact absurd this (by decide)

/-- Second row of the table (high end `D`): the high-end support of the two `D` rows is `G`, and
both residual coefficient rows equal `1`. -/
theorem Kmid_high_D {s : ℝ} (hsh : T.IsShape s) (hs : 0 < s) (hsa : s < T.par) {f f' : ZMod 7}
    (hf : T.σ f ∈ petD) (hf' : T.σ f' ∈ petD) : highP T f f' := by
  have h1 := s5b_sh_high_D hsh hs hf
  have h2 := s5b_sh_high_D hsh hs hf'
  refine s5b_high_agree (c := 1) (by rw [h1, h2]) fun k hk => ?_
  rw [h2, s5b_mem_cols] at hk
  rw [one_mul, PetData.row, PetData.row, s5b_petDG hf hf' hk]

/-- Second row of the table: within the comparison range, two distinct rows whose high ends are
proportional modulo constants must be the two `D` rows (on `A ∪ D` the two `A` rows contain `N⁻`;
`A` and `D` rows have complementary supports). -/
theorem Kmid_high_neg {s : ℝ} (hsh : T.IsShape s) (hs : 0 < s) (hsa : s < T.par) {f f' : ZMod 7}
    (hne : f ≠ f') (hf : T.σ f ∉ petG) (hf' : T.σ f' ∉ petG) (h : highP T f f') :
    T.σ f ∈ petD ∧ T.σ f' ∈ petD := by
  have n0 : (0 : ZMod 7) ∉ petA ∪ petD := by decide
  have hcG : ¬ 7 ∣ (T.cols petG).card := by rw [T.card_cols]; decide
  have hcAD : ¬ 7 ∣ (T.cols (petA ∪ petD)).card := by rw [T.card_cols]; decide
  rcases s5b_notG hf with hfA | hfD <;> rcases s5b_notG hf' with hfA' | hfD'
  · exfalso
    have h1 := s5b_sh_high_A hsh hsa hfA
    have h2 := s5b_sh_high_A hsh hsa hfA'
    obtain ⟨-, c, hc'⟩ := s5b_high_zero h (k0 := T.τ.symm 0) (h1 ▸ s5b_nmem_cols n0)
      (h2 ▸ s5b_nmem_cols n0)
    have := T.high_prop_card hne hc'
    rw [h1, T.card_cols] at this
    exact absurd this (by decide)
  · exfalso
    have h1 := s5b_sh_high_A hsh hsa hfA
    have h2 := s5b_sh_high_D hsh hs hfD'
    refine s5b_high_compl hZ h (fun k hk => ?_) (h2 ▸ hcG)
    rw [h2, s5b_mem_cols] at hk
    rw [h1, s5b_mem_cols]
    intro hk'
    rcases Finset.mem_union.1 hk' with hk' | hk'
    · exact (s5b_mem_A hk').1 hk
    · exact (s5b_mem_D hk').1 hk
  · exfalso
    have h1 := s5b_sh_high_D hsh hs hfD
    have h2 := s5b_sh_high_A hsh hsa hfA'
    refine s5b_high_compl hZ h (fun k hk => ?_) (h2 ▸ hcAD)
    rw [h2, s5b_mem_cols] at hk
    rw [h1, s5b_mem_cols]
    intro hk'
    rcases Finset.mem_union.1 hk with hk | hk
    · exact (s5b_mem_A hk).1 hk'
    · exact (s5b_mem_D hk).1 hk'
  · exact ⟨hfD, hfD'⟩

/-- Third row of the table (`s = 0`, low end `A`): the low-end support of the two `A` rows is
`G`. -/
theorem K0_low_A (hsh : T.IsShape 0) {f f' : ZMod 7} (hf : T.σ f ∈ petA) (hf' : T.σ f' ∈ petA) :
    lowP T f f' := by
  have h1 := s5b_sh_low_A hsh T.par_pos hf
  have h2 := s5b_sh_low_A hsh T.par_pos hf'
  refine s5b_low_agree (c := 1) (by rw [h1, h2]) fun k hk => ?_
  rw [h2, s5b_mem_cols] at hk
  rw [one_mul, PetData.row, PetData.row, s5b_petAG hf hf' hk]

/-- Third row of the table: within the comparison range `G ∪ A`, two distinct rows with
  proportional low ends must be the two `A` rows (the three `G` rows have support `G ∪ A`, and any
  two rows of `M` are proportional on at most two columns, `Sec5A.petCoef_G_prop_card_le_two`; a
  mixed pair misses the `D` columns and has different supports). -/
theorem K0_low_neg (hsh : T.IsShape 0) {f f' : ZMod 7} (hne : f ≠ f') (hf : T.σ f ∉ petD)
    (hf' : T.σ f' ∉ petD) (h : lowP T f f') : T.σ f ∈ petA ∧ T.σ f' ∈ petA := by
  have n5 : (5 : ZMod 7) ∉ petG ∪ petA := by decide
  have n5' : (5 : ZMod 7) ∉ petG := by decide
  rcases s5b_notD hf with hfG | hfA <;> rcases s5b_notD hf' with hfG' | hfA'
  · exfalso
    have h1 := s5b_sh0_low_G hsh hfG
    have h2 := s5b_sh0_low_G hsh hfG'
    obtain ⟨-, c, hc'⟩ := s5b_low_zero h (k0 := T.τ.symm 5) (h1 ▸ s5b_nmem_cols n5)
      (h2 ▸ s5b_nmem_cols n5)
    have := T.low_prop_card hne hc'
    rw [h1, T.card_cols] at this
    exact absurd this (by decide)
  · exfalso
    have h1 := s5b_sh0_low_G hsh hfG
    have h2 := s5b_sh_low_A hsh T.par_pos hfA'
    obtain ⟨hS, -⟩ := s5b_low_zero h (k0 := T.τ.symm 5) (h1 ▸ s5b_nmem_cols n5)
      (h2 ▸ s5b_nmem_cols n5')
    rw [h1, h2] at hS
    exact s5b_cols_ne (g := 3) (by decide) (by decide) hS.symm
  · exfalso
    have h1 := s5b_sh_low_A hsh T.par_pos hfA
    have h2 := s5b_sh0_low_G hsh hfG'
    obtain ⟨hS, -⟩ := s5b_low_zero h (k0 := T.τ.symm 5) (h1 ▸ s5b_nmem_cols n5')
      (h2 ▸ s5b_nmem_cols n5)
    rw [h1, h2] at hS
    exact s5b_cols_ne (g := 3) (by decide) (by decide) hS
  · exact ⟨hfA, hfA'⟩

/-- Third row of the table (high end `G`): the high-end support of the three `G` rows is `D`, and
all residual coefficient rows equal `1`. -/
theorem K0_high_G (hsh : T.IsShape 0) {f f' : ZMod 7} (hf : T.σ f ∈ petG) (hf' : T.σ f' ∈ petG) :
    highP T f f' := by
  have h1 := s5b_sh0_high_G hsh hf
  have h2 := s5b_sh0_high_G hsh hf'
  refine s5b_high_agree (c := 1) (by rw [h1, h2]) fun k hk => ?_
  rw [h2, s5b_mem_cols] at hk
  rw [one_mul, PetData.row, PetData.row, s5b_petGD1 hf hk, s5b_petGD1 hf' hk]

/-- Third row of the table: within the comparison range `G ∪ A`, two distinct rows with
proportional high ends must both lie in `G` (on `A ∪ D` the two `A` rows contain `N⁻`; a mixed
pair misses the `G` columns and has different supports). -/
theorem K0_high_neg (hsh : T.IsShape 0) {f f' : ZMod 7} (hne : f ≠ f') (hf : T.σ f ∉ petD)
    (hf' : T.σ f' ∉ petD) (h : highP T f f') : T.σ f ∈ petG ∧ T.σ f' ∈ petG := by
  have n0 : (0 : ZMod 7) ∉ petA ∪ petD := by decide
  have n0' : (0 : ZMod 7) ∉ petD := by decide
  rcases s5b_notD hf with hfG | hfA <;> rcases s5b_notD hf' with hfG' | hfA'
  · exact ⟨hfG, hfG'⟩
  · exfalso
    have h1 := s5b_sh0_high_G hsh hfG
    have h2 := s5b_sh_high_A hsh T.par_pos hfA'
    obtain ⟨hS, -⟩ := s5b_high_zero h (k0 := T.τ.symm 0) (h1 ▸ s5b_nmem_cols n0')
      (h2 ▸ s5b_nmem_cols n0)
    rw [h1, h2] at hS
    exact s5b_cols_ne (g := 3) (by decide) (by decide) hS
  · exfalso
    have h1 := s5b_sh_high_A hsh T.par_pos hfA
    have h2 := s5b_sh0_high_G hsh hfG'
    obtain ⟨hS, -⟩ := s5b_high_zero h (k0 := T.τ.symm 0) (h1 ▸ s5b_nmem_cols n0)
      (h2 ▸ s5b_nmem_cols n0')
    rw [h1, h2] at hS
    exact s5b_cols_ne (g := 3) (by decide) (by decide) hS.symm
  · exfalso
    have h1 := s5b_sh_high_A hsh T.par_pos hfA
    have h2 := s5b_sh_high_A hsh T.par_pos hfA'
    obtain ⟨-, c, hc'⟩ := s5b_high_zero h (k0 := T.τ.symm 0) (h1 ▸ s5b_nmem_cols n0)
      (h2 ▸ s5b_nmem_cols n0)
    have := T.high_prop_card hne hc'
    rw [h1, T.card_cols] at this
    exact absurd this (by decide)

/-- Fourth row of the table (`s ≥ a`, low end `G`): the low-end support of the three `G` rows is
`A`, and the residual coefficients `(ρ, ρ)`, `(ρ², ρ²)`, `(1, 1)` are proportional. -/
theorem Kge_low_G {s : ℝ} (hsh : T.IsShape s) (hsa : T.par ≤ s) {f f' : ZMod 7}
    (hf : T.σ f ∈ petG) (hf' : T.σ f' ∈ petG) : lowP T f f' := by
  have hs : 0 < s := lt_of_lt_of_le T.par_pos hsa
  have h1 := s5b_sh_low_G hsh hs hf
  have h2 := s5b_sh_low_G hsh hs hf'
  obtain ⟨m, hm⟩ := s5b_g3_surj _ hf
  obtain ⟨m', hm'⟩ := s5b_g3_surj _ hf'
  have hne := s5b_hv_ne T.hr m
  refine s5b_low_agree (c := ι (![T.r, T.r ^ 2, 1] m') / ι (![T.r, T.r ^ 2, 1] m))
    (by rw [h1, h2]) fun k hk => ?_
  rw [h2, s5b_mem_cols] at hk
  rw [PetData.row, PetData.row, ← hm, ← hm', s5b_petGA m hk, s5b_petGA m' hk]
  have : ι (![T.r, T.r ^ 2, 1] m) ≠ 0 := (map_ne_zero ι).2 hne
  field_simp

/-- Fourth row of the table: within the comparison range `G ∪ D`, two distinct rows with
proportional low ends must both lie in `G` (on `A ∪ D` the two `D` rows contain `N`; a mixed pair
misses the `G` columns and has different supports). -/
theorem Kge_low_neg {s : ℝ} (hsh : T.IsShape s) (hsa : T.par ≤ s) {f f' : ZMod 7} (hne : f ≠ f')
    (hf : T.σ f ∉ petA) (hf' : T.σ f' ∉ petA) (h : lowP T f f') :
    T.σ f ∈ petG ∧ T.σ f' ∈ petG := by
  have hs : 0 < s := lt_of_lt_of_le T.par_pos hsa
  have n0 : (0 : ZMod 7) ∉ petA ∪ petD := by decide
  have n0' : (0 : ZMod 7) ∉ petA := by decide
  rcases s5b_notA hf with hfG | hfD <;> rcases s5b_notA hf' with hfG' | hfD'
  · exact ⟨hfG, hfG'⟩
  · exfalso
    have h1 := s5b_sh_low_G hsh hs hfG
    have h2 := s5b_sh_low_D hsh hs hfD'
    obtain ⟨hS, -⟩ := s5b_low_zero h (k0 := T.τ.symm 0) (h1 ▸ s5b_nmem_cols n0')
      (h2 ▸ s5b_nmem_cols n0)
    rw [h1, h2] at hS
    exact s5b_cols_ne (g := 5) (by decide) (by decide) hS
  · exfalso
    have h1 := s5b_sh_low_D hsh hs hfD
    have h2 := s5b_sh_low_G hsh hs hfG'
    obtain ⟨hS, -⟩ := s5b_low_zero h (k0 := T.τ.symm 0) (h1 ▸ s5b_nmem_cols n0)
      (h2 ▸ s5b_nmem_cols n0')
    rw [h1, h2] at hS
    exact s5b_cols_ne (g := 5) (by decide) (by decide) hS.symm
  · exfalso
    have h1 := s5b_sh_low_D hsh hs hfD
    have h2 := s5b_sh_low_D hsh hs hfD'
    obtain ⟨-, c, hc'⟩ := s5b_low_zero h (k0 := T.τ.symm 0) (h1 ▸ s5b_nmem_cols n0)
      (h2 ▸ s5b_nmem_cols n0)
    have := T.low_prop_card hne hc'
    rw [h1, T.card_cols] at this
    exact absurd this (by decide)

/-- Fourth row of the table (high end `D`): the high-end support of the two `D` rows is `G`, and
both residual coefficient rows equal `1`. -/
theorem Kge_high_D {s : ℝ} (hsh : T.IsShape s) (hsa : T.par ≤ s) {f f' : ZMod 7}
    (hf : T.σ f ∈ petD) (hf' : T.σ f' ∈ petD) : highP T f f' := by
  have hs : 0 < s := lt_of_lt_of_le T.par_pos hsa
  have h1 := s5b_sh_high_D hsh hs hf
  have h2 := s5b_sh_high_D hsh hs hf'
  refine s5b_high_agree (c := 1) (by rw [h1, h2]) fun k hk => ?_
  rw [h2, s5b_mem_cols] at hk
  rw [one_mul, PetData.row, PetData.row, s5b_petDG hf hf' hk]

/-- Fourth row of the table: within the comparison range `G ∪ D`, two distinct rows with
  proportional high ends must be the two `D` rows (on `G` the high ends of the `G` rows are rows
  of `M⁻`, pairwise non-proportional and non-constant, hence also not proportional to a `D` row,
  which is a constant row times the same column factor; for `s = a` the support of a `G` row also
  contains `D`). -/
theorem Kge_high_neg {s : ℝ} (hsh : T.IsShape s) (hsa : T.par ≤ s) {f f' : ZMod 7} (hne : f ≠ f')
    (hf : T.σ f ∉ petA) (hf' : T.σ f' ∉ petA) (h : highP T f f') :
    T.σ f ∈ petD ∧ T.σ f' ∈ petD := by
  have hs : 0 < s := lt_of_lt_of_le T.par_pos hsa
  have n3 : (3 : ZMod 7) ∉ petG ∪ petD := by decide
  have n3' : (3 : ZMod 7) ∉ petG := by decide
  have hmap : (T.cols petG).map T.τ.toEmbedding = petG := by
    ext g
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, s5b_mem_cols]
    exact ⟨fun ⟨k, hk, he⟩ => he ▸ hk, fun hg => ⟨T.τ.symm g, by simpa using hg, by simp⟩⟩
  rcases s5b_notA hf with hfG | hfD <;> rcases s5b_notA hf' with hfG' | hfD'
  · exfalso
    rcases eq_or_lt_of_le hsa with heq | hlt
    · have h1 := s5b_sh_high_G_eq hsh heq hfG
      have h2 := s5b_sh_high_G_eq hsh heq hfG'
      obtain ⟨-, c, hc'⟩ := s5b_high_zero h (k0 := T.τ.symm 3) (h1 ▸ s5b_nmem_cols n3)
        (h2 ▸ s5b_nmem_cols n3)
      have := T.high_prop_card hne hc'
      rw [h1, T.card_cols] at this
      exact absurd this (by decide)
    · have h1 := s5b_sh_high_G_gt hsh hlt hfG
      have h2 := s5b_sh_high_G_gt hsh hlt hfG'
      obtain ⟨-, c, hc'⟩ := s5b_high_zero h (k0 := T.τ.symm 3) (h1 ▸ s5b_nmem_cols n3')
        (h2 ▸ s5b_nmem_cols n3')
      have := T.G_high_prop_card hfG hfG' hne hc'
      rw [h1, T.card_cols] at this
      exact absurd this (by decide)
  · exfalso
    have h2 := s5b_sh_high_D hsh hs hfD'
    rcases eq_or_lt_of_le hsa with heq | hlt
    · have h1 := s5b_sh_high_G_eq hsh heq hfG
      obtain ⟨hS, -⟩ := s5b_high_zero h (k0 := T.τ.symm 3) (h1 ▸ s5b_nmem_cols n3)
        (h2 ▸ s5b_nmem_cols n3')
      rw [h1, h2] at hS
      exact s5b_cols_ne (g := 5) (by decide) (by decide) hS.symm
    · have h1 := s5b_sh_high_G_gt hsh hlt hfG
      obtain ⟨hS, c, hc'⟩ := s5b_high_zero h (k0 := T.τ.symm 3) (h1 ▸ s5b_nmem_cols n3')
        (h2 ▸ s5b_nmem_cols n3')
      have hp := (T.highVec_prop_iff hS.symm).1 ⟨c, hc'⟩
      rw [h1, hmap, hρ] at hp
      exact (s5b_rowsProp_GD hfG hfD').1 hp
  · exfalso
    have h1 := s5b_sh_high_D hsh hs hfD
    rcases eq_or_lt_of_le hsa with heq | hlt
    · have h2 := s5b_sh_high_G_eq hsh heq hfG'
      obtain ⟨hS, -⟩ := s5b_high_zero h (k0 := T.τ.symm 3) (h1 ▸ s5b_nmem_cols n3')
        (h2 ▸ s5b_nmem_cols n3)
      rw [h1, h2] at hS
      exact s5b_cols_ne (g := 5) (by decide) (by decide) hS
    · have h2 := s5b_sh_high_G_gt hsh hlt hfG'
      obtain ⟨hS, c, hc'⟩ := s5b_high_zero h (k0 := T.τ.symm 3) (h1 ▸ s5b_nmem_cols n3')
        (h2 ▸ s5b_nmem_cols n3')
      have hp := (T.highVec_prop_iff hS.symm).1 ⟨c, hc'⟩
      rw [h1, hmap, hρ] at hp
      exact (s5b_rowsProp_GD hfG' hfD).2 hp
  · exact ⟨hfD, hfD'⟩

end Classify

/-! ## 4. Alignment of the two tables -/

section Match

variable {T1 T2 : PetData}

/-- If the widths agree row by row, the first type can only match the first type: the first type
has three rows of width zero (`G`), the second type at most two (`D` for `s = 0`, `A` for
`s = a`). -/
theorem const_of_const (hZ2 : T2.ZeroSums) (hρ2 : T2.ρ = 4)
    (hw : ∀ f, width (T1.row f) = width (T2.row f)) (hc1 : IsConst T1) : IsConst T2 := by
  rcases T2.zs_shape hZ2 hρ2 with hc2 | ⟨s, hs, hsh⟩
  · exact hc2
  exfalso
  have hpar := T2.par_pos
  have h0 : ∀ f ∈ T1.rows petG, width (T2.row f) = 0 := fun f hf => by
    rw [← hw f]; exact width_const_G hc1 (mem_rows.1 hf)
  by_cases hs0 : s = 0
  · have hmap : ∀ f ∈ T1.rows petG, T2.σ f ∈ petD := by
      intro f hf
      have h := h0 f hf
      rcases pet_groups (T2.σ f) with hg | ha | hd
      · rw [width_shape_G hs hsh hg] at h; linarith [le_max_right s T2.par]
      · rw [width_shape_A hs hsh ha, hs0, zero_sub, abs_neg, abs_of_pos hpar] at h; linarith
      · exact hd
    have h := card_le_of_mapsTo T2 hmap
    rw [T1.card_rows] at h
    exact absurd h (by decide)
  · have hmap : ∀ f ∈ T1.rows petG, T2.σ f ∈ petA := by
      intro f hf
      have h := h0 f hf
      rcases pet_groups (T2.σ f) with hg | ha | hd
      · rw [width_shape_G hs hsh hg] at h; linarith [le_max_right s T2.par]
      · exact ha
      · rw [width_shape_D hs hsh hd] at h; exact absurd h hs0
    have h := card_le_of_mapsTo T2 hmap
    rw [T1.card_rows] at h
    exact absurd h (by decide)

/-- If two tables have the same widths row by row, they have the same maximal width. -/
theorem eq_of_maxw (hw : ∀ f, width (T1.row f) = width (T2.row f)) {m1 m2 : ℝ}
    (h1 : ∀ f, width (T1.row f) ≤ m1) (h2 : ∀ f, width (T2.row f) ≤ m2) {f1 f2 : ZMod 7}
    (hf1 : width (T1.row f1) = m1) (hf2 : width (T2.row f2) = m2) : m1 = m2 :=
  le_antisymm (by rw [← hf1, hw]; exact h2 f1) (by rw [← hf2, ← hw]; exact h1 f2)

/-- End of §3 of `notes/petrescu-deep-alignment.md`: the counts of four, three or five rows of
  maximal width are mutually distinct; for `0 < s < a` exactly three rows attain the maximal width,
  for `s = 0` and for `s ≥ a` five rows each. -/
theorem mid_of_mid (hw : ∀ f, width (T1.row f) = width (T2.row f)) {s1 s2 : ℝ}
    (hsh1 : T1.IsShape s1) (hs1 : 0 < s1) (hs1a : s1 < T1.par) (hsh2 : T2.IsShape s2)
    (hs2 : 0 ≤ s2) : 0 < s2 ∧ s2 < T2.par := by
  have ha1 := T1.par_pos
  have ha2 := T2.par_pos
  have hm1 : max s1 T1.par = T1.par := max_eq_right hs1a.le
  have heq : T1.par = max s2 T2.par := eq_of_maxw hw
    (fun f => hm1 ▸ width_shape_le hs1.le hsh1 f) (width_shape_le hs2 hsh2)
    (f1 := T1.σ.symm 0) (f2 := T2.σ.symm 0)
    (by rw [width_shape_G hs1.le hsh1 (by rw [Equiv.apply_symm_apply]; decide), hm1])
    (width_shape_G hs2 hsh2 (by rw [Equiv.apply_symm_apply]; decide))
  have hG : ∀ f, width (T2.row f) = max s2 T2.par → T1.σ f ∈ petG := by
    intro f hf
    rw [← hw f, ← heq] at hf
    rcases pet_groups (T1.σ f) with h | h | h
    · exact h
    · rw [width_shape_A hs1.le hsh1 h, abs_of_neg (by linarith)] at hf; linarith
    · rw [width_shape_D hs1.le hsh1 h] at hf; linarith
  by_contra hcon
  have hX : ∀ f ∈ T2.rows (if s2 = 0 then petG ∪ petA else petG ∪ petD), T1.σ f ∈ petG := by
    intro f hf
    rw [mem_rows] at hf
    apply hG
    split_ifs at hf with h0
    · rcases Finset.mem_union.1 hf with h | h
      · exact width_shape_G hs2 hsh2 h
      · rw [width_shape_A hs2 hsh2 h, h0, zero_sub, abs_neg, abs_of_pos ha2,
          max_eq_right ha2.le]
    · have h2 : T2.par ≤ s2 := by
        by_contra h'
        exact hcon ⟨lt_of_le_of_ne hs2 (Ne.symm h0), lt_of_not_ge h'⟩
      rcases Finset.mem_union.1 hf with h | h
      · exact width_shape_G hs2 hsh2 h
      · rw [width_shape_D hs2 hsh2 h, max_eq_left h2]
  have h := card_le_of_mapsTo T1 hX
  rw [T2.card_rows] at h
  split_ifs at h <;> exact absurd h (by decide)

/-- Cross correspondence: after inverting one side globally, the low-end relations of one
normalized table correspond to the high-end relations of the other (§3 of
`notes/ppd-leading-terms.md`: if the high and low relations are exchanged, the `A, D` of the two
tables must be swapped). -/
structure Cross (T1 T2 : PetData) : Prop where
  w : ∀ f, width (T1.row f) = width (T2.row f)
  lh : ∀ f f', lowP T1 f f' ↔ highP T2 f f'
  hl : ∀ f f', highP T1 f f' ↔ lowP T2 f f'

/-- Direct correspondence (§3 of `notes/ppd-leading-terms.md`: when comparing two normalized tables
whose leading-term relations have the same orientation, the two tables also agree in the order of
`A, D`). -/
structure Direct (T1 T2 : PetData) : Prop where
  w : ∀ f, width (T1.row f) = width (T2.row f)
  ll : ∀ f f', lowP T1 f f' ↔ lowP T2 f f'
  hh : ∀ f f', highP T1 f f' ↔ highP T2 f f'

/-- Symmetry of the cross correspondence. -/
theorem Cross.symm (h : Cross T1 T2) : Cross T2 T1 :=
  ⟨fun f => (h.w f).symm, fun f f' => (h.hl f f').symm, fun f f' => (h.lh f f').symm⟩

/-- Symmetry of the direct correspondence. -/
theorem Direct.symm (h : Direct T1 T2) : Direct T2 T1 :=
  ⟨fun f => (h.w f).symm, fun f f' => (h.ll f f').symm, fun f f' => (h.hh f f').symm⟩

/-- If the first table is of the second type, so is the second. -/
theorem shape_of_shape (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (hw : ∀ f, width (T1.row f) = width (T2.row f)) {s1 : ℝ}
    (hsh1 : T1.IsShape s1) : ∃ s2, 0 ≤ s2 ∧ T2.IsShape s2 := by
  rcases T2.zs_shape hZ2 hρ2 with hc2 | h
  · exact absurd (not_const_shape (const_of_const hZ1 hρ1 (fun f => (hw f).symm) hc2) hsh1)
      id
  · exact h

end Match

section Match2

variable {T1 T2 : PetData}

/-- Pigeonhole: the three `G` rows of the first table cannot all lie in one pair of the second
table. -/
theorem G_rows_card {X : Finset (ZMod 7)} (hX : X.card = 2)
    (h : ∀ f, T1.σ f ∈ petG → T2.σ f ∈ X) : False := by
  have h' := card_le_of_mapsTo T2 (s := T1.rows petG) (fun f hf => h f (mem_rows.1 hf))
  rw [T1.card_rows, hX] at h'
  exact absurd h' (by decide)

/-- If both tables have `0 < s < a`, their parameter depths agree (both equal the maximal width
`w`), and their `G` rows coincide (the three rows of maximal width). -/
theorem mid_G (hw : ∀ f, width (T1.row f) = width (T2.row f)) {s1 s2 : ℝ}
    (hsh1 : T1.IsShape s1) (hs1 : 0 < s1) (hs1a : s1 < T1.par) (hsh2 : T2.IsShape s2)
    (hs2 : 0 < s2) (hs2a : s2 < T2.par) :
    T1.par = T2.par ∧ ∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG := by
  have hm1 : max s1 T1.par = T1.par := max_eq_right hs1a.le
  have hm2 : max s2 T2.par = T2.par := max_eq_right hs2a.le
  have heq : T1.par = T2.par := eq_of_maxw hw (fun f => hm1 ▸ width_shape_le hs1.le hsh1 f)
    (fun f => hm2 ▸ width_shape_le hs2.le hsh2 f) (f1 := T1.σ.symm 0) (f2 := T2.σ.symm 0)
    (by rw [width_shape_G hs1.le hsh1 (by rw [Equiv.apply_symm_apply]; decide), hm1])
    (by rw [width_shape_G hs2.le hsh2 (by rw [Equiv.apply_symm_apply]; decide), hm2])
  refine ⟨heq, fun f hf => ?_⟩
  have hw1 := hw f
  rw [width_shape_G hs1.le hsh1 hf, hm1, heq] at hw1
  rcases pet_groups (T2.σ f) with h2 | h2 | h2
  · exact h2
  · rw [width_shape_A hs2.le hsh2 h2, abs_of_neg (by linarith)] at hw1; linarith
  · rw [width_shape_D hs2.le hsh2 h2] at hw1; linarith

/-- `Cross`, first type: the `G` rows are the rows of width zero, and equation (4) reads
`0 + 0 = 0`. -/
theorem Cross.match_const (hZ2 : T2.ZeroSums) (hρ2 : T2.ρ = 4) (h : Cross T1 T2)
    (hc1 : IsConst T1) : (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ sG T1 + sG T2 = wG T1 := by
  have hc2 := const_of_const hZ2 hρ2 h.w hc1
  refine ⟨fun f hf => ?_, by rw [sG_const hc1, sG_const hc2, wG_const hc1, add_zero]⟩
  by_contra hn
  have h1 := width_const_G hc1 hf
  rw [h.w f, width_const_nG hc2 hn] at h1
  linarith [T2.par_pos]

/-- `Cross`, `0 < s < a` (§5 of `notes/petrescu-deep-alignment.md`: if the maximal width is attained
  by three rows, both sides have `0 < s < a` and `a = w`; since `A, D` are swapped, comparing their
  widths `a - s, s` gives (4)). -/
theorem Cross.match_mid (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Cross T1 T2) {s1 : ℝ} (hsh1 : T1.IsShape s1) (hs1 : 0 < s1)
    (hs1a : s1 < T1.par) : (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ sG T1 + sG T2 = wG T1 := by
  obtain ⟨s2, hs2, hsh2⟩ := shape_of_shape hZ1 hZ2 hρ1 hρ2 h.w hsh1
  obtain ⟨hs2p, hs2a⟩ := mid_of_mid h.w hsh1 hs1 hs1a hsh2 hs2
  obtain ⟨heq, hG⟩ := mid_G h.w hsh1 hs1 hs1a hsh2 hs2p hs2a
  have hm1 : max s1 T1.par = T1.par := max_eq_right hs1a.le
  have hnG : ∀ f, width (T2.row f) < T2.par → T2.σ f ∉ petG := fun f hf hg => by
    rw [width_shape_G hs2 hsh2 hg, max_eq_right hs2a.le] at hf; linarith
  refine ⟨hG, ?_⟩
  have fA : T1.σ (T1.σ.symm 3) ∈ petA := by rw [Equiv.apply_symm_apply]; decide
  have fA' : T1.σ (T1.σ.symm 4) ∈ petA := by rw [Equiv.apply_symm_apply]; decide
  have hne : T1.σ.symm 3 ≠ T1.σ.symm 4 := fun e => absurd (T1.σ.symm.injective e) (by decide)
  have hAw : ∀ f, T1.σ f ∈ petA → width (T2.row f) = T1.par - s1 := fun f hf => by
    rw [← h.w f, width_shape_A hs1.le hsh1 hf, abs_of_neg (by linarith)]; ring
  have hD := Kmid_high_neg hZ2 hρ2 hsh2 hs2p hs2a hne
    (hnG _ (by rw [hAw _ fA]; linarith)) (hnG _ (by rw [hAw _ fA']; linarith))
    ((h.lh _ _).1 (Kmid_low_A hZ1 hρ1 hsh1 hs1 hs1a fA fA'))
  have hw3 := hAw _ fA
  rw [width_shape_D hs2 hsh2 hD.1] at hw3
  rw [sG_shape hsh1, sG_shape hsh2, wG_shape hs1.le hsh1, hm1, hw3]
  ring

/-- `Cross`, `s = 0`: the other table must have `s ≥ a` (§5 of `notes/petrescu-deep-alignment.md`:
  if the maximal width is attained by five rows, one side has `s = 0` and the other `s ≥ a`, so the
  nonzero `s` equals `w`). -/
theorem Cross.match_zero (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Cross T1 T2) (hsh1 : T1.IsShape 0) :
    (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ sG T1 + sG T2 = wG T1 := by
  obtain ⟨s2, hs2, hsh2⟩ := shape_of_shape hZ1 hZ2 hρ1 hρ2 h.w hsh1
  have ha1 := T1.par_pos
  have ha2 := T2.par_pos
  have hm1 : max 0 T1.par = T1.par := max_eq_right ha1.le
  have heq : T1.par = max s2 T2.par := eq_of_maxw h.w
    (fun f => hm1 ▸ width_shape_le le_rfl hsh1 f) (width_shape_le hs2 hsh2)
    (f1 := T1.σ.symm 0) (f2 := T2.σ.symm 0)
    (by rw [width_shape_G le_rfl hsh1 (by rw [Equiv.apply_symm_apply]; decide), hm1])
    (width_shape_G hs2 hsh2 (by rw [Equiv.apply_symm_apply]; decide))
  have hGw : ∀ f, T1.σ f ∈ petG → width (T2.row f) = T1.par := fun f hf => by
    rw [← h.w f, width_shape_G le_rfl hsh1 hf, hm1]
  have hpair : ∀ f f', T1.σ f ∈ petG → T1.σ f' ∈ petG → lowP T2 f f' := fun f f' hf hf' =>
    (h.hl f f').1 (K0_high_G hZ1 hρ1 hsh1 hf hf')
  have hnm : ¬ (0 < s2 ∧ s2 < T2.par) := fun ⟨h1, h2⟩ =>
    lt_irrefl _ (mid_of_mid (fun f => (h.w f).symm) hsh2 h1 h2 hsh1 le_rfl).1
  rcases eq_or_lt_of_le hs2 with h0 | hpos
  · subst h0
    exfalso
    rw [max_eq_right ha2.le] at heq
    have hnD : ∀ g, T1.σ g ∈ petG → T2.σ g ∉ petD := fun g hg hd => by
      have := hGw g hg; rw [width_shape_D hs2 hsh2 hd] at this; linarith
    refine G_rows_card (T1 := T1) (T2 := T2) (X := petA) (by decide) fun f hf => ?_
    obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
    exact (K0_low_neg hZ2 hρ2 hsh2 (Ne.symm hne) (hnD f hf) (hnD f' hf')
      (hpair f f' hf hf')).1
  · have ha : T2.par ≤ s2 := by
      by_contra h'
      exact hnm ⟨hpos, lt_of_not_ge h'⟩
    rw [max_eq_left ha] at heq
    have hnA : ∀ g, T1.σ g ∈ petG → T2.σ g ∉ petA := fun g hg hA => by
      have := hGw g hg
      rw [width_shape_A hs2 hsh2 hA, abs_of_nonneg (by linarith)] at this
      linarith
    have hG : ∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG := fun f hf => by
      obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
      exact (Kge_low_neg hZ2 hρ2 hsh2 ha (Ne.symm hne) (hnA f hf) (hnA f' hf')
        (hpair f f' hf hf')).1
    refine ⟨hG, ?_⟩
    rw [sG_shape hsh1, sG_shape hsh2, wG_shape le_rfl hsh1, hm1, heq, zero_add]

/-- `Cross`, `s ≥ a`: the other table must have `s = 0`. -/
theorem Cross.match_ge (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Cross T1 T2) {s1 : ℝ} (hsh1 : T1.IsShape s1) (hs1a : T1.par ≤ s1) :
    (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ sG T1 + sG T2 = wG T1 := by
  have ha1 := T1.par_pos
  have ha2 := T2.par_pos
  have hs1 : 0 ≤ s1 := by linarith
  obtain ⟨s2, hs2, hsh2⟩ := shape_of_shape hZ1 hZ2 hρ1 hρ2 h.w hsh1
  have hm1 : max s1 T1.par = s1 := max_eq_left hs1a
  have heq : s1 = max s2 T2.par := eq_of_maxw h.w (fun f => hm1 ▸ width_shape_le hs1 hsh1 f)
    (width_shape_le hs2 hsh2) (f1 := T1.σ.symm 0) (f2 := T2.σ.symm 0)
    (by rw [width_shape_G hs1 hsh1 (by rw [Equiv.apply_symm_apply]; decide), hm1])
    (width_shape_G hs2 hsh2 (by rw [Equiv.apply_symm_apply]; decide))
  have hGw : ∀ f, T1.σ f ∈ petG → width (T2.row f) = s1 := fun f hf => by
    rw [← h.w f, width_shape_G hs1 hsh1 hf, hm1]
  have hpair : ∀ f f', T1.σ f ∈ petG → T1.σ f' ∈ petG → highP T2 f f' := fun f f' hf hf' =>
    (h.lh f f').1 (Kge_low_G hZ1 hρ1 hsh1 hs1a hf hf')
  have hnm : ¬ (0 < s2 ∧ s2 < T2.par) := fun ⟨h1, h2⟩ => by
    have := (mid_of_mid (fun f => (h.w f).symm) hsh2 h1 h2 hsh1 hs1).2
    linarith
  rcases eq_or_lt_of_le hs2 with h0 | hpos
  · subst h0
    rw [max_eq_right ha2.le] at heq
    have hnD : ∀ g, T1.σ g ∈ petG → T2.σ g ∉ petD := fun g hg hd => by
      have := hGw g hg; rw [width_shape_D hs2 hsh2 hd] at this; linarith
    have hG : ∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG := fun f hf => by
      obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
      exact (K0_high_neg hZ2 hρ2 hsh2 (Ne.symm hne) (hnD f hf) (hnD f' hf')
        (hpair f f' hf hf')).1
    refine ⟨hG, ?_⟩
    rw [sG_shape hsh1, sG_shape hsh2, wG_shape hs1 hsh1, hm1, add_zero]
  · exfalso
    have ha : T2.par ≤ s2 := by
      by_contra h'
      exact hnm ⟨hpos, lt_of_not_ge h'⟩
    rw [max_eq_left ha] at heq
    have hnA : ∀ g, T1.σ g ∈ petG → T2.σ g ∉ petA := fun g hg hA => by
      have := hGw g hg
      rw [width_shape_A hs2 hsh2 hA, abs_of_nonneg (by linarith)] at this
      linarith
    refine G_rows_card (T1 := T1) (T2 := T2) (X := petD) (by decide) fun f hf => ?_
    obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
    exact (Kge_high_neg hZ2 hρ2 hsh2 ha (Ne.symm hne) (hnA f hf) (hnA f' hf')
      (hpair f f' hf hf')).1

/-- **Cross alignment** (equation (4) of §5 of `notes/petrescu-deep-alignment.md`, first paragraph
of §4 of `notes/ppd-leading-terms.md`): if one side is inverted, the two normalized tables have the
same `G` rows, and `b + b' = w`. -/
theorem Cross.align (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Cross T1 T2) :
    (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ sG T1 + sG T2 = wG T1 := by
  rcases T1.zs_shape hZ1 hρ1 with hc | ⟨s1, hs1, hsh1⟩
  · exact h.match_const hZ2 hρ2 hc
  rcases eq_or_lt_of_le hs1 with h0 | hpos
  · subst h0
    exact h.match_zero hZ1 hZ2 hρ1 hρ2 hsh1
  by_cases ha : s1 < T1.par
  · exact h.match_mid hZ1 hZ2 hρ1 hρ2 hsh1 hpos ha
  · exact h.match_ge hZ1 hZ2 hρ1 hρ2 hsh1 (le_of_not_gt ha)

/-- `Direct`, first type: the only proportional pair at the low end is `D` and at the high end
`A`, so the two tables are aligned block by block. -/
theorem Direct.match_const (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Direct T1 T2) (hc1 : IsConst T1) :
    (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ (∀ f, T1.σ f ∈ petA → T2.σ f ∈ petA) ∧
      sG T1 = sG T2 := by
  have hc2 := const_of_const hZ2 hρ2 h.w hc1
  have ha1 := T1.par_pos
  have ha2 := T2.par_pos
  have hnG : ∀ f, T1.σ f ∉ petG → T2.σ f ∉ petG := fun f hf hg => by
    have h1 := h.w f
    rw [width_const_nG hc1 hf, width_const_G hc2 hg] at h1
    linarith
  have hAG : ∀ g, T1.σ g ∈ petA → T1.σ g ∉ petG := fun g hg h' => (pet_excl _).1 ⟨h', hg⟩
  refine ⟨fun f hf => ?_, fun f hf => ?_, by rw [sG_const hc1, sG_const hc2]⟩
  · by_contra hn
    have h1 := h.w f
    rw [width_const_G hc1 hf, width_const_nG hc2 hn] at h1
    linarith
  · obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
    exact (K1_high_neg hZ2 hρ2 hc2 (Ne.symm hne) (hnG f (hAG f hf)) (hnG f' (hAG f' hf'))
      ((h.hh f f').1 (K1_high_A hZ1 hρ1 hc1 hf hf'))).1

/-- `Direct`, `0 < s < a`: low end `A` and high end `D` are aligned block by block, and the widths
of the `D` rows show that `s` agrees. -/
theorem Direct.match_mid (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Direct T1 T2) {s1 : ℝ} (hsh1 : T1.IsShape s1) (hs1 : 0 < s1)
    (hs1a : s1 < T1.par) :
    (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ (∀ f, T1.σ f ∈ petA → T2.σ f ∈ petA) ∧
      sG T1 = sG T2 := by
  obtain ⟨s2, hs2, hsh2⟩ := shape_of_shape hZ1 hZ2 hρ1 hρ2 h.w hsh1
  obtain ⟨hs2p, hs2a⟩ := mid_of_mid h.w hsh1 hs1 hs1a hsh2 hs2
  obtain ⟨heq, hG⟩ := mid_G h.w hsh1 hs1 hs1a hsh2 hs2p hs2a
  have hnG : ∀ f, width (T2.row f) < T2.par → T2.σ f ∉ petG := fun f hf hg => by
    rw [width_shape_G hs2 hsh2 hg, max_eq_right hs2a.le] at hf; linarith
  have hAw : ∀ f, T1.σ f ∈ petA → width (T2.row f) < T2.par := fun f hf => by
    rw [← h.w f, width_shape_A hs1.le hsh1 hf, abs_of_neg (by linarith)]; linarith
  have hDw : ∀ f, T1.σ f ∈ petD → width (T2.row f) = s1 := fun f hf => by
    rw [← h.w f, width_shape_D hs1.le hsh1 hf]
  refine ⟨hG, fun f hf => ?_, ?_⟩
  · obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
    exact (Kmid_low_neg hZ2 hρ2 hsh2 hs2p hs2a (Ne.symm hne) (hnG f (hAw f hf))
      (hnG f' (hAw f' hf')) ((h.ll f f').1 (Kmid_low_A hZ1 hρ1 hsh1 hs1 hs1a hf hf'))).1
  · have fD : T1.σ (T1.σ.symm 5) ∈ petD := by rw [Equiv.apply_symm_apply]; decide
    have fD' : T1.σ (T1.σ.symm 6) ∈ petD := by rw [Equiv.apply_symm_apply]; decide
    have hne : T1.σ.symm 5 ≠ T1.σ.symm 6 := fun e => absurd (T1.σ.symm.injective e) (by decide)
    have hD := Kmid_high_neg hZ2 hρ2 hsh2 hs2p hs2a hne
      (hnG _ (by rw [hDw _ fD]; linarith)) (hnG _ (by rw [hDw _ fD']; linarith))
      ((h.hh _ _).1 (Kmid_high_D hZ1 hρ1 hsh1 hs1 hs1a fD fD'))
    have hw3 := hDw _ fD
    rw [width_shape_D hs2 hsh2 hD.1] at hw3
    rw [sG_shape hsh1, sG_shape hsh2, hw3]

/-- `Direct`, `s = 0`: the other table also has `s = 0` (if it had `s ≥ a`, the high ends of the
three `G` rows would fall into the two `D` rows). -/
theorem Direct.match_zero (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Direct T1 T2) (hsh1 : T1.IsShape 0) :
    (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ (∀ f, T1.σ f ∈ petA → T2.σ f ∈ petA) ∧
      sG T1 = sG T2 := by
  obtain ⟨s2, hs2, hsh2⟩ := shape_of_shape hZ1 hZ2 hρ1 hρ2 h.w hsh1
  have ha1 := T1.par_pos
  have ha2 := T2.par_pos
  have hm1 : max 0 T1.par = T1.par := max_eq_right ha1.le
  have heq : T1.par = max s2 T2.par := eq_of_maxw h.w
    (fun f => hm1 ▸ width_shape_le le_rfl hsh1 f) (width_shape_le hs2 hsh2)
    (f1 := T1.σ.symm 0) (f2 := T2.σ.symm 0)
    (by rw [width_shape_G le_rfl hsh1 (by rw [Equiv.apply_symm_apply]; decide), hm1])
    (width_shape_G hs2 hsh2 (by rw [Equiv.apply_symm_apply]; decide))
  have hGw : ∀ f, T1.σ f ∈ petG → width (T2.row f) = T1.par := fun f hf => by
    rw [← h.w f, width_shape_G le_rfl hsh1 hf, hm1]
  have hpair : ∀ f f', T1.σ f ∈ petG → T1.σ f' ∈ petG → highP T2 f f' := fun f f' hf hf' =>
    (h.hh f f').1 (K0_high_G hZ1 hρ1 hsh1 hf hf')
  have hnm : ¬ (0 < s2 ∧ s2 < T2.par) := fun ⟨h1, h2⟩ =>
    lt_irrefl _ (mid_of_mid (fun f => (h.w f).symm) hsh2 h1 h2 hsh1 le_rfl).1
  rcases eq_or_lt_of_le hs2 with h0 | hpos
  · subst h0
    rw [max_eq_right ha2.le] at heq
    have hnD : ∀ g, T1.σ g ∈ petG → T2.σ g ∉ petD := fun g hg hd => by
      have := hGw g hg; rw [width_shape_D hs2 hsh2 hd] at this; linarith
    have hAw : ∀ g, T1.σ g ∈ petA → T2.σ g ∉ petD := fun g hg hd => by
      have h1 := h.w g
      rw [width_shape_A le_rfl hsh1 hg, width_shape_D hs2 hsh2 hd, zero_sub, abs_neg,
        abs_of_pos ha1] at h1
      linarith
    refine ⟨fun f hf => ?_, fun f hf => ?_, by rw [sG_shape hsh1, sG_shape hsh2]⟩
    · obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
      exact (K0_high_neg hZ2 hρ2 hsh2 (Ne.symm hne) (hnD f hf) (hnD f' hf')
        (hpair f f' hf hf')).1
    · obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
      exact (K0_low_neg hZ2 hρ2 hsh2 (Ne.symm hne) (hAw f hf) (hAw f' hf')
        ((h.ll f f').1 (K0_low_A hZ1 hρ1 hsh1 hf hf'))).1
  · exfalso
    have ha : T2.par ≤ s2 := by
      by_contra h'
      exact hnm ⟨hpos, lt_of_not_ge h'⟩
    rw [max_eq_left ha] at heq
    have hnA : ∀ g, T1.σ g ∈ petG → T2.σ g ∉ petA := fun g hg hA => by
      have := hGw g hg
      rw [width_shape_A hs2 hsh2 hA, abs_of_nonneg (by linarith)] at this
      linarith
    refine G_rows_card (T1 := T1) (T2 := T2) (X := petD) (by decide) fun f hf => ?_
    obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
    exact (Kge_high_neg hZ2 hρ2 hsh2 ha (Ne.symm hne) (hnA f hf) (hnA f' hf')
      (hpair f f' hf hf')).1

/-- `Direct`, `s ≥ a`: the other table also has `s ≥ a`; `G` and `D` are aligned block by block,
and `A` consists of the remaining two rows. -/
theorem Direct.match_ge (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Direct T1 T2) {s1 : ℝ} (hsh1 : T1.IsShape s1) (hs1a : T1.par ≤ s1) :
    (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ (∀ f, T1.σ f ∈ petA → T2.σ f ∈ petA) ∧
      sG T1 = sG T2 := by
  have ha1 := T1.par_pos
  have ha2 := T2.par_pos
  have hs1 : 0 ≤ s1 := by linarith
  obtain ⟨s2, hs2, hsh2⟩ := shape_of_shape hZ1 hZ2 hρ1 hρ2 h.w hsh1
  have hm1 : max s1 T1.par = s1 := max_eq_left hs1a
  have heq : s1 = max s2 T2.par := eq_of_maxw h.w (fun f => hm1 ▸ width_shape_le hs1 hsh1 f)
    (width_shape_le hs2 hsh2) (f1 := T1.σ.symm 0) (f2 := T2.σ.symm 0)
    (by rw [width_shape_G hs1 hsh1 (by rw [Equiv.apply_symm_apply]; decide), hm1])
    (width_shape_G hs2 hsh2 (by rw [Equiv.apply_symm_apply]; decide))
  have hGw : ∀ f, T1.σ f ∈ petG → width (T2.row f) = s1 := fun f hf => by
    rw [← h.w f, width_shape_G hs1 hsh1 hf, hm1]
  have hpair : ∀ f f', T1.σ f ∈ petG → T1.σ f' ∈ petG → lowP T2 f f' := fun f f' hf hf' =>
    (h.ll f f').1 (Kge_low_G hZ1 hρ1 hsh1 hs1a hf hf')
  have hnm : ¬ (0 < s2 ∧ s2 < T2.par) := fun ⟨h1, h2⟩ => by
    have := (mid_of_mid (fun f => (h.w f).symm) hsh2 h1 h2 hsh1 hs1).2
    linarith
  rcases eq_or_lt_of_le hs2 with h0 | hpos
  · subst h0
    exfalso
    rw [max_eq_right ha2.le] at heq
    have hnD : ∀ g, T1.σ g ∈ petG → T2.σ g ∉ petD := fun g hg hd => by
      have := hGw g hg; rw [width_shape_D hs2 hsh2 hd] at this; linarith
    refine G_rows_card (T1 := T1) (T2 := T2) (X := petA) (by decide) fun f hf => ?_
    obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
    exact (K0_low_neg hZ2 hρ2 hsh2 (Ne.symm hne) (hnD f hf) (hnD f' hf')
      (hpair f f' hf hf')).1
  · have ha : T2.par ≤ s2 := by
      by_contra h'
      exact hnm ⟨hpos, lt_of_not_ge h'⟩
    rw [max_eq_left ha] at heq
    have hnA2 : ∀ g, width (T2.row g) = s1 → T2.σ g ∉ petA := fun g hg hA => by
      rw [width_shape_A hs2 hsh2 hA, abs_of_nonneg (by linarith)] at hg
      linarith
    have hG : ∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG := fun f hf => by
      obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
      exact (Kge_low_neg hZ2 hρ2 hsh2 ha (Ne.symm hne) (hnA2 f (hGw f hf)) (hnA2 f' (hGw f' hf'))
        (hpair f f' hf hf')).1
    have hDw : ∀ f, T1.σ f ∈ petD → width (T2.row f) = s1 := fun f hf => by
      rw [← h.w f, width_shape_D hs1 hsh1 hf]
    have hDD : ∀ f, T1.σ f ∈ petD → T2.σ f ∈ petD := fun f hf => by
      obtain ⟨f', hf', hne⟩ := rows_partner T1 (by decide) hf
      exact (Kge_high_neg hZ2 hρ2 hsh2 ha (Ne.symm hne) (hnA2 f (hDw f hf))
        (hnA2 f' (hDw f' hf')) ((h.hh f f').1 (Kge_high_D hZ1 hρ1 hsh1 hs1a hf hf'))).1
    refine ⟨hG, fun f hf => ?_, by rw [sG_shape hsh1, sG_shape hsh2, heq]⟩
    have hnG : T2.σ f ∉ petG := fun hg => by
      have h1 := h.w f
      rw [width_shape_A hs1 hsh1 hf, width_shape_G hs2 hsh2 hg, max_eq_left ha,
        abs_of_nonneg (by linarith)] at h1
      linarith
    have hnD : T2.σ f ∉ petD := fun hd => by
      have hsub : ∀ g ∈ insert f (T1.rows petD), T2.σ g ∈ petD := fun g hg => by
        rcases Finset.mem_insert.1 hg with rfl | hg
        · exact hd
        · exact hDD g (mem_rows.1 hg)
      have hc := card_le_of_mapsTo T2 hsub
      rw [Finset.card_insert_of_notMem (fun h' => (pet_excl _).2.2 ⟨hf, mem_rows.1 h'⟩),
        T1.card_rows] at hc
      exact absurd hc (by decide)
    rcases pet_groups (T2.σ f) with h2 | h2 | h2
    · exact absurd h2 hnG
    · exact h2
    · exact absurd h2 hnD

/-- One-directional version of `Direct.align`. -/
theorem Direct.align₁ (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Direct T1 T2) :
    (∀ f, T1.σ f ∈ petG → T2.σ f ∈ petG) ∧ (∀ f, T1.σ f ∈ petA → T2.σ f ∈ petA) ∧
      sG T1 = sG T2 := by
  rcases T1.zs_shape hZ1 hρ1 with hc | ⟨s1, hs1, hsh1⟩
  · exact h.match_const hZ1 hZ2 hρ1 hρ2 hc
  rcases eq_or_lt_of_le hs1 with h0 | hpos
  · subst h0
    exact h.match_zero hZ1 hZ2 hρ1 hρ2 hsh1
  by_cases ha : s1 < T1.par
  · exact h.match_mid hZ1 hZ2 hρ1 hρ2 hsh1 hpos ha
  · exact h.match_ge hZ1 hZ2 hρ1 hρ2 hsh1 (le_of_not_gt ha)

/-- **Direct alignment** (second paragraph of §4 of `notes/ppd-leading-terms.md`: the relation in
the same orientation matches `A` with `A` and `D` with `D`, and the two tables have the same column
potentials on `G`): the three blocks of rows coincide block by block, and the `G` column potentials
agree. -/
theorem Direct.align (hZ1 : T1.ZeroSums) (hZ2 : T2.ZeroSums) (hρ1 : T1.ρ = 4)
    (hρ2 : T2.ρ = 4) (h : Direct T1 T2) :
    (∀ f, T1.σ f ∈ petG ↔ T2.σ f ∈ petG) ∧ (∀ f, T1.σ f ∈ petA ↔ T2.σ f ∈ petA) ∧
      sG T1 = sG T2 := by
  obtain ⟨h1, h2, h3⟩ := h.align₁ hZ1 hZ2 hρ1 hρ2
  obtain ⟨h1', h2', -⟩ := h.symm.align₁ hZ2 hZ1 hρ2 hρ1
  exact ⟨fun f => ⟨h1 f, h1' f⟩, fun f => ⟨h2 f, h2' f⟩, h3⟩

end Match2

/-! ## 5. Residual computation for the `3 × 3` block (general part) -/

/-- Every index of `G` is of the form `g3 m`. -/
theorem exists_g3 {g : ZMod 7} (hg : g ∈ petG) : ∃ m, g3 m = g := by
  revert g
  decide

/-- Split the sum over the seven rays, according to the first table, into the three `G` rows and
the other four rows. -/
theorem sum_rows_G (T : PetData) (F : ZMod 7 → ℂ_[7]) :
    ∑ f, F f = ∑ m : Fin 3, F (T.σ.symm (g3 m)) +
      ∑ f ∈ Finset.univ.filter (fun f => T.σ f ∉ petG), F f := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => T.σ f ∈ petG)]
  congr 1
  have hinj : Function.Injective (fun m => T.σ.symm (g3 m)) :=
    T.σ.symm.injective.comp g3_injective
  have himg : Finset.univ.image (fun m => T.σ.symm (g3 m)) =
      Finset.univ.filter (fun f => T.σ f ∈ petG) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨m, rfl⟩
      rw [Equiv.apply_symm_apply]
      exact g3_mem m
    · intro hf
      obtain ⟨m, hm⟩ := exists_g3 hf
      exact ⟨m, by rw [hm, Equiv.symm_apply_apply]⟩
  rw [← himg, Finset.sum_image (fun a _ b _ h => hinj h)]

/-- Split the other four rows further into the two `A` rows and the two `D` rows. -/
theorem sum_rows_nG (T : PetData) (F : ZMod 7 → ℂ_[7]) :
    ∑ f ∈ Finset.univ.filter (fun f => T.σ f ∉ petG), F f =
      ∑ f ∈ T.rows petA, F f + ∑ f ∈ T.rows petD, F f := by
  have hdisj : Disjoint (T.rows petA) (T.rows petD) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [mem_rows] at h1 h2
    exact (pet_excl _).2.2 ⟨h1, h2⟩
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  rw [Finset.mem_union, mem_rows, mem_rows, Finset.mem_filter]
  have h1 := pet_groups (T.σ f)
  have h2 := pet_excl (T.σ f)
  simp only [Finset.mem_univ, true_and]
  tauto

/-- The `3 × 3` determinant of a sum of two rank-one matrices vanishes (§5 of
`notes/petrescu-deep-alignment.md`: the contributions of the other two blocks `A, D` to this
`3 × 3` block each have rank at most one). -/
theorem det_rank_two {R : Type*} [CommRing R] (p p' q q' : Fin 3 → R) :
    (Matrix.of fun k l => p k * q l + p' k * q' l).det = 0 := by
  simp [Matrix.det_fin_three]
  ring

/-- The determinant of `Σ_m λ_m μ_k ν_l A_mk B_ml = (diag μ · Aᵀ · diag λ · B · diag ν)_kl`. -/
theorem det_sum_prod (lam μ ν : Fin 3 → k7) (A B : Matrix (Fin 3) (Fin 3) k7) :
    (Matrix.of fun k l => ∑ m, lam m * μ k * ν l * (A m k * B m l)).det =
      (∏ m, lam m) * (∏ k, μ k) * (∏ l, ν l) * A.det * B.det := by
  have e : (Matrix.of fun k l => ∑ m, lam m * μ k * ν l * (A m k * B m l)) =
      Matrix.diagonal μ * Aᵀ * Matrix.diagonal lam * B * Matrix.diagonal ν := by
    ext k l
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    ring
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_transpose]
  ring

/-- For `ρ = 4` the block `M` is invertible (`det M ≡ 6 (mod 7)`; for `ρ = 2`, `det M ≡ 0`, see
  `Sec5A.PetData.zs_G_low`), and it remains invertible after permuting rows. -/
theorem det_petCoef_rows {π : Fin 3 → ZMod 7} (hπ : ∀ m, π m ∈ petG)
    (hinj : Function.Injective π) :
    (Matrix.of fun m l => petCoef 4 (π m) (g3 l)).det ≠ 0 := by
  have h7 : (7 : k7) = 0 := by exact_mod_cast CharP.cast_eq_zero k7 7
  have h6 : (6 : k7) ≠ 0 := by exact_mod_cast s5b_k7_natCast_ne_zero (n := 6) (by decide)
  have h1k : (1 : k7) ≠ 0 := one_ne_zero
  have hG : ∀ m, π m = 0 ∨ π m = 1 ∨ π m = 2 := fun m => by
    have := hπ m
    simp only [petG, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have e00 : petCoef 4 0 0 = -1 := rfl
  have e01 : petCoef 4 0 1 = 4 := rfl
  have e02 : petCoef 4 0 2 = 1 := rfl
  have e10 : petCoef 4 1 0 = 4 := rfl
  have e11 : petCoef 4 1 1 = -4 := rfl
  have e12 : petCoef 4 1 2 = 4 ^ 2 := rfl
  have e20 : petCoef 4 2 0 = 1 := rfl
  have e21 : petCoef 4 2 1 = 4 ^ 2 := rfl
  have e22 : petCoef 4 2 2 = -4 ^ 2 := rfl
  have g0 : g3 0 = 0 := rfl
  have g1 : g3 1 = 1 := rfl
  have g2 : g3 2 = 2 := rfl
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  rcases hG 0 with h0 | h0 | h0 <;> rcases hG 1 with h1 | h1 | h1 <;>
    rcases hG 2 with h2 | h2 | h2 <;>
    first
    | (exfalso; exact absurd (hinj (h0.trans h1.symm)) (by decide))
    | (exfalso; exact absurd (hinj (h0.trans h2.symm)) (by decide))
    | (exfalso; exact absurd (hinj (h1.trans h2.symm)) (by decide))
    | (rw [h0, h1, h2]
       simp only [g0, g1, g2, e00, e01, e02, e10, e11, e12, e20, e21, e22]
       intro h
       first
       | exact h6 (by linear_combination h - 82 * h7)
       | exact h1k (by linear_combination h + 83 * h7))

/-- Reduction of integral matrices commutes with the determinant. -/
theorem red_det {W : Matrix (Fin 3) (Fin 3) ℂ_[7]} (hW : ∀ k l, ‖W k l‖ ≤ 1) :
    red W.det = (Matrix.of fun k l => red (W k l)).det := by
  let W' : Matrix (Fin 3) (Fin 3) 𝓞_ℂ_[7] := fun k l => ⟨W k l, (mem_integers_iff _).2 (hW k l)⟩
  have hW' : W = ((𝓞_ℂ_[7]).toSubring.subtype).mapMatrix W' := by
    ext k l
    rfl
  have h1 : W.det = ((W'.det : 𝓞_ℂ_[7]) : ℂ_[7]) := by
    rw [hW', ← RingHom.map_det]
    rfl
  rw [h1, red_coe, RingHom.map_det]
  congr 1
  ext k l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← red_coe]

/-- Ultrametric: the difference of two integral elements is integral. -/
theorem norm_sub_le_one {a b : ℂ_[7]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max a (-b)).trans (max_le ha (by rwa [norm_neg]))

/-- **The `3 × 3` rank contradiction** (last two paragraphs of §5 of
  `notes/petrescu-deep-alignment.md`): `T + W = V`, where `V/N` reduces to zero, `T/N` is integral
  with invertible reduction, and `W` has rank at most two, which is impossible. That is, the
  contribution of the three common rows reduces to rank three, the other four rows together have
  rank at most two, and they cannot cancel. Only the integrality of `W` as a difference is needed
  (even if the contributions of the two pairs are not integral individually, only their sum needs
  to be). -/
theorem rank_contra {T W V : Matrix (Fin 3) (Fin 3) ℂ_[7]} {N : ℂ_[7]} (hN : N ≠ 0)
    (hsum : ∀ k l, T k l + W k l = V k l) (hV : ∀ k l, ‖V k l / N‖ < 1)
    (hT : ∀ k l, ‖T k l / N‖ ≤ 1) (hdet : (Matrix.of fun k l => red (T k l / N)).det ≠ 0)
    (hW : W.det = 0) : False := by
  set W' : Matrix (Fin 3) (Fin 3) ℂ_[7] := Matrix.of fun k l => W k l / N with hW'
  have hW'e : ∀ k l, W' k l = V k l / N - T k l / N := fun k l => by
    rw [hW', Matrix.of_apply, ← hsum k l]
    ring
  have hW'i : ∀ k l, ‖W' k l‖ ≤ 1 := fun k l => by
    rw [hW'e]
    exact norm_sub_le_one (hV k l).le (hT k l)
  have hred : (Matrix.of fun k l => red (W' k l)) = -(Matrix.of fun k l => red (T k l / N)) := by
    ext k l
    rw [Matrix.of_apply, hW'e, red_sub (hV k l).le (hT k l),
      (red_eq_zero_iff (hV k l).le).2 (hV k l)]
    simp
  have hdW' : W'.det = 0 := by
    have : W' = N⁻¹ • W := by
      ext k l
      rw [hW', Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [this, Matrix.det_smul, hW, mul_zero]
  have h1 := red_det hW'i
  rw [hdW', red_zero, hred, Matrix.det_neg] at h1
  simp only [Fintype.card_fin] at h1
  apply hdet
  have h2 : ((-1 : k7) ^ 3) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  exact (mul_eq_zero.1 h1.symm).resolve_left h2

namespace DeepRays

/-- `v(g H⁻_ij) = 3`; after division by an element of valuation zero it still has positive
valuation, so it reduces to zero (the right-hand side reduces to zero). -/
theorem norm_gHinv_div (D : DeepRays) {N : ℂ_[7]} (hN : N ≠ 0) (hv : val N = 0) (i j : ZMod 7) :
    ‖ι gC * (D.H i j)⁻¹ / N‖ < 1 := by
  rw [norm_div, norm_mul, norm_inv, s5b_norm_near (D.hH i j), (val_eq_zero_iff hN).1 hv]
  simpa using norm_ι_gC_lt_one

end DeepRays

/-- Multiplication by a constant shifts the minimal valuation. -/
theorem vmin_mul_left {x : ZMod 7 → ℂ_[7]} {c : ℂ_[7]} (hc : c ≠ 0) (hx : ∀ k, x k ≠ 0) :
    vmin (fun k => c * x k) = val c + vmin x := by
  have he : ∀ k, val (c * x k) = val c + val (x k) := fun k => val_mul hc (hx k)
  obtain ⟨k0, hk0⟩ := s5b_exists_vmin x
  apply le_antisymm
  · calc vmin (fun k => c * x k) ≤ val (c * x k0) := vmin_le_val _ k0
      _ = val c + vmin x := by rw [he, hk0]
  · refine Finset.le_inf' _ _ fun k _ => ?_
    show val c + vmin x ≤ val (c * x k)
    rw [he]
    linarith [vmin_le_val x k]

/-- A row scalar multiplies the low-end leading term only by a nonzero constant
(`Sec5A.lowVec_mul_left`). -/
theorem lowVec_eq_smul_row {T : PetData} {z : ZMod 7 → ℂ_[7]} {e : ℂ_[7]} {f : ZMod 7}
    (he : e ≠ 0) (hz : ∀ k, z k = e * T.row f k) :
    ∃ c : k7, c ≠ 0 ∧ lowVec z = c • lowVec (T.row f) := by
  rw [show z = fun k => e * T.row f k from funext hz]
  exact lowVec_mul_left (T.row_ne f) he

/-- The high-end version. -/
theorem highVec_eq_smul_row {T : PetData} {z : ZMod 7 → ℂ_[7]} {e : ℂ_[7]} {f : ZMod 7}
    (he : e ≠ 0) (hz : ∀ k, z k = e * T.row f k) :
    ∃ c : k7, c ≠ 0 ∧ highVec z = c • highVec (T.row f) := by
  rw [show z = fun k => e * T.row f k from funext hz]
  exact highVec_mul_left (T.row_ne f) he

/-- Row scalars do not change the width. -/
theorem width_eq_row {T : PetData} {z : ZMod 7 → ℂ_[7]} {e : ℂ_[7]} {f : ZMod 7}
    (he : e ≠ 0) (hz : ∀ k, z k = e * T.row f k) : width z = width (T.row f) := by
  rw [show z = fun k => e * T.row f k from funext hz]
  exact width_mul_left (T.row_ne f) he

/-- Row scalars do not affect the low-end `ModProp`. -/
theorem modProp_low_rows {T : PetData} {z : ZMod 7 → ZMod 7 → ℂ_[7]} {e : ZMod 7 → ℂ_[7]}
    (he : ∀ f, e f ≠ 0) (hz : ∀ f k, z f k = e f * T.row f k) (f f' : ZMod 7) :
    ModProp (lowVec (z f)) (lowVec (z f')) ↔ lowP T f f' := by
  obtain ⟨c, hc, h1⟩ := lowVec_eq_smul_row (he f) (hz f)
  obtain ⟨c', hc', h2⟩ := lowVec_eq_smul_row (he f') (hz f')
  rw [h1, h2]
  exact modProp_smul_iff hc hc'

/-- Row scalars do not affect the high-end `ModProp`. -/
theorem modProp_high_rows {T : PetData} {z : ZMod 7 → ZMod 7 → ℂ_[7]} {e : ZMod 7 → ℂ_[7]}
    (he : ∀ f, e f ≠ 0) (hz : ∀ f k, z f k = e f * T.row f k) (f f' : ZMod 7) :
    ModProp (highVec (z f)) (highVec (z f')) ↔ highP T f f' := by
  obtain ⟨c, hc, h1⟩ := highVec_eq_smul_row (he f) (hz f)
  obtain ⟨c', hc', h2⟩ := highVec_eq_smul_row (he f') (hz f')
  rw [h1, h2]
  exact modProp_smul_iff hc hc'

/-! ## 6. The first case: the `3 × 3` blocks of both tables are invertible after global
inversion -/

/-- There are no parameter powers on the `G` columns. -/
private theorem s5b_patZ_G' : ∀ i k : ZMod 7, k ∈ petG → patZ i k = 0 := by decide

private theorem s5b_patZ_G {i k : ZMod 7} (hk : k ∈ petG) : patZ i k = 0 :=
  s5b_patZ_G' i k hk

/-- On the `G` columns the Petrescu entries are units with reduction `petCoef`
(`Sec5A.PetData.red_coef`). -/
private theorem s5b_coef_G (P : PetData) (i : ZMod 7) {k : ZMod 7} (hk : k ∈ petG) :
    ‖ι (petrescuMat P.r P.u i k)‖ = 1 ∧ red (ι (petrescuMat P.r P.u i k)) = petCoef P.ρ i k := by
  have h := P.red_coef i k
  rw [s5b_patZ_G hk, zpow_zero, div_one] at h
  exact h

private theorem s5b_ne_zero_of_norm {z : ℂ_[7]} (hz : ‖z‖ = 1) : z ≠ 0 := fun h => by
  rw [h, norm_zero] at hz
  exact zero_ne_one hz


/-- The first case (first paragraph of §4 of `notes/ppd-leading-terms.md`; third item of §5.1 of
  the main proof, "if the `3 × 3` blocks of `X⁻, Y` are both invertible after global inversion"):
  the two coordinate tables have different orientations, and after global inversion the normalized
  table `P` of `x⁻` and the normalized table `Q` of `y` both have `ρ = 4`. -/
structure Case1Data extends DeepRays where
  P : PetData
  Q : PetData
  ex : ZMod 7 → ℂ_[7]
  ey : ZMod 7 → ℂ_[7]
  hex : ∀ f, ex f ≠ 0
  hey : ∀ f, ey f ≠ 0
  hxP : ∀ f i, (x f i)⁻¹ = ex f * P.row f i
  hyQ : ∀ f j, y f j = ey f * Q.row f j
  hP : P.ρ = 4
  hQ : Q.ρ = 4

namespace Case1Data

variable (C : Case1Data)

/-- The zero sums of leading terms of `P` (the low end of `x⁻` is the high end of `x`). -/
theorem zsP : C.P.ZeroSums :=
  zeroSums_of_scaled (y := fun f i => (C.x f i)⁻¹) C.hex C.hxP fun f =>
    ⟨(C.zs_x f).2, by rw [highVec_inv]; exact (C.zs_x f).1⟩

/-- The zero sums of leading terms of `Q`. -/
theorem zsQ : C.Q.ZeroSums := zeroSums_of_scaled C.hey C.hyQ fun f => C.zs_y f

/-- The low end of `x⁻` is the high end of `x`, which corresponds via the deep edge to the high end
of `y`: the two tables are in cross correspondence. -/
theorem cross : Cross C.P C.Q where
  w f := by
    rw [← width_eq_row (C.hex f) (C.hxP f), ← width_eq_row (C.hey f) (C.hyQ f),
      width_inv (C.hx f)]
    exact C.width_eq f
  lh f f' := (modProp_low_rows (z := fun f i => (C.x f i)⁻¹) C.hex C.hxP f f').symm.trans
    ((C.transfer_high f f').trans (modProp_high_rows C.hey C.hyQ f f'))
  hl f f' := by
    have e1 : ∀ g, highVec (fun i => (C.x g i)⁻¹) = lowVec (C.x g) := fun g => highVec_inv _
    refine (modProp_high_rows (z := fun f i => (C.x f i)⁻¹) C.hex C.hxP f f').symm.trans ?_
    rw [e1, e1]
    exact (C.transfer_low f f').trans (modProp_low_rows C.hey C.hyQ f f')

/-- §5 of `notes/petrescu-deep-alignment.md`: the two row potentials of a `G` row sum to `-w`, so
  every product coming from these three rows has valuation `p_i + q_i + b + b' = 0` on the chosen
  `3 × 3` block (from `bal` and equation (4)). -/
theorem val_term (hG : ∀ f, C.P.σ f ∈ petG → C.Q.σ f ∈ petG) (hs : sG C.P + sG C.Q = wG C.P)
    {f i j : ZMod 7} (hf : C.P.σ f ∈ petG) (hi : C.P.τ i ∈ petG) (hj : C.Q.τ j ∈ petG) :
    val ((C.x f i)⁻¹ * C.y f j) = 0 := by
  rw [val_mul (inv_ne_zero (C.hx f i)) (C.hy f j), C.hxP f i, C.hyQ f j,
    val_mul (C.hex f) (C.P.row_ne f i), val_mul (C.hey f) (C.Q.row_ne f j),
    val_GG C.zsP C.hP hf hi, val_GG C.zsQ C.hQ (hG f hf) hj]
  have h1 : val (C.ex f) + vmin (C.P.row f) = -vmax (C.x f) := by
    rw [← vmin_mul_left (C.hex f) (C.P.row_ne f),
      show (fun k => C.ex f * C.P.row f k) = fun k => (C.x f k)⁻¹ from
        funext fun k => (C.hxP f k).symm]
    exact vmin_inv (C.hx f)
  have h2 : val (C.ey f) + vmin (C.Q.row f) = vmin (C.y f) := by
    rw [← vmin_mul_left (C.hey f) (C.Q.row_ne f),
      show (fun k => C.ey f * C.Q.row f k) = C.y f from funext fun k => (C.hyQ f k).symm]
  have h3 : width (C.x f) = wG C.P := by
    rw [← width_inv (C.hx f), width_eq_row (C.hex f) (C.hxP f), width_rows_G hf]
  have h4 := C.bal f
  unfold width at h3
  linarith

/-- The indices of the `3 × 3` block: the `G` columns of the first table. -/
noncomputable def iG (k : Fin 3) : ZMod 7 := C.P.τ.symm (g3 k)
/-- The `G` columns of the second table. -/
noncomputable def jG (l : Fin 3) : ZMod 7 := C.Q.τ.symm (g3 l)
/-- The `G` rows of the first table (the three common points). -/
noncomputable def fG (m : Fin 3) : ZMod 7 := C.P.σ.symm (g3 m)

/-- The contribution of the `m`-th of the three `G` rows at position `(k, l)`. -/
noncomputable def term (m k l : Fin 3) : ℂ_[7] := (C.x (C.fG m) (C.iG k))⁻¹ * C.y (C.fG m) (C.jG l)

/-- The contribution of the three `G` rows. -/
noncomputable def Tm : Matrix (Fin 3) (Fin 3) ℂ_[7] := Matrix.of fun k l => ∑ m, C.term m k l

/-- The contribution of the other four rows. -/
noncomputable def Wm : Matrix (Fin 3) (Fin 3) ℂ_[7] := Matrix.of fun k l =>
  ∑ f ∈ Finset.univ.filter (fun f => C.P.σ f ∉ petG), (C.x f (C.iG k))⁻¹ * C.y f (C.jG l)

/-- The right-hand side `g H⁻` (the identity in its corrected form). -/
noncomputable def Vm : Matrix (Fin 3) (Fin 3) ℂ_[7] := Matrix.of fun k l =>
  ι gC * (C.H (C.iG k) (C.jG l))⁻¹

/-- `(X⁻)ᵀ Y = g H⁻` split by rows. -/
theorem split (k l : Fin 3) : C.Tm k l + C.Wm k l = C.Vm k l := by
  simp only [Tm, Wm, Vm, Matrix.of_apply, term, fG]
  rw [← C.prod (C.iG k) (C.jG l), sum_rows_G C.P]

/-- Each product from the three `G` rows, divided by the normalizing constant, is a unit with
  reduction `λ_m μ_k ν_l M_{m k} M_{π m, l}` (`M` the `G` block of `petCoef 4`,
  `π m = Q.σ (fG m) ∈ G`). -/
theorem term_red (hG : ∀ f, C.P.σ f ∈ petG → C.Q.σ f ∈ petG)
    (hval : ∀ m k l, val (C.term m k l) = 0) :
    ∃ lam μ ν : Fin 3 → k7, (∀ m, lam m ≠ 0) ∧ (∀ k, μ k ≠ 0) ∧ (∀ l, ν l ≠ 0) ∧
      ∀ m k l, ‖C.term m k l / C.term 0 0 0‖ = 1 ∧
        red (C.term m k l / C.term 0 0 0) =
          lam m * μ k * ν l * (petCoef 4 (g3 m) (g3 k) * petCoef 4 (C.Q.σ (C.fG m)) (g3 l)) := by
  have hσ : ∀ m, C.P.σ (C.fG m) = g3 m := fun m => by simp [fG]
  have hτ : ∀ k, C.P.τ (C.iG k) = g3 k := fun k => by simp [iG]
  have hτ' : ∀ l, C.Q.τ (C.jG l) = g3 l := fun l => by simp [jG]
  have cP : ∀ m k, ‖ι (petrescuMat C.P.r C.P.u (g3 m) (g3 k))‖ = 1 ∧
      red (ι (petrescuMat C.P.r C.P.u (g3 m) (g3 k))) = petCoef 4 (g3 m) (g3 k) := fun m k => by
    have := s5b_coef_G C.P (g3 m) (g3_mem k)
    rw [C.hP] at this
    exact this
  have cQ : ∀ m l, ‖ι (petrescuMat C.Q.r C.Q.u (C.Q.σ (C.fG m)) (g3 l))‖ = 1 ∧
      red (ι (petrescuMat C.Q.r C.Q.u (C.Q.σ (C.fG m)) (g3 l))) =
        petCoef 4 (C.Q.σ (C.fG m)) (g3 l) := fun m l => by
    have := s5b_coef_G C.Q (C.Q.σ (C.fG m)) (g3_mem l)
    rw [C.hQ] at this
    exact this
  obtain ⟨A, hA⟩ : ∃ A : Fin 3 → ℂ_[7], A = fun m =>
      C.ex (C.fG m) * C.ey (C.fG m) / (C.ex (C.fG 0) * C.ey (C.fG 0)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → ℂ_[7], B = fun k => C.P.b (C.iG k) / C.P.b (C.iG 0) :=
    ⟨_, rfl⟩
  obtain ⟨Cc, hC⟩ : ∃ Cc : Fin 3 → ℂ_[7], Cc = fun l => C.Q.b (C.jG l) / C.Q.b (C.jG 0) :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin 3 → Fin 3 → Fin 3 → ℂ_[7], W = fun m k l =>
      ι (petrescuMat C.P.r C.P.u (g3 m) (g3 k)) *
        ι (petrescuMat C.Q.r C.Q.u (C.Q.σ (C.fG m)) (g3 l)) /
      (ι (petrescuMat C.P.r C.P.u (g3 0) (g3 0)) *
        ι (petrescuMat C.Q.r C.Q.u (C.Q.σ (C.fG 0)) (g3 0))) := ⟨_, rfl⟩
  have hWp : ∀ m k l, ‖W m k l‖ = 1 ∧ red (W m k l) =
      petCoef 4 (g3 m) (g3 k) * petCoef 4 (C.Q.σ (C.fG m)) (g3 l) *
        (petCoef 4 (g3 0) (g3 0) * petCoef 4 (C.Q.σ (C.fG 0)) (g3 0))⁻¹ := by
    intro m k l
    have n1 : ‖ι (petrescuMat C.P.r C.P.u (g3 m) (g3 k)) *
        ι (petrescuMat C.Q.r C.Q.u (C.Q.σ (C.fG m)) (g3 l))‖ = 1 := by
      rw [norm_mul, (cP m k).1, (cQ m l).1, one_mul]
    have n2 : ‖ι (petrescuMat C.P.r C.P.u (g3 0) (g3 0)) *
        ι (petrescuMat C.Q.r C.Q.u (C.Q.σ (C.fG 0)) (g3 0))‖ = 1 := by
      rw [norm_mul, (cP 0 0).1, (cQ 0 0).1, one_mul]
    simp only [hW]
    refine ⟨by rw [norm_div, n1, n2, div_one], ?_⟩
    rw [div_eq_mul_inv, red_mul n1.le (by rw [norm_inv, n2]; norm_num), red_inv n2,
      red_mul (cP m k).1.le (cQ m l).1.le, red_mul (cP 0 0).1.le (cQ 0 0).1.le, (cP m k).2,
      (cQ m l).2, (cP 0 0).2, (cQ 0 0).2]
  have e : ∀ m k l, C.term m k l / C.term 0 0 0 = A m * B k * Cc l * W m k l := by
    intro m k l
    simp only [term, hA, hB, hC, hW, C.hxP, C.hyQ, PetData.row, hτ, hτ', hσ]
    have := C.P.hb (C.iG 0)
    have := C.Q.hb (C.jG 0)
    have := C.hex (C.fG 0)
    have := C.hey (C.fG 0)
    have := s5b_ne_zero_of_norm (cP 0 0).1
    have := s5b_ne_zero_of_norm (cQ 0 0).1
    field_simp
  have ht : ∀ m k l, C.term m k l ≠ 0 := fun m k l =>
    mul_ne_zero (inv_ne_zero (C.hx _ _)) (C.hy _ _)
  have hABC : ∀ m k l, ‖A m * B k * Cc l‖ = 1 := fun m k l => by
    have h1 : val (C.term m k l / C.term 0 0 0) = 0 := by
      rw [val_div (ht m k l) (ht 0 0 0), hval, hval, sub_zero]
    have h2 := (val_eq_zero_iff (div_ne_zero (ht m k l) (ht 0 0 0))).1 h1
    rw [e, norm_mul, (hWp m k l).1, mul_one] at h2
    exact h2
  have hA0 : A 0 = 1 := by rw [hA]; exact div_self (mul_ne_zero (C.hex _) (C.hey _))
  have hB0 : B 0 = 1 := by rw [hB]; exact div_self (C.P.hb _)
  have hC0 : Cc 0 = 1 := by rw [hC]; exact div_self (C.Q.hb _)
  have nA : ∀ m, ‖A m‖ = 1 := fun m => by simpa [hB0, hC0] using hABC m 0 0
  have nB : ∀ k, ‖B k‖ = 1 := fun k => by simpa [hA0, hC0] using hABC 0 k 0
  have nC : ∀ l, ‖Cc l‖ = 1 := fun l => by simpa [hA0, hB0] using hABC 0 0 l
  have c0 : petCoef 4 (g3 0) (g3 0) * petCoef 4 (C.Q.σ (C.fG 0)) (g3 0) ≠ 0 := by
    rw [← (cP 0 0).2, ← (cQ 0 0).2]
    exact mul_ne_zero (red_ne_zero_of_norm_eq_one (cP 0 0).1)
      (red_ne_zero_of_norm_eq_one (cQ 0 0).1)
  refine ⟨fun m => red (A m) *
      (petCoef 4 (g3 0) (g3 0) * petCoef 4 (C.Q.σ (C.fG 0)) (g3 0))⁻¹,
    fun k => red (B k), fun l => red (Cc l),
    fun m => mul_ne_zero (red_ne_zero_of_norm_eq_one (nA m)) (inv_ne_zero c0),
    fun k => red_ne_zero_of_norm_eq_one (nB k), fun l => red_ne_zero_of_norm_eq_one (nC l),
    fun m k l => ⟨?_, ?_⟩⟩
  · rw [e, norm_mul, norm_mul, norm_mul, nA, nB, nC, (hWp m k l).1]
    norm_num
  · have n1 : ‖A m * B k‖ ≤ 1 := by rw [norm_mul, nA, nB, one_mul]
    have n2 : ‖A m * B k * Cc l‖ ≤ 1 := (hABC m k l).le
    rw [e, red_mul n2 (hWp m k l).1.le, red_mul n1 (nC l).le, red_mul (nA m).le (nB k).le,
      (hWp m k l).2]
    ring

/-- The other four rows: on the `A` rows and `G` columns `x⁻` equals `b_i ι(h_i)` times a row
factor, and on the `D` rows `b_i` times a row factor, so `W = p qᵀ + p' q'ᵀ`. -/
theorem W_form : ∃ p p' q q' : Fin 3 → ℂ_[7], ∀ k l, C.Wm k l = p k * q l + p' k * q' l := by
  refine ⟨fun k => C.P.b (C.iG k) * ι (![C.P.r, C.P.r ^ 2, 1] k), fun k => C.P.b (C.iG k),
    fun l => ∑ f ∈ C.P.rows petA, C.ex f * C.y f (C.jG l),
    fun l => ∑ f ∈ C.P.rows petD, C.ex f * C.y f (C.jG l), fun k l => ?_⟩
  have hτ : C.P.τ (C.iG k) = g3 k := by simp [iG]
  simp only [Wm, Matrix.of_apply]
  rw [sum_rows_nG C.P, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun f hf => ?_
    rw [C.hxP, PetData.row, hτ, s5b_pet_A_G (mem_rows.1 hf)]
    ring
  · refine Finset.sum_congr rfl fun f hf => ?_
    rw [C.hxP, PetData.row, hτ, s5b_pet_D_G (mem_rows.1 hf), map_one]
    ring

/-- The contribution of the three common rows reduces to rank three (§5 of
`notes/petrescu-deep-alignment.md`: two invertible `M` blocks with an invertible diagonal matrix
between them). -/
theorem T_red (hG : ∀ f, C.P.σ f ∈ petG → C.Q.σ f ∈ petG)
    (hval : ∀ m k l, val (C.term m k l) = 0) :
    (∀ k l, ‖C.Tm k l / C.term 0 0 0‖ ≤ 1) ∧
      (Matrix.of fun k l => red (C.Tm k l / C.term 0 0 0)).det ≠ 0 := by
  obtain ⟨lam, μ, ν, hlam, hμ, hν, ht⟩ := C.term_red hG hval
  have hdiv : ∀ k l, C.Tm k l / C.term 0 0 0 = ∑ m, C.term m k l / C.term 0 0 0 := fun k l => by
    simp only [Tm, Matrix.of_apply, Finset.sum_div]
  refine ⟨fun k l => ?_, ?_⟩
  · rw [hdiv]
    exact norm_sum_le_of_forall_le _ _ 1 zero_le_one fun m _ => (ht m k l).1.le
  set A : Matrix (Fin 3) (Fin 3) k7 := Matrix.of fun m k => petCoef 4 (g3 m) (g3 k)
  set B : Matrix (Fin 3) (Fin 3) k7 := Matrix.of fun m l => petCoef 4 (C.Q.σ (C.fG m)) (g3 l)
  have hM : (Matrix.of fun k l => red (C.Tm k l / C.term 0 0 0)) =
      Matrix.of fun k l => ∑ m, lam m * μ k * ν l * (A m k * B m l) := by
    ext k l
    rw [Matrix.of_apply, Matrix.of_apply, hdiv, red_sum _ _ fun m _ => (ht m k l).1.le]
    exact Finset.sum_congr rfl fun m _ => (ht m k l).2
  rw [hM, det_sum_prod]
  have hA : A.det ≠ 0 := det_petCoef_rows g3_mem g3_injective
  have hB : B.det ≠ 0 := det_petCoef_rows
    (fun m => hG _ (by rw [fG, Equiv.apply_symm_apply]; exact g3_mem m))
    (C.Q.σ.injective.comp (C.P.σ.symm.injective.comp g3_injective))
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hA) hB
  · exact Finset.prod_ne_zero_iff.2 fun m _ => hlam m
  · exact Finset.prod_ne_zero_iff.2 fun k _ => hμ k
  · exact Finset.prod_ne_zero_iff.2 fun l _ => hν l

/-- **Contradiction in the first case** (first paragraph of §4 of `notes/ppd-leading-terms.md`, §5
of `notes/petrescu-deep-alignment.md`). -/
theorem false (C : Case1Data) : False := by
  obtain ⟨hG, hs⟩ := Cross.align C.zsP C.zsQ C.hP C.hQ (Case1Data.cross C)
  have hval : ∀ m k l, val (C.term m k l) = 0 := fun m k l =>
    C.val_term hG hs (by rw [fG, Equiv.apply_symm_apply]; exact g3_mem m)
      (by rw [iG, Equiv.apply_symm_apply]; exact g3_mem k)
      (by rw [jG, Equiv.apply_symm_apply]; exact g3_mem l)
  have hN : C.term 0 0 0 ≠ 0 := mul_ne_zero (inv_ne_zero (C.hx _ _)) (C.hy _ _)
  obtain ⟨hTi, hTd⟩ := C.T_red hG hval
  obtain ⟨p, p', q, q', hW⟩ := C.W_form
  have hWd : C.Wm.det = 0 := by
    rw [show C.Wm = Matrix.of fun k l => p k * q l + p' k * q' l from Matrix.ext hW]
    exact det_rank_two p p' q q'
  exact rank_contra hN C.split (fun k l => C.norm_gHinv_div hN (hval 0 0 0) _ _) hTi hTd hWd

end Case1Data

/-! ## 7. The second case: the `3 × 3` blocks of both tables are invertible in the same
direction -/

/-- A general `P,P,D` configuration: deep-edge data together with the table `P` of `x` and the
  table `Q` of `y` (row scalars `ex, ey`). In the configuration extracted from a complete set (§9)
  the two tables are exactly the Petrescu tables given by Theorem P. -/
structure PPDConfig extends DeepRays where
  P : PetData
  Q : PetData
  ex : ZMod 7 → ℂ_[7]
  ey : ZMod 7 → ℂ_[7]
  hex : ∀ f, ex f ≠ 0
  hey : ∀ f, ey f ≠ 0
  hxP : ∀ f i, x f i = ex f * P.row f i
  hyQ : ∀ f j, y f j = ey f * Q.row f j

/-- The coefficients `h = (r, r², 1)` of the `A` rows on the `G` columns (the first three entries
of rows 3, 4 of `petrescuMat`, independent of the parameter). -/
noncomputable def hvec (r : ℂ) (g : ZMod 7) : ℂ := petrescuMat r 1 3 g

private theorem s5b_hvec {r : ℂ} (hr : r ^ 2 + r + 1 = 0) (k : Fin 3) :
    ‖ι (hvec r (g3 k))‖ = 1 ∧ red (ι (hvec r (g3 k))) = petCoef (red (ι r)) 3 (g3 k) := by
  have hn := s5b_norm_ι_cube hr
  fin_cases k
  · exact ⟨hn, rfl⟩
  · refine ⟨?_, ?_⟩
    · show ‖ι (r ^ 2)‖ = 1
      rw [map_pow, norm_pow, hn, one_pow]
    · show red (ι (r ^ 2)) = red (ι r) ^ 2
      rw [map_pow, red_pow hn.le]
  · refine ⟨?_, ?_⟩
    · show ‖ι 1‖ = 1
      rw [map_one, norm_one]
    · show red (ι 1) = 1
      rw [map_one, red_one]

/-- For `ρ = 4`, `h⁻_k h_l` is a unit whose reduction is the corresponding ratio in row 3 of
`petCoef`. -/
theorem hvec_red (P Q : PetData) (hP : P.ρ = 4) (hQ : Q.ρ = 4) (k l : Fin 3) :
    ‖(ι (hvec P.r (g3 k)))⁻¹ * ι (hvec Q.r (g3 l))‖ = 1 ∧
      red ((ι (hvec P.r (g3 k)))⁻¹ * ι (hvec Q.r (g3 l))) =
        (petCoef 4 3 (g3 k))⁻¹ * petCoef 4 3 (g3 l) := by
  obtain ⟨hk1, hk2⟩ := s5b_hvec P.hr k
  obtain ⟨hl1, hl2⟩ := s5b_hvec Q.hr l
  refine ⟨by rw [norm_mul, norm_inv, hk1, hl1]; norm_num, ?_⟩
  rw [red_mul (by rw [norm_inv, hk1]; norm_num) hl1.le, red_inv hk1, hk2, hl2]
  change (petCoef P.ρ 3 (g3 k))⁻¹ * petCoef Q.ρ 3 (g3 l) = _
  rw [hP, hQ]

/-- The reductions of `h⁻hᵀ` and `J` are linearly independent (§4 of
`notes/ppd-leading-terms.md`). -/
theorem hvec_indep (a b : k7)
    (h : ∀ k l : Fin 3, a * ((petCoef 4 3 (g3 k))⁻¹ * petCoef 4 3 (g3 l)) + b = 0) :
    a = 0 ∧ b = 0 := by
  have e2 : petCoef 4 3 (g3 2) = 1 := rfl
  have e0 : petCoef 4 3 (g3 0) = 4 := rfl
  have h1 := h 2 2
  have h2 := h 2 0
  rw [e2] at h1
  rw [e2, e0] at h2
  simp only [inv_one, one_mul, mul_one] at h1 h2
  have h3 : (3 : k7) ≠ 0 := by exact_mod_cast s5b_k7_natCast_ne_zero (n := 3) (by decide)
  have ha : a = 0 := by
    have : 3 * a = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.1 this).resolve_left h3
  exact ⟨ha, by linear_combination h1 - ha⟩

/-- §4 of `notes/ppd-leading-terms.md`: hence if the matrix is integral, so are both
coefficients. -/
theorem two_gen_integral {p q : ℂ_[7]} {U : Fin 3 → Fin 3 → ℂ_[7]} (hU : ∀ k l, ‖U k l‖ ≤ 1)
    (hind : ∀ a b : k7, (∀ k l, a * red (U k l) + b = 0) → a = 0 ∧ b = 0)
    (h : ∀ k l, ‖p * U k l + q‖ ≤ 1) : ‖p‖ ≤ 1 ∧ ‖q‖ ≤ 1 := by
  suffices hM : max ‖p‖ ‖q‖ ≤ 1 from
    ⟨(le_max_left _ _).trans hM, (le_max_right _ _).trans hM⟩
  by_contra hM
  rw [not_le] at hM
  obtain ⟨c, hc, hcM⟩ : ∃ c, (c = p ∨ c = q) ∧ ‖c‖ = max ‖p‖ ‖q‖ := by
    rcases le_total ‖p‖ ‖q‖ with hle | hle
    · exact ⟨q, Or.inr rfl, (max_eq_right hle).symm⟩
    · exact ⟨p, Or.inl rfl, (max_eq_left hle).symm⟩
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcM
    linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hpc : ‖p / c‖ ≤ 1 := by
    rw [norm_div, hcM]; exact div_le_one_of_le₀ (le_max_left _ _) (by linarith)
  have hqc : ‖q / c‖ ≤ 1 := by
    rw [norm_div, hcM]; exact div_le_one_of_le₀ (le_max_right _ _) (by linarith)
  have hsmall : ∀ k l, red (p / c) * red (U k l) + red (q / c) = 0 := by
    intro k l
    have e : p / c * U k l + q / c = (p * U k l + q) / c := by field_simp
    have hlt : ‖p / c * U k l + q / c‖ < 1 := by
      rw [e, norm_div, hcM]; exact (div_lt_one (by linarith)).2 (lt_of_le_of_lt (h k l) hM)
    have hpu : ‖p / c * U k l‖ ≤ 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg (p / c), norm_nonneg (U k l), hU k l]
    rw [← red_mul hpc (hU k l), ← red_add hpu hqc]
    exact (red_eq_zero_iff hlt.le).2 hlt
  obtain ⟨ha, hb⟩ := hind _ _ hsmall
  rcases hc with rfl | rfl
  · rw [div_self hc0, red_one] at ha; exact one_ne_zero ha
  · rw [div_self hc0, red_one] at hb; exact one_ne_zero hb

/-- **The residual equation** (second paragraph of §4 of `notes/ppd-leading-terms.md`): if
  `(M⁻)ᵀ diag(λ) Π M + α h⁻hᵀ + δ J = 0` with `λ` nowhere zero, then `Π` is a cyclic shift.
  Proof: `3M⁻ = h⁻1ᵀ + 1(h⁻)ᵀ`, `M1 = h` and `Mh⁻ = 1` show that `λ` is constant and that `Π`
  preserves the line spanned by `h⁻`, whose three values are pairwise distinct. (For the three
  transpositions the 9 equations in 5 unknowns have rank five; for the three cycles the solution
  space is one-dimensional with `λ` constant.) -/
theorem res_perm_cyclic {π : Fin 3 → ZMod 7} (hπ : ∀ m, π m ∈ petG)
    (hinj : Function.Injective π) {lam : Fin 3 → k7} (hlam : ∀ m, lam m ≠ 0) {α δ : k7}
    (h : ∀ k l, ∑ m, lam m * ((petCoef 4 (g3 m) (g3 k))⁻¹ * petCoef 4 (π m) (g3 l)) +
      (α * ((petCoef 4 3 (g3 k))⁻¹ * petCoef 4 3 (g3 l)) + δ) = 0) :
    ∃ n : ℕ, n < 3 ∧ ∀ m, π m = cyc3^[n] (g3 m) := by
  have h7 : (7 : k7) = 0 := by exact_mod_cast CharP.cast_eq_zero k7 7
  have i1 : (-1 : k7)⁻¹ = -1 := by rw [inv_neg, inv_one]
  have i2 : (4 : k7)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  have i3 : (-4 : k7)⁻¹ = -2 := by rw [inv_neg, i2]
  have i4 : ((4 : k7) ^ 2)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by linear_combination 9 * h7)
  have i5 : (-(4 : k7) ^ 2)⁻¹ = -4 := by rw [inv_neg, i4]
  have e00 : petCoef 4 0 0 = -1 := rfl
  have e01 : petCoef 4 0 1 = 4 := rfl
  have e02 : petCoef 4 0 2 = 1 := rfl
  have e10 : petCoef 4 1 0 = 4 := rfl
  have e11 : petCoef 4 1 1 = -4 := rfl
  have e12 : petCoef 4 1 2 = 4 ^ 2 := rfl
  have e20 : petCoef 4 2 0 = 1 := rfl
  have e21 : petCoef 4 2 1 = 4 ^ 2 := rfl
  have e22 : petCoef 4 2 2 = -4 ^ 2 := rfl
  have e30 : petCoef 4 3 0 = 4 := rfl
  have e31 : petCoef 4 3 1 = 4 ^ 2 := rfl
  have e32 : petCoef 4 3 2 = 1 := rfl
  have g0 : g3 0 = 0 := rfl
  have g1 : g3 1 = 1 := rfl
  have g2 : g3 2 = 2 := rfl
  have hG : ∀ m, π m = 0 ∨ π m = 1 ∨ π m = 2 := fun m => by
    have := hπ m
    simp only [petG, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have fin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ m, P m := fun h0 h1 h2 m => by
    fin_cases m
    exacts [h0, h1, h2]
  have q00 := h 0 0
  have q01 := h 0 1
  have q02 := h 0 2
  have q10 := h 1 0
  have q11 := h 1 1
  rcases hG 0 with h0 | h0 | h0 <;> rcases hG 1 with h1 | h1 | h1 <;>
    rcases hG 2 with h2 | h2 | h2
  all_goals simp only [Fin.sum_univ_three, h0, h1, h2, g0, g1, g2, e00, e01, e02, e10, e11, e12,
    e20, e21, e22, e30, e31, e32, i1, i2, i3, i4, i5, inv_one] at q00 q01 q02 q10 q11
  all_goals first
    | (exfalso; exact absurd (hinj (h0.trans h1.symm)) (by decide))
    | (exfalso; exact absurd (hinj (h0.trans h2.symm)) (by decide))
    | (exfalso; exact absurd (hinj (h1.trans h2.symm)) (by decide))
    | exact ⟨0, by norm_num, fin3 (h0.trans (by decide)) (h1.trans (by decide))
        (h2.trans (by decide))⟩
    | exact ⟨1, by norm_num, fin3 (h0.trans (by decide)) (h1.trans (by decide))
        (h2.trans (by decide))⟩
    | exact ⟨2, by norm_num, fin3 (h0.trans (by decide)) (h1.trans (by decide))
        (h2.trans (by decide))⟩
    | (exfalso; apply hlam 0
       linear_combination 3 * q01 + 3 * q02 + 2 * q10 + 6 * q11 +
         (-4 * lam 0 + 28 * lam 1 + 4 * lam 2 - 74 * α - 2 * δ) * h7)
    | (exfalso; apply hlam 0
       linear_combination 5 * q01 + 5 * q02 + 1 * q10 + 3 * q11 +
         (11 * lam 0 - 4 * lam 1 - 28 * lam 2 - 54 * α - 2 * δ) * h7)
    | (exfalso; apply hlam 0
       linear_combination 4 * q00 + 6 * q01 + 5 * q02 + 5 * q10 + 1 * q11 +
         (-3 * lam 0 - 16 * lam 1 - 3 * lam 2 - 54 * α - 3 * δ) * h7)

/-- A cube root of unity is determined by its reduction (`2 ≠ 4` in the residue field). -/
theorem cube_root_eq_of_red_eq {r r' : ℂ} (hr : r ^ 2 + r + 1 = 0) (hr' : r' ^ 2 + r' + 1 = 0)
    (h : red (ι r) = red (ι r')) : r = r' := by
  have hfac : (r' - r) * (r' + r + 1) = 0 := by linear_combination hr' - hr
  rcases mul_eq_zero.1 hfac with h1 | h1
  · linear_combination -h1
  · exfalso
    have e : ι r' = -1 - ι r := by
      rw [show r' = -1 - r by linear_combination h1, map_sub, map_neg, map_one]
    have hn := s5b_norm_ι_cube hr
    have hred : red (ι r') = -1 - red (ι r) := by
      rw [e, red_sub (by rw [norm_neg, norm_one]) hn.le, red_neg (by rw [norm_one]), red_one]
    rw [hred] at h
    have h5 : (5 : k7) ≠ 0 := by exact_mod_cast s5b_k7_natCast_ne_zero (n := 5) (by decide)
    have h2 : (2 : k7) ≠ 0 := by exact_mod_cast s5b_k7_natCast_ne_zero (n := 2) (by decide)
    have h7 : (7 : k7) = 0 := by exact_mod_cast CharP.cast_eq_zero k7 7
    rcases cube_root_red hr with h' | h'
    · rw [h'] at h
      exact h5 (by linear_combination h)
    · rw [h'] at h
      exact h2 (by linear_combination h - h7)

/-- `r² = r'²` implies `r = r'` (`r = r⁴`). -/
theorem cube_root_eq_of_sq_eq {r r' : ℂ} (hr : r ^ 2 + r + 1 = 0) (hr' : r' ^ 2 + r' + 1 = 0)
    (h : r ^ 2 = r' ^ 2) : r = r' := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have h3' : r' ^ 3 = 1 := by linear_combination (r' - 1) * hr'
  linear_combination (-r) * h3 + r' * h3' + (r ^ 2 + r' ^ 2) * h

namespace PPDConfig

variable (C : PPDConfig)

/-- The zero sums of leading terms of `P`. -/
theorem zsP : C.P.ZeroSums := zeroSums_of_scaled C.hex C.hxP fun f => C.zs_x f

/-- The zero sums of leading terms of `Q`. -/
theorem zsQ : C.Q.ZeroSums := zeroSums_of_scaled C.hey C.hyQ fun f => C.zs_y f

/-- The two tables are in direct correspondence (`transfer_low`, `transfer_high`). -/
theorem direct : Direct C.P C.Q where
  w f := by
    rw [← width_eq_row (C.hex f) (C.hxP f), ← width_eq_row (C.hey f) (C.hyQ f)]
    exact C.width_eq f
  ll f f' := (modProp_low_rows C.hex C.hxP f f').symm.trans
    ((C.transfer_low f f').trans (modProp_low_rows C.hey C.hyQ f f'))
  hh f f' := (modProp_high_rows C.hex C.hxP f f').symm.trans
    ((C.transfer_high f f').trans (modProp_high_rows C.hey C.hyQ f f'))

/-- In the same orientation, the depths of the `G` rows on the `G` columns at the two ends agree
  (§4 of `notes/ppd-leading-terms.md`: the lowest depth of a `G` row is the same on both sides, so
  the depth of each `G` row on the `G` columns of either side is the same), and the products have
  valuation zero. -/
theorem val_term (hP4 : C.P.ρ = 4) (hQ4 : C.Q.ρ = 4) (hG : ∀ f, C.P.σ f ∈ petG → C.Q.σ f ∈ petG)
    (hs : sG C.P = sG C.Q) {f i j : ZMod 7} (hf : C.P.σ f ∈ petG) (hi : C.P.τ i ∈ petG)
    (hj : C.Q.τ j ∈ petG) : val ((C.x f i)⁻¹ * C.y f j) = 0 := by
  rw [val_mul (inv_ne_zero (C.hx f i)) (C.hy f j), val_inv, C.hxP f i, C.hyQ f j,
    val_mul (C.hex f) (C.P.row_ne f i), val_mul (C.hey f) (C.Q.row_ne f j),
    val_GG C.zsP hP4 hf hi, val_GG C.zsQ hQ4 (hG f hf) hj]
  have h1 : val (C.ex f) + vmin (C.P.row f) = vmin (C.x f) := by
    rw [← vmin_mul_left (C.hex f) (C.P.row_ne f),
      show (fun k => C.ex f * C.P.row f k) = C.x f from funext fun k => (C.hxP f k).symm]
  have h2 : val (C.ey f) + vmin (C.Q.row f) = vmin (C.y f) := by
    rw [← vmin_mul_left (C.hey f) (C.Q.row_ne f),
      show (fun k => C.ey f * C.Q.row f k) = C.y f from funext fun k => (C.hyQ f k).symm]
  have h3 := C.bal f
  linarith

/-- The indices of the `3 × 3` block: the `G` columns of the first table. -/
noncomputable def iG (k : Fin 3) : ZMod 7 := C.P.τ.symm (g3 k)
/-- The `G` columns of the second table. -/
noncomputable def jG (l : Fin 3) : ZMod 7 := C.Q.τ.symm (g3 l)
/-- The `G` rows of the first table. -/
noncomputable def fG (m : Fin 3) : ZMod 7 := C.P.σ.symm (g3 m)

/-- The contribution of the `m`-th of the three `G` rows at position `(k, l)`. -/
noncomputable def term (m k l : Fin 3) : ℂ_[7] := (C.x (C.fG m) (C.iG k))⁻¹ * C.y (C.fG m) (C.jG l)

/-- The sum of the row factors of the two `A` rows. -/
noncomputable def αA : ℂ_[7] := ∑ f ∈ C.P.rows petA, (C.ex f)⁻¹ * C.ey f

/-- The sum of the row factors of the two `D` rows. -/
noncomputable def αD : ℂ_[7] := ∑ f ∈ C.P.rows petD, (C.ex f)⁻¹ * C.ey f

/-- The row factor of the first `G` row. -/
noncomputable def κ0 : ℂ_[7] := (C.ex (C.fG 0))⁻¹ * C.ey (C.fG 0)

/-- The normalizing constant at position `(k, l)` (removing the unit parts of the column factors
on both sides). -/
noncomputable def Nkl (k l : Fin 3) : ℂ_[7] := (C.P.b (C.iG k))⁻¹ * C.Q.b (C.jG l) * C.κ0

/-- `(X⁻)ᵀ Y = g H⁻` restricted to the `G` columns at both ends and split into the three blocks
  of rows: the two `A` rows give the direction `h⁻hᵀ` (the `A` rows of the two tables are aligned),
  and the two `D` rows give the direction `J` (§4 of `notes/ppd-leading-terms.md`: the matrices
  given by the other two pairs lie in the span of `h⁻(hᵀ)` and `J` over the original field). -/
theorem split2 (hG : ∀ f, C.P.σ f ∈ petG ↔ C.Q.σ f ∈ petG)
    (hA : ∀ f, C.P.σ f ∈ petA ↔ C.Q.σ f ∈ petA) (k l : Fin 3) :
    ∑ m, C.term m k l + (C.P.b (C.iG k))⁻¹ * C.Q.b (C.jG l) *
      (C.αA * ((ι (hvec C.P.r (g3 k)))⁻¹ * ι (hvec C.Q.r (g3 l))) + C.αD) =
        ι gC * (C.H (C.iG k) (C.jG l))⁻¹ := by
  have hτ : C.P.τ (C.iG k) = g3 k := by simp [iG]
  have hτ' : C.Q.τ (C.jG l) = g3 l := by simp [jG]
  have hk : ∀ r : ℂ, hvec r (g3 k) = ![r, r ^ 2, 1] k := fun r =>
    s5b_pet_A_G (u := 1) (g := 3) (by decide) k
  have hl : ∀ r : ℂ, hvec r (g3 l) = ![r, r ^ 2, 1] l := fun r =>
    s5b_pet_A_G (u := 1) (g := 3) (by decide) l
  rw [← C.prod (C.iG k) (C.jG l), sum_rows_G C.P, sum_rows_nG C.P, hk, hl]
  refine congrArg₂ (· + ·) rfl ?_
  rw [mul_add, αA, αD, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun f hf => ?_
    have hfA := mem_rows.1 hf
    rw [C.hxP, C.hyQ, PetData.row, PetData.row, hτ, hτ', s5b_pet_A_G hfA,
      s5b_pet_A_G ((hA f).1 hfA)]
    simp only [mul_inv]
    ring
  · refine Finset.sum_congr rfl fun f hf => ?_
    have hfD := mem_rows.1 hf
    have hQD : C.Q.σ f ∈ petD := by
      have h1 : C.Q.σ f ∉ petG := fun h => (pet_excl _).2.1 ⟨(hG f).2 h, hfD⟩
      have h2 : C.Q.σ f ∉ petA := fun h => (pet_excl _).2.2 ⟨(hA f).2 h, hfD⟩
      rcases pet_groups (C.Q.σ f) with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    rw [C.hxP, C.hyQ, PetData.row, PetData.row, hτ, hτ', s5b_pet_D_G hfD, s5b_pet_D_G hQD,
      map_one]
    simp only [mul_inv, mul_one, inv_one]
    ring

/-- The normalizing constant is nonzero of valuation zero (from the valuations of the products of
the three `G` rows). -/
theorem Nkl_val (hval : ∀ m k l, val (C.term m k l) = 0) (k l : Fin 3) :
    C.Nkl k l ≠ 0 ∧ val (C.Nkl k l) = 0 := by
  have hτ : C.P.τ (C.iG k) = g3 k := by simp [iG]
  have hτ' : C.Q.τ (C.jG l) = g3 l := by simp [jG]
  have hN : C.Nkl k l ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (C.P.hb _)) (C.Q.hb _))
    (mul_ne_zero (inv_ne_zero (C.hex _)) (C.hey _))
  obtain ⟨h1, -⟩ := s5b_coef_G C.P (C.P.σ (C.fG 0)) (g3_mem k)
  obtain ⟨h2, -⟩ := s5b_coef_G C.Q (C.Q.σ (C.fG 0)) (g3_mem l)
  set w := (ι (petrescuMat C.P.r C.P.u (C.P.σ (C.fG 0)) (g3 k)))⁻¹ *
    ι (petrescuMat C.Q.r C.Q.u (C.Q.σ (C.fG 0)) (g3 l)) with hw_def
  have hw : ‖w‖ = 1 := by rw [hw_def, norm_mul, norm_inv, h1, h2]; norm_num
  have e : C.term 0 k l = C.Nkl k l * w := by
    simp only [term, Nkl, κ0, hw_def, C.hxP, C.hyQ, PetData.row, hτ, hτ']
    simp only [mul_inv]
    have := C.P.hb (C.iG k)
    have := C.Q.hb (C.jG l)
    have := C.hex (C.fG 0)
    field_simp
  refine ⟨hN, ?_⟩
  have h := hval 0 k l
  rw [e, val_mul hN (s5b_ne_zero_of_norm hw), (val_eq_zero_iff (s5b_ne_zero_of_norm hw)).2 hw,
    add_zero] at h
  exact h

/-- Each term of the three `G` rows divided by `N_kl` is a unit with reduction
`λ_m (M_{m k})⁻¹ M_{π m, l}` (`λ_i` is the leading coefficient of the quotient of row factors of
the first three rows after removing the column factors). -/
theorem term_red2 (hP4 : C.P.ρ = 4) (hQ4 : C.Q.ρ = 4)
    (hG : ∀ f, C.P.σ f ∈ petG → C.Q.σ f ∈ petG) (hval : ∀ m k l, val (C.term m k l) = 0) :
    ∃ lam : Fin 3 → k7, (∀ m, lam m ≠ 0) ∧ ∀ m k l, ‖C.term m k l / C.Nkl k l‖ = 1 ∧
      red (C.term m k l / C.Nkl k l) =
        lam m * ((petCoef 4 (g3 m) (g3 k))⁻¹ * petCoef 4 (C.Q.σ (C.fG m)) (g3 l)) := by
  have hσ : ∀ m, C.P.σ (C.fG m) = g3 m := fun m => by simp [fG]
  obtain ⟨κ, hκ_def⟩ : ∃ κ : Fin 3 → ℂ_[7],
      κ = fun m => (C.ex (C.fG m))⁻¹ * C.ey (C.fG m) / C.κ0 := ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ W : Fin 3 → Fin 3 → Fin 3 → ℂ_[7], W = fun m k l =>
      (ι (petrescuMat C.P.r C.P.u (g3 m) (g3 k)))⁻¹ *
        ι (petrescuMat C.Q.r C.Q.u (C.Q.σ (C.fG m)) (g3 l)) := ⟨_, rfl⟩
  have hW : ∀ m k l, ‖W m k l‖ = 1 ∧ red (W m k l) =
      (petCoef 4 (g3 m) (g3 k))⁻¹ * petCoef 4 (C.Q.σ (C.fG m)) (g3 l) := by
    intro m k l
    obtain ⟨h1, h1'⟩ := s5b_coef_G C.P (g3 m) (g3_mem k)
    obtain ⟨h2, h2'⟩ := s5b_coef_G C.Q (C.Q.σ (C.fG m)) (g3_mem l)
    rw [hW_def]
    refine ⟨by rw [norm_mul, norm_inv, h1, h2]; norm_num, ?_⟩
    rw [red_mul (by rw [norm_inv, h1]; norm_num) h2.le, red_inv h1, h1', h2', hP4, hQ4]
  have e : ∀ m k l, C.term m k l / C.Nkl k l = κ m * W m k l := by
    intro m k l
    have hτ : C.P.τ (C.iG k) = g3 k := by simp [iG]
    have hτ' : C.Q.τ (C.jG l) = g3 l := by simp [jG]
    simp only [term, Nkl, κ0, hκ_def, hW_def, C.hxP, C.hyQ, PetData.row, hτ, hτ', hσ]
    have := C.P.hb (C.iG k)
    have := C.Q.hb (C.jG l)
    have := C.hex (C.fG 0)
    have := C.hey (C.fG 0)
    have := C.hex (C.fG m)
    have := s5b_ne_zero_of_norm (s5b_coef_G C.P (g3 m) (g3_mem k)).1
    field_simp
  have hκ : ∀ m, ‖κ m‖ = 1 := fun m => by
    have hN := C.Nkl_val hval 0 0
    have ht : C.term m 0 0 ≠ 0 := mul_ne_zero (inv_ne_zero (C.hx _ _)) (C.hy _ _)
    have h1 : val (C.term m 0 0 / C.Nkl 0 0) = 0 := by
      rw [val_div ht hN.1, hval, hN.2, sub_zero]
    have h2 := (val_eq_zero_iff (div_ne_zero ht hN.1)).1 h1
    rw [e, norm_mul, (hW m 0 0).1, mul_one] at h2
    exact h2
  refine ⟨fun m => red (κ m), fun m => red_ne_zero_of_norm_eq_one (hκ m), fun m k l => ⟨?_, ?_⟩⟩
  · rw [e, norm_mul, hκ, (hW m k l).1, one_mul]
  · rw [e, red_mul (hκ m).le (hW m k l).1.le, (hW m k l).2]

/-- Assemble the residual equation from `split2`, `term_red2` and `two_gen_integral`. -/
theorem res_eq (hP4 : C.P.ρ = 4) (hQ4 : C.Q.ρ = 4) (hG : ∀ f, C.P.σ f ∈ petG ↔ C.Q.σ f ∈ petG)
    (hA : ∀ f, C.P.σ f ∈ petA ↔ C.Q.σ f ∈ petA) (hval : ∀ m k l, val (C.term m k l) = 0) :
    ∃ lam : Fin 3 → k7, (∀ m, lam m ≠ 0) ∧ ∃ α δ : k7, ∀ k l,
      ∑ m, lam m * ((petCoef 4 (g3 m) (g3 k))⁻¹ * petCoef 4 (C.Q.σ (C.fG m)) (g3 l)) +
        (α * ((petCoef 4 3 (g3 k))⁻¹ * petCoef 4 3 (g3 l)) + δ) = 0 := by
  obtain ⟨lam, hlam, ht⟩ := C.term_red2 hP4 hQ4 (fun f h => (hG f).1 h) hval
  have hκ : C.κ0 ≠ 0 := mul_ne_zero (inv_ne_zero (C.hex _)) (C.hey _)
  set U : Fin 3 → Fin 3 → ℂ_[7] := fun k l => (ι (hvec C.P.r (g3 k)))⁻¹ * ι (hvec C.Q.r (g3 l))
    with hUdef
  have hU := hvec_red C.P C.Q hP4 hQ4
  have key : ∀ k l, ∑ m, C.term m k l / C.Nkl k l + (C.αA / C.κ0 * U k l + C.αD / C.κ0) =
      ι gC * (C.H (C.iG k) (C.jG l))⁻¹ / C.Nkl k l := by
    intro k l
    have hb : C.P.b (C.iG k) ≠ 0 := C.P.hb _
    have hb' : C.Q.b (C.jG l) ≠ 0 := C.Q.hb _
    rw [← C.split2 hG hA k l, add_div, Finset.sum_div]
    congr 1
    simp only [Nkl, hUdef]
    field_simp
  have hV : ∀ k l, ‖ι gC * (C.H (C.iG k) (C.jG l))⁻¹ / C.Nkl k l‖ < 1 := fun k l =>
    C.norm_gHinv_div (C.Nkl_val hval k l).1 (C.Nkl_val hval k l).2 _ _
  have hS : ∀ k l, ‖∑ m, C.term m k l / C.Nkl k l‖ ≤ 1 := fun k l =>
    norm_sum_le_of_forall_le _ _ 1 zero_le_one fun m _ => (ht m k l).1.le
  have hint : ∀ k l, ‖C.αA / C.κ0 * U k l + C.αD / C.κ0‖ ≤ 1 := fun k l => by
    have e : C.αA / C.κ0 * U k l + C.αD / C.κ0 =
        ι gC * (C.H (C.iG k) (C.jG l))⁻¹ / C.Nkl k l - ∑ m, C.term m k l / C.Nkl k l := by
      rw [← key k l]; ring
    rw [e]
    exact norm_sub_le_one (hV k l).le (hS k l)
  obtain ⟨hp, hq⟩ := two_gen_integral (fun k l => (hU k l).1.le)
    (fun a b h => hvec_indep a b fun k l => by rw [← (hU k l).2]; exact h k l) hint
  refine ⟨lam, hlam, red (C.αA / C.κ0), red (C.αD / C.κ0), fun k l => ?_⟩
  have h1 := congrArg red (key k l)
  have hpu : ‖C.αA / C.κ0 * U k l‖ ≤ 1 := by rw [norm_mul, (hU k l).1, mul_one]; exact hp
  rw [(red_eq_zero_iff (hV k l).le).2 (hV k l), red_add (hS k l) (hint k l),
    red_sum _ _ (fun m _ => (ht m k l).1.le), red_add hpu hq, red_mul hp (hU k l).1.le,
    (hU k l).2, Finset.sum_congr rfl (fun m _ => (ht m k l).2)] at h1
  exact h1

/-- **The second case** (second paragraph of §4 of `notes/ppd-leading-terms.md`): in the same
orientation the two tables have the same cube root, their blocks are aligned at the common
endpoint, and the relative permutation on `G` is a 3-cycle or the identity. -/
theorem case2 (hP4 : C.P.ρ = 4) (hQ4 : C.Q.ρ = 4) : C.P.r = C.Q.r ∧ Aligned C.P.σ C.Q.σ := by
  obtain ⟨hG, hA, hs⟩ := Direct.align C.zsP C.zsQ hP4 hQ4 C.direct
  have hval : ∀ m k l, val (C.term m k l) = 0 := fun m k l =>
    C.val_term hP4 hQ4 (fun f h => (hG f).1 h) hs
      (by rw [fG, Equiv.apply_symm_apply]; exact g3_mem m)
      (by rw [iG, Equiv.apply_symm_apply]; exact g3_mem k)
      (by rw [jG, Equiv.apply_symm_apply]; exact g3_mem l)
  obtain ⟨lam, hlam, α, δ, heq⟩ := C.res_eq hP4 hQ4 hG hA hval
  obtain ⟨n, hn, hπ⟩ := res_perm_cyclic (π := fun m => C.Q.σ (C.fG m))
    (fun m => (hG _).1 (by rw [fG, Equiv.apply_symm_apply]; exact g3_mem m))
    (C.Q.σ.injective.comp (C.P.σ.symm.injective.comp g3_injective)) hlam heq
  refine ⟨cube_root_eq_of_red_eq C.P.hr C.Q.hr (hP4.trans hQ4.symm), fun f hf => (hA f).1 hf,
    fun f hf => ?_, n, hn, fun f hf => ?_⟩
  · have h1 : C.Q.σ f ∉ petG := fun h => (pet_excl _).2.1 ⟨(hG f).2 h, hf⟩
    have h2 : C.Q.σ f ∉ petA := fun h => (pet_excl _).2.2 ⟨(hA f).2 h, hf⟩
    rcases pet_groups (C.Q.σ f) with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  · obtain ⟨m, hm⟩ := exists_g3 hf
    have hfm : f = C.fG m := by rw [fG, hm, Equiv.symm_apply_apply]
    subst hfm
    have h1 := hπ m
    rw [h1, fG, Equiv.apply_symm_apply]

end PPDConfig

/-! ## 8. Global inversion and the four orientations -/

/-- The root-of-unity factors on the triple under entrywise inversion,
`s = (r², r, 1, 1, 1, 1, 1)`. -/
private noncomputable def s5bS (r : ℂ) (i : ZMod 7) : ℂ :=
  if i = 0 then r ^ 2 else if i = 1 then r else 1

private theorem s5bS_ne {r : ℂ} (hr : r ^ 2 + r + 1 = 0) (i : ZMod 7) : s5bS r i ≠ 0 := by
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  unfold s5bS
  split_ifs
  · exact pow_ne_zero 2 hr0
  · exact hr0
  · exact one_ne_zero

/-- The entrywise inversion formula: `(H_r(u)_ij)⁻¹ = s_i s_j H_{r²}(u)_{π i, π j}` with
`π = petInvPerm`. -/
private theorem s5b_inv_entry {r u : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : u ≠ 0) (i j : ZMod 7) :
    (petrescuMat r u i j)⁻¹ =
      s5bS r i * s5bS r j * petrescuMat (r ^ 2) u (petInvPerm i) (petInvPerm j) := by
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  have hr3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have hr6 : r ^ 6 = 1 := by rw [show r ^ 6 = (r ^ 3) ^ 2 by ring, hr3, one_pow]
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5b_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5b_pm (r ^ 2) u
  have t0 : petInvPerm 0 = 1 := by decide
  have t1 : petInvPerm 1 = 0 := by decide
  have t2 : petInvPerm 2 = 2 := by decide
  have t3 : petInvPerm 3 = 5 := by decide
  have t4 : petInvPerm 4 = 6 := by decide
  have t5 : petInvPerm 5 = 3 := by decide
  have t6 : petInvPerm 6 = 4 := by decide
  have s0 : s5bS r 0 = r ^ 2 := rfl
  have s1 : s5bS r 1 = r := rfl
  have s2 : s5bS r 2 = 1 := rfl
  have s3 : s5bS r 3 = 1 := rfl
  have s4 : s5bS r 4 = 1 := rfl
  have s5 : s5bS r 5 = 1 := rfl
  have s6 : s5bS r 6 = 1 := rfl
  have hall : ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  rcases hall i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hall j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [t0, t1, t2, t3, t4, t5, t6, s0, s1, s2, s3, s4, s5, s6,
      p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66,
      q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66] <;>
    field_simp <;> ring_nf <;> simp only [hr3, hr6]

/-- Beginning of §2 of `notes/petrescu-deep-alignment.md`, §2 of `notes/ppd-leading-terms.md`:
  entrywise inversion gives a Petrescu row family with `ρ' = ρ²` (`H_r(u)⁻ = H_{r²}(u⁻¹)`); the
  relabelling `petInvPerm` restores the parameter to `u` (keeping the parameter depth positive),
  and the blocks become `σ.trans petInvPerm`. This is an explicit version of
  `Sec5A.PetData.exists_inv`. -/
theorem exists_invPerm (P : PetData) : ∃ P' : PetData, P'.r = P.r ^ 2 ∧
    P'.σ = P.σ.trans petInvPerm ∧ ∃ e : ZMod 7 → ℂ_[7], (∀ f, e f ≠ 0) ∧
      ∀ f k, (P.row f k)⁻¹ = e f * P'.row f k := by
  have hr := P.hr
  have hu0 : P.u ≠ 0 := fun h => by
    have := P.hu
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hr' : (P.r ^ 2) ^ 2 + P.r ^ 2 + 1 = 0 := by linear_combination (P.r ^ 2 - P.r + 1) * hr
  refine ⟨⟨P.r ^ 2, P.u, P.σ.trans petInvPerm, P.τ.trans petInvPerm,
    fun k => (P.b k)⁻¹ * ι (s5bS P.r (P.τ k)), hr', P.hu, P.hval,
    fun k => mul_ne_zero (inv_ne_zero (P.hb k)) ((map_ne_zero ι).2 (s5bS_ne hr _))⟩, rfl, rfl,
    fun f => ι (s5bS P.r (P.σ f)), fun f => (map_ne_zero ι).2 (s5bS_ne hr _), fun f k => ?_⟩
  simp only [PetData.row, Equiv.trans_apply]
  rw [mul_inv, ← map_inv₀, s5b_inv_entry hr hu0, map_mul, map_mul]
  ring

/-- Squaring the cube root also squares its reduction. -/
theorem ρ_sq {P P' : PetData} (h : P'.r = P.r ^ 2) : P'.ρ = P.ρ ^ 2 := by
  unfold PetData.ρ
  rw [h, map_pow, red_pow (s5b_norm_ι_cube P.hr).le]

/-- Relabelling both tables by `petInvPerm` preserves alignment: `A, D` are swapped
simultaneously, and the 3-cycle on `G` is conjugated by the transposition `(0 1)` to its
inverse. -/
theorem aligned_of_inv {σ σ' : Equiv.Perm (ZMod 7)}
    (h : Aligned (σ.trans petInvPerm) (σ'.trans petInvPerm)) : Aligned σ σ' := by
  obtain ⟨hA, hD, n, hn, hG⟩ := h
  have pA : ∀ g, petInvPerm g ∈ petA ↔ g ∈ petD := by decide
  have pD : ∀ g, petInvPerm g ∈ petD ↔ g ∈ petA := by decide
  have pG : ∀ g, petInvPerm g ∈ petG ↔ g ∈ petG := by decide
  have key : ∀ n < 3, ∀ g ∈ petG, ∀ g', petInvPerm g' = cyc3^[n] (petInvPerm g) →
      g' = cyc3^[(3 - n) % 3] g := by decide
  refine ⟨fun f hf => ?_, fun f hf => ?_, (3 - n) % 3, Nat.mod_lt _ (by norm_num), fun f hf => ?_⟩
  · exact (pD _).1 (hD f ((pD _).2 hf))
  · exact (pA _).1 (hA f ((pA _).2 hf))
  · exact key n hn _ hf _ (hG f ((pG _).2 hf))

namespace PPDConfig

variable (C : PPDConfig)

/-- The globally inverted `PPDConfig` (§4 of `notes/ppd-leading-terms.md`: a global inversion
normalizes the orientation). -/
theorem exists_inv : ∃ C' : PPDConfig, C'.P.r = C.P.r ^ 2 ∧ C'.Q.r = C.Q.r ^ 2 ∧
    C'.P.σ = C.P.σ.trans petInvPerm ∧ C'.Q.σ = C.Q.σ.trans petInvPerm := by
  obtain ⟨P', hr1, hs1, e, he, hP'⟩ := exists_invPerm C.P
  obtain ⟨Q', hr2, hs2, e', he', hQ'⟩ := exists_invPerm C.Q
  refine ⟨
    { toDeepRays := C.toDeepRays.inv, P := P', Q := Q',
      ex := fun f => (C.ex f)⁻¹ * e f, ey := fun f => -((C.ey f)⁻¹ * e' f),
      hex := fun f => mul_ne_zero (inv_ne_zero (C.hex f)) (he f),
      hey := fun f => neg_ne_zero.2 (mul_ne_zero (inv_ne_zero (C.hey f)) (he' f)),
      hxP := fun f i => ?_, hyQ := fun f j => ?_ }, hr1, hr2, hs1, hs2⟩
  · show (C.x f i)⁻¹ = (C.ex f)⁻¹ * e f * P'.row f i
    rw [C.hxP f i, mul_inv, hP' f i, mul_assoc]
  · show -(C.y f j)⁻¹ = -((C.ey f)⁻¹ * e' f) * Q'.row f j
    rw [C.hyQ f j, mul_inv, hQ' f j, neg_mul, mul_assoc]

/-- Orientation `(ρ_P, ρ_Q) = (2, 4)`: inverting `P` gives the first case. -/
theorem false_24 (hP2 : C.P.ρ = 2) (hQ4 : C.Q.ρ = 4) : False := by
  obtain ⟨P', hr1, -, e, he, hP'⟩ := exists_invPerm C.P
  have h4 : P'.ρ = 4 := by rw [ρ_sq hr1, hP2]; norm_num
  exact Case1Data.false
    { toDeepRays := C.toDeepRays, P := P', Q := C.Q, ex := fun f => (C.ex f)⁻¹ * e f, ey := C.ey,
      hex := fun f => mul_ne_zero (inv_ne_zero (C.hex f)) (he f), hey := C.hey,
      hxP := fun f i => by rw [C.hxP f i, mul_inv, hP' f i, mul_assoc],
      hyQ := C.hyQ, hP := h4, hQ := hQ4 }

/-- Orientation `(4, 2)`: after global inversion the table of `x⁻` is `P`; inverting `Q` then
gives the first case. -/
theorem false_42 (hP4 : C.P.ρ = 4) (hQ2 : C.Q.ρ = 2) : False := by
  obtain ⟨Q', hr2, -, e', he', hQ'⟩ := exists_invPerm C.Q
  have h4 : Q'.ρ = 4 := by rw [ρ_sq hr2, hQ2]; norm_num
  exact Case1Data.false
    { toDeepRays := C.toDeepRays.inv, P := C.P, Q := Q', ex := C.ex,
      ey := fun f => -((C.ey f)⁻¹ * e' f), hex := C.hex,
      hey := fun f => neg_ne_zero.2 (mul_ne_zero (inv_ne_zero (C.hey f)) (he' f)),
      hxP := fun f i => by
        show ((C.x f i)⁻¹)⁻¹ = C.ex f * C.P.row f i
        rw [inv_inv, C.hxP f i],
      hyQ := fun f j => by
        show -(C.y f j)⁻¹ = -((C.ey f)⁻¹ * e' f) * Q'.row f j
        rw [C.hyQ f j, mul_inv, hQ' f j, neg_mul, mul_assoc],
      hP := hP4, hQ := h4 }

/-- **Abstract main theorem**: the two tables of any `P,P,D` configuration have the same cube root
  and their blocks are aligned at the common endpoint. Of the four orientations, `(2,4)` and `(4,2)`
  reduce to the contradiction of the first case, `(4,4)` is the second case, and `(2,2)` reduces to
  `(4,4)` by global inversion (the treatment of the normalization `r ≡ 4`). -/
theorem main (C : PPDConfig) : C.P.r = C.Q.r ∧ Aligned C.P.σ C.Q.σ := by
  rcases cube_root_red C.P.hr with hP | hP <;> rcases cube_root_red C.Q.hr with hQ | hQ
  · obtain ⟨C', hr1, hr2, hs1, hs2⟩ := C.exists_inv
    have h1 : C'.P.ρ = 4 := by
      rw [ρ_sq hr1]
      change red (ι C.P.r) ^ 2 = 4
      rw [hP]; norm_num
    have h2 : C'.Q.ρ = 4 := by
      rw [ρ_sq hr2]
      change red (ι C.Q.r) ^ 2 = 4
      rw [hQ]; norm_num
    obtain ⟨hr, hal⟩ := C'.case2 h1 h2
    rw [hr1, hr2] at hr
    rw [hs1, hs2] at hal
    exact ⟨cube_root_eq_of_sq_eq C.P.hr C.Q.hr hr, aligned_of_inv hal⟩
  · exact (C.false_24 hP hQ).elim
  · exact (C.false_42 hP hQ).elim
  · exact C.case2 hP hQ

end PPDConfig

/-! ## 9. Extracting a `P,P,D` configuration from a complete set -/

/-- §1 of `notes/petrescu-deep-alignment.md`: for positive width the minimal valuations at the two
ends are equal. -/
theorem deepPair_vmin_eq {x y : ZMod 7 → ℂ_[7]} (h : DeepPair x y) (hw : 0 < width x) :
    vmin x = vmin y := by
  rcases lt_trichotomy (vmin x) (vmin y) with hlt | heq | hgt
  · exfalso
    have h1 := vmax_eq_vmin_of_lowVec_eq_one h.1 (h.low_x hlt)
    unfold width at hw
    linarith
  · exact heq
  · exfalso
    have h1 := vmax_eq_vmin_of_lowVec_eq_one h.2.1 (h.low_y hgt)
    have h2 := h.width_eq
    unfold width at hw h2
    linarith

/-- `‖7‖ < ‖ι g‖` (`v(7) = 6 > 3`). -/
private theorem s5b_norm_seven_lt : ‖(7 : ℂ_[7])‖ < ‖ι gC‖ := by
  have h7 : (7 : ℂ_[7]) ≠ 0 := by norm_num
  have hg : ι gC ≠ 0 := (map_ne_zero ι).2 gC_ne_zero
  refine lt_of_not_ge fun h => ?_
  have := (val_le_val_iff h7 hg).2 h
  rw [val_seven, val_ι_gC] at this
  norm_num at this

/-- The first row of the dephased matrix is all ones, and row orthogonality gives
`Σ_j H_ij = 7 δ_{i0}`, so `Σ_j (H_ij - 1) ∈ {0, -7}` has valuation greater than that of `g`. -/
theorem cross_rowsum (S : CompleteMUB) {a c : Fin 8} (hac : a ≠ c) (i : ZMod 7) :
    ‖∑ j, (ι (cross S a c i j) - 1)‖ < ‖ι gC‖ := by
  have hs : ∑ j, cross S a c i j = if i = 0 then 7 else 0 := by
    have := sum_cross_div_row S hac i 0
    simpa [cross_zero_left S hac] using this
  have e : ∑ j, (ι (cross S a c i j) - 1) = ι (∑ j, cross S a c i j) - 7 := by
    rw [Finset.sum_sub_distrib, map_sum]
    simp
  rw [e, hs]
  split_ifs
  · rw [show ι (7 : ℂ) = 7 from ι_seven, sub_self, norm_zero]
    exact s5b_gC_norm_pos
  · rw [map_zero, zero_sub, norm_neg]
    exact s5b_norm_seven_lt

/-- The column version (`Σ_i H_ij = 7 δ_{j0}`). -/
theorem cross_colsum (S : CompleteMUB) {a c : Fin 8} (hac : a ≠ c) (j : ZMod 7) :
    ‖∑ i, (ι (cross S a c i j) - 1)‖ < ‖ι gC‖ := by
  have hs : ∑ i, cross S a c i j = if j = 0 then 7 else 0 := by
    have := sum_cross_div_col S hac j 0
    simpa [cross_zero_right S hac] using this
  have e : ∑ i, (ι (cross S a c i j) - 1) = ι (∑ i, cross S a c i j) - 7 := by
    rw [Finset.sum_sub_distrib, map_sum]
    simp
  rw [e, hs]
  split_ifs
  · rw [show ι (7 : ℂ) = 7 from ι_seven, sub_self, norm_zero]
    exact s5b_gC_norm_pos
  · rw [map_zero, zero_sub, norm_neg]
    exact s5b_norm_seven_lt

/-- **The product identity** (`(X⁻)ᵀ Y = √7 H⁻`; in the form of §4 of
  `notes/ppd-leading-terms.md`, `7 Bᵀ F̄ Fᵀ C̄ = √7 H⁻`). In the normalization of `Sec5A.xa/yb` it
  reads `Σ_f x_f(i)⁻¹ y_f(j) = g (H_ij)⁻¹` (from `uu_swap`, `sum_uu_mul`, `uu_cross_factor`). -/
theorem ppd_prod (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (i j : ZMod 7) :
    ∑ f, (xa S a c b f i)⁻¹ * yb S a c b f j = ι gC * (ι (cross S a c i j))⁻¹ := by
  have hα := tri_alphaf_ne_zero S hac i
  have hβ := tri_betaf_ne_zero S hac j
  have hcr : ι (cross S a c i j) ≠ 0 := (map_ne_zero ι).2 (cross_ne_zero S hac i j)
  calc ∑ f, (xa S a c b f i)⁻¹ * yb S a c b f j
      = ∑ f, -(αf S a c i * βf S a c j) * (uu S c b j f * uu S b a f i) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [xa, yb]
        rw [uu_swap S hab.symm f i]
        simp only [div_eq_mul_inv, mul_inv, inv_neg, inv_inv, neg_mul, mul_neg]
        ring
    _ = -(αf S a c i * βf S a c j) * (ι gC * uu S c a j i) := by
        rw [← Finset.mul_sum, sum_uu_mul]
    _ = ι gC * (ι (cross S a c i j))⁻¹ := by
        rw [uu_swap S hac i j, uu_cross_factor S hac i j]
        field_simp

/-- The identity after global inversion: `Σ_f x_f(i) y_f(j)⁻¹ = -g H_ij`. -/
theorem ppd_prod' (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (i j : ZMod 7) :
    ∑ f, xa S a c b f i * (yb S a c b f j)⁻¹ = -(ι gC * ι (cross S a c i j)) := by
  have hα := tri_alphaf_ne_zero S hac i
  have hβ := tri_betaf_ne_zero S hac j
  calc ∑ f, xa S a c b f i * (yb S a c b f j)⁻¹
      = ∑ f, -(αf S a c i * βf S a c j)⁻¹ * (uu S a b i f * uu S b c f j) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [xa, yb]
        rw [uu_swap S hbc f j]
        simp only [mul_inv, inv_neg, inv_inv, mul_neg, neg_mul]
        ring
    _ = -(αf S a c i * βf S a c j)⁻¹ * (ι gC * uu S a c i j) := by
        rw [← Finset.mul_sum, sum_uu_mul]
    _ = -(ι gC * ι (cross S a c i j)) := by
        rw [uu_cross_factor S hac i j]
        field_simp

/-! ### 9.0 Private tools for balance in the case of width zero (last section of
`notes/depth-unit-anchor.md`; nondegeneracy of the column-difference Gram matrix of a deep
edge) -/

private theorem s5b_mul_le_one {a b : ℂ_[7]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- `(ι g)² = -7`. -/
private theorem s5b_gC_sq : ι gC ^ 2 = -7 := by
  rw [← map_pow, gC_sq, map_neg, ι_seven]

/-- The Gram relation for column differences (from the second-order expansion of the column
  orthogonality of `H` and its entrywise inverse): for distinct nonzero columns `j, j'`,
  `Σ_i z_{ij'} (z_{ij} - z_{ij'}) = -1`, where `z = red((H - 1)/g)`. -/
private theorem s5b_gram {H : Matrix (ZMod 7) (ZMod 7) ℂ_[7]} (hH : ∀ i j, ‖H i j - 1‖ ≤ ‖ι gC‖)
    (hi0 : ∀ i, H i 0 = 1)
    (hcol : ∀ j j', ∑ i, H i j / H i j' = if j = j' then 7 else 0)
    {j j' : ZMod 7} (hj : j ≠ 0) (hj' : j' ≠ 0) (hjj : j ≠ j') :
    ∑ i, red ((H i j' - 1) / ι gC) * (red ((H i j - 1) / ι gC) - red ((H i j' - 1) / ι gC)) =
      -1 := by
  have hg0 : ι gC ≠ 0 := (map_ne_zero ι).2 gC_ne_zero
  have hgn := s5b_gC_norm_pos
  have hcs : ∀ k, k ≠ 0 → ∑ i, H i k = 0 := fun k hk => by
    have := hcol k 0
    simp only [hi0, div_one, if_neg hk] at this
    exact this
  have hZ : ∀ i k, ‖(H i k - 1) / ι gC‖ ≤ 1 := fun i k => by
    rw [norm_div]; exact div_le_one_of_le₀ (hH i k) (norm_nonneg _)
  have hHn : ∀ i k, ‖H i k‖ = 1 := fun i k => s5b_norm_near (hH i k)
  have hHne : ∀ i k, H i k ≠ 0 := fun i k => s5b_ne_zero_near (hH i k)
  have hredH : ∀ i k, red (H i k) = 1 := fun i k => by
    rw [← red_one, red_eq_red_iff (hHn i k).le (by rw [norm_one])]
    exact (hH i k).trans_lt norm_ι_gC_lt_one
  set E : ZMod 7 → ℂ_[7] := fun i =>
    (H i j' - 1) / ι gC * ((H i j - 1) / ι gC - (H i j' - 1) / ι gC) * (H i j')⁻¹ with hE
  have hEi : ∀ i, ι gC ^ 2 * E i = (H i j - 1) - (H i j' - 1) - (H i j / H i j' - 1) := by
    intro i
    have := hHne i j'
    simp only [hE]
    field_simp
    ring
  have hsum : ι gC ^ 2 * ∑ i, E i = 7 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hEi i, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hcs j hj, hcs j' hj', hcol j j', if_neg hjj]
    simp
  rw [s5b_gC_sq] at hsum
  have hsum' : ∑ i, E i = -1 := by linear_combination -hsum / 7
  have hP : ∀ i, ‖(H i j' - 1) / ι gC * ((H i j - 1) / ι gC - (H i j' - 1) / ι gC)‖ ≤ 1 :=
    fun i => s5b_mul_le_one (hZ i j') (s5b_norm_sub_le_one (hZ i j) (hZ i j'))
  have hHi : ∀ i, ‖(H i j')⁻¹‖ ≤ 1 := fun i => by rw [norm_inv, hHn]; norm_num
  have hEn : ∀ i ∈ Finset.univ, ‖E i‖ ≤ 1 := fun i _ => s5b_mul_le_one (hP i) (hHi i)
  have h1 := congrArg red hsum'
  rw [red_sum _ _ hEn, red_neg (by rw [norm_one]), red_one] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hE]
  rw [red_mul (hP i) (hHi i), red_inv (hHn i j'), hredH, inv_one, mul_one,
    red_mul (hZ i j') (s5b_norm_sub_le_one (hZ i j) (hZ i j')), red_sub (hZ i j) (hZ i j')]

/-- Consequence of the nondegeneracy of the Gram matrix: if `Σ_j z_{ij} w_j = 0` for all `i`, then
`w` is constant on the nonzero column indices. -/
private theorem s5b_ker {H : Matrix (ZMod 7) (ZMod 7) ℂ_[7]} (hH : ∀ i j, ‖H i j - 1‖ ≤ ‖ι gC‖)
    (hi0 : ∀ i, H i 0 = 1)
    (hcol : ∀ j j', ∑ i, H i j / H i j' = if j = j' then 7 else 0) {w : ZMod 7 → k7}
    (hw : ∀ i, ∑ j, red ((H i j - 1) / ι gC) * w j = 0) {j j' : ZMod 7} (hj : j ≠ 0)
    (hj' : j' ≠ 0) : w j = w j' := by
  set z : ZMod 7 → ZMod 7 → k7 := fun i k => red ((H i k - 1) / ι gC) with hz
  set G : ZMod 7 → ZMod 7 → k7 := fun k k' => ∑ i, z i k * z i k' with hGdef
  have hz0 : ∀ i, z i 0 = 0 := fun i => by simp [hz, hi0, red_zero]
  have hG0 : ∀ k, G k 0 = 0 := fun k => by simp [hGdef, hz0]
  have hGd : ∀ k k', k ≠ 0 → k' ≠ 0 → k ≠ k' → G k k' = G k k - 1 := fun k k' hk hk' hkk => by
    have h := s5b_gram hH hi0 hcol hk' hk (Ne.symm hkk)
    simp only [mul_sub, Finset.sum_sub_distrib] at h
    simp only [hGdef, hz]
    linear_combination h
  have hGc : ∀ k k', k ≠ 0 → k' ≠ 0 → G k k = G k' k' := fun k k' hk hk' => by
    by_cases hkk : k = k'
    · rw [hkk]
    · have h1 := hGd k k' hk hk' hkk
      have h2 := hGd k' k hk' hk (Ne.symm hkk)
      have hs : G k k' = G k' k := by
        simp only [hGdef]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      linear_combination h2 - h1 + hs
  have key : ∀ k, k ≠ 0 → w k + (G k k - 1) * ∑ l, (if l = 0 then 0 else w l) = 0 := by
    intro k hk
    have h1 : ∑ l, G k l * w l = 0 := by
      have e : ∑ l, G k l * w l = ∑ i, z i k * ∑ l, z i l * w l := by
        simp only [hGdef, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [e]
      simp only [hz, hw, mul_zero, Finset.sum_const_zero]
    have h2 : ∀ l, G k l * w l =
        (if l = k then w l else 0) + (G k k - 1) * (if l = 0 then 0 else w l) := by
      intro l
      by_cases hl0 : l = 0
      · subst hl0
        simp [hG0, Ne.symm hk]
      · by_cases hlk : l = k
        · subst hlk
          simp only [if_true, if_neg hl0]
          ring
        · rw [hGd k l hk hl0 (Ne.symm hlk), if_neg hlk, if_neg hl0]
          ring
    rw [Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.mul_sum] at h1
    simpa using h1
  have e1 := key j hj
  have e2 := key j' hj'
  rw [hGc j j' hj hj'] at e1
  linear_combination e1 - e2

/-- Ultrametric: a smaller term does not change the norm. -/
private theorem s5b_norm_add_of_lt {a b : ℂ_[7]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

private theorem s5b_norm_two_le : ‖(2 : ℂ_[7])‖ ≤ 1 := by
  rw [show (2 : ℂ_[7]) = 1 + 1 by norm_num]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp)

/-- **Abstract balance for width zero (one direction)** (last section of
  `notes/depth-unit-anchor.md`): if both ends have width zero, then `min v(y) ≤ min v(x)`.
  Suppose `M = 3 + v(x) - v(y) < 3`. Put `Y = y / y₀`, `S_i = Σ_j H_ij Y_j`,
  `T_i = Σ_j H⁻_ij Y_j⁻¹`, so that `S_i T_i = 7`. Since `T_i - T_0` has valuation greater than
  three, the nondegeneracy of the Gram matrix gives `Y ≡ 1`. Then, from
  `S_0 + T_0 - 14 = Σ (Y_j - 1)²/Y_j` with `d = min v(Y_j - 1)`, the differences `S_i - S_0` and
  `T_i - T_0` in both directions have depth exactly `3 + d`, contradicting
  `T_i - T_0 = 7(S_0 - S_i)/(S_i S_0)`. -/
private theorem s5b_bal_aux {x y : ZMod 7 → ℂ_[7]} {H : Matrix (ZMod 7) (ZMod 7) ℂ_[7]}
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (hH : ∀ i j, ‖H i j - 1‖ ≤ ‖ι gC‖)
    (h0j : ∀ j, H 0 j = 1) (hi0 : ∀ i, H i 0 = 1)
    (hrow : ∀ i i', ∑ j, H i j / H i' j = if i = i' then 7 else 0)
    (hcol : ∀ j j', ∑ i, H i j / H i j' = if j = j' then 7 else 0)
    (rel1 : ∀ i, ι gC * x i = ∑ j, H i j * y j)
    (rel3 : ∀ i, ι gC * (x i)⁻¹ = -∑ j, (H i j)⁻¹ * (y j)⁻¹)
    (hwx : width x = 0) (hwy : width y = 0) : vmin y ≤ vmin x := by
  have hvx : ∀ i, val (x i) = vmin x := fun i => le_antisymm
    (by have := val_le_vmax x i; unfold width at hwx; linarith) (vmin_le_val x i)
  have hvy : ∀ j, val (y j) = vmin y := fun j => le_antisymm
    (by have := val_le_vmax y j; unfold width at hwy; linarith) (vmin_le_val y j)
  have hnx : ∀ i, ‖x i‖ = ‖x 0‖ := fun i => le_antisymm
    ((val_le_val_iff (hx 0) (hx i)).1 (by rw [hvx, hvx]))
    ((val_le_val_iff (hx i) (hx 0)).1 (by rw [hvx, hvx]))
  have hny : ∀ j, ‖y j‖ = ‖y 0‖ := fun j => le_antisymm
    ((val_le_val_iff (hy 0) (hy j)).1 (by rw [hvy, hvy]))
    ((val_le_val_iff (hy j) (hy 0)).1 (by rw [hvy, hvy]))
  by_contra hlt
  rw [not_le] at hlt
  have hxy : ‖y 0‖ < ‖x 0‖ := by
    by_contra h
    rw [not_lt] at h
    have := (val_le_val_iff (hy 0) (hx 0)).2 h
    rw [hvx, hvy] at this
    linarith
  have hg0 : ι gC ≠ 0 := (map_ne_zero ι).2 gC_ne_zero
  have hgn : 0 < ‖ι gC‖ := s5b_gC_norm_pos
  have hg1 : ‖ι gC‖ < 1 := norm_ι_gC_lt_one
  have hg2 : ι gC ^ 2 = -7 := s5b_gC_sq
  have h7n : ‖(7 : ℂ_[7])‖ = ‖ι gC‖ ^ 2 := by rw [← norm_pow, hg2, norm_neg]
  have h7 : (7 : k7) = 0 := by exact_mod_cast CharP.cast_eq_zero k7 7
  have hy0 := hy 0
  have hy0n : 0 < ‖y 0‖ := norm_pos_iff.2 hy0
  have hHn : ∀ i k, ‖H i k‖ = 1 := fun i k => s5b_norm_near (hH i k)
  have hHne : ∀ i k, H i k ≠ 0 := fun i k => s5b_ne_zero_near (hH i k)
  have hredH : ∀ i k, red (H i k) = 1 := fun i k => by
    rw [← red_one, red_eq_red_iff (hHn i k).le (by rw [norm_one])]
    exact (hH i k).trans_lt hg1
  have hZ : ∀ i k, ‖(H i k - 1) / ι gC‖ ≤ 1 := fun i k => by
    rw [norm_div]; exact div_le_one_of_le₀ (hH i k) (norm_nonneg _)
  have hZH : ∀ i k, ‖(H i k - 1) / ι gC * (H i k)⁻¹‖ ≤ 1 := fun i k =>
    s5b_mul_le_one (hZ i k) (by rw [norm_inv, hHn]; norm_num)
  have hredZH : ∀ i k, red ((H i k - 1) / ι gC * (H i k)⁻¹) = red ((H i k - 1) / ι gC) :=
    fun i k => by
      rw [red_mul (hZ i k) (by rw [norm_inv, hHn]; norm_num), red_inv (hHn i k), hredH, inv_one,
        mul_one]
  -- row sums
  have hrs : ∀ i, i ≠ 0 → ∑ j, H i j = 0 := fun i hi => by
    have := hrow i 0
    simp only [h0j, div_one, if_neg hi] at this
    exact this
  have hrs' : ∀ i, i ≠ 0 → ∑ j, (H i j)⁻¹ = 0 := fun i hi => by
    have := hrow 0 i
    simp only [h0j, one_div, if_neg (Ne.symm hi)] at this
    exact this
  -- `Y`, `S`, `T`
  obtain ⟨Y, hYdef⟩ : ∃ Y : ZMod 7 → ℂ_[7], Y = fun j => y j / y 0 := ⟨_, rfl⟩
  have hYn : ∀ j, ‖Y j‖ = 1 := fun j => by
    rw [hYdef, norm_div, hny, div_self hy0n.ne']
  have hYne : ∀ j, Y j ≠ 0 := fun j => s5b_ne_zero_of_norm (hYn j)
  have hY0 : Y 0 = 1 := by rw [hYdef]; exact div_self hy0
  obtain ⟨S, hSdef⟩ : ∃ S : ZMod 7 → ℂ_[7], S = fun i => ∑ j, H i j * Y j := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ZMod 7 → ℂ_[7], T = fun i => ∑ j, (H i j)⁻¹ * (Y j)⁻¹ := ⟨_, rfl⟩
  have hS : ∀ i, S i = ι gC * x i / y 0 := fun i => by
    rw [hSdef, hYdef]
    simp only
    rw [rel1 i, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hT : ∀ i, T i = -(ι gC * y 0 / x i) := fun i => by
    have e : ∑ j, (H i j)⁻¹ * (y j / y 0)⁻¹ = y 0 * ∑ j, (H i j)⁻¹ * (y j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inv_div]
      ring
    rw [hTdef, hYdef]
    simp only
    have h3 : ∑ j, (H i j)⁻¹ * (y j)⁻¹ = -(ι gC * (x i)⁻¹) := by rw [rel3 i, neg_neg]
    rw [e, h3, div_eq_mul_inv]
    ring
  have hSne : ∀ i, S i ≠ 0 := fun i => by
    rw [hS]; exact div_ne_zero (mul_ne_zero hg0 (hx i)) hy0
  have hST : ∀ i, T i = 7 / S i := fun i => by
    rw [eq_div_iff (hSne i), hS, hT]
    have := hx i
    field_simp
    linear_combination -hg2
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = ‖ι gC‖ * ‖x 0‖ / ‖y 0‖ := ⟨_, rfl⟩
  have hSn : ∀ i, ‖S i‖ = ν := fun i => by rw [hS, norm_div, norm_mul, hnx, hνdef]
  have hν : ‖ι gC‖ < ν := by
    rw [hνdef, lt_div_iff₀ hy0n]
    exact mul_lt_mul_of_pos_left hxy hgn
  have hνpos : 0 < ν := hgn.trans hν
  have hTn : ∀ i, ‖T i‖ < ‖ι gC‖ := fun i => by
    rw [hST, norm_div, hSn, h7n, div_lt_iff₀ hνpos]
    nlinarith
  -- step 1: `Y ≡ 1`
  have hT0 : T 0 = ∑ j, (Y j)⁻¹ := by rw [hTdef]; simp [h0j]
  have hTd : ∀ i, T i - T 0 = -ι gC * ∑ j, (H i j - 1) / ι gC * (H i j)⁻¹ * (Y j)⁻¹ := by
    intro i
    rw [hT0, hTdef]
    simp only
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hHne i j
    field_simp
    ring
  have hYi : ∀ j, ‖(Y j)⁻¹‖ ≤ 1 := fun j => by rw [norm_inv, hYn]; norm_num
  have hQ : ∀ i, ∑ j, red ((H i j - 1) / ι gC) * red ((Y j)⁻¹) = 0 := by
    intro i
    have hle : ∀ j ∈ Finset.univ, ‖(H i j - 1) / ι gC * (H i j)⁻¹ * (Y j)⁻¹‖ ≤ 1 :=
      fun j _ => s5b_mul_le_one (hZH i j) (hYi j)
    have hlt : ‖∑ j, (H i j - 1) / ι gC * (H i j)⁻¹ * (Y j)⁻¹‖ < 1 := by
      have h1 : ‖T i - T 0‖ < ‖ι gC‖ := by
        rw [sub_eq_add_neg]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
          (max_lt (hTn i) (by rw [norm_neg]; exact hTn 0))
      rw [hTd, norm_mul, norm_neg] at h1
      exact (mul_lt_iff_lt_one_right hgn).1 h1
    have h2 := (red_eq_zero_iff (norm_sum_le_of_forall_le _ _ 1 zero_le_one hle)).2 hlt
    rw [red_sum _ _ hle] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [red_mul (hZH i j) (hYi j), hredZH]
  have hw0 : ∑ j, red ((Y j)⁻¹) = 0 := by
    have hle : ∀ j ∈ Finset.univ, ‖(Y j)⁻¹‖ ≤ 1 := fun j _ => hYi j
    have hlt : ‖T 0‖ < 1 := (hTn 0).trans hg1
    rw [hT0] at hlt
    rw [← red_sum _ _ hle]
    exact (red_eq_zero_iff hlt.le).2 hlt
  have hwc : ∀ j, j ≠ 0 → red ((Y j)⁻¹) = red ((Y 1)⁻¹) := fun j hj =>
    s5b_ker hH hi0 hcol hQ hj one_ne_zero
  have hw1 : red ((Y 1)⁻¹) = 1 := by
    rw [s5b_sum7, hY0, inv_one, red_one, hwc 2 (by decide), hwc 3 (by decide),
      hwc 4 (by decide), hwc 5 (by decide), hwc 6 (by decide)] at hw0
    linear_combination -hw0 + red ((Y 1)⁻¹) * h7
  have hYc : ∀ j, ‖Y j - 1‖ < 1 := fun j => by
    have hr : red ((Y j)⁻¹) = red 1 := by
      by_cases hj : j = 0
      · rw [hj, hY0, inv_one]
      · rw [hwc j hj, hw1, red_one]
    rw [red_eq_red_iff (hYi j) (by rw [norm_one])] at hr
    have e : Y j - 1 = -(Y j * ((Y j)⁻¹ - 1)) := by
      have := hYne j
      field_simp
      ring
    rw [e, norm_neg, norm_mul, hYn, one_mul]
    exact hr
  -- step 2
  by_cases hall1 : ∀ j, Y j = 1
  · have h1 : S 1 = 0 := by
      rw [hSdef]
      simp only [hall1, mul_one]
      exact hrs 1 one_ne_zero
    exact hSne 1 h1
  obtain ⟨j1, hj1⟩ : ∃ j, Y j ≠ 1 := by
    by_contra h
    exact hall1 fun j => by by_contra h'; exact h ⟨j, h'⟩
  obtain ⟨jm, hjm⟩ := Finite.exists_max fun j => ‖Y j - 1‖
  have hεpos : 0 < ‖Y jm - 1‖ :=
    lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hj1)) (hjm j1)
  have hε0 : Y jm - 1 ≠ 0 := norm_pos_iff.1 hεpos
  have hεn : ‖Y jm - 1‖ < 1 := hYc jm
  have hid : S 0 + (T 0 - 2 * 7) = ∑ j, (Y j - 1) ^ 2 / Y j := by
    have e14 : (2 * 7 : ℂ_[7]) = ∑ _j : ZMod 7, (2 : ℂ_[7]) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast
      ring
    rw [hT0, hSdef, e14]
    simp only [h0j, one_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hYne j
    field_simp
    ring
  have h14 : ‖(2 * 7 : ℂ_[7])‖ < ν := by
    rw [norm_mul, h7n]
    have := s5b_norm_two_le
    nlinarith
  have hνle : ν ≤ ‖Y jm - 1‖ ^ 2 := by
    have h1 : ‖S 0 + (T 0 - 2 * 7)‖ = ν := by
      rw [s5b_norm_add_of_lt, hSn]
      rw [hSn, sub_eq_add_neg]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt ((hTn 0).trans hν) (by rw [norm_neg]; exact h14))
    rw [hid] at h1
    rw [← h1]
    refine norm_sum_le_of_forall_le _ _ _ (sq_nonneg _) fun j _ => ?_
    rw [norm_div, norm_pow, hYn, div_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hjm j) 2
  have hεg : ‖ι gC‖ < ‖Y jm - 1‖ := by nlinarith
  -- `δ_j = red((Y_j - 1)/ε)`
  have hδn : ∀ j, ‖(Y j - 1) / (Y jm - 1)‖ ≤ 1 := fun j => by
    rw [norm_div]; exact div_le_one_of_le₀ (hjm j) (norm_nonneg _)
  have hsY : ∑ j, (Y j - 1) = S 0 - 7 := by
    rw [hSdef]
    simp only [h0j, one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hδsum : ∑ j, red ((Y j - 1) / (Y jm - 1)) = 0 := by
    have hle : ∀ j ∈ Finset.univ, ‖(Y j - 1) / (Y jm - 1)‖ ≤ 1 := fun j _ => hδn j
    rw [← red_sum _ _ hle, ← Finset.sum_div, hsY]
    have h1 : ‖S 0 - 7‖ ≤ ν := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hSn 0).le ?_)
      rw [norm_neg, h7n]
      nlinarith
    have hlt : ‖(S 0 - 7) / (Y jm - 1)‖ < 1 := by
      rw [norm_div, div_lt_one hεpos]
      nlinarith
    exact (red_eq_zero_iff hlt.le).2 hlt
  have hδ0 : red ((Y 0 - 1) / (Y jm - 1)) = 0 := by rw [hY0, sub_self, zero_div, red_zero]
  have hδm : red ((Y jm - 1) / (Y jm - 1)) = 1 := by rw [div_self hε0, red_one]
  have hjm0 : jm ≠ 0 := fun h => by
    rw [h, hY0, sub_self, zero_div, red_zero] at hδm
    exact zero_ne_one hδm
  -- some row has `Σ_j z_ij δ_j ≠ 0`
  obtain ⟨i, hi⟩ : ∃ i, ∑ j, red ((H i j - 1) / ι gC) * red ((Y j - 1) / (Y jm - 1)) ≠ 0 := by
    by_contra hne
    have hne' : ∀ i, ∑ j, red ((H i j - 1) / ι gC) * red ((Y j - 1) / (Y jm - 1)) = 0 :=
      fun i => by by_contra h; exact hne ⟨i, h⟩
    have hc : ∀ j, j ≠ 0 → red ((Y j - 1) / (Y jm - 1)) = red ((Y 1 - 1) / (Y jm - 1)) :=
      fun j hj => s5b_ker hH hi0 hcol hne' hj one_ne_zero
    have hs := hδsum
    rw [s5b_sum7, hδ0, hc 2 (by decide), hc 3 (by decide), hc 4 (by decide),
      hc 5 (by decide), hc 6 (by decide)] at hs
    have h1 : red ((Y 1 - 1) / (Y jm - 1)) = 0 := by
      linear_combination -hs + red ((Y 1 - 1) / (Y jm - 1)) * h7
    rw [hc jm hjm0, h1] at hδm
    exact zero_ne_one hδm
  have hi0' : i ≠ 0 := fun h => by
    apply hi
    rw [h]
    simp [h0j, red_zero]
  -- the differences in both directions
  have hP : ∀ j, ‖(H i j - 1) / ι gC * ((Y j - 1) / (Y jm - 1))‖ ≤ 1 := fun j =>
    s5b_mul_le_one (hZ i j) (hδn j)
  have hP' : ∀ j, ‖(H i j - 1) / ι gC * (H i j)⁻¹ * ((Y j - 1) / (Y jm - 1) * (Y j)⁻¹)‖ ≤ 1 :=
    fun j => s5b_mul_le_one (hZH i j) (s5b_mul_le_one (hδn j) (hYi j))
  have hredY : ∀ j, red ((Y j)⁻¹) = 1 := fun j => by
    by_cases hj : j = 0
    · rw [hj, hY0, inv_one, red_one]
    · rw [hwc j hj, hw1]
  have hPn : ‖∑ j, (H i j - 1) / ι gC * ((Y j - 1) / (Y jm - 1))‖ = 1 := by
    have hle := norm_sum_le_of_forall_le Finset.univ _ 1 zero_le_one fun j _ => hP j
    refine le_antisymm hle (not_lt.1 fun hlt => hi ?_)
    have h2 := (red_eq_zero_iff hle).2 hlt
    rw [red_sum _ _ fun j _ => hP j] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => (red_mul (hZ i j) (hδn j)).symm
  have hPn' : ‖∑ j, (H i j - 1) / ι gC * (H i j)⁻¹ * ((Y j - 1) / (Y jm - 1) * (Y j)⁻¹)‖ = 1 := by
    have hle := norm_sum_le_of_forall_le Finset.univ _ 1 zero_le_one fun j _ => hP' j
    refine le_antisymm hle (not_lt.1 fun hlt => hi ?_)
    have h2 := (red_eq_zero_iff hle).2 hlt
    rw [red_sum _ _ fun j _ => hP' j] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [red_mul (hZH i j) (s5b_mul_le_one (hδn j) (hYi j)), hredZH,
      red_mul (hδn j) (hYi j), hredY, mul_one]
  have hSd : S i - S 0 = -7 + ι gC * (Y jm - 1) *
      ∑ j, (H i j - 1) / ι gC * ((Y j - 1) / (Y jm - 1)) := by
    have e1 : ∀ j, H i j * Y j - H 0 j * Y j = (H i j - 1) +
        ι gC * (Y jm - 1) * ((H i j - 1) / ι gC * ((Y j - 1) / (Y jm - 1))) := fun j => by
      rw [h0j]
      field_simp
      ring
    rw [hSdef]
    simp only
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hrs i hi0', Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hTd' : T i - T 0 = -7 + ι gC * (Y jm - 1) *
      ∑ j, (H i j - 1) / ι gC * (H i j)⁻¹ * ((Y j - 1) / (Y jm - 1) * (Y j)⁻¹) := by
    have e2 : ∀ j, (H i j)⁻¹ * (Y j)⁻¹ - (H 0 j)⁻¹ * (Y j)⁻¹ = ((H i j)⁻¹ - 1) +
        ι gC * (Y jm - 1) * ((H i j - 1) / ι gC * (H i j)⁻¹ *
          ((Y j - 1) / (Y jm - 1) * (Y j)⁻¹)) := fun j => by
      rw [h0j]
      have := hHne i j
      have := hYne j
      field_simp
      ring
    rw [hTdef]
    simp only
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hrs' i hi0', Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have h7lt : ‖(-7 : ℂ_[7])‖ < ‖ι gC‖ * ‖Y jm - 1‖ := by
    rw [norm_neg, h7n]
    nlinarith
  have hn1 : ‖S i - S 0‖ = ‖ι gC‖ * ‖Y jm - 1‖ := by
    rw [hSd, add_comm, s5b_norm_add_of_lt (by rw [norm_mul, norm_mul, hPn, mul_one]; exact h7lt),
      norm_mul, norm_mul, hPn, mul_one]
  have hn2 : ‖T i - T 0‖ = ‖ι gC‖ * ‖Y jm - 1‖ := by
    rw [hTd', add_comm, s5b_norm_add_of_lt (by rw [norm_mul, norm_mul, hPn', mul_one]; exact h7lt),
      norm_mul, norm_mul, hPn', mul_one]
  have hn3 : ‖T i - T 0‖ = ‖(7 : ℂ_[7])‖ * ‖S i - S 0‖ / (ν * ν) := by
    have e : T i - T 0 = -(7 * (S i - S 0) / (S i * S 0)) := by
      rw [hST, hST]
      have := hSne i
      have := hSne 0
      field_simp
      ring
    rw [e, norm_neg, norm_div, norm_mul, norm_mul, hSn, hSn]
  rw [hn1, hn2, h7n] at hn3
  have hpos : 0 < ‖ι gC‖ * ‖Y jm - 1‖ := mul_pos hgn hεpos
  have hνν : ν * ν = ‖ι gC‖ ^ 2 := by
    field_simp at hn3
    nlinarith
  nlinarith

/-- **Balance for width zero** (last section of `notes/depth-unit-anchor.md`: a ray whose
  entries are units on a deep edge is balanced; beginning of §5 of
  `notes/petrescu-deep-alignment.md`; beginning of §4 of `notes/ppd-leading-terms.md`): for width
  zero the minimal valuations at the two ends are also equal. The proof uses the nondegeneracy of
  the column-difference Gram matrix of the deep edge and
  `S⁺_0 + S⁻_0 - 14 = Σ (p_i - 1)²/p_i`; it does not follow from the four relations of
  `DeepPair` alone. -/
theorem deep_balance_zero_width (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hD : IsDeep S a c) (f : ZMod 7) (h0 : width (xa S a c b f) = 0) :
    vmin (xa S a c b f) = vmin (yb S a c b f) := by
  have hP := deepPair_of_isDeep S hac hbc.symm hab hD f
  have hwy : width (yb S a c b f) = 0 := by rw [← hP.width_eq]; exact h0
  have hH : ∀ i j, ‖ι (cross S a c i j) - 1‖ ≤ ‖ι gC‖ := hD
  have h0j : ∀ j, ι (cross S a c 0 j) = 1 := fun j => by rw [cross_zero_left S hac, map_one]
  have hi0 : ∀ i, ι (cross S a c i 0) = 1 := fun i => by rw [cross_zero_right S hac, map_one]
  have hrow : ∀ i i', ∑ j, ι (cross S a c i j) / ι (cross S a c i' j) =
      if i = i' then 7 else 0 := fun i i' => by
    simp only [← map_div₀, ← map_sum, sum_cross_div_row S hac i i']
    split_ifs
    · exact ι_seven
    · exact map_zero ι
  have hcol : ∀ j j', ∑ i, ι (cross S a c i j) / ι (cross S a c i j') =
      if j = j' then 7 else 0 := fun j j' => by
    simp only [← map_div₀, ← map_sum, sum_cross_div_col S hac j j']
    split_ifs
    · exact ι_seven
    · exact map_zero ι
  have h1 : vmin (yb S a c b f) ≤ vmin (xa S a c b f) :=
    s5b_bal_aux hP.1 hP.2.1 hH h0j hi0 hrow hcol (dpu_rel1 S hac hbc.symm hab f)
      (dpu_rel3 S hac hbc.symm hab f) h0 hwy
  have hwx' : width (fun i => -xa S a c b f i) = 0 := by
    unfold width
    rw [vmin_neg, s5b_vmax_congr fun k => val_neg _]
    exact h0
  have h2 : vmin (fun i => -xa S a c b f i) ≤ vmin (yb S a c b f) :=
    s5b_bal_aux (H := fun j i => (ι (cross S a c i j))⁻¹) hP.2.1
      (fun i => neg_ne_zero.2 (hP.1 i)) (fun j i => s5b_norm_inv_sub_one_le (hD i j))
      (fun i => by simp only [hi0, inv_one]) (fun j => by simp only [h0j, inv_one])
      (fun j j' => by
        simp only [inv_div_inv]
        rw [hcol j' j]
        simp only [eq_comm])
      (fun i i' => by
        simp only [inv_div_inv]
        rw [hrow i' i]
        simp only [eq_comm])
      (fun j => by
        rw [dpu_rel2 S hac hbc.symm hab f j]
        simp only [mul_neg, Finset.sum_neg_distrib])
      (fun j => by
        rw [dpu_rel4 S hac hbc.symm hab f j]
        simp only [inv_inv, inv_neg, mul_neg, Finset.sum_neg_distrib, neg_neg])
      hwy hwx'
  rw [vmin_neg] at h2
  exact le_antisymm h2 h1

/-- For all rays the minimal valuations at the two ends are equal (for positive width by
`deepPair_vmin_eq`). -/
theorem deep_balance (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hD : IsDeep S a c) (f : ZMod 7) : vmin (xa S a c b f) = vmin (yb S a c b f) := by
  by_cases h0 : width (xa S a c b f) = 0
  · exact deep_balance_zero_width S hab hbc hac hD f h0
  · exact deepPair_vmin_eq (deepPair_of_isDeep S hac hbc.symm hab hD f)
      (lt_of_le_of_ne (sub_nonneg.2 (vmin_le_vmax _)) (Ne.symm h0))

/-- The seven rays of `b` on the deep edge `ac` of a complete set (`Sec5A.xa`, `Sec5A.yb`, with
change-of-basis relations `Sec5A.dpu_rel1`–`dpu_rel4`). -/
noncomputable def ppdRays (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hD : IsDeep S a c) : DeepRays where
  x f i := xa S a c b f i
  y f j := yb S a c b f j
  H i j := ι (cross S a c i j)
  hx f := (deepPair_of_isDeep S hac hbc.symm hab hD f).1
  hy f := (deepPair_of_isDeep S hac hbc.symm hab hD f).2.1
  hH i j := hD i j
  rowsum := cross_rowsum S hac
  colsum := cross_colsum S hac
  rel1 f i := dpu_rel1 S hac hbc.symm hab f i
  rel2 f j := dpu_rel2 S hac hbc.symm hab f j
  rel3 f i := dpu_rel3 S hac hbc.symm hab f i
  rel4 f j := dpu_rel4 S hac hbc.symm hab f j
  prod := ppd_prod S hab hbc hac
  prod' := ppd_prod' S hab hbc hac
  bal := deep_balance S hab hbc hac hD

/-- Theorem P gives `cross S b a = d₁ · H_r(u)(σ·, τ·) · d₂`; by `uu_swap` and `uu_cross_factor`,
  `x_f(i)⁻¹ = -αf^{ac}_i · uu^{ba}_{fi}` is a row scalar times `b_i ι(H_r(u)(σ f, τ i))`. -/
theorem ppd_factor_x (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {r u : ℂ} {σ τ : Equiv.Perm (ZMod 7)} {d₁ d₂ : ZMod 7 → ℂ} (hd₁ : ∀ f, ‖d₁ f‖ = 1)
    (hd₂ : ∀ i, ‖d₂ i‖ = 1)
    (hH : ∀ f i, cross S b a f i = d₁ f * petrescuMat r u (σ f) (τ i) * d₂ i) :
    ∃ ex bP : ZMod 7 → ℂ_[7], (∀ f, ex f ≠ 0) ∧ (∀ k, bP k ≠ 0) ∧
      ∀ f i, (xa S a c b f i)⁻¹ = ex f * (bP i * ι (petrescuMat r u (σ f) (τ i))) := by
  have hne : ∀ {z : ℂ}, ‖z‖ = 1 → ι z ≠ 0 := fun {z} hz => (map_ne_zero ι).2 fun h => by
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  refine ⟨fun f => αf S b a f * ι (d₁ f), fun i => -(αf S a c i * βf S b a i * ι (d₂ i)),
    fun f => mul_ne_zero (tri_alphaf_ne_zero S hab.symm f) (hne (hd₁ f)),
    fun i => neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (tri_alphaf_ne_zero S hac i)
      (tri_betaf_ne_zero S hab.symm i)) (hne (hd₂ i))), fun f i => ?_⟩
  simp only [xa]
  rw [uu_swap S hab.symm f i, uu_cross_factor S hab.symm f i, hH f i, map_mul, map_mul]
  simp only [div_eq_mul_inv, mul_inv, inv_neg, inv_inv, neg_mul, mul_neg]
  ring

/-- Likewise: `-y_f(j)⁻¹ = uu^{bc}_{fj} / βf^{ac}_j` is a Petrescu row family for
`cross S b c`. -/
theorem ppd_factor_y (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {r u : ℂ} {σ τ : Equiv.Perm (ZMod 7)} {e₁ e₂ : ZMod 7 → ℂ} (he₁ : ∀ f, ‖e₁ f‖ = 1)
    (he₂ : ∀ j, ‖e₂ j‖ = 1)
    (hK : ∀ f j, cross S b c f j = e₁ f * petrescuMat r u (σ f) (τ j) * e₂ j) :
    ∃ ey bQ : ZMod 7 → ℂ_[7], (∀ f, ey f ≠ 0) ∧ (∀ k, bQ k ≠ 0) ∧
      ∀ f j, -(yb S a c b f j)⁻¹ = ey f * (bQ j * ι (petrescuMat r u (σ f) (τ j))) := by
  have hne : ∀ {z : ℂ}, ‖z‖ = 1 → ι z ≠ 0 := fun {z} hz => (map_ne_zero ι).2 fun h => by
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  refine ⟨fun f => αf S b c f * ι (e₁ f), fun j => (βf S a c j)⁻¹ * βf S b c j * ι (e₂ j),
    fun f => mul_ne_zero (tri_alphaf_ne_zero S hbc f) (hne (he₁ f)),
    fun j => mul_ne_zero (mul_ne_zero (inv_ne_zero (tri_betaf_ne_zero S hac j)) (tri_betaf_ne_zero S hbc j))
      (hne (he₂ j)), fun f j => ?_⟩
  simp only [yb]
  rw [uu_swap S hbc f j, uu_cross_factor S hbc f j, hK f j, map_mul, map_mul]
  simp only [mul_inv, inv_neg, inv_inv, mul_neg, neg_neg]
  ring

/-- Assemble `PPDConfig`: the globally inverted deep-edge data, with the two tables given by
Theorem P (keeping `r, σ`). -/
theorem exists_ppdConfig (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hD : IsDeep S a c) {r u r' u' : ℂ} {σ τ σ' τ' : Equiv.Perm (ZMod 7)}
    {d₁ d₂ e₁ e₂ : ZMod 7 → ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : 0 < val (ι u))
    (hr' : r' ^ 2 + r' + 1 = 0) (hu' : ‖u'‖ = 1) (hv' : 0 < val (ι u'))
    (hd₁ : ∀ f, ‖d₁ f‖ = 1) (hd₂ : ∀ i, ‖d₂ i‖ = 1) (he₁ : ∀ f, ‖e₁ f‖ = 1)
    (he₂ : ∀ j, ‖e₂ j‖ = 1)
    (hH : ∀ f i, cross S b a f i = d₁ f * petrescuMat r u (σ f) (τ i) * d₂ i)
    (hK : ∀ f j, cross S b c f j = e₁ f * petrescuMat r' u' (σ' f) (τ' j) * e₂ j) :
    ∃ C : PPDConfig, C.P.r = r ∧ C.P.σ = σ ∧ C.Q.r = r' ∧ C.Q.σ = σ' := by
  obtain ⟨ex, bP, hex, hbP, hx⟩ := ppd_factor_x S hab hbc hac hd₁ hd₂ hH
  obtain ⟨ey, bQ, hey, hbQ, hy⟩ := ppd_factor_y S hab hbc hac he₁ he₂ hK
  exact ⟨
    { toDeepRays := (ppdRays S hab hbc hac hD).inv,
      P := ⟨r, u, σ, τ, bP, hr, hu, hv, hbP⟩, Q := ⟨r', u', σ', τ', bQ, hr', hu', hv', hbQ⟩,
      ex := ex, ey := ey, hex := hex, hey := hey, hxP := fun f i => hx f i,
      hyQ := fun f j => hy f j }, rfl, rfl, rfl, rfl⟩

/-! ## 10. The complex side: applying the three-point character lemma after alignment -/

/-- A complex identity: `gram S a c = Σ_f conj(gram S b a f ·) · gram S b c f ·`, each term of
  squared modulus `1/7`; removing the row and column phases gives
  `|Σ_f Z_f H_r(u)(σ f, τ i) conj(H_{r'}(u')(σ' f, τ' j))|² = 7` (main proof: take the complex
  conjugate of the whole product). -/
theorem ppd_complex_identity (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) {r u r' u' : ℂ} {σ τ σ' τ' : Equiv.Perm (ZMod 7)} {d₁ d₂ e₁ e₂ : ZMod 7 → ℂ}
    (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hr' : r' ^ 2 + r' + 1 = 0) (hu' : ‖u'‖ = 1)
    (hd₁ : ∀ f, ‖d₁ f‖ = 1) (hd₂ : ∀ i, ‖d₂ i‖ = 1) (he₁ : ∀ f, ‖e₁ f‖ = 1)
    (he₂ : ∀ j, ‖e₂ j‖ = 1)
    (hH : ∀ f i, cross S b a f i = d₁ f * petrescuMat r u (σ f) (τ i) * d₂ i)
    (hK : ∀ f j, cross S b c f j = e₁ f * petrescuMat r' u' (σ' f) (τ' j) * e₂ j) :
    ∃ Z : ZMod 7 → ℂ, (∀ f, ‖Z f‖ = 1) ∧ ∀ i j,
      Complex.normSq (∑ f, Z f * petrescuMat r u (σ f) (τ i) *
        starRingEnd ℂ (petrescuMat r' u' (σ' f) (τ' j))) = 7 := by
  have hba : b ≠ a := hab.symm
  have nG1 : ∀ f i, Complex.normSq (gram S b a f i) = 1 / 7 := gram_normSq S hba
  have nG2 : ∀ f j, Complex.normSq (gram S b c f j) = 1 / 7 := gram_normSq S hbc
  have hn1 : ∀ {z : ℂ}, ‖z‖ = 1 → Complex.normSq z = 1 := fun {z} hz => by
    rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  have cr1 : ∀ f i, gram S b a f i =
      cross S b a f i * gram S b a f 0 * gram S b a 0 i / gram S b a 0 0 := fun f i => by
    have h1 := gram_ne_zero S hba f 0
    have h2 := gram_ne_zero S hba 0 i
    have h3 := gram_ne_zero S hba 0 0
    simp only [cross]
    field_simp
  have cr2 : ∀ f j, gram S b c f j =
      cross S b c f j * gram S b c f 0 * gram S b c 0 j / gram S b c 0 0 := fun f j => by
    have h1 := gram_ne_zero S hbc f 0
    have h2 := gram_ne_zero S hbc 0 j
    have h3 := gram_ne_zero S hbc 0 0
    simp only [cross]
    field_simp
  refine ⟨fun f => 7 * gram S b a f 0 * starRingEnd ℂ (gram S b c f 0) * d₁ f *
    starRingEnd ℂ (e₁ f), fun f => ?_, fun i j => ?_⟩
  · have h : Complex.normSq (7 * gram S b a f 0 * starRingEnd ℂ (gram S b c f 0) * d₁ f *
        starRingEnd ℂ (e₁ f)) = 1 := by
      simp only [Complex.normSq_mul, Complex.normSq_conj, nG1, nG2, hn1 (hd₁ f), hn1 (he₁ f)]
      norm_num
    rw [Complex.normSq_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  · dsimp only
    have hgac : gram S a c i j = ∑ f, starRingEnd ℂ (gram S b a f i) * gram S b c f j := by
      rw [← gram_mul S a b c, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [gram_swap S b a f i]
    have key : starRingEnd ℂ (∑ f, 7 * gram S b a f 0 * starRingEnd ℂ (gram S b c f 0) * d₁ f *
        starRingEnd ℂ (e₁ f) * petrescuMat r u (σ f) (τ i) *
          starRingEnd ℂ (petrescuMat r' u' (σ' f) (τ' j))) *
        (starRingEnd ℂ (d₂ i) * starRingEnd ℂ (gram S b a 0 i) / starRingEnd ℂ (gram S b a 0 0) *
          e₂ j * gram S b c 0 j / gram S b c 0 0) = 7 * gram S a c i j := by
      rw [hgac, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [cr1 f i, cr2 f j, hH f i, hK f j]
      simp only [map_mul, map_div₀, map_ofNat, Complex.conj_conj]
      ring
    have h1 := congrArg Complex.normSq key
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, gram_normSq S hac] at h1
    have hP : Complex.normSq (starRingEnd ℂ (d₂ i) * starRingEnd ℂ (gram S b a 0 i) /
        starRingEnd ℂ (gram S b a 0 0) * e₂ j * gram S b c 0 j / gram S b c 0 0) = 1 := by
      simp only [Complex.normSq_mul, Complex.normSq_div, Complex.normSq_conj, nG1, nG2,
        hn1 (hd₂ i), hn1 (he₂ j)]
      norm_num
    rw [hP, mul_one] at h1
    rw [h1]
    norm_num

/-! ### 10.0 Generators of the aligned normal form (private) -/

/-- The row factors `(r, r, r, r, r, 1, 1)` for the cyclic relabelling on `G`. -/
private noncomputable def s5bSc (r : ℂ) (g : ZMod 7) : ℂ := if g = 5 then 1 else if g = 6 then 1 else r

/-- The column factors `(1, 1, 1, 1, 1, r², r²)` for the cyclic relabelling on `G`. -/
private noncomputable def s5bTc (r : ℂ) (q : ZMod 7) : ℂ :=
  if q = 5 then r ^ 2 else if q = 6 then r ^ 2 else 1

set_option linter.unusedSimpArgs false in
/-- The cycle on `G`: `H_r(u)(cyc g, q) = s_g t_q H_r(r² u)(g, π' q)`. -/
private theorem s5b_nf_cyc {r : ℂ} (hr : r ^ 2 + r + 1 = 0) {u : ℂ} (hu : u ≠ 0) (g q : ZMod 7) :
    petrescuMat r u (cyc3 g) q = s5bSc r g * s5bTc r q * petrescuMat r (r ^ 2 * u) g (((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (ZMod 7))) q) := by
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5b_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5b_pm r (r ^ 2 * u)
  have a0 : cyc3 0 = 1 := by decide
  have a1 : cyc3 1 = 2 := by decide
  have a2 : cyc3 2 = 0 := by decide
  have a3 : cyc3 3 = 3 := by decide
  have a4 : cyc3 4 = 4 := by decide
  have a5 : cyc3 5 = 5 := by decide
  have a6 : cyc3 6 = 6 := by decide
  have b0 : ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (ZMod 7))) 0 = 2 := by decide
  have b1 : ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (ZMod 7))) 1 = 0 := by decide
  have b2 : ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (ZMod 7))) 2 = 1 := by decide
  have b3 : ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (ZMod 7))) 3 = 3 := by decide
  have b4 : ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (ZMod 7))) 4 = 4 := by decide
  have b5 : ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (ZMod 7))) 5 = 5 := by decide
  have b6 : ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (ZMod 7))) 6 = 6 := by decide
  have c0 : s5bSc r 0 = r := rfl
  have c1 : s5bSc r 1 = r := rfl
  have c2 : s5bSc r 2 = r := rfl
  have c3 : s5bSc r 3 = r := rfl
  have c4 : s5bSc r 4 = r := rfl
  have c5 : s5bSc r 5 = 1 := rfl
  have c6 : s5bSc r 6 = 1 := rfl
  have d0 : s5bTc r 0 = 1 := rfl
  have d1 : s5bTc r 1 = 1 := rfl
  have d2 : s5bTc r 2 = 1 := rfl
  have d3 : s5bTc r 3 = 1 := rfl
  have d4 : s5bTc r 4 = 1 := rfl
  have d5 : s5bTc r 5 = r ^ 2 := rfl
  have d6 : s5bTc r 6 = r ^ 2 := rfl
  have hall : ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    decide
  rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6, c0, c1, c2, c3, c4, c5, c6, d0, d1, d2, d3, d4, d5, d6, Pi.one_apply, one_mul,
      p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66,
      q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66] <;>
    field_simp <;> ring_nf <;> (try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]) <;> (try ring_nf)

set_option linter.unusedSimpArgs false in
/-- A transposition within `A` combined with a transposition of the `D` columns, `u ↦ -u`. -/
private theorem s5b_nf_swA {r : ℂ} (hr : r ^ 2 + r + 1 = 0) {u : ℂ} (hu : u ≠ 0) (g q : ZMod 7) :
    petrescuMat r u (Equiv.swap (3 : ZMod 7) 4 g) q = (1 : ZMod 7 → ℂ) g * (1 : ZMod 7 → ℂ) q * petrescuMat r (-u) g (Equiv.swap (5 : ZMod 7) 6 q) := by
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5b_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5b_pm r (-u)
  have a0 : Equiv.swap (3 : ZMod 7) 4 0 = 0 := by decide
  have a1 : Equiv.swap (3 : ZMod 7) 4 1 = 1 := by decide
  have a2 : Equiv.swap (3 : ZMod 7) 4 2 = 2 := by decide
  have a3 : Equiv.swap (3 : ZMod 7) 4 3 = 4 := by decide
  have a4 : Equiv.swap (3 : ZMod 7) 4 4 = 3 := by decide
  have a5 : Equiv.swap (3 : ZMod 7) 4 5 = 5 := by decide
  have a6 : Equiv.swap (3 : ZMod 7) 4 6 = 6 := by decide
  have b0 : Equiv.swap (5 : ZMod 7) 6 0 = 0 := by decide
  have b1 : Equiv.swap (5 : ZMod 7) 6 1 = 1 := by decide
  have b2 : Equiv.swap (5 : ZMod 7) 6 2 = 2 := by decide
  have b3 : Equiv.swap (5 : ZMod 7) 6 3 = 3 := by decide
  have b4 : Equiv.swap (5 : ZMod 7) 6 4 = 4 := by decide
  have b5 : Equiv.swap (5 : ZMod 7) 6 5 = 6 := by decide
  have b6 : Equiv.swap (5 : ZMod 7) 6 6 = 5 := by decide
  have hall : ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    decide
  rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6, Pi.one_apply, one_mul,
      p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66,
      q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66] <;>
    field_simp <;> ring_nf <;> (try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]) <;> (try ring_nf)

set_option linter.unusedSimpArgs false in
/-- A transposition within `D` combined with a transposition of the `A` columns, `u ↦ -u`. -/
private theorem s5b_nf_swD {r : ℂ} (hr : r ^ 2 + r + 1 = 0) {u : ℂ} (hu : u ≠ 0) (g q : ZMod 7) :
    petrescuMat r u (Equiv.swap (5 : ZMod 7) 6 g) q = (1 : ZMod 7 → ℂ) g * (1 : ZMod 7 → ℂ) q * petrescuMat r (-u) g (Equiv.swap (3 : ZMod 7) 4 q) := by
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5b_rpow hr
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5b_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5b_pm r (-u)
  have a0 : Equiv.swap (5 : ZMod 7) 6 0 = 0 := by decide
  have a1 : Equiv.swap (5 : ZMod 7) 6 1 = 1 := by decide
  have a2 : Equiv.swap (5 : ZMod 7) 6 2 = 2 := by decide
  have a3 : Equiv.swap (5 : ZMod 7) 6 3 = 3 := by decide
  have a4 : Equiv.swap (5 : ZMod 7) 6 4 = 4 := by decide
  have a5 : Equiv.swap (5 : ZMod 7) 6 5 = 6 := by decide
  have a6 : Equiv.swap (5 : ZMod 7) 6 6 = 5 := by decide
  have b0 : Equiv.swap (3 : ZMod 7) 4 0 = 0 := by decide
  have b1 : Equiv.swap (3 : ZMod 7) 4 1 = 1 := by decide
  have b2 : Equiv.swap (3 : ZMod 7) 4 2 = 2 := by decide
  have b3 : Equiv.swap (3 : ZMod 7) 4 3 = 4 := by decide
  have b4 : Equiv.swap (3 : ZMod 7) 4 4 = 3 := by decide
  have b5 : Equiv.swap (3 : ZMod 7) 4 5 = 5 := by decide
  have b6 : Equiv.swap (3 : ZMod 7) 4 6 = 6 := by decide
  have hall : ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    decide
  rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6, Pi.one_apply, one_mul,
      p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66,
      q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66] <;>
    field_simp <;> ring_nf <;> (try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]) <;> (try ring_nf)

/-- Normalizable row relabellings: for every unimodular parameter they can be absorbed into row
and column phases, the parameter, and a column permutation. -/
private def s5bGood (r : ℂ) (π : ZMod 7 → ZMod 7) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∃ (u' : ℂ) (s t : ZMod 7 → ℂ) (π' : Equiv.Perm (ZMod 7)), ‖u'‖ = 1 ∧
    (∀ g, ‖s g‖ = 1) ∧ (∀ q, ‖t q‖ = 1) ∧
    ∀ g q, petrescuMat r u (π g) q = s g * t q * petrescuMat r u' g (π' q)

private theorem s5bGood_id (r : ℂ) : s5bGood r id := fun u hu =>
  ⟨u, 1, 1, 1, hu, fun g => by simp, fun q => by simp, fun g q => by simp⟩

private theorem s5bGood_comp {r : ℂ} {f h : ZMod 7 → ZMod 7} (hf : s5bGood r f)
    (hh : s5bGood r h) : s5bGood r (f ∘ h) := by
  intro u hu
  obtain ⟨u1, s1, t1, p1, hu1, hs1, ht1, e1⟩ := hf u hu
  obtain ⟨u2, s2, t2, p2, hu2, hs2, ht2, e2⟩ := hh u1 hu1
  refine ⟨u2, fun g => s1 (h g) * s2 g, fun q => t1 q * t2 (p1 q), p1.trans p2, hu2,
    fun g => by rw [norm_mul, hs1, hs2, one_mul], fun q => by rw [norm_mul, ht1, ht2, one_mul],
    fun g q => ?_⟩
  simp only [Function.comp_apply, Equiv.trans_apply]
  rw [e1, e2]
  ring

private theorem s5bGood_iter {r : ℂ} {f : ZMod 7 → ZMod 7} (hf : s5bGood r f) (n : ℕ) :
    s5bGood r f^[n] := by
  induction n with
  | zero => exact s5bGood_id r
  | succ n ih =>
    rw [Function.iterate_succ]
    exact s5bGood_comp ih hf

private theorem s5bGood_congr {r : ℂ} {f h : ZMod 7 → ZMod 7} (hf : s5bGood r f)
    (e : ∀ g, f g = h g) : s5bGood r h := by
  have : f = h := funext e
  rw [← this]
  exact hf

private theorem s5bGood_cyc {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : s5bGood r cyc3 := by
  intro u hu
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hn := norm_cube_root hr
  refine ⟨r ^ 2 * u, s5bSc r, s5bTc r, Equiv.swap 0 1 * Equiv.swap 0 2, ?_, fun g => ?_,
    fun q => ?_, s5b_nf_cyc hr hu0⟩
  · rw [norm_mul, norm_pow, hn, hu]; norm_num
  · unfold s5bSc; split_ifs <;> simp [hn]
  · unfold s5bTc; split_ifs <;> simp [hn]

private theorem s5bGood_swA {r : ℂ} (hr : r ^ 2 + r + 1 = 0) :
    s5bGood r (Equiv.swap (3 : ZMod 7) 4) := by
  intro u hu
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  exact ⟨-u, 1, 1, Equiv.swap 5 6, by rw [norm_neg, hu], fun g => by simp, fun q => by simp,
    s5b_nf_swA hr hu0⟩

private theorem s5bGood_swD {r : ℂ} (hr : r ^ 2 + r + 1 = 0) :
    s5bGood r (Equiv.swap (5 : ZMod 7) 6) := by
  intro u hu
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  exact ⟨-u, 1, 1, Equiv.swap 3 4, by rw [norm_neg, hu], fun g => by simp, fun q => by simp,
    s5b_nf_swD hr hu0⟩

/-- Last section of `notes/petrescu-character.md` (how to bring the table into this order): the
  cyclic relabelling on `G` (absorbed into the parameter and phases), a transposition within `A`
  combined with a transposition of the `D` columns (`u ↦ -u`), and a transposition within `D`
  combined with a transposition of the `A` columns eliminate the relative permutation of the
  alignment. All `3 × 2 × 2` cases are covered. -/
theorem aligned_normal_form {r u : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1)
    (π : Equiv.Perm (ZMod 7)) (hA : ∀ g ∈ petA, π g ∈ petA) (hD : ∀ g ∈ petD, π g ∈ petD)
    {n : ℕ} (hn : n < 3) (hG : ∀ g ∈ petG, π g = cyc3^[n] g) :
    ∃ (u' : ℂ) (s t : ZMod 7 → ℂ) (π' : Equiv.Perm (ZMod 7)), ‖u'‖ = 1 ∧
      (∀ g, ‖s g‖ = 1) ∧ (∀ q, ‖t q‖ = 1) ∧
      ∀ g q, petrescuMat r u (π g) q = s g * t q * petrescuMat r u' g (π' q) := by
  have hall : ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  have hA3 : π 3 = 3 ∨ π 3 = 4 := by
    have := hA 3 (by decide)
    simpa [petA] using this
  have hA4 : π 4 = 3 ∨ π 4 = 4 := by
    have := hA 4 (by decide)
    simpa [petA] using this
  have hD5 : π 5 = 5 ∨ π 5 = 6 := by
    have := hD 5 (by decide)
    simpa [petD] using this
  have hD6 : π 6 = 5 ∨ π 6 = 6 := by
    have := hD 6 (by decide)
    simpa [petD] using this
  have h34 : π 3 ≠ π 4 := fun h => absurd (π.injective h) (by decide)
  have h56 : π 5 ≠ π 6 := fun h => absurd (π.injective h) (by decide)
  -- the `A` part
  have hgA : s5bGood r (fun g => if g ∈ petA then π g else g) := by
    rcases hA3 with h3 | h3
    · have h4 : π 4 = 4 := by
        rcases hA4 with h4 | h4
        · exact absurd (h3.trans h4.symm) h34
        · exact h4
      refine s5bGood_congr (s5bGood_id r) fun g => ?_
      rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [ite_eq_right (by decide)]; rfl)
        | (rw [ite_eq_left (by decide), h3]; rfl)
        | (rw [ite_eq_left (by decide), h4]; rfl)
    · have h4 : π 4 = 3 := by
        rcases hA4 with h4 | h4
        · exact h4
        · exact absurd (h3.trans h4.symm) h34
      refine s5bGood_congr (s5bGood_swA hr) fun g => ?_
      rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [ite_eq_right (by decide)]; decide)
        | (rw [ite_eq_left (by decide), h3]; decide)
        | (rw [ite_eq_left (by decide), h4]; decide)
  -- the `D` part
  have hgD : s5bGood r (fun g => if g ∈ petD then π g else g) := by
    rcases hD5 with h5 | h5
    · have h6 : π 6 = 6 := by
        rcases hD6 with h6 | h6
        · exact absurd (h5.trans h6.symm) h56
        · exact h6
      refine s5bGood_congr (s5bGood_id r) fun g => ?_
      rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [ite_eq_right (by decide)]; rfl)
        | (rw [ite_eq_left (by decide), h5]; rfl)
        | (rw [ite_eq_left (by decide), h6]; rfl)
    · have h6 : π 6 = 5 := by
        rcases hD6 with h6 | h6
        · exact h6
        · exact absurd (h5.trans h6.symm) h56
      refine s5bGood_congr (s5bGood_swD hr) fun g => ?_
      rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [ite_eq_right (by decide)]; decide)
        | (rw [ite_eq_left (by decide), h5]; decide)
        | (rw [ite_eq_left (by decide), h6]; decide)
  have hfix : ∀ g, g ∉ petG → ∀ m : ℕ, cyc3^[m] g = g := fun g hg m =>
    Function.iterate_fixed (by
      have h0 : g ≠ 0 := fun h => hg (by rw [h]; decide)
      have h1 : g ≠ 1 := fun h => hg (by rw [h]; decide)
      have h2 : g ≠ 2 := fun h => hg (by rw [h]; decide)
      simp [cyc3, h0, h1, h2]) m
  have hgood := s5bGood_comp (s5bGood_iter (s5bGood_cyc hr) n) (s5bGood_comp hgA hgD)
  refine s5bGood_congr hgood (fun g => ?_) u hu
  simp only [Function.comp_apply]
  rcases pet_groups g with hg | hg | hg
  · rw [ite_eq_right (s5b_mem_G hg).2, ite_eq_right (s5b_mem_G hg).1, hG g hg]
  · rw [ite_eq_right (s5b_mem_A hg).2, ite_eq_left hg]
    exact hfix _ (s5b_mem_A (hA g hg)).1 n
  · rw [ite_eq_left hg, ite_eq_right (s5b_mem_D (hD g hg)).2]
    exact hfix _ (s5b_mem_D (hD g hg)).1 n

/-- The last step of the third item of §5.1 of the main proof: after aligning the common indices
  pointwise, apply the three-point character lemma directly. Both tables are written as
  `petrescuMat r ·`; the correspondence of parameters (`u = -rt` in the main proof) is handled in
  `aligned_normal_form`. -/
theorem ppd_complex_false (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) {r u u' : ℂ} {σ τ σ' τ' : Equiv.Perm (ZMod 7)} {d₁ d₂ e₁ e₂ : ZMod 7 → ℂ}
    (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hd₁ : ∀ f, ‖d₁ f‖ = 1) (hd₂ : ∀ i, ‖d₂ i‖ = 1) (he₁ : ∀ f, ‖e₁ f‖ = 1)
    (he₂ : ∀ j, ‖e₂ j‖ = 1)
    (hH : ∀ f i, cross S b a f i = d₁ f * petrescuMat r u (σ f) (τ i) * d₂ i)
    (hK : ∀ f j, cross S b c f j = e₁ f * petrescuMat r u' (σ' f) (τ' j) * e₂ j)
    (hal : Aligned σ σ') : False := by
  obtain ⟨Z, hZ, hL⟩ := ppd_complex_identity S hab hbc hac hr hu hr hu' hd₁ hd₂ he₁ he₂ hH hK
  obtain ⟨hA, hD, n, hn, hG⟩ := hal
  have hπA : ∀ g ∈ petA, (σ.symm.trans σ') g ∈ petA := fun g hg => by
    rw [Equiv.trans_apply]
    exact hA _ (by rwa [Equiv.apply_symm_apply])
  have hπD : ∀ g ∈ petD, (σ.symm.trans σ') g ∈ petD := fun g hg => by
    rw [Equiv.trans_apply]
    exact hD _ (by rwa [Equiv.apply_symm_apply])
  have hπG : ∀ g ∈ petG, (σ.symm.trans σ') g = cyc3^[n] g := fun g hg => by
    rw [Equiv.trans_apply, hG _ (by rwa [Equiv.apply_symm_apply]), Equiv.apply_symm_apply]
  obtain ⟨u'', s, t, π', hu'', hs, ht, hnf⟩ :=
    aligned_normal_form hr hu' (σ.symm.trans σ') hπA hπD hn hπG
  have hσ' : ∀ f, σ' f = (σ.symm.trans σ') (σ f) := fun f => by
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  set Z' : ZMod 7 → ℂ := fun g => Z (σ.symm g) * starRingEnd ℂ (s g) with hZ'
  refine char_lemma hr hu hu'' Z' (fun g => by rw [hZ', norm_mul, hZ, Complex.norm_conj, hs,
    mul_one]) fun p q => ?_
  have h1 := hL (τ.symm p) (τ'.symm (π'.symm q))
  have hR : charL r u u'' Z' p q =
      ∑ g, petrescuMat r u p g * Z' g * starRingEnd ℂ (petrescuMat r u'' g q) := by
    rw [charL, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.map_apply]
  have hsum : ∑ f, Z f * petrescuMat r u (σ f) (τ (τ.symm p)) *
      starRingEnd ℂ (petrescuMat r u' (σ' f) (τ' (τ'.symm (π'.symm q)))) =
      starRingEnd ℂ (t (π'.symm q)) * charL r u u'' Z' p q := by
    rw [hR, Finset.mul_sum, ← Equiv.sum_comp σ (fun g => starRingEnd ℂ (t (π'.symm q)) *
      (petrescuMat r u p g * Z' g * starRingEnd ℂ (petrescuMat r u'' g q)))]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Equiv.apply_symm_apply]
    rw [hσ' f, hnf, Equiv.apply_symm_apply, petrescuMat_symm r u p (σ f)]
    simp only [hZ', Equiv.symm_apply_apply, map_mul]
    ring
  rw [hsum, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq, ht,
    one_pow, one_mul] at h1
  exact h1

end Sec5B

/-! ## Final theorem (with the same statement as `no_PPD` in `MUB7Main.lean`) -/

/-- Third item of §5.1 of the main proof (in its corrected form): there is no `P,P,D` triangle.
  The `D` edge is turned into a deep edge by `D_isDeep` (§§3.1–3.2 of the main proof), the two
  `P` edges are written as Petrescu tables by Theorem P (`CHad.petrescu`), and then
  `Sec5B.PPDConfig.main` and `Sec5B.ppd_complex_false` are applied. -/
theorem no_PPD' (S : CompleteMUB) (hS : ¬ IsStandard S) {a b c : Fin 8}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : label S a b = .P) (h2 : label S b c = .P) : label S a c ≠ .D := by
  intro hD
  have hdeep := D_isDeep S hS hac hD
  obtain ⟨r, u, σ, τ, d₁, d₂, hr, hu1, hv, hd₁, hd₂, hH⟩ :=
    (cross_chad S hab.symm).petrescu
      ((label_eq_P_iff S hab.symm).1 (by rw [label_symm]; exact h1))
  obtain ⟨r', u', σ', τ', e₁, e₂, hr', hu1', hv', he₁, he₂, hK⟩ :=
    (cross_chad S hbc).petrescu ((label_eq_P_iff S hbc).1 h2)
  obtain ⟨C, hCr, hCσ, hCr', hCσ'⟩ := Sec5B.exists_ppdConfig S hab hbc hac hdeep hr hu1 hv hr'
    hu1' hv' hd₁ hd₂ he₁ he₂ hH hK
  obtain ⟨hrr, hal⟩ := C.main
  rw [hCr, hCr'] at hrr
  rw [hCσ, hCσ'] at hal
  subst hrr
  exact Sec5B.ppd_complex_false S hab hbc hac hr hu1 hu1' hd₁ hd₂ he₁ he₂ hH hK hal

end MUB7
