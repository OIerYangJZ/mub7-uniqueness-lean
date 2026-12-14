import MUB7Sec5A

/-!
# §5.2 of the main proof: orientation of `P` edges and exclusion of transitive triangles

Corresponds to §5.2 of `notes/main-proof.md` and to `notes/petrescu-four-bases.md` (below "the
four-base note", in seven parts), together with `notes/petrescu-character.md` (the three-point
character lemma, part two of the four-base note), `notes/petrescu-common-triple.md` (uniform
restrictions for a common triple, part three), `notes/reverse-mixed.md` (part four) and
`notes/reverse-middle.md` (part five).

All lemmas are proved. The final theorem `MUB7.P_orientation'` has exactly the statement of
`P_orientation` in `MUB7Main.lean`. Private auxiliary lemmas are grouped by prefix: `s5c_` for
general tools used throughout the file; `s5c2_` for block valuations, extremal layers, leading-term
ratios and direction labels (§5.0, used in §5); `s5c3_` for the explicit computations over the
residue field in §§6.1, 7.1, 7.2 and 8.1; and `s5c4_` for the column symmetries of the Petrescu
matrix used in `align_odd` (§6).

## Structure

* §0 The relabelling `invPerm = (0 1)(3 5)(4 6)` for entrywise inversion and the root-of-unity
  factors `invFac`.
* §1 Petrescu parameters `PetPar`, Petrescu forms `IsPetForm`, the orientation `orient` (§1 of part
  one of the four-base note: the leading `3 × 3` block `M` has determinant `1 + 3r`; it is
  invertible when `r` reduces to four and has rank two when `r` reduces to two), and totality of the
  orientation.
* §2 The complex three-point character lemma (part two of the four-base note); the purely complex
  absolute-value bound `modulus_bound`: `7 ≤ 9|x|² ≤ 9/2`.
* §3 The data `VConf` at a common vertex (the product sums `F`, `F'` of §3 of part one, with
  `F F' = 7`), leading-term tools (low end `lowF`, high end `highF`), the triple-repetition
  condition for row ratios (§2 of part one), row differences taking at most two values, the sum of
  four cells (§1 of part three), and the operations `swap` (exchanging tables), `inv` (entrywise
  inverse) and `dual`.
* §4 The contradiction for at most five directions (§5 of part three; the two kinds of directions
  `p`, `q` of §4 of part one).
* §5 Uniform restrictions for a common triple (§§2–4 of part three).
* §6 The reversed case at a mixed vertex (part four).
* §7 The reversed case at a middle vertex (part five).
* §8 The leading matrix when the three triples are pairwise distinct (part six).
* §9 Shared pairs (part seven).
* §10 Assembly: extracting the data of three vertices from a complete set, `P_orientation'`.

## Notation and conventions

* In `VConf` the common vertex index is `j`; the outer row basis has index `i` (rows of the first
  table `P1`), the outer column basis has index `k` (rows of the second table `P2`; by symmetry
  `P2` has the common endpoint on its columns), and the third table `P3` has rows `i` and columns
  `k`. `F i k = ∑ⱼ z_j P1(i,j) P2(k,j) = fr_i fc_k P3(i,k)`, where `z` are unimodular complex phases
  (the `z_j` of the four-base note) and `|F|² = 7`. The `F'` of the four-base note (the sum after
  entrywise inversion) equals `conj F = 7 / F`, so it is not a separate field.
* Blocks at the common endpoint: `G₁ = P1.cols petG`, `A₁ = P1.cols petA`, `D₁ = P1.cols petD`, and
  similarly `G₂, A₂, D₂` using `P2.cols`. The two triples at the outer row basis are
  `P1.rows petG` and `P3.rows petG`; those at the outer column basis are `P2.rows petG` and
  `P3.cols petG`.
* `β j = val (ι z_j)`; `c = P1.par = v(u₁) > 0`, `d = P2.par`. In the cell `(P, Q)` the `j`-th term
  has depth `β_j + c σ(P, τ₁ j) + d σ(Q, τ₂ j)` (the valuation version of `patZ`).
* Leading coefficients: `ℂ₇` has no uniformizer, so `lowVec`/`highVec` (`MUB7Sec5A`) normalize by
  a lowest coordinate; all statements (nonvanishing, ratios, zero sums, proportionality) are
  independent of this normalizing constant. "`j, j'` have the same depth and the same leading
  coefficient" is written `‖ι z_{j'} / ι z_j - 1‖ < 1`, and "opposite leading coefficients" is
  written `‖… + 1‖ < 1`.
* "Two rows have opposite signs in a column" (§1 of part three) is written `RowEq i i' k (-1)`:
  the row ratio has valuation zero and leading coefficient `-1`.
-/

open Matrix

namespace MUB7

namespace Sec5C

open Classical
open Sec5A

/-! ## 0. The relabelling for entrywise inversion and small arithmetic in `k7` -/

/-- The relabelling `(0 1)(3 5)(4 6)` after entrywise inversion: it reverses two points of the
triple and swaps `A, D` (part one of the four-base note, the paragraph "one may assume
`v(u) > 0`"; end of part two, on swapping both pairs and reversing the triple in one table). -/
def invPerm : Equiv.Perm (ZMod 7) := Equiv.swap 0 1 * Equiv.swap 3 5 * Equiv.swap 4 6

/-- `invPerm` preserves the triple (finite check). -/
theorem invPerm_mem_G (g : ZMod 7) : invPerm g ∈ petG ↔ g ∈ petG := by
  revert g; decide

/-- `invPerm` maps `D` to `A` (finite check). -/
theorem invPerm_mem_A (g : ZMod 7) : invPerm g ∈ petA ↔ g ∈ petD := by
  revert g; decide

/-- `invPerm` maps `A` to `D` (finite check). -/
theorem invPerm_mem_D (g : ZMod 7) : invPerm g ∈ petD ↔ g ∈ petA := by
  revert g; decide

/-- The root-of-unity factors `(r², r, 1, 1, 1, 1, 1)` on the triple under entrywise inversion
(multiplying the `G` positions of both axes by `h_i` in the four-base note). -/
noncomputable def invFac (r : ℂ) (g : ZMod 7) : ℂ := if g = 0 then r ^ 2 else if g = 1 then r else 1

/-- A primitive cube root of unity has absolute value one. -/
theorem norm_cube_root {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : ‖r‖ = 1 := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have : ‖r‖ ^ 3 = 1 := by rw [← norm_pow, h3, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

/-- A cube root of unity is a unit in `ℂ₇`. -/
theorem norm_ι_cube_root {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : ‖ι r‖ = 1 := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have : ‖ι r‖ ^ 3 = 1 := by rw [← norm_pow, ← map_pow, h3, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

/-- The root-of-unity factors have absolute value one. -/
theorem norm_invFac {r : ℂ} (hr : r ^ 2 + r + 1 = 0) (g : ZMod 7) : ‖invFac r g‖ = 1 := by
  unfold invFac
  split_ifs <;> simp [norm_cube_root hr]

/-- The root-of-unity factors are nonzero. -/
theorem invFac_ne_zero {r : ℂ} (hr : r ^ 2 + r + 1 = 0) (g : ZMod 7) : invFac r g ≠ 0 := by
  intro h
  have := norm_invFac hr g
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The factor is one on labels outside the triple. -/
theorem invFac_of_not_G (r : ℂ) {g : ZMod 7} (hg : g ∉ petG) : invFac r g = 1 := by
  have h0 : g ≠ 0 := fun h => hg (by rw [h]; decide)
  have h1 : g ≠ 1 := fun h => hg (by rw [h]; decide)
  simp [invFac, h0, h1]

/-- **Entrywise inversion formula** (part one of the four-base note: `H_r(u)⁻ = H_{r²}(u⁻¹)`; the
parameter is restored to `u` by swapping `A, D` on both axes, reversing the triple, and multiplying
the `G` positions of both axes by `h_i`):
`(H_r(u)_{gg'})⁻¹ = s_g s_{g'} H_{r²}(u)_{π g, π g'}` with `s = invFac r` and `π = invPerm`. -/
theorem petrescuMat_inv_formula {r u : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : u ≠ 0) (g g' : ZMod 7) :
    (petrescuMat r u g g')⁻¹ =
      invFac r g * invFac r g' * petrescuMat (r ^ 2) u (invPerm g) (invPerm g') := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have hu' : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  apply inv_eq_of_mul_eq_one_right
  have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by revert g; decide
  have hk : g' = 0 ∨ g' = 1 ∨ g' = 2 ∨ g' = 3 ∨ g' = 4 ∨ g' = 5 ∨ g' = 6 := by revert g'; decide
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show petrescuMat r u 0 0 = -1 from rfl, show invFac r 0 = r ^ 2 from rfl,
      show invPerm 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 1 1 = -((r ^ 2)) from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 0 1 = r from rfl, show invFac r 0 = r ^ 2 from rfl,
      show invFac r 1 = r from rfl, show invPerm 0 = 1 from rfl, show invPerm 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 1 0 = (r ^ 2) from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 0 2 = 1 from rfl, show invFac r 0 = r ^ 2 from rfl,
      show invFac r 2 = 1 from rfl, show invPerm 0 = 1 from rfl, show invPerm 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 1 2 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 0 3 = r from rfl, show invFac r 0 = r ^ 2 from rfl,
      show invFac r 3 = 1 from rfl, show invPerm 0 = 1 from rfl, show invPerm 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 1 5 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 0 4 = r from rfl, show invFac r 0 = r ^ 2 from rfl,
      show invFac r 4 = 1 from rfl, show invPerm 0 = 1 from rfl, show invPerm 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 1 6 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 0 5 = 1 from rfl, show invFac r 0 = r ^ 2 from rfl,
      show invFac r 5 = 1 from rfl, show invPerm 0 = 1 from rfl, show invPerm 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 1 3 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 0 6 = 1 from rfl, show invFac r 0 = r ^ 2 from rfl,
      show invFac r 6 = 1 from rfl, show invPerm 0 = 1 from rfl, show invPerm 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 1 4 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 1 0 = r from rfl, show invFac r 1 = r from rfl,
      show invFac r 0 = r ^ 2 from rfl, show invPerm 1 = 0 from rfl, show invPerm 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 0 1 = (r ^ 2) from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 1 1 = -(r) from rfl, show invFac r 1 = r from rfl,
      show invPerm 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 0 0 = -1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 2 = r ^ 2 from rfl, show invFac r 1 = r from rfl,
      show invFac r 2 = 1 from rfl, show invPerm 1 = 0 from rfl, show invPerm 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 0 2 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 3 = r ^ 2 from rfl, show invFac r 1 = r from rfl,
      show invFac r 3 = 1 from rfl, show invPerm 1 = 0 from rfl, show invPerm 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 0 5 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 4 = r ^ 2 from rfl, show invFac r 1 = r from rfl,
      show invFac r 4 = 1 from rfl, show invPerm 1 = 0 from rfl, show invPerm 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 0 6 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 5 = 1 from rfl, show invFac r 1 = r from rfl,
      show invFac r 5 = 1 from rfl, show invPerm 1 = 0 from rfl, show invPerm 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 0 3 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 1 6 = 1 from rfl, show invFac r 1 = r from rfl,
      show invFac r 6 = 1 from rfl, show invPerm 1 = 0 from rfl, show invPerm 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 0 4 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 2 0 = 1 from rfl, show invFac r 2 = 1 from rfl,
      show invFac r 0 = r ^ 2 from rfl, show invPerm 2 = 2 from rfl, show invPerm 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 2 1 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 2 1 = r ^ 2 from rfl, show invFac r 2 = 1 from rfl,
      show invFac r 1 = r from rfl, show invPerm 2 = 2 from rfl, show invPerm 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 2 0 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 2 2 = -(r ^ 2) from rfl, show invFac r 2 = 1 from rfl,
      show invPerm 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 2 2 = -((r ^ 2) ^ 2) from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 2 3 = 1 from rfl, show invFac r 2 = 1 from rfl,
      show invFac r 3 = 1 from rfl, show invPerm 2 = 2 from rfl, show invPerm 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 2 5 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 2 4 = 1 from rfl, show invFac r 2 = 1 from rfl,
      show invFac r 4 = 1 from rfl, show invPerm 2 = 2 from rfl, show invPerm 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 2 6 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 2 5 = 1 from rfl, show invFac r 2 = 1 from rfl,
      show invFac r 5 = 1 from rfl, show invPerm 2 = 2 from rfl, show invPerm 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 2 3 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 2 6 = 1 from rfl, show invFac r 2 = 1 from rfl,
      show invFac r 6 = 1 from rfl, show invPerm 2 = 2 from rfl, show invPerm 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 2 4 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 3 0 = r from rfl, show invFac r 3 = 1 from rfl,
      show invFac r 0 = r ^ 2 from rfl, show invPerm 3 = 5 from rfl, show invPerm 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 5 1 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 3 1 = r ^ 2 from rfl, show invFac r 3 = 1 from rfl,
      show invFac r 1 = r from rfl, show invPerm 3 = 5 from rfl, show invPerm 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 5 0 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 3 2 = 1 from rfl, show invFac r 3 = 1 from rfl,
      show invFac r 2 = 1 from rfl, show invPerm 3 = 5 from rfl, show invPerm 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 5 2 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 3 3 = u from rfl, show invFac r 3 = 1 from rfl,
      show invPerm 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 5 5 = u⁻¹ from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 3 4 = -(u) from rfl, show invFac r 3 = 1 from rfl,
      show invFac r 4 = 1 from rfl, show invPerm 3 = 5 from rfl, show invPerm 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 5 6 = -(u⁻¹) from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 3 5 = r ^ 2 from rfl, show invFac r 3 = 1 from rfl,
      show invFac r 5 = 1 from rfl, show invPerm 3 = 5 from rfl, show invPerm 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 5 3 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 3 6 = r from rfl, show invFac r 3 = 1 from rfl,
      show invFac r 6 = 1 from rfl, show invPerm 3 = 5 from rfl, show invPerm 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 5 4 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 4 0 = r from rfl, show invFac r 4 = 1 from rfl,
      show invFac r 0 = r ^ 2 from rfl, show invPerm 4 = 6 from rfl, show invPerm 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 6 1 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 4 1 = r ^ 2 from rfl, show invFac r 4 = 1 from rfl,
      show invFac r 1 = r from rfl, show invPerm 4 = 6 from rfl, show invPerm 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 6 0 = 1 from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 4 2 = 1 from rfl, show invFac r 4 = 1 from rfl,
      show invFac r 2 = 1 from rfl, show invPerm 4 = 6 from rfl, show invPerm 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 6 2 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 4 3 = -(u) from rfl, show invFac r 4 = 1 from rfl,
      show invFac r 3 = 1 from rfl, show invPerm 4 = 6 from rfl, show invPerm 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 6 5 = -(u⁻¹) from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 4 4 = u from rfl, show invFac r 4 = 1 from rfl,
      show invPerm 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 6 6 = u⁻¹ from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 4 5 = r from rfl, show invFac r 4 = 1 from rfl,
      show invFac r 5 = 1 from rfl, show invPerm 4 = 6 from rfl, show invPerm 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 6 3 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 4 6 = r ^ 2 from rfl, show invFac r 4 = 1 from rfl,
      show invFac r 6 = 1 from rfl, show invPerm 4 = 6 from rfl, show invPerm 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 6 4 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 5 0 = 1 from rfl, show invFac r 5 = 1 from rfl,
      show invFac r 0 = r ^ 2 from rfl, show invPerm 5 = 3 from rfl, show invPerm 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 3 1 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 5 1 = 1 from rfl, show invFac r 5 = 1 from rfl,
      show invFac r 1 = r from rfl, show invPerm 5 = 3 from rfl, show invPerm 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 3 0 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 5 2 = 1 from rfl, show invFac r 5 = 1 from rfl,
      show invFac r 2 = 1 from rfl, show invPerm 5 = 3 from rfl, show invPerm 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 3 2 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 5 3 = r ^ 2 from rfl, show invFac r 5 = 1 from rfl,
      show invFac r 3 = 1 from rfl, show invPerm 5 = 3 from rfl, show invPerm 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 3 5 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 5 4 = r from rfl, show invFac r 5 = 1 from rfl,
      show invFac r 4 = 1 from rfl, show invPerm 5 = 3 from rfl, show invPerm 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 3 6 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 5 5 = u⁻¹ from rfl, show invFac r 5 = 1 from rfl,
      show invPerm 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 3 3 = u from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 5 6 = -(u⁻¹) from rfl, show invFac r 5 = 1 from rfl,
      show invFac r 6 = 1 from rfl, show invPerm 5 = 3 from rfl, show invPerm 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 3 4 = -(u) from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 6 0 = 1 from rfl, show invFac r 6 = 1 from rfl,
      show invFac r 0 = r ^ 2 from rfl, show invPerm 6 = 4 from rfl, show invPerm 0 = 1 from rfl,
      show petrescuMat (r ^ 2) u 4 1 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 6 1 = 1 from rfl, show invFac r 6 = 1 from rfl,
      show invFac r 1 = r from rfl, show invPerm 6 = 4 from rfl, show invPerm 1 = 0 from rfl,
      show petrescuMat (r ^ 2) u 4 0 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 6 2 = 1 from rfl, show invFac r 6 = 1 from rfl,
      show invFac r 2 = 1 from rfl, show invPerm 6 = 4 from rfl, show invPerm 2 = 2 from rfl,
      show petrescuMat (r ^ 2) u 4 2 = 1 from rfl]
    linear_combination 0
  · rw [show petrescuMat r u 6 3 = r from rfl, show invFac r 6 = 1 from rfl,
      show invFac r 3 = 1 from rfl, show invPerm 6 = 4 from rfl, show invPerm 3 = 5 from rfl,
      show petrescuMat (r ^ 2) u 4 5 = (r ^ 2) from rfl]
    linear_combination (1) * h3
  · rw [show petrescuMat r u 6 4 = r ^ 2 from rfl, show invFac r 6 = 1 from rfl,
      show invFac r 4 = 1 from rfl, show invPerm 6 = 4 from rfl, show invPerm 4 = 6 from rfl,
      show petrescuMat (r ^ 2) u 4 6 = (r ^ 2) ^ 2 from rfl]
    linear_combination (1 + r ^ 3) * h3
  · rw [show petrescuMat r u 6 5 = -(u⁻¹) from rfl, show invFac r 6 = 1 from rfl,
      show invFac r 5 = 1 from rfl, show invPerm 6 = 4 from rfl, show invPerm 5 = 3 from rfl,
      show petrescuMat (r ^ 2) u 4 3 = -(u) from rfl]
    linear_combination hu'
  · rw [show petrescuMat r u 6 6 = u⁻¹ from rfl, show invFac r 6 = 1 from rfl,
      show invPerm 6 = 4 from rfl,
      show petrescuMat (r ^ 2) u 4 4 = u from rfl]
    linear_combination hu'

/-- The entries of a Petrescu matrix are unimodular complex numbers (`r` a cube root of unity,
`|u| = 1`). -/
theorem norm_petrescuMat {r u : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (g g' : ZMod 7) :
    ‖petrescuMat r u g g'‖ = 1 := by
  have hr1 := norm_cube_root hr
  fin_cases g <;> fin_cases g' <;> simp [petrescuMat, hr1, hu]

/-- The residue field has characteristic seven (`MUB7Res.charP_k7`). -/
theorem k7_cast_eq_zero (n : ℕ) : ((n : ℕ) : k7) = 0 ↔ 7 ∣ n := CharP.cast_eq_zero_iff k7 7 n

/-- `4² = 2` in the residue field (part one of the four-base note: inversion turns `r ≡ 4` into
`r ≡ 2`). -/
theorem k7_four_sq : (4 : k7) ^ 2 = 2 := by
  have h : ((14 : ℕ) : k7) = 0 := (k7_cast_eq_zero 14).2 (by norm_num)
  push_cast at h
  linear_combination h

/-- `2² = 4` in the residue field. -/
theorem k7_two_sq : (2 : k7) ^ 2 = 4 := by norm_num

/-- `2 ≠ 4` in the residue field (the two primitive cube roots have distinct reductions). -/
theorem k7_two_ne_four : (2 : k7) ≠ 4 := by
  intro h
  have h2 : ((2 : ℕ) : k7) = 0 := by push_cast; linear_combination -h
  rw [k7_cast_eq_zero] at h2
  norm_num at h2

/-! ### 0.1 General valuation-layer lemmas (the common form of "inversion exchanges the high and
low ends" in the four-base note) -/

/-- If the valuations change sign entrywise, the minimum and maximum are exchanged and negated. -/
theorem vmin_of_val_neg {x y : ZMod 7 → ℂ_[7]} (h : ∀ j, val (y j) = -val (x j)) :
    vmin y = -vmax x := by
  apply le_antisymm
  · obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => val (x k))
    have h1 : vmax x = val (x k₀) := hk₀
    have h2 := vmin_le_val y k₀
    rw [h k₀] at h2
    linarith
  · obtain ⟨k₁, -, hk₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => val (y k))
    have h1 : vmin y = val (y k₁) := hk₁
    have h2 := val_le_vmax x k₁
    rw [h1, h k₁]
    linarith

/-- If the valuations change sign entrywise, the maximum becomes the negative of the minimum. -/
theorem vmax_of_val_neg {x y : ZMod 7 → ℂ_[7]} (h : ∀ j, val (y j) = -val (x j)) :
    vmax y = -vmin x := by
  have h' : ∀ j, val (x j) = -val (y j) := fun j => by rw [h j, neg_neg]
  rw [vmin_of_val_neg h', neg_neg]

/-- If the valuations change sign entrywise, the lowest layer becomes the highest layer (in the
four-base note: entrywise inversion exchanges high and low). -/
theorem lowSet_of_val_neg {x y : ZMod 7 → ℂ_[7]} (h : ∀ j, val (y j) = -val (x j)) :
    lowSet y = highSet x := by
  ext j
  simp only [lowSet, highSet, Finset.mem_filter, Finset.mem_univ, true_and, h,
    vmin_of_val_neg h, neg_inj]

/-- If the valuations change sign entrywise, the highest layer becomes the lowest layer. -/
theorem highSet_of_val_neg {x y : ZMod 7 → ℂ_[7]} (h : ∀ j, val (y j) = -val (x j)) :
    highSet y = lowSet x := by
  ext j
  simp only [lowSet, highSet, Finset.mem_filter, Finset.mem_univ, true_and, h,
    vmax_of_val_neg h, neg_inj]

/-- "Same depth and same leading coefficient" implies same depth. -/
theorem val_eq_of_lead {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖y / x - 1‖ < 1) :
    val y = val x := by
  have hlt : ‖y / x - 1‖ < ‖(1 : ℂ_[7])‖ := by rw [norm_one]; exact h
  have e : y / x = 1 + (y / x - 1) := by ring
  have hn : ‖y / x‖ = 1 := by
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one]
    exact max_eq_left h.le
  have hv := (val_eq_zero_iff (div_ne_zero hy hx)).2 hn
  rw [val_div hy hx] at hv
  linarith

/-- A coordinate of maximal valuation. -/
theorem exists_val_eq_vmax (x : ZMod 7 → ℂ_[7]) : ∃ j, val (x j) = vmax x := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => val (x k))
  exact ⟨j, hj.symm⟩

/-- A coordinate of minimal valuation. -/
theorem exists_val_eq_vmin (x : ZMod 7 → ℂ_[7]) : ∃ j, val (x j) = vmin x := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => val (x k))
  exact ⟨j, hj.symm⟩

/-- Labels in `A` are not in the triple. -/
theorem notG_of_A {g : ZMod 7} (h : g ∈ petA) : g ∉ petG := fun hg => (pet_excl g).1 ⟨hg, h⟩

/-- Labels in `D` are not in the triple. -/
theorem notG_of_D {g : ZMod 7} (h : g ∈ petD) : g ∉ petG := fun hg => (pet_excl g).2.1 ⟨hg, h⟩

/-- Two two-element sets (such as `A₁` and `D₂`) are equal, meet in exactly one point, or are
disjoint. -/
theorem two_sets_cases {s t : Finset (ZMod 7)} (hs : s.card = 2) (ht : t.card = 2) :
    s = t ∨ (s ∩ t).card = 1 ∨ Disjoint s t := by
  by_cases h0 : Disjoint s t
  · exact Or.inr (Or.inr h0)
  · have hpos : 0 < (s ∩ t).card :=
      Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 h0)
    have hle : (s ∩ t).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hs.le
    rcases (by omega : (s ∩ t).card = 1 ∨ (s ∩ t).card = 2) with h1 | h2
    · exact Or.inr (Or.inl h1)
    · left
      have e1 : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have e2 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← e1, e2]

/-! ## 1. Petrescu parameters, Petrescu forms and orientation (§1 of part one of the four-base
note) -/

/-- A set of Petrescu parameters: `H_r(u)` with row and column labellings `σ, τ`, and `v(u) > 0`
(Theorem P). -/
structure PetPar where
  r : ℂ
  u : ℂ
  σ : Equiv.Perm (ZMod 7)
  τ : Equiv.Perm (ZMod 7)
  hr : r ^ 2 + r + 1 = 0
  hu : ‖u‖ = 1
  hval : 0 < val (ι u)

namespace PetPar

variable (P : PetPar)

/-- The entry `H_r(u)_{σ i, τ k}`. -/
noncomputable def Q (i k : ZMod 7) : ℂ := petrescuMat P.r P.u (P.σ i) (P.τ k)

/-- The reduction `ρ = red (ι r) ∈ {2, 4}` of the cube root. -/
noncomputable def ρ : k7 := red (ι P.r)

/-- The parameter depth `v(u) > 0`. -/
noncomputable def par : ℝ := val (ι P.u)

/-- The rows with label in `X`. -/
noncomputable def rows (X : Finset (ZMod 7)) : Finset (ZMod 7) :=
  Finset.univ.filter fun i => P.σ i ∈ X

/-- The columns with label in `X`. -/
noncomputable def cols (X : Finset (ZMod 7)) : Finset (ZMod 7) :=
  Finset.univ.filter fun k => P.τ k ∈ X

/-- The residual coefficient `petCoef ρ (σ i) (τ k)` after removing the parameter powers. -/
noncomputable def coef (i k : ZMod 7) : k7 := petCoef P.ρ (P.σ i) (P.τ k)

/-- Transpose (`petrescuMat` is symmetric, so transposition only exchanges the row and column
labellings). -/
def T : PetPar := { P with σ := P.τ, τ := P.σ }

/-- Entrywise inverse: `r ↦ r²`, both axes relabelled by `invPerm`, the parameter `u`
unchanged. -/
noncomputable def inv : PetPar where
  r := P.r ^ 2
  u := P.u
  σ := P.σ.trans invPerm
  τ := P.τ.trans invPerm
  hr := by linear_combination (P.r ^ 2 - P.r + 1) * P.hr
  hu := P.hu
  hval := P.hval

/-- The parameters of the reverse transition `b → a` (entrywise inverse, then transpose). -/
noncomputable def rev : PetPar := P.inv.T

/-- The parameter is nonzero. -/
theorem u_ne_zero : P.u ≠ 0 := by
  intro h
  have := P.hu
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- `petrescuMat` is symmetric (`Sec5A.petrescuMat_symm`), so the transposed parameters give the
transposed entries. -/
theorem T_Q (i k : ZMod 7) : P.T.Q k i = P.Q i k :=
  petrescuMat_symm P.r P.u (P.τ k) (P.σ i)

/-- Transposition exchanges the row and column blocks. -/
@[simp] theorem T_rows (X : Finset (ZMod 7)) : P.T.rows X = P.cols X := rfl
/-- Transposition exchanges the row and column blocks. -/
@[simp] theorem T_cols (X : Finset (ZMod 7)) : P.T.cols X = P.rows X := rfl
/-- Transposition does not change the cube root. -/
@[simp] theorem T_ρ : P.T.ρ = P.ρ := rfl
/-- Transposition does not change the parameter depth. -/
@[simp] theorem T_par : P.T.par = P.par := rfl
/-- Transposition does not change the cube root. -/
@[simp] theorem T_r : P.T.r = P.r := rfl
/-- Transposition does not change the parameter. -/
@[simp] theorem T_u : P.T.u = P.u := rfl
/-- Entrywise inversion does not change the parameter depth (the parameter is still `u`). -/
@[simp] theorem inv_par : P.inv.par = P.par := rfl

/-- The entries have absolute value one. -/
theorem norm_Q (i k : ZMod 7) : ‖P.Q i k‖ = 1 := norm_petrescuMat P.hr P.hu _ _

/-- The entries are nonzero. -/
theorem Q_ne_zero (i k : ZMod 7) : P.Q i k ≠ 0 := by
  intro h
  have := P.norm_Q i k
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The row/column version of the entrywise inversion formula. -/
theorem Q_inv (i k : ZMod 7) :
    (P.Q i k)⁻¹ = invFac P.r (P.σ i) * invFac P.r (P.τ k) * P.inv.Q i k :=
  petrescuMat_inv_formula P.hr P.u_ne_zero _ _

/-- Entrywise inversion turns `ρ` into `ρ²` (§1 of part one of the four-base note: `r` becomes
`r⁻¹`). -/
theorem inv_ρ : P.inv.ρ = P.ρ ^ 2 := by
  change red (ι (P.r ^ 2)) = red (ι P.r) ^ 2
  rw [map_pow, red_pow (le_of_eq (norm_ι_cube_root P.hr))]

/-- The `ρ` of the reverse transition is `ρ²`. -/
theorem rev_ρ : P.rev.ρ = P.ρ ^ 2 := P.inv_ρ

/-- `ρ` is a cube root of unity in the residue field (from `Sec5A.cube_root_red`). -/
theorem ρ_cube : P.ρ ^ 2 + P.ρ + 1 = 0 := by
  rcases cube_root_red P.hr with h | h
  · change red (ι P.r) ^ 2 + red (ι P.r) + 1 = 0
    rw [h]
    have h7 : ((7 : ℕ) : k7) = 0 := (k7_cast_eq_zero 7).2 dvd_rfl
    push_cast at h7
    linear_combination h7
  · change red (ι P.r) ^ 2 + red (ι P.r) + 1 = 0
    rw [h]
    have h21 : ((21 : ℕ) : k7) = 0 := (k7_cast_eq_zero 21).2 (by norm_num)
    push_cast at h21
    linear_combination h21

/-- Entrywise inversion preserves the triple (`invPerm_mem_G`). -/
theorem inv_rows_G : P.inv.rows petG = P.rows petG := by
  ext i; simp [rows, inv, invPerm_mem_G]
/-- Entrywise inversion swaps the two pairs. -/
theorem inv_rows_A : P.inv.rows petA = P.rows petD := by
  ext i; simp [rows, inv, invPerm_mem_A]
/-- Entrywise inversion swaps the two pairs. -/
theorem inv_rows_D : P.inv.rows petD = P.rows petA := by
  ext i; simp [rows, inv, invPerm_mem_D]
/-- Entrywise inversion preserves the triple. -/
theorem inv_cols_G : P.inv.cols petG = P.cols petG := by
  ext i; simp [cols, inv, invPerm_mem_G]
/-- Entrywise inversion swaps the two pairs. -/
theorem inv_cols_A : P.inv.cols petA = P.cols petD := by
  ext i; simp [cols, inv, invPerm_mem_A]
/-- Entrywise inversion swaps the two pairs. -/
theorem inv_cols_D : P.inv.cols petD = P.cols petA := by
  ext i; simp [cols, inv, invPerm_mem_D]

/-- The reverse transition has the same triple at the original column basis (part one of the
four-base note: the partition at each end of an edge is determined by the edge). -/
theorem rev_rows_G : P.rev.rows petG = P.cols petG := P.inv_cols_G
/-- The reverse transition has the same triple at the original row basis. -/
theorem rev_cols_G : P.rev.cols petG = P.rows petG := P.inv_rows_G

/-- Coefficient decomposition (from `Sec5A.PetData.red_coef`): `ι(H_{σi,τk}) / ι(u)^{patZ}` is a
unit with reduction `coef`. -/
theorem red_coef (i k : ZMod 7) :
    ‖ι (P.Q i k) / ι P.u ^ patZ (P.σ i) (P.τ k)‖ = 1 ∧
      red (ι (P.Q i k) / ι P.u ^ patZ (P.σ i) (P.τ k)) = P.coef i k :=
  PetData.red_coef ⟨P.r, P.u, P.σ, P.τ, fun _ => 1, P.hr, P.hu, P.hval, fun _ => one_ne_zero⟩
    (P.σ i) (P.τ k)

/-- Sizes of the row blocks: three, two, two. -/
theorem card_rows (X : Finset (ZMod 7)) : (P.rows X).card = X.card := by
  have : P.rows X = X.map P.σ.symm.toEmbedding := by
    ext i; simp [rows, Finset.mem_map_equiv]
  rw [this, Finset.card_map]

/-- Sizes of the column blocks: three, two, two. -/
theorem card_cols (X : Finset (ZMod 7)) : (P.cols X).card = X.card := by
  have : P.cols X = X.map P.τ.symm.toEmbedding := by
    ext i; simp [cols, Finset.mem_map_equiv]
  rw [this, Finset.card_map]

/-- The triple is the complement of the two pairs. -/
theorem cols_G_eq_compl : P.cols petG = Finset.univ \ (P.cols petA ∪ P.cols petD) := by
  ext k
  simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_union, not_or]
  have h1 := pet_groups (P.τ k)
  have h2 := pet_excl (P.τ k)
  tauto

end PetPar

/-- The three labels of the triple. -/
def g3 : Fin 3 → ZMod 7 := ![0, 1, 2]

/-- The leading `3 × 3` block: the submatrix of `petCoef ρ` on `G × G` (the reduction of `M` in §1
of part one of the four-base note). -/
noncomputable def blockG (ρ : k7) : Matrix (Fin 3) (Fin 3) k7 := (petCoef ρ).submatrix g3 g3

/-- §1 of part one of the four-base note: `det M = 1 + 3r` (an identity for `r³ = 1`, which also
holds after reduction). -/
theorem det_blockG {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) : (blockG ρ).det = 1 + 3 * ρ := by
  have h3 : ρ ^ 3 = 1 := by linear_combination (ρ - 1) * hρ
  rw [Matrix.det_fin_three]
  rw [show blockG ρ 0 0 = -1 from rfl, show blockG ρ 0 1 = ρ from rfl,
    show blockG ρ 0 2 = 1 from rfl, show blockG ρ 1 0 = ρ from rfl,
    show blockG ρ 1 1 = -ρ from rfl, show blockG ρ 1 2 = ρ ^ 2 from rfl,
    show blockG ρ 2 0 = 1 from rfl, show blockG ρ 2 1 = ρ ^ 2 from rfl,
    show blockG ρ 2 2 = -ρ ^ 2 from rfl]
  linear_combination (2 * ρ + 1) * h3

/-- §1 of part one of the four-base note: in the residue field `r` can only be four or two; in the
first case the `3 × 3` block is invertible, in the second it has rank two. -/
theorem isUnit_det_blockG_iff {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) :
    IsUnit (blockG ρ).det ↔ ρ = 4 := by
  rw [det_blockG hρ, isUnit_iff_ne_zero]
  rcases k7_cube_root hρ with h | h
  · subst h
    constructor
    · intro h'
      exfalso
      apply h'
      have h7 : ((7 : ℕ) : k7) = 0 := (k7_cast_eq_zero 7).2 dvd_rfl
      push_cast at h7
      linear_combination h7
    · intro h'
      exact absurd h' k7_two_ne_four
  · subst h
    refine ⟨fun _ => rfl, fun _ h' => ?_⟩
    have h13 : ((13 : ℕ) : k7) = 0 := by push_cast; linear_combination h'
    rw [k7_cast_eq_zero] at h13
    norm_num at h13

/-- The dephased matrix of the pair `a → b` is of Petrescu form:
`cross_{ij} = d₁_i H_r(u)_{σ i, τ j} d₂_j` (the output of Theorem P, with unimodular complex
phases `d`). -/
def IsPetForm (S : CompleteMUB) (a b : Fin 8) (P : PetPar) : Prop :=
  ∃ d₁ d₂ : ZMod 7 → ℂ, (∀ i, ‖d₁ i‖ = 1) ∧ (∀ j, ‖d₂ j‖ = 1) ∧
    ∀ i j, cross S a b i j = d₁ i * P.Q i j * d₂ j

/-- **Orientation** (§1 of part one of the four-base note, §5.2 of the main proof): the `P` edge
`a b` points `a → b` if the transition `a → b` has a Petrescu form whose leading `3 × 3` block is
invertible. -/
def orient (S : CompleteMUB) (a b : Fin 8) : Prop :=
  a ≠ b ∧ label S a b = .P ∧ ∃ P : PetPar, IsPetForm S a b P ∧ IsUnit (blockG P.ρ).det

/-- Theorem P provides a Petrescu form. -/
theorem exists_petForm (S : CompleteMUB) {a b : Fin 8} (hab : a ≠ b) (h : label S a b = .P) :
    ∃ P : PetPar, IsPetForm S a b P := by
  obtain ⟨r, u, σ, τ, d₁, d₂, hr, hu, hv, hd₁, hd₂, hH⟩ :=
    (cross_chad S hab).petrescu ((label_eq_P_iff S hab).1 h)
  exact ⟨⟨r, u, σ, τ, hr, hu, hv⟩, d₁, d₂, hd₁, hd₂, fun i j => hH i j⟩

/-- §1 of part one of the four-base note: the reverse transition is the transposed entrywise
inverse, with `r` replaced by `r⁻¹`. -/
theorem isPetForm_rev (S : CompleteMUB) {a b : Fin 8} (hab : a ≠ b) {P : PetPar}
    (h : IsPetForm S a b P) : IsPetForm S b a P.rev := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hH⟩ := h
  refine ⟨fun i => (d₂ i)⁻¹ * invFac P.r (P.τ i), fun j => invFac P.r (P.σ j) * (d₁ j)⁻¹,
    fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · rw [norm_mul, norm_inv, hd₂, norm_invFac P.hr]; norm_num
  · rw [norm_mul, norm_inv, hd₁, norm_invFac P.hr]; norm_num
  · have hrevQ : P.rev.Q i j = P.inv.Q j i := P.inv.T_Q j i
    have hQ := P.Q_inv j i
    rw [cross_swap S hab i j, hH j i, hrevQ, mul_inv, mul_inv, hQ]
    ring

/-- Totality of the orientation: every `P` edge has at least one direction (if `ρ = 2`, the
reverse transition has `ρ = 4`). -/
theorem orient_total (S : CompleteMUB) {a b : Fin 8} (hab : a ≠ b) (h : label S a b = .P) :
    orient S a b ∨ orient S b a := by
  obtain ⟨P, hP⟩ := exists_petForm S hab h
  rcases cube_root_red P.hr with h2 | h4
  · right
    refine ⟨hab.symm, by rw [label_symm]; exact h, P.rev, isPetForm_rev S hab hP, ?_⟩
    rw [isUnit_det_blockG_iff P.rev.ρ_cube, P.rev_ρ]
    change red (ι P.r) ^ 2 = 4
    rw [h2]
    exact k7_two_sq
  · left
    exact ⟨hab, h, P, hP, (isUnit_det_blockG_iff P.ρ_cube).2 h4⟩

/-- Extract a Petrescu form with `ρ = 4` from an orientation. -/
theorem orient_form {S : CompleteMUB} {a b : Fin 8} (h : orient S a b) :
    ∃ P : PetPar, IsPetForm S a b P ∧ P.ρ = 4 := by
  obtain ⟨-, -, P, hP, hdet⟩ := h
  exact ⟨P, hP, (isUnit_det_blockG_iff P.ρ_cube).1 hdet⟩

/-- The cube roots are distinct in the residue field: `ρ = 4` and `ρ' = 2` force `r' = r²` (§3 of
part four of the four-base note: the cube roots are distinct at 7, so the two characters have the
same orientation in the complex embedding as well). -/
theorem r_sq_of_ρ (P P' : PetPar) (h : P.ρ = 4) (h' : P'.ρ = 2) : P'.r = P.r ^ 2 := by
  have hr := P.hr
  have hr' := P'.hr
  have h3 : P.r ^ 3 = 1 := by linear_combination (P.r - 1) * hr
  have hf : (P'.r - P.r) * (P'.r - P.r ^ 2) = 0 := by
    linear_combination hr' - P'.r * hr + h3
  rcases mul_eq_zero.1 hf with h1 | h1
  · exfalso
    have e : P'.r = P.r := by linear_combination h1
    have : P'.ρ = P.ρ := by change red (ι P'.r) = red (ι P.r); rw [e]
    rw [h, h'] at this
    exact k7_two_ne_four this
  · linear_combination h1

/-! ## 2. The absolute-value obstruction for the complex three-point character (part two of the
four-base note, `notes/petrescu-character.md`)

This section consists entirely of statements about complex numbers; no 7-adic valuation is
involved. -/

section Character

variable (r : ℂ) (Z : ZMod 7 → ℂ)

/-- The constant coefficient of `Z = z 1 + x h + y h̄` on the triple (`h = (r, r², 1)`,
`h̄ = (r², r, 1)`). -/
noncomputable def chz : ℂ := (Z 0 + Z 1 + Z 2) / 3

/-- The coefficient of `Z` in the direction `h`. -/
noncomputable def chx : ℂ := (Z 0 * r ^ 2 + Z 1 * r + Z 2) / 3

/-- The coefficient of `Z` in the direction `h̄`. -/
noncomputable def chy : ℂ := (Z 0 * r + Z 1 * r ^ 2 + Z 2) / 3

/-- The `a` of the `A` part `(a + p, a - p)`. -/
noncomputable def cha : ℂ := (Z 3 + Z 4) / 2

/-- The `p` of the `A` part. -/
noncomputable def chp : ℂ := (Z 3 - Z 4) / 2

/-- The `d` of the `D` part `(d + q, d - q)`. -/
noncomputable def chd : ℂ := (Z 5 + Z 6) / 2

/-- The `q` of the `D` part. -/
noncomputable def chq : ℂ := (Z 5 - Z 6) / 2

/-- `3C = z + 6d + (z + 6a) r + 7 z r̄` (`r̄ = r²`). -/
noncomputable def chC : ℂ :=
  (chz Z + 6 * chd Z + (chz Z + 6 * cha Z) * r + 7 * chz Z * r ^ 2) / 3

/-- The character `h = (r, r², 1)` (set to one outside `G`; not used there). -/
noncomputable def chh (g : ZMod 7) : ℂ := if g = 0 then r else if g = 1 then r ^ 2 else 1

end Character

/-- `L = Q(u) diag(Z) conj(Q(v))` with `Q = petrescuMat` (the `L` of the lemma in part two of the
four-base note). -/
noncomputable def charL (r u v : ℂ) (Z : ZMod 7 → ℂ) (g g' : ZMod 7) : ℂ :=
  ∑ l, petrescuMat r u g l * Z l * starRingEnd ℂ (petrescuMat r v l g')

/-- The 49 entries of `petrescuMat` (evaluated entrywise). -/
private theorem s5c_pm (r u : ℂ) :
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
private theorem s5c_sum7 {M : Type*} [AddCommMonoid M] (F : ZMod 7 → M) :
    ∑ k, F k = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 :=
  Fin.sum_univ_seven F

/-- The conjugate of a primitive cube root of unity is its square. -/
private theorem s5c_conj_r {r : ℂ} (hr : r ^ 2 + r + 1 = 0) : starRingEnd ℂ r = r ^ 2 := by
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
private theorem s5c_rpow {r : ℂ} (hr : r ^ 2 + r + 1 = 0) :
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

private theorem s5c_nsq {w : ℂ} (h : Complex.normSq w = 7) : w * starRingEnd ℂ w = 7 := by
  rw [Complex.mul_conj, h]
  norm_num

private theorem s5c_mul_conj (w : ℂ) : (Complex.normSq w : ℂ) = w * starRingEnd ℂ w :=
  (Complex.mul_conj w).symm

set_option linter.unusedSimpArgs false in
/-- The three positions of `G × G` (`θ = h_i`, `θ h̄_j = r`): `L = C - xθ + 2ry θ̄`. -/
private theorem s5c_L_GG {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (Z : ZMod 7 → ℂ) :
    charL r u v Z 0 2 = chC r Z - chx r Z * r + 2 * r * chy r Z * r ^ 2 ∧
    charL r u v Z 1 0 = chC r Z - chx r Z * r ^ 2 + 2 * r * chy r Z * r ∧
    charL r u v Z 2 1 = chC r Z - chx r Z + 2 * r * chy r Z := by
  have hc := s5c_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5c_rpow hr
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5c_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5c_pm r v
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [charL, s5c_sum7]
    simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66, q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66, map_neg, map_one, map_pow, map_inv₀, hc]
    simp only [chC, chz, chx, chy, cha, chp, chd, chq]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf

set_option linter.unusedSimpArgs false in
/-- The two `A` rows on the `G` columns: `L = z - d + yφ + γ̄ x φ̄ ± (2upφ + (r² - r)q)` with
  `φ = h̄_j`, `γ̄ = 1 + 3r²`. -/
private theorem s5c_L_A {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (Z : ZMod 7 → ℂ) :
    charL r u v Z 3 0 = chz Z - chd Z + chy r Z * r ^ 2 + (1 + 3 * r ^ 2) * chx r Z * r +
      (2 * u * chp Z * r ^ 2 + (r ^ 2 - r) * chq Z) ∧
    charL r u v Z 4 0 = chz Z - chd Z + chy r Z * r ^ 2 + (1 + 3 * r ^ 2) * chx r Z * r -
      (2 * u * chp Z * r ^ 2 + (r ^ 2 - r) * chq Z) ∧
    charL r u v Z 3 1 = chz Z - chd Z + chy r Z * r + (1 + 3 * r ^ 2) * chx r Z * r ^ 2 +
      (2 * u * chp Z * r + (r ^ 2 - r) * chq Z) ∧
    charL r u v Z 4 1 = chz Z - chd Z + chy r Z * r + (1 + 3 * r ^ 2) * chx r Z * r ^ 2 -
      (2 * u * chp Z * r + (r ^ 2 - r) * chq Z) ∧
    charL r u v Z 3 2 = chz Z - chd Z + chy r Z + (1 + 3 * r ^ 2) * chx r Z +
      (2 * u * chp Z + (r ^ 2 - r) * chq Z) ∧
    charL r u v Z 4 2 = chz Z - chd Z + chy r Z + (1 + 3 * r ^ 2) * chx r Z -
      (2 * u * chp Z + (r ^ 2 - r) * chq Z) := by
  have hc := s5c_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5c_rpow hr
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5c_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5c_pm r v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [charL, s5c_sum7]
    simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66, q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66, map_neg, map_one, map_pow, map_inv₀, hc]
    simp only [chC, chz, chx, chy, cha, chp, chd, chq]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf

set_option linter.unusedSimpArgs false in
/-- The two `D` rows on the `G` columns: `L = (z - a)φ + x + γ̄ y φ̄ ± ((r² - r) p φ + 2u⁻¹ q)`. -/
private theorem s5c_L_D {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (Z : ZMod 7 → ℂ) :
    charL r u v Z 5 0 = (chz Z - cha Z) * r ^ 2 + chx r Z + (1 + 3 * r ^ 2) * chy r Z * r +
      ((r ^ 2 - r) * chp Z * r ^ 2 + 2 * u⁻¹ * chq Z) ∧
    charL r u v Z 6 0 = (chz Z - cha Z) * r ^ 2 + chx r Z + (1 + 3 * r ^ 2) * chy r Z * r -
      ((r ^ 2 - r) * chp Z * r ^ 2 + 2 * u⁻¹ * chq Z) ∧
    charL r u v Z 5 1 = (chz Z - cha Z) * r + chx r Z + (1 + 3 * r ^ 2) * chy r Z * r ^ 2 +
      ((r ^ 2 - r) * chp Z * r + 2 * u⁻¹ * chq Z) ∧
    charL r u v Z 6 1 = (chz Z - cha Z) * r + chx r Z + (1 + 3 * r ^ 2) * chy r Z * r ^ 2 -
      ((r ^ 2 - r) * chp Z * r + 2 * u⁻¹ * chq Z) ∧
    charL r u v Z 5 2 = (chz Z - cha Z) + chx r Z + (1 + 3 * r ^ 2) * chy r Z +
      ((r ^ 2 - r) * chp Z + 2 * u⁻¹ * chq Z) ∧
    charL r u v Z 6 2 = (chz Z - cha Z) + chx r Z + (1 + 3 * r ^ 2) * chy r Z -
      ((r ^ 2 - r) * chp Z + 2 * u⁻¹ * chq Z) := by
  have hc := s5c_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5c_rpow hr
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5c_pm r u
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66⟩ := s5c_pm r v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [charL, s5c_sum7]
    simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66, q00, q01, q02, q03, q04, q05, q06, q10, q11, q12, q13, q14, q15, q16, q20, q21, q22, q23, q24, q25, q26, q30, q31, q32, q33, q34, q35, q36, q40, q41, q42, q43, q44, q45, q46, q50, q51, q52, q53, q54, q55, q56, q60, q61, q62, q63, q64, q65, q66, map_neg, map_one, map_pow, map_inv₀, hc]
    simp only [chC, chz, chx, chy, cha, chp, chd, chq]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf

/-- First paragraph of the proof in `notes/petrescu-character.md`: `|z|² + |x|² + |y|² = 1` and
  `|a|² + |p|² = |d|² + |q|² = 1` (`1, h, h̄` are pairwise orthogonal of squared norm three). -/
private theorem s5c_char_norms {r : ℂ} (hr : r ^ 2 + r + 1 = 0) {Z : ZMod 7 → ℂ} (hZ : ∀ j, ‖Z j‖ = 1) :
    Complex.normSq (chz Z) + Complex.normSq (chx r Z) + Complex.normSq (chy r Z) = 1 ∧
      Complex.normSq (cha Z) + Complex.normSq (chp Z) = 1 ∧
      Complex.normSq (chd Z) + Complex.normSq (chq Z) = 1 := by
  have hc := s5c_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5c_rpow hr
  have n : ∀ j, Z j * starRingEnd ℂ (Z j) = 1 := fun j => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hZ j]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ofReal_injective <;> push_cast <;>
    simp only [s5c_mul_conj] <;> simp only [chz, chx, chy, cha, chp, chd, chq] <;>
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, hc]
  · linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 3 : ℂ) * n 0 + (1 / 3 : ℂ) * n 1 + (1 / 3 : ℂ) * n 2
  · linear_combination (1 / 2 : ℂ) * n 3 + (1 / 2 : ℂ) * n 4
  · linear_combination (1 / 2 : ℂ) * n 5 + (1 / 2 : ℂ) * n 6

/-- Equation (1): squared modulus seven at the six positions of `A × G` gives
`|z - d|² + |y|² + 7|x|² = 4|a|² + 3|d|²`. -/
private theorem s5c_eq1 {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ j, ‖Z j‖ = 1)
    (hL : ∀ i ∈ petA, ∀ j ∈ petG, Complex.normSq (charL r u v Z i j) = 7) :
    Complex.normSq (chz Z - chd Z) + Complex.normSq (chy r Z) + 7 * Complex.normSq (chx r Z) =
      4 * Complex.normSq (cha Z) + 3 * Complex.normSq (chd Z) := by
  have hc := s5c_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5c_rpow hr
  obtain ⟨-, hap, hdq⟩ := s5c_char_norms hr hZ
  have hap' : cha Z * starRingEnd ℂ (cha Z) + chp Z * starRingEnd ℂ (chp Z) = 1 := by
    simp only [Complex.mul_conj]; exact_mod_cast hap
  have hdq' : chd Z * starRingEnd ℂ (chd Z) + chq Z * starRingEnd ℂ (chq Z) = 1 := by
    simp only [Complex.mul_conj]; exact_mod_cast hdq
  have hu' : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  obtain ⟨f30, f40, f31, f41, f32, f42⟩ := s5c_L_A (u := u) (v := v) hr Z
  have E30 := s5c_nsq (hL 3 (by decide) 0 (by decide))
  have E40 := s5c_nsq (hL 4 (by decide) 0 (by decide))
  have E31 := s5c_nsq (hL 3 (by decide) 1 (by decide))
  have E41 := s5c_nsq (hL 4 (by decide) 1 (by decide))
  have E32 := s5c_nsq (hL 3 (by decide) 2 (by decide))
  have E42 := s5c_nsq (hL 4 (by decide) 2 (by decide))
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
  simp only [s5c_mul_conj, map_sub]
  linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 6 : ℂ) * (E30 + E40 + E31 + E41 + E32 + E42) -
    4 * chp Z * starRingEnd ℂ (chp Z) * hu' - 4 * hap' - 3 * hdq'

private theorem s5c_char_xy_ne {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ j, ‖Z j‖ = 1)
    (hL : ∀ i j, (i ∈ petA ∨ i ∈ petD) → j ∈ petG → Complex.normSq (charL r u v Z i j) = 7) :
    chx r Z ≠ 0 ∨ chy r Z ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨hx, hy⟩ := hcon
  have hc := s5c_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5c_rpow hr
  obtain ⟨hzxy, hap, hdq⟩ := s5c_char_norms hr hZ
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
  have h1 := s5c_eq1 hr hu hZ fun i hi j hj => hL i j (Or.inl hi) hj
  rw [hx, hy, Complex.normSq_zero, mul_zero, add_zero, add_zero] at h1
  obtain ⟨f30, f40, f31, f41, f32, f42⟩ := s5c_L_A (u := u) (v := v) hr Z
  have E30 := s5c_nsq (hL 3 0 (Or.inl (by decide)) (by decide))
  have E40 := s5c_nsq (hL 4 0 (Or.inl (by decide)) (by decide))
  have E31 := s5c_nsq (hL 3 1 (Or.inl (by decide)) (by decide))
  have E41 := s5c_nsq (hL 4 1 (Or.inl (by decide)) (by decide))
  have E32 := s5c_nsq (hL 3 2 (Or.inl (by decide)) (by decide))
  have E42 := s5c_nsq (hL 4 2 (Or.inl (by decide)) (by decide))
  rw [f30, hx, hy] at E30
  rw [f40, hx, hy] at E40
  rw [f31, hx, hy] at E31
  rw [f41, hx, hy] at E41
  rw [f32, hx, hy] at E32
  rw [f42, hx, hy] at E42
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero, hc]
    at E30 E40 E31 E41 E32 E42
  -- `|2upφ + (r² - r)q|` is constant on the three points, so `u p (r - r²) q̄ = 0`
  have hw : u * chp Z * ((r - r ^ 2) * starRingEnd ℂ (chq Z)) = 0 := by
    linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 12 : ℂ) *
      (r * (E30 + E40) + r ^ 2 * (E31 + E41) + (E32 + E42))
  have hpq : chp Z = 0 ∨ chq Z = 0 := by
    rcases mul_eq_zero.1 hw with h | h
    · exact Or.inl ((mul_eq_zero.1 h).resolve_left hu0)
    · exact Or.inr ((map_eq_zero _).1 ((mul_eq_zero.1 h).resolve_left hr0))
  have hz1 : ‖chz Z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hzxy
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 hzxy
  rcases hpq with hp | hq
  · -- `p = 0`: `|a| = 1` and `|z - d|² = 4 + 3|d|² > (1 + |d|)²`
    rw [hp, Complex.normSq_zero, add_zero] at hap
    rw [hap] at h1
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
    have ht : ‖chz Z - chd Z‖ ≤ 1 + ‖chd Z‖ := by
      have := norm_sub_le (chz Z) (chd Z); rw [hz1] at this; exact this
    have hd0 := norm_nonneg (chd Z)
    nlinarith [norm_nonneg (chz Z - chd Z), sq_nonneg (‖chd Z‖ - 1 / 2)]
  · -- `q = 0`: the `D` rows give `|z - a|² + 3|p|² = 7`
    rw [hq, Complex.normSq_zero, add_zero] at hdq
    obtain ⟨-, -, -, -, f52, f62⟩ := s5c_L_D (u := u) (v := v) hr Z
    have E52 := s5c_nsq (hL 5 2 (Or.inr (by decide)) (by decide))
    have E62 := s5c_nsq (hL 6 2 (Or.inr (by decide)) (by decide))
    rw [f52, hx, hy, hq] at E52
    rw [f62, hx, hy, hq] at E62
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero,
      map_inv₀, hc] at E52 E62
    have h2 : Complex.normSq (chz Z - cha Z) + 3 * Complex.normSq (chp Z) = 7 := by
      apply Complex.ofReal_injective
      push_cast
      simp only [s5c_mul_conj, map_sub]
      linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 2 : ℂ) * (E52 + E62)
    have h3 : Complex.normSq (chz Z - cha Z) = 4 + 3 * Complex.normSq (cha Z) := by linarith
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h3
    have ht : ‖chz Z - cha Z‖ ≤ 1 + ‖cha Z‖ := by
      have := norm_sub_le (chz Z) (cha Z); rw [hz1] at this; exact this
    have ha0 := norm_nonneg (cha Z)
    nlinarith [norm_nonneg (chz Z - cha Z), sq_nonneg (‖cha Z‖ - 1 / 2)]

/-- `notes/petrescu-character.md`: at the three positions of `G × G`, `L = C + Uθ + Vθ̄`
  (`U = -x`, `V = 2ry`); constant squared modulus seven gives `|C|² + |x|² + 4|y|² = 7` and
  `U C̄ + C V̄ + V Ū = 0` (the coefficient of the linear term in `θ` vanishes). -/
private theorem s5c_char_GG {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ j, ‖Z j‖ = 1)
    (hL : ∀ i ∈ petG, ∀ j ∈ petG, Complex.normSq (charL r u v Z i j) = 7) :
    Complex.normSq (chC r Z) + Complex.normSq (chx r Z) + 4 * Complex.normSq (chy r Z) = 7 ∧
      -chx r Z * starRingEnd ℂ (chC r Z) + chC r Z * starRingEnd ℂ (2 * r * chy r Z) +
        2 * r * chy r Z * starRingEnd ℂ (-chx r Z) = 0 := by
  have hc := s5c_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5c_rpow hr
  obtain ⟨f02, f10, f21⟩ := s5c_L_GG (u := u) (v := v) hr Z
  have E02 := s5c_nsq (hL 0 (by decide) 2 (by decide))
  have E10 := s5c_nsq (hL 1 (by decide) 0 (by decide))
  have E21 := s5c_nsq (hL 2 (by decide) 1 (by decide))
  rw [f02] at E02
  rw [f10] at E10
  rw [f21] at E21
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hc] at E02 E10 E21
  refine ⟨?_, ?_⟩
  · apply Complex.ofReal_injective
    push_cast
    simp only [s5c_mul_conj]
    linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 3 : ℂ) * (E02 + E10 + E21)
  · simp only [map_mul, map_neg, map_ofNat, hc]
    linear_combination (norm := (ring_nf; try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; try ring_nf)) (1 / 3 : ℂ) * (r ^ 2 * E02 + r * E10 + E21)

/-- Transposition: `charL r v u (conj ∘ Z) i j = conj (charL r u v Z j i)` (`petrescuMat` is
symmetric). -/
private theorem s5c_charL_T (r u v : ℂ) (Z : ZMod 7 → ℂ) (i j : ZMod 7) :
    charL r v u (fun k => starRingEnd ℂ (Z k)) i j = starRingEnd ℂ (charL r u v Z j i) := by
  rw [charL, charL, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, Complex.conj_conj, petrescuMat_symm r v i k, petrescuMat_symm r u k j]
  ring

/-- First paragraph of the proof in part two: the Parseval identities of the three decompositions,
`|z|² + |x|² + |y|² = 1` and `|a|² + |p|² = |d|² + |q|² = 1`. -/
theorem ch_parseval {r : ℂ} (hr : r ^ 2 + r + 1 = 0) {Z : ZMod 7 → ℂ} (hZ : ∀ l, ‖Z l‖ = 1) :
    ‖chz Z‖ ^ 2 + ‖chx r Z‖ ^ 2 + ‖chy r Z‖ ^ 2 = 1 ∧ ‖cha Z‖ ^ 2 + ‖chp Z‖ ^ 2 = 1 ∧
      ‖chd Z‖ ^ 2 + ‖chq Z‖ ^ 2 = 1 := by
  obtain ⟨h1, h2, h3⟩ := s5c_char_norms hr hZ
  simp only [Complex.normSq_eq_norm_sq] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Part two: using `M1 = h`, `M h̄ = 1`, `Mh = γ h̄`, the two `A` rows of `L` in column `j` are
`z - d + yφ + γ̄ x φ̄ ± (2upφ + (r² - r)q)`, where `φ = h̄_j` and `γ = 1 + 3r` (an algebraic
identity). -/
theorem ch_A_rows {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (Z : ZMod 7 → ℂ) {j : ZMod 7}
    (hj : j ∈ petG) :
    charL r u v Z 3 j = chz Z - chd Z + chy r Z * starRingEnd ℂ (chh r j) +
        starRingEnd ℂ (1 + 3 * r) * chx r Z * chh r j +
        (2 * u * chp Z * starRingEnd ℂ (chh r j) + (r ^ 2 - r) * chq Z) ∧
      charL r u v Z 4 j = chz Z - chd Z + chy r Z * starRingEnd ℂ (chh r j) +
        starRingEnd ℂ (1 + 3 * r) * chx r Z * chh r j -
        (2 * u * chp Z * starRingEnd ℂ (chh r j) + (r ^ 2 - r) * chq Z) := by
  have hc := s5c_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5c_rpow hr
  obtain ⟨f30, f40, f31, f41, f32, f42⟩ := s5c_L_A (u := u) (v := v) hr Z
  have hγ : starRingEnd ℂ (1 + 3 * r) = 1 + 3 * r ^ 2 := by
    simp only [map_add, map_one, map_mul, map_ofNat, hc]
  have hj' : ∀ j ∈ petG, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hj' j hj with rfl | rfl | rfl
  · have e1 : chh r 0 = r := rfl
    rw [hγ, e1, hc, f30, f40]
    exact ⟨by ring, by ring⟩
  · have e1 : chh r 1 = r ^ 2 := rfl
    have e2 : starRingEnd ℂ (r ^ 2) = r := by rw [map_pow, hc]; linear_combination r4
    rw [hγ, e1, e2, f31, f41]
    exact ⟨by ring, by ring⟩
  · have e1 : chh r 2 = 1 := rfl
    rw [hγ, e1, map_one, f32, f42]
    exact ⟨by ring, by ring⟩

/-- Equation (1) of part two: averaging the squared moduli over the two `A` rows and then over `φ`,
using `|γ|² = 7`, gives `|z - d|² + |y|² + 7|x|² = 4|a|² + 3|d|²` (from `ch_A_rows` and
`ch_parseval`). -/
theorem ch_eq1 {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ l, ‖Z l‖ = 1)
    (hL : ∀ g g', (g ∈ petG ∨ g' ∈ petG) → ‖charL r u v Z g g'‖ ^ 2 = 7) :
    ‖chz Z - chd Z‖ ^ 2 + ‖chy r Z‖ ^ 2 + 7 * ‖chx r Z‖ ^ 2 =
      4 * ‖cha Z‖ ^ 2 + 3 * ‖chd Z‖ ^ 2 := by
  have h := s5c_eq1 (v := v) hr hu hZ fun i _ j hj => by
    rw [Complex.normSq_eq_norm_sq]; exact hL i j (Or.inr hj)
  simp only [Complex.normSq_eq_norm_sq] at h
  exact h

/-- Part two: transposing `L` exchanges the two factors and leaves the common phase unchanged;
expanding along the new character `h̄` exchanges `x, y`. Averaging likewise at the positions
`(G, A)` gives `|z - d|² + |x|² + 7|y|² = 4|a|² + 3|d|²`. -/
theorem ch_eq1_T {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ l, ‖Z l‖ = 1)
    (hL : ∀ g g', (g ∈ petG ∨ g' ∈ petG) → ‖charL r u v Z g g'‖ ^ 2 = 7) :
    ‖chz Z - chd Z‖ ^ 2 + ‖chx r Z‖ ^ 2 + 7 * ‖chy r Z‖ ^ 2 =
      4 * ‖cha Z‖ ^ 2 + 3 * ‖chd Z‖ ^ 2 := by
  have hc := s5c_conj_r hr
  obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := s5c_rpow hr
  set Z' : ZMod 7 → ℂ := fun k => starRingEnd ℂ (Z k) with hZ'
  have hZ'n : ∀ j, ‖Z' j‖ = 1 := fun j => by rw [hZ', Complex.norm_conj, hZ j]
  have h2 := s5c_eq1 (u := v) (v := u) hr hv hZ'n fun i _ j hj => by
    rw [hZ', s5c_charL_T, Complex.normSq_conj, Complex.normSq_eq_norm_sq]
    exact hL j i (Or.inl hj)
  have ez : chz Z' = starRingEnd ℂ (chz Z) := by
    simp only [hZ', chz, map_add, map_div₀, map_ofNat]
  have ed : chd Z' = starRingEnd ℂ (chd Z) := by
    simp only [hZ', chd, map_add, map_div₀, map_ofNat]
  have ea : cha Z' = starRingEnd ℂ (cha Z) := by
    simp only [hZ', cha, map_add, map_div₀, map_ofNat]
  have ex : chx r Z' = starRingEnd ℂ (chy r Z) := by
    simp only [hZ', chx, chy, map_add, map_mul, map_div₀, map_pow, map_ofNat, hc]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf
  have ey : chy r Z' = starRingEnd ℂ (chx r Z) := by
    simp only [hZ', chx, chy, map_add, map_mul, map_div₀, map_pow, map_ofNat, hc]
    ring_nf
    try simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    try ring_nf
  rw [ez, ed, ea, ex, ey, ← map_sub, Complex.normSq_conj, Complex.normSq_conj,
    Complex.normSq_conj, Complex.normSq_conj, Complex.normSq_conj] at h2
  simp only [Complex.normSq_eq_norm_sq] at h2
  linarith

/-- Part two: if `x = y = 0`, then `|2upφ + (r² - r)q|` is constant on the three points, so
`pq = 0`. If `p = 0`, then `|a| = 1`, and `4 + 3|d|² > (1 + |d|)²` violates (1). If `q = 0`, the
same average over the two `D` rows gives `|z - a|² = 4 + 3|a|²`, which is equally impossible. -/
theorem ch_xy_zero {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ l, ‖Z l‖ = 1)
    (hL : ∀ g g', (g ∈ petG ∨ g' ∈ petG) → ‖charL r u v Z g g'‖ ^ 2 = 7)
    (hx : chx r Z = 0) (hy : chy r Z = 0) : False := by
  rcases s5c_char_xy_ne hr hu hv hZ (fun i j _ hj => by
      rw [Complex.normSq_eq_norm_sq]; exact hL i j (Or.inr hj)) with h | h
  · exact h hx
  · exact h hy

/-- Part two: at the three positions of `G × G` with `θ = h_i`, `θ h̄_j = r`, the entries are
`C - xθ + 2ry θ̄`. Constant squared modulus seven gives `|C|² + 5|x|² = 7` (using `|x| = |y|`) and
`U C̄ + C V̄ + V Ū = 0` with `U = -x`, `V = 2ry`. -/
theorem ch_GG {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ l, ‖Z l‖ = 1)
    (hL : ∀ g g', (g ∈ petG ∨ g' ∈ petG) → ‖charL r u v Z g g'‖ ^ 2 = 7)
    (hxy : ‖chx r Z‖ = ‖chy r Z‖) :
    ‖chC r Z‖ ^ 2 + 5 * ‖chx r Z‖ ^ 2 = 7 ∧
      -chx r Z * starRingEnd ℂ (chC r Z) + chC r Z * starRingEnd ℂ (2 * r * chy r Z) +
        2 * r * chy r Z * starRingEnd ℂ (-chx r Z) = 0 := by
  obtain ⟨h1, h2⟩ := s5c_char_GG hr hu hv hZ (fun i hi j _ => by
    rw [Complex.normSq_eq_norm_sq]; exact hL i j (Or.inl hi))
  refine ⟨?_, h2⟩
  simp only [Complex.normSq_eq_norm_sq] at h1
  rw [← hxy] at h1
  linarith

/-- **Complex absolute-value bound** (end of part two of the four-base note; §5.2 of the main
proof, the bound `7 ≤ 9|x|² ≤ 9/2` of part two): if `|C|² + 5|x|² = 7`, `U C̄ + C V̄ + V Ū = 0`
(`U = -x`, `V = 2ry`, `|r| = 1`), `|x| = |y|`, `|x|² + |y|² ≤ 1` and `x ≠ 0`, then the reverse
triangle inequality gives `|C||x| ≤ 2|x|²`, hence `7 ≤ 9|x|² ≤ 9/2`. -/
theorem modulus_bound {C x y r : ℂ} (hr : ‖r‖ = 1) (hx : x ≠ 0) (hxy : ‖x‖ = ‖y‖)
    (hsum : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1) (hC : ‖C‖ ^ 2 + 5 * ‖x‖ ^ 2 = 7)
    (hrel : -x * starRingEnd ℂ C + C * starRingEnd ℂ (2 * r * y) +
      2 * r * y * starRingEnd ℂ (-x) = 0) :
    7 ≤ 9 * ‖x‖ ^ 2 ∧ 9 * ‖x‖ ^ 2 ≤ 9 / 2 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hCn := norm_nonneg C
  have h1 : C * starRingEnd ℂ (2 * r * y) =
      -(-x * starRingEnd ℂ C + 2 * r * y * starRingEnd ℂ (-x)) := by
    linear_combination hrel
  have hn1 : ‖C * starRingEnd ℂ (2 * r * y)‖ = ‖x‖ * (2 * ‖C‖) := by
    simp only [norm_mul, RCLike.norm_conj, hr, ← hxy, Complex.norm_ofNat]
    ring
  have hn2 : ‖-x * starRingEnd ℂ C + 2 * r * y * starRingEnd ℂ (-x)‖ ≤
      ‖x‖ * (‖C‖ + 2 * ‖x‖) := by
    calc _ ≤ ‖-x * starRingEnd ℂ C‖ + ‖2 * r * y * starRingEnd ℂ (-x)‖ := norm_add_le _ _
      _ = ‖x‖ * (‖C‖ + 2 * ‖x‖) := by
        simp only [norm_mul, norm_neg, RCLike.norm_conj, hr, ← hxy, Complex.norm_ofNat]
        ring
  have h3 : ‖x‖ * (2 * ‖C‖) ≤ ‖x‖ * (‖C‖ + 2 * ‖x‖) := by
    rw [← hn1, h1, norm_neg]
    exact hn2
  have h4 : 2 * ‖C‖ ≤ ‖C‖ + 2 * ‖x‖ := le_of_mul_le_mul_left h3 hxpos
  rw [← hxy] at hsum
  constructor
  · nlinarith
  · linarith

/-- **Three-point character lemma** (part two of the four-base note,
`notes/petrescu-character.md`): `L = Q(u) diag(Z) conj(Q(v))` cannot have squared modulus seven at
every position with at least one index in `G`. Assembly: equation (1) and its transpose give
`|x| = |y|`; `x = y = 0` is excluded by `ch_xy_zero`; otherwise `ch_GG` and `modulus_bound` give
`7 ≤ 9/2`. -/
theorem char_lemma {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Z : ZMod 7 → ℂ} (hZ : ∀ l, ‖Z l‖ = 1)
    (hL : ∀ g g', (g ∈ petG ∨ g' ∈ petG) → ‖charL r u v Z g g'‖ ^ 2 = 7) : False := by
  have h1 := ch_eq1 hr hu hv hZ hL
  have h2 := ch_eq1_T hr hu hv hZ hL
  have hsq : ‖chx r Z‖ ^ 2 = ‖chy r Z‖ ^ 2 := by linarith
  have hxy : ‖chx r Z‖ = ‖chy r Z‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  by_cases hx : chx r Z = 0
  · have hy : chy r Z = 0 := by
      rw [hx, norm_zero] at hxy
      exact norm_eq_zero.1 hxy.symm
    exact ch_xy_zero hr hu hv hZ hL hx hy
  · obtain ⟨hC, hrel⟩ := ch_GG hr hu hv hZ hL hxy
    obtain ⟨hp, -, -⟩ := ch_parseval hr hZ
    have hsum : ‖chx r Z‖ ^ 2 + ‖chy r Z‖ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖chz Z‖]
    obtain ⟨h7, h9⟩ := modulus_bound (norm_cube_root hr) hx hxy hsum hC hrel
    linarith

/-! ## 3. The data at a common vertex (§§2–3 of part one and §1 of part three of the four-base
note) -/

/-! ### 3.0 Private auxiliary lemmas: valuations, reductions and unit parts -/

/-- The valuation of an integer power. -/
private theorem s5c_val_zpow {x : ℂ_[7]} (hx : x ≠ 0) (n : ℤ) : val (x ^ n) = n * val x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, val_pow hx]; norm_cast
  · rw [_root_.zpow_neg, zpow_natCast, val_inv, val_pow hx]; push_cast; ring

private theorem s5c_norm_one_iff_val {x a : ℂ_[7]} (hx : x ≠ 0) (ha : a ≠ 0) :
    ‖x / a‖ = 1 ↔ val x = val a := by
  rw [← val_eq_zero_iff (div_ne_zero hx ha), val_div hx ha, sub_eq_zero]

private theorem s5c_red_ne_iff {x : ℂ_[7]} (hx : ‖x‖ ≤ 1) : red x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, red_eq_zero_iff hx, not_lt]
  exact ⟨fun h => le_antisymm hx h, fun h => h.ge⟩

private theorem s5c_red_div {x y : ℂ_[7]} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x / y‖ = 1 ∧ red (x / y) = red x / red y := by
  refine ⟨by rw [norm_div, hx, hy, div_one], ?_⟩
  rw [div_eq_mul_inv, red_mul hx.le (by rw [norm_inv, hy, inv_one]), red_inv hy, div_eq_mul_inv]

private theorem s5c_inv_eq_conj {w : ℂ} (hw : ‖w‖ = 1) : w⁻¹ = starRingEnd ℂ w := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]; simp

private theorem s5c_seven_ne : (7 : ℂ_[7]) ≠ 0 := by
  have h := val_seven
  intro h0
  rw [h0] at h
  unfold val at h
  simp at h

/-- The unit part of an entry after removing the parameter power. -/
private noncomputable def s5c_U (P : PetPar) (i k : ZMod 7) : ℂ_[7] :=
  ι (P.Q i k) / ι P.u ^ patZ (P.σ i) (P.τ k)

private theorem s5c_U_norm (P : PetPar) (i k : ZMod 7) : ‖s5c_U P i k‖ = 1 := (P.red_coef i k).1

private theorem s5c_U_red (P : PetPar) (i k : ZMod 7) : red (s5c_U P i k) = P.coef i k :=
  (P.red_coef i k).2

private theorem s5c_ιu_ne (P : PetPar) : ι P.u ≠ 0 := (map_ne_zero ι).2 P.u_ne_zero

private theorem s5c_U_ne (P : PetPar) (i k : ZMod 7) : s5c_U P i k ≠ 0 := fun h => by
  have := s5c_U_norm P i k
  rw [h, norm_zero] at this
  exact zero_ne_one this

private theorem s5c_ιQ (P : PetPar) (i k : ZMod 7) :
    ι (P.Q i k) = ι P.u ^ patZ (P.σ i) (P.τ k) * s5c_U P i k := by
  have := zpow_ne_zero (patZ (P.σ i) (P.τ k)) (s5c_ιu_ne P)
  unfold s5c_U
  field_simp

private theorem s5c_val_Q (P : PetPar) (i k : ZMod 7) :
    val (ι (P.Q i k)) = P.par * patZ (P.σ i) (P.τ k) := by
  rw [s5c_ιQ, val_mul (zpow_ne_zero _ (s5c_ιu_ne P)) (s5c_U_ne P i k), s5c_val_zpow (s5c_ιu_ne P),
    (val_eq_zero_iff (s5c_U_ne P i k)).2 (s5c_U_norm P i k)]
  unfold PetPar.par
  ring

private theorem s5c_petCoefZ_ne : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ i k : ZMod 7,
    petCoefZ ρ₀ i k ≠ 0 := by
  intro ρ₀ hρ i k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
  rcases hρ with rfl | rfl <;> fin_cases i <;> fin_cases k <;> decide

private theorem s5c_rho_cast {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) :
    ∃ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ZMod.castHom (dvd_refl 7) k7 ρ₀ = ρ := by
  rcases k7_cube_root hρ with h | h
  · exact ⟨2, by decide, by rw [h]; exact map_ofNat _ 2⟩
  · exact ⟨4, by decide, by rw [h]; exact map_ofNat _ 4⟩

private theorem s5c_petCoef_ne {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) (i k : ZMod 7) :
    petCoef ρ i k ≠ 0 := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast, Matrix.map_apply, map_ne_zero]
  exact s5c_petCoefZ_ne ρ₀ hρ₀ i k

/-- Finite check: if the residual coefficients of two rows are proportional on three columns and
the difference of parameter powers is constant, the two rows both lie in `A` or both lie in `D`. -/
private theorem s5c_pair3Z : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ g g' t₀ : ZMod 7, g ≠ g' →
    ∀ c : ZMod 7, 3 ≤ (Finset.univ.filter fun t => petCoefZ ρ₀ g' t = c * petCoefZ ρ₀ g t ∧
      patZ g t - patZ g' t = patZ g t₀ - patZ g' t₀).card →
    (g ∈ petA ∧ g' ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD) := by
  decide

/-- Finite check: the difference of the parameter powers of two rows takes at most two values
(zero and one fixed value). -/
private theorem s5c_patdiff : ∀ g g' t : ZMod 7, patZ g t - patZ g' t = 0 ∨
    patZ g t - patZ g' t =
      (if patZ g 3 - patZ g' 3 ≠ 0 then patZ g 3 - patZ g' 3 else patZ g 5 - patZ g' 5) := by
  decide

/-- Finite check: `invPerm` swaps `A, D`, which negates the parameter powers. -/
private theorem s5c_patZ_inv : ∀ g k : ZMod 7, patZ (invPerm g) (invPerm k) = -patZ g k := by
  decide

private theorem s5c_norm_ι_invFac {r : ℂ} (hr : r ^ 2 + r + 1 = 0) (g : ZMod 7) :
    ‖ι (invFac r g)‖ = 1 := by
  unfold invFac
  split_ifs
  · rw [map_pow, norm_pow, norm_ι_cube_root hr, one_pow]
  · exact norm_ι_cube_root hr
  · rw [map_one, norm_one]

private theorem s5c_val_ι_invFac {r : ℂ} (hr : r ^ 2 + r + 1 = 0) (g : ZMod 7) :
    val (ι (invFac r g)) = 0 :=
  (val_eq_zero_iff ((map_ne_zero ι).2 (invFac_ne_zero hr g))).2 (s5c_norm_ι_invFac hr g)

private theorem s5c_mem_cols {P : PetPar} {X : Finset (ZMod 7)} {k : ZMod 7} :
    k ∈ P.cols X ↔ P.τ k ∈ X := by
  simp [PetPar.cols]

private theorem s5c_mem_rows {P : PetPar} {X : Finset (ZMod 7)} {i : ZMod 7} :
    i ∈ P.rows X ↔ P.σ i ∈ X := by
  simp [PetPar.rows]

private theorem s5c_cols_cases (P : PetPar) (k : ZMod 7) :
    k ∈ P.cols petG ∨ k ∈ P.cols petA ∨ k ∈ P.cols petD := by
  simp only [s5c_mem_cols]; exact pet_groups _

private theorem s5c_cols_GA (P : PetPar) {k : ZMod 7} (h1 : k ∈ P.cols petG)
    (h2 : k ∈ P.cols petA) : False := by
  rw [s5c_mem_cols] at h1 h2; exact (pet_excl _).1 ⟨h1, h2⟩

private theorem s5c_cols_GD (P : PetPar) {k : ZMod 7} (h1 : k ∈ P.cols petG)
    (h2 : k ∈ P.cols petD) : False := by
  rw [s5c_mem_cols] at h1 h2; exact (pet_excl _).2.1 ⟨h1, h2⟩

private theorem s5c_cols_AD (P : PetPar) {k : ZMod 7} (h1 : k ∈ P.cols petA)
    (h2 : k ∈ P.cols petD) : False := by
  rw [s5c_mem_cols] at h1 h2; exact (pet_excl _).2.2 ⟨h1, h2⟩

private theorem s5c_card_cols_A (P : PetPar) : (P.cols petA).card = 2 := by
  rw [P.card_cols]; rfl

private theorem s5c_card_rows_A (P : PetPar) : (P.rows petA).card = 2 := by
  rw [P.card_rows]; rfl

private theorem s5c_card_cols_D (P : PetPar) : (P.cols petD).card = 2 := by
  rw [P.card_cols]; rfl

private theorem s5c_card_rows_G (P : PetPar) : (P.rows petG).card = 3 := by
  rw [P.card_rows]; rfl

private theorem s5c_card_cols_G (P : PetPar) : (P.cols petG).card = 3 := by
  rw [P.card_cols]; rfl

private theorem s5c_vmax_eq {x : ZMod 7 → ℂ_[7]} {M : ℝ} (h1 : ∀ j, val (x j) ≤ M)
    (h2 : ∃ j, val (x j) = M) : vmax x = M := by
  obtain ⟨j0, hj0⟩ := h2
  exact le_antisymm (Finset.sup'_le _ _ fun j _ => h1 j) (hj0 ▸ val_le_vmax x j0)

private theorem s5c_vmin_eq {x : ZMod 7 → ℂ_[7]} {M : ℝ} (h1 : ∀ j, M ≤ val (x j))
    (h2 : ∃ j, val (x j) = M) : vmin x = M := by
  obtain ⟨j0, hj0⟩ := h2
  exact le_antisymm (hj0 ▸ vmin_le_val x j0) (Finset.le_inf' _ _ fun j _ => h1 j)

private theorem s5c_patZ_G : ∀ g ∈ petG, ∀ k : ZMod 7, patZ g k = 0 := by decide

private theorem s5c_patZ_A : ∀ g ∈ petA, ∀ k : ZMod 7,
    patZ g k = if k ∈ petA then 1 else 0 := by decide

/-- Two rows of the same pair agree on the columns of the triple (finite check). -/
private theorem s5c_pair_G (r u : ℂ) {g g' t : ZMod 7}
    (hg : (g ∈ petA ∧ g' ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD)) (ht : t ∈ petG) :
    petrescuMat r u g t = petrescuMat r u g' t := by
  have hA : ∀ g ∈ petA, g = 3 ∨ g = 4 := by decide
  have hD : ∀ g ∈ petD, g = 5 ∨ g = 6 := by decide
  have hG : ∀ t ∈ petG, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5c_pm r u
  rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hA g h1 with rfl | rfl <;> rcases hA g' h2 with rfl | rfl <;>
      rcases hG t ht with rfl | rfl | rfl <;> simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66]
  · rcases hD g h1 with rfl | rfl <;> rcases hD g' h2 with rfl | rfl <;>
      rcases hG t ht with rfl | rfl | rfl <;> simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66]

/-- A `2 × 2` block of a pair times a pair is a scalar multiple of `E` or `N` (finite check). -/
private theorem s5c_block {r u : ℂ} (hr : r ^ 2 + r + 1 = 0) {g g' t t' : ZMod 7}
    (hg : (g ∈ petA ∧ g' ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD)) (hgg : g ≠ g')
    (ht : (t ∈ petA ∧ t' ∈ petA) ∨ (t ∈ petD ∧ t' ∈ petD)) (htt : t ≠ t') :
    ∃ ω : ℂ, (ω = -1 ∨ ω = r ∨ ω = r ^ 2) ∧
      petrescuMat r u g t' = ω * petrescuMat r u g t ∧
      petrescuMat r u g' t = ω * petrescuMat r u g t ∧
      petrescuMat r u g' t' = petrescuMat r u g t := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have hA : ∀ g ∈ petA, g = 3 ∨ g = 4 := by decide
  have hD : ∀ g ∈ petD, g = 5 ∨ g = 6 := by decide
  have hgs : g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by
    rcases hg with ⟨h1, -⟩ | ⟨h1, -⟩
    · rcases hA g h1 with h | h <;> simp [h]
    · rcases hD g h1 with h | h <;> simp [h]
  have hgs' : g' = 3 ∨ g' = 4 ∨ g' = 5 ∨ g' = 6 := by
    rcases hg with ⟨-, h1⟩ | ⟨-, h1⟩
    · rcases hA g' h1 with h | h <;> simp [h]
    · rcases hD g' h1 with h | h <;> simp [h]
  have hts : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by
    rcases ht with ⟨h1, -⟩ | ⟨h1, -⟩
    · rcases hA t h1 with h | h <;> simp [h]
    · rcases hD t h1 with h | h <;> simp [h]
  have hts' : t' = 3 ∨ t' = 4 ∨ t' = 5 ∨ t' = 6 := by
    rcases ht with ⟨-, h1⟩ | ⟨-, h1⟩
    · rcases hA t' h1 with h | h <;> simp [h]
    · rcases hD t' h1 with h | h <;> simp [h]
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5c_pm r u
  rcases hgs with rfl | rfl | rfl | rfl <;> rcases hgs' with rfl | rfl | rfl | rfl <;>
    rcases hts with rfl | rfl | rfl | rfl <;> rcases hts' with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hgg
    | exact absurd rfl htt
    | (exfalso; revert hg; decide)
    | (exfalso; revert ht; decide)
    | (refine ⟨-1, Or.inl rfl, ?_, ?_, ?_⟩ <;> simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66] <;> ring1)
    | (refine ⟨r, Or.inr (Or.inl rfl), ?_, ?_, ?_⟩ <;> simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66] <;> ring1)
    | (refine ⟨r ^ 2, Or.inr (Or.inr rfl), ?_, ?_, ?_⟩ <;> simp only [p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66] <;>
        linear_combination (-r) * h3)

private theorem s5c_k7_two_ne' : (2 : k7) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : k7) = 0 := by exact_mod_cast h
  rw [k7_cast_eq_zero] at this
  norm_num at this

private theorem s5c_k7_three_ne : (3 : k7) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : k7) = 0 := by exact_mod_cast h
  rw [k7_cast_eq_zero] at this
  norm_num at this

/-- A sixth root `ω ∈ {-1, r, r²}` is not one in the residue field. -/
private theorem s5c_omega_red {r ω : ℂ} (hr : r ^ 2 + r + 1 = 0) (hω : ω = -1 ∨ ω = r ∨ ω = r ^ 2) :
    ‖ι ω‖ = 1 ∧ red (ι ω) ≠ 1 := by
  have hn := norm_ι_cube_root hr
  have h2 : (2 : k7) ≠ 1 := fun h => one_ne_zero (by linear_combination h)
  have h4 : (4 : k7) ≠ 1 := fun h => s5c_k7_three_ne (by linear_combination h)
  rcases hω with rfl | rfl | rfl
  · refine ⟨by rw [map_neg, map_one, norm_neg, norm_one], ?_⟩
    rw [map_neg, map_one, red_neg (by rw [norm_one]), red_one]
    intro h
    exact s5c_k7_two_ne' (by linear_combination -h)
  · refine ⟨hn, ?_⟩
    rcases cube_root_red hr with h | h <;> rw [h]
    · exact h2
    · exact h4
  · refine ⟨by rw [map_pow, norm_pow, hn, one_pow], ?_⟩
    rw [map_pow, red_pow hn.le]
    rcases cube_root_red hr with h | h <;> rw [h]
    · rw [k7_two_sq]; exact h4
    · rw [k7_four_sq]; exact h2

private theorem s5c_red_add4 {x1 x2 x3 x4 : ℂ_[7]} (h1 : ‖x1‖ ≤ 1) (h2 : ‖x2‖ ≤ 1)
    (h3 : ‖x3‖ ≤ 1) (h4 : ‖x4‖ ≤ 1) :
    red x1 + red x2 + red x3 + red x4 = red (x1 + x2 + x3 + x4) := by
  have s1 : ‖x1 + x2‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have s2 : ‖x1 + x2 + x3‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le s1 h3)
  rw [red_add s2 h4, red_add s1 h3, red_add h1 h2]

/-- The product sums of the two incident tables at the common vertex (§3 of part one of the
four-base note): `F i k = ∑ⱼ z_j P1(i,j) P2(k,j) = fr_i fc_k P3(i,k)`, `|fr_i fc_k|² = 7`.
(The `R` of the note is `F`; `R' = ∑ⱼ (z_j P1 P2)⁻¹ = conj F`, so `R R' = 7` is `|F|² = 7`.) -/
structure VConf where
  P1 : PetPar
  P2 : PetPar
  P3 : PetPar
  z : ZMod 7 → ℂ
  fr : ZMod 7 → ℂ
  fc : ZMod 7 → ℂ
  hz : ∀ j, ‖z j‖ = 1
  hfrc : ∀ i k, ‖fr i * fc k‖ ^ 2 = 7
  sumF : ∀ i k, ∑ j, z j * P1.Q i j * P2.Q k j = fr i * fc k * P3.Q i k

/-- Two Petrescu labels lie in the same block. -/
def SameGrp (g g' : ZMod 7) : Prop :=
  (g ∈ petG ∧ g' ∈ petG) ∨ (g ∈ petA ∧ g' ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD)

/-- The parameter powers depend only on the blocks of the row labels (finite check). -/
theorem patZ_congr {g g' : ZMod 7} (h : SameGrp g g') (k : ZMod 7) : patZ g k = patZ g' k := by
  have key : ∀ g g' : ZMod 7, ((g ∈ petG ∧ g' ∈ petG) ∨ (g ∈ petA ∧ g' ∈ petA) ∨
      (g ∈ petD ∧ g' ∈ petD)) → ∀ k, patZ g k = patZ g' k := by decide
  exact key g g' h k

/-- Counting: three distinct elements cannot all lie in a two-element set. -/
theorem three_in_two_false {s : Finset (ZMod 7)} (hs : s.card = 2) {a b c : ZMod 7}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have h3 : ({a, b, c} : Finset (ZMod 7)).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hsub : ({a, b, c} : Finset (ZMod 7)) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  omega

private theorem s5c_sameGrp_refl (g : ZMod 7) : SameGrp g g := by
  rcases pet_groups g with h | h | h
  · exact Or.inl ⟨h, h⟩
  · exact Or.inr (Or.inl ⟨h, h⟩)
  · exact Or.inr (Or.inr ⟨h, h⟩)

private theorem s5c_partnerZ : ∀ g : ZMod 7, ∃ g' : ZMod 7, g' ≠ g ∧
    ((g ∈ petG ∧ g' ∈ petG) ∨ (g ∈ petA ∧ g' ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD)) := by
  decide

/-- The other row label of the same pair. -/
private theorem s5c_partner_row (P : PetPar) (i : ZMod 7) :
    ∃ i', i' ≠ i ∧ SameGrp (P.σ i) (P.σ i') := by
  obtain ⟨g', hne, hg⟩ := s5c_partnerZ (P.σ i)
  refine ⟨P.σ.symm g', fun h => hne ?_, ?_⟩
  · rw [← h, Equiv.apply_symm_apply]
  · rw [Equiv.apply_symm_apply]; exact hg

namespace VConf

variable (C : VConf)

/-- The product sum `F`. -/
noncomputable def F (i k : ZMod 7) : ℂ := ∑ j, C.z j * C.P1.Q i j * C.P2.Q k j

/-- The image in `ℂ₇` of the common phase. -/
noncomputable def zv : ZMod 7 → ℂ_[7] := fun j => ι (C.z j)

/-- The valuation `β_j` of the common phase. -/
noncomputable def β (j : ZMod 7) : ℝ := val (ι (C.z j))

/-- The part of the `j`-th term in the cell `(σ₁ i, σ₂ k)` after removing the unit coefficient:
`z_j u₁^{patZ} u₂^{patZ}` (with valuation `β_j + c σ(P, a_j) + d σ(Q, b_j)` in the four-base
note). -/
noncomputable def term (i k : ZMod 7) : ZMod 7 → ℂ_[7] := fun j =>
  ι (C.z j) * ι C.P1.u ^ patZ (C.P1.σ i) (C.P1.τ j) * ι C.P2.u ^ patZ (C.P2.σ k) (C.P2.τ j)

/-- The low-end leading term (the leading contribution of the lowest layer to `F`; cancellation
allowed). -/
noncomputable def lowF (i k : ZMod 7) : k7 :=
  ∑ j, lowVec (C.term i k) j * C.P1.coef i j * C.P2.coef k j

/-- The high-end leading term (the leading contribution of the highest layer to `F' = 7/F`;
cancellation allowed). -/
noncomputable def highF (i k : ZMod 7) : k7 :=
  ∑ j, highVec (C.term i k) j * (C.P1.coef i j)⁻¹ * (C.P2.coef k j)⁻¹

/-- The row ratio `F i k / F i' k` has valuation zero and leading coefficient `w` (`w = -1` is
"two rows have opposite signs in a column" in the four-base note). -/
def RowEq (i i' k : ZMod 7) (w : k7) : Prop :=
  ‖ι (C.F i k / C.F i' k)‖ = 1 ∧ red (ι (C.F i k / C.F i' k)) = w

/-- The column ratio `F i k / F i k'` has valuation zero and leading coefficient `w`. -/
def ColEq (i k k' : ZMod 7) (w : k7) : Prop :=
  ‖ι (C.F i k / C.F i k')‖ = 1 ∧ red (ι (C.F i k / C.F i k')) = w

/-- The product sum equals the third table times row and column factors (§3 of part one of the
four-base note). -/
theorem F_eq (i k : ZMod 7) : C.F i k = C.fr i * C.fc k * C.P3.Q i k := C.sumF i k

/-- The common phase is nonzero. -/
theorem z_ne (j : ZMod 7) : C.z j ≠ 0 := by
  intro h
  have := C.hz j
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The common phase is nonzero in `ℂ₇`. -/
theorem zv_ne (j : ZMod 7) : C.zv j ≠ 0 := (map_ne_zero ι).2 (C.z_ne j)

/-- `β` is the valuation of `zv`. -/
theorem β_eq (j : ZMod 7) : C.β j = val (C.zv j) := rfl

/-- `β ≤ max β`. -/
theorem β_le_vmax (j : ZMod 7) : C.β j ≤ vmax C.zv := val_le_vmax C.zv j

/-- `min β ≤ β`. -/
theorem vmin_le_β (j : ZMod 7) : vmin C.zv ≤ C.β j := vmin_le_val C.zv j

/-- `|F|² = 7` (the complex form of equation (1), `R R' = 7`, of §3 of part one of the four-base
note). -/
theorem norm_F_sq (i k : ZMod 7) : ‖C.F i k‖ ^ 2 = 7 := by
  rw [F_eq, norm_mul, C.P3.norm_Q, mul_one, C.hfrc]

/-- The product sum is nonzero. -/
theorem F_ne (i k : ZMod 7) : C.F i k ≠ 0 := by
  intro h
  have := C.norm_F_sq i k
  rw [h, norm_zero] at this
  norm_num at this

/-- The coordinates of the term vector are nonzero. -/
theorem term_ne (i k j : ZMod 7) : C.term i k j ≠ 0 := by
  have h1 : ι C.P1.u ≠ 0 := (map_ne_zero ι).2 C.P1.u_ne_zero
  have h2 : ι C.P2.u ≠ 0 := (map_ne_zero ι).2 C.P2.u_ne_zero
  exact mul_ne_zero (mul_ne_zero (C.zv_ne j) (zpow_ne_zero _ h1)) (zpow_ne_zero _ h2)

/-- Rows of the same block and columns of the same block share the same term vector (hence the
same normalization of leading terms). -/
theorem term_congr {i i' k k' : ZMod 7} (hi : SameGrp (C.P1.σ i) (C.P1.σ i'))
    (hk : SameGrp (C.P2.σ k) (C.P2.σ k')) : C.term i k = C.term i' k' := by
  funext j
  simp only [term, patZ_congr hi, patZ_congr hk]

/-- The unit part of the `j`-th term of the product sum. -/
private noncomputable def s5c_m (C : VConf) (i k j : ZMod 7) : ℂ_[7] :=
  s5c_U C.P1 i j * s5c_U C.P2 k j

private theorem s5c_m_norm (C : VConf) (i k j : ZMod 7) : ‖s5c_m C i k j‖ = 1 := by
  rw [s5c_m, norm_mul, s5c_U_norm, s5c_U_norm, mul_one]

private theorem s5c_m_red (C : VConf) (i k j : ZMod 7) :
    red (s5c_m C i k j) = C.P1.coef i j * C.P2.coef k j := by
  rw [s5c_m, red_mul (s5c_U_norm _ _ _).le (s5c_U_norm _ _ _).le, s5c_U_red, s5c_U_red]

private theorem s5c_term_mul (C : VConf) (i k j : ZMod 7) :
    C.term i k j * s5c_m C i k j = ι (C.z j * C.P1.Q i j * C.P2.Q k j) := by
  rw [map_mul, map_mul, s5c_ιQ C.P1 i j, s5c_ιQ C.P2 k j]
  simp only [term, s5c_m]
  ring

private theorem s5c_ιF (C : VConf) (i k : ZMod 7) :
    ι (C.F i k) = ∑ j, C.term i k j * s5c_m C i k j := by
  rw [F, map_sum]
  exact Finset.sum_congr rfl fun j _ => (s5c_term_mul C i k j).symm

private theorem s5c_conj_F (C : VConf) (i k : ZMod 7) :
    starRingEnd ℂ (C.F i k) = 7 / C.F i k := by
  rw [eq_div_iff (C.F_ne i k), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    C.norm_F_sq]
  norm_num

private theorem s5c_sum_inv (C : VConf) (i k : ZMod 7) :
    ∑ j, (C.z j * C.P1.Q i j * C.P2.Q k j)⁻¹ = 7 / C.F i k := by
  rw [← s5c_conj_F C, F, map_sum]
  refine Finset.sum_congr rfl fun j _ => s5c_inv_eq_conj ?_
  rw [norm_mul, norm_mul, C.hz, C.P1.norm_Q, C.P2.norm_Q]
  norm_num

private theorem s5c_ι7F (C : VConf) (i k : ZMod 7) :
    ι (7 / C.F i k) = ∑ j, (C.term i k j)⁻¹ * (s5c_m C i k j)⁻¹ := by
  rw [← s5c_sum_inv C, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_inv₀, ← s5c_term_mul, mul_inv]

private theorem s5c_low_red (C : VConf) (i k : ZMod 7) :
    ‖ι (C.F i k) / C.term i k (lowIdx (C.term i k))‖ ≤ 1 ∧
      red (ι (C.F i k) / C.term i k (lowIdx (C.term i k))) = C.lowF i k := by
  obtain ⟨h1, h2⟩ := sum_div_lowIdx (C.term i k) (s5c_m C i k) (C.term_ne i k)
    (fun j => (s5c_m_norm C i k j).le)
  rw [s5c_ιF]
  refine ⟨h1, ?_⟩
  rw [h2, lowF]
  exact Finset.sum_congr rfl fun j _ => by rw [s5c_m_red]; ring

private theorem s5c_high_red (C : VConf) (i k : ZMod 7) :
    ‖ι (7 / C.F i k) / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹‖ ≤ 1 ∧
      red (ι (7 / C.F i k) / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹) =
        C.highF i k := by
  obtain ⟨h1, h2⟩ := sum_div_lowIdx (fun j => (C.term i k j)⁻¹) (fun j => (s5c_m C i k j)⁻¹)
    (fun j => inv_ne_zero (C.term_ne i k j)) (fun j => by rw [norm_inv, s5c_m_norm, inv_one])
  rw [s5c_ι7F]
  refine ⟨h1, ?_⟩
  rw [h2, highF]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [red_inv (s5c_m_norm C i k j), s5c_m_red, mul_inv]
  simp only [highVec]
  ring

private theorem s5c_fr_ne (C : VConf) (i : ZMod 7) : C.fr i ≠ 0 := fun h => by
  have := C.hfrc i 0
  rw [h, zero_mul, norm_zero] at this
  norm_num at this

private theorem s5c_fc_ne (C : VConf) (k : ZMod 7) : C.fc k ≠ 0 := fun h => by
  have := C.hfrc 0 k
  rw [h, mul_zero, norm_zero] at this
  norm_num at this

private theorem s5c_val_F (C : VConf) (i k : ZMod 7) :
    val (ι (C.F i k)) = val (ι (C.fr i)) + val (ι (C.fc k)) +
      C.P3.par * patZ (C.P3.σ i) (C.P3.τ k) := by
  have h1 := (map_ne_zero ι).2 (s5c_fr_ne C i)
  have h2 := (map_ne_zero ι).2 (s5c_fc_ne C k)
  have h3 := (map_ne_zero ι).2 (C.P3.Q_ne_zero i k)
  rw [C.F_eq, map_mul, map_mul, val_mul (mul_ne_zero h1 h2) h3, val_mul h1 h2, s5c_val_Q]

/-- Decomposition of the ratio of two rows of the third table:
`F i k / F i' k = (c₀ u^{n_k}) · (U i k / U i' k)`. -/
private theorem s5c_ratio_eq (C : VConf) (i i' k : ZMod 7) :
    ι (C.F i k / C.F i' k) = (ι (C.fr i / C.fr i') * ι C.P3.u ^
      (patZ (C.P3.σ i) (C.P3.τ k) - patZ (C.P3.σ i') (C.P3.τ k))) *
        (s5c_U C.P3 i k / s5c_U C.P3 i' k) := by
  have e1 : C.F i k / C.F i' k = (C.fr i / C.fr i') * (C.P3.Q i k / C.P3.Q i' k) := by
    rw [C.F_eq, C.F_eq]
    have := s5c_fc_ne C k
    have := s5c_fr_ne C i'
    have := C.P3.Q_ne_zero i' k
    field_simp
  rw [e1, map_mul, map_div₀ ι (C.P3.Q i k), s5c_ιQ, s5c_ιQ, mul_div_mul_comm,
    ← zpow_sub₀ (s5c_ιu_ne C.P3)]
  ring

/-- Core of the triple-repetition condition: if the row ratio has constant valuation and leading
coefficient, the residual coefficients of the two rows are proportional and the difference of
parameter powers is constant. -/
private theorem s5c_rowEq_core (C : VConf) {i i' : ZMod 7} {w : k7} (hw : w ≠ 0)
    {T : Finset (ZMod 7)} (h : ∀ k ∈ T, C.RowEq i i' k w) {k₀ : ZMod 7} (hk₀ : k₀ ∈ T) :
    ∃ c : k7, ∀ k ∈ T,
      petCoef C.P3.ρ (C.P3.σ i') (C.P3.τ k) = c * petCoef C.P3.ρ (C.P3.σ i) (C.P3.τ k) ∧
      patZ (C.P3.σ i) (C.P3.τ k) - patZ (C.P3.σ i') (C.P3.τ k) =
        patZ (C.P3.σ i) (C.P3.τ k₀) - patZ (C.P3.σ i') (C.P3.τ k₀) := by
  have hu := s5c_ιu_ne C.P3
  have hc0ne : ι (C.fr i / C.fr i') ≠ 0 :=
    (map_ne_zero ι).2 (div_ne_zero (s5c_fr_ne C i) (s5c_fr_ne C i'))
  have hUU : ∀ k, ‖s5c_U C.P3 i k / s5c_U C.P3 i' k‖ = 1 := fun k => by
    rw [norm_div, s5c_U_norm, s5c_U_norm, div_one]
  have hV : ∀ k ∈ T, ‖ι (C.fr i / C.fr i') * ι C.P3.u ^
      (patZ (C.P3.σ i) (C.P3.τ k) - patZ (C.P3.σ i') (C.P3.τ k))‖ = 1 := by
    intro k hk
    have := (h k hk).1
    rw [s5c_ratio_eq, norm_mul, hUU, mul_one] at this
    exact this
  have hn : ∀ k ∈ T, patZ (C.P3.σ i) (C.P3.τ k) - patZ (C.P3.σ i') (C.P3.τ k) =
      patZ (C.P3.σ i) (C.P3.τ k₀) - patZ (C.P3.σ i') (C.P3.τ k₀) := by
    intro k hk
    have v1 := (val_eq_zero_iff (mul_ne_zero hc0ne (zpow_ne_zero _ hu))).2 (hV k hk)
    have v2 := (val_eq_zero_iff (mul_ne_zero hc0ne (zpow_ne_zero _ hu))).2 (hV k₀ hk₀)
    rw [val_mul hc0ne (zpow_ne_zero _ hu), s5c_val_zpow hu] at v1 v2
    have hpar : 0 < val (ι C.P3.u) := C.P3.hval
    have h3 : (((patZ (C.P3.σ i) (C.P3.τ k) - patZ (C.P3.σ i') (C.P3.τ k) : ℤ) : ℝ) -
        ((patZ (C.P3.σ i) (C.P3.τ k₀) - patZ (C.P3.σ i') (C.P3.τ k₀) : ℤ) : ℝ)) *
          val (ι C.P3.u) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact_mod_cast sub_eq_zero.1 h4
    · linarith
  have hne : red (ι (C.fr i / C.fr i') * ι C.P3.u ^
      (patZ (C.P3.σ i) (C.P3.τ k₀) - patZ (C.P3.σ i') (C.P3.τ k₀))) ≠ 0 :=
    red_ne_zero_of_norm_eq_one (hV k₀ hk₀)
  refine ⟨red (ι (C.fr i / C.fr i') * ι C.P3.u ^
      (patZ (C.P3.σ i) (C.P3.τ k₀) - patZ (C.P3.σ i') (C.P3.τ k₀))) / w,
    fun k hk => ⟨?_, hn k hk⟩⟩
  have hr := (h k hk).2
  have hVk := hV k hk
  rw [hn k hk] at hVk
  rw [s5c_ratio_eq, hn k hk, red_mul hVk.le (hUU k).le,
    (s5c_red_div (s5c_U_norm C.P3 i k) (s5c_U_norm C.P3 i' k)).2, s5c_U_red, s5c_U_red] at hr
  have hc1 : C.P3.coef i' k ≠ 0 := s5c_petCoef_ne C.P3.ρ_cube _ _
  change C.P3.coef i' k = _ * C.P3.coef i k
  set e := red (ι (C.fr i / C.fr i') * ι C.P3.u ^
      (patZ (C.P3.σ i) (C.P3.τ k₀) - patZ (C.P3.σ i') (C.P3.τ k₀)))
  have hr' : e * C.P3.coef i k = w * C.P3.coef i' k := by
    rw [← hr]; field_simp
  field_simp
  linear_combination -hr'

/-- If the lowest layer is a single point, the low-end leading terms on the blocks with the same
term vector form a rank-one matrix. -/
private theorem s5c_lowF_single (C : VConf) {i k j0 : ZMod 7}
    (hL : lowSet (C.term i k) = {j0}) {i' k' : ZMod 7} (ht : C.term i' k' = C.term i k) :
    C.lowF i' k' = lowVec (C.term i k) j0 * C.P1.coef i' j0 * C.P2.coef k' j0 := by
  unfold lowF
  rw [ht, Finset.sum_eq_single j0]
  · intro j _ hj
    have : lowVec (C.term i k) j = 0 := by
      by_contra hne
      have hm : j ∈ vsupp (lowVec (C.term i k)) := by simp [vsupp, hne]
      rw [vsupp_lowVec (C.term_ne i k), hL] at hm
      exact hj (Finset.mem_singleton.1 hm)
    rw [this]; ring
  · intro h; exact absurd (Finset.mem_univ j0) h

private theorem s5c_lowVec_single_ne (C : VConf) {i k j0 : ZMod 7}
    (hL : lowSet (C.term i k) = {j0}) : lowVec (C.term i k) j0 ≠ 0 := by
  have : j0 ∈ vsupp (lowVec (C.term i k)) := by
    rw [vsupp_lowVec (C.term_ne i k), hL]; exact Finset.mem_singleton_self _
  simpa [vsupp] using this

/-- If the highest layer is a single point, the high-end leading terms on the blocks with the same
term vector form a rank-one matrix. -/
private theorem s5c_highF_single (C : VConf) {i k j0 : ZMod 7}
    (hL : highSet (C.term i k) = {j0}) {i' k' : ZMod 7} (ht : C.term i' k' = C.term i k) :
    C.highF i' k' = highVec (C.term i k) j0 * (C.P1.coef i' j0)⁻¹ * (C.P2.coef k' j0)⁻¹ := by
  unfold highF
  rw [ht, Finset.sum_eq_single j0]
  · intro j _ hj
    have : highVec (C.term i k) j = 0 := by
      by_contra hne
      have hm : j ∈ vsupp (highVec (C.term i k)) := by simp [vsupp, hne]
      rw [vsupp_highVec (C.term_ne i k), hL] at hm
      exact hj (Finset.mem_singleton.1 hm)
    rw [this]; ring
  · intro h; exact absurd (Finset.mem_univ j0) h

private theorem s5c_highVec_single_ne (C : VConf) {i k j0 : ZMod 7}
    (hL : highSet (C.term i k) = {j0}) : highVec (C.term i k) j0 ≠ 0 := by
  have : j0 ∈ vsupp (highVec (C.term i k)) := by
    rw [vsupp_highVec (C.term_ne i k), hL]; exact Finset.mem_singleton_self _
  simpa [vsupp] using this

private theorem s5c_coef1_ne (C : VConf) (i j : ZMod 7) : C.P1.coef i j ≠ 0 :=
  s5c_petCoef_ne C.P1.ρ_cube _ _

private theorem s5c_coef2_ne (C : VConf) (k j : ZMod 7) : C.P2.coef k j ≠ 0 :=
  s5c_petCoef_ne C.P2.ρ_cube _ _

/-- The valuation of a term: `β_j + c σ(σ₁ i, τ₁ j) + d σ(σ₂ k, τ₂ j)`. -/
theorem val_term (i k j : ZMod 7) :
    val (C.term i k j) = C.β j + C.P1.par * patZ (C.P1.σ i) (C.P1.τ j) +
      C.P2.par * patZ (C.P2.σ k) (C.P2.τ j) := by
  have hu1 := s5c_ιu_ne C.P1
  have hu2 := s5c_ιu_ne C.P2
  have hz : ι (C.z j) ≠ 0 := C.zv_ne j
  simp only [term]
  rw [val_mul (mul_ne_zero hz (zpow_ne_zero _ hu1)) (zpow_ne_zero _ hu2),
    val_mul hz (zpow_ne_zero _ hu1), s5c_val_zpow hu1, s5c_val_zpow hu2]
  unfold β PetPar.par
  ring

/-! ### 3.1 Leading-term tools ("low end" and "high end" in §1 of part three of the four-base
note) -/

/-- The leading-layer lemma (`Sec5A.sum_div_lowIdx` and `PetPar.red_coef`): the low-end leading
term is nonzero if and only if the valuation of `F` equals the depth of the lowest layer. -/
theorem lowF_ne_iff (i k : ZMod 7) :
    C.lowF i k ≠ 0 ↔ val (ι (C.F i k)) = vmin (C.term i k) := by
  obtain ⟨h1, h2⟩ := s5c_low_red C i k
  have hF : ι (C.F i k) ≠ 0 := (map_ne_zero ι).2 (C.F_ne i k)
  rw [← h2, s5c_red_ne_iff h1, s5c_norm_one_iff_val hF (C.term_ne i k _),
    val_lowIdx (C.term_ne i k)]

/-- The high-end version: `F' = conj F = 7 / F`, and the high-end leading term is nonzero if and
only if `v(F) = v(7) + max`. -/
theorem highF_ne_iff (i k : ZMod 7) :
    C.highF i k ≠ 0 ↔ val (ι (C.F i k)) = 6 + vmax (C.term i k) := by
  obtain ⟨h1, h2⟩ := s5c_high_red C i k
  have hF0 : ι (C.F i k) ≠ 0 := (map_ne_zero ι).2 (C.F_ne i k)
  have hF : ι (7 / C.F i k) ≠ 0 := (map_ne_zero ι).2 (div_ne_zero (by norm_num) (C.F_ne i k))
  rw [← h2, s5c_red_ne_iff h1, s5c_norm_one_iff_val hF (inv_ne_zero (C.term_ne i k _)), val_inv]
  have hl : -val (C.term i k (lowIdx fun j => (C.term i k j)⁻¹)) = -vmax (C.term i k) := by
    have := val_lowIdx (fun j => inv_ne_zero (C.term_ne i k j))
    rw [vmin_inv (C.term_ne i k)] at this
    simpa only [val_inv] using this
  rw [hl, map_div₀, ι_seven, val_div s5c_seven_ne hF0, val_seven]
  constructor <;> intro h <;> linarith

/-- §1 of part three of the four-base note: the nonzero supports of the two are disjoint, since the
expected depths sum to at most zero, while the actual depth of the cellwise product is
`v(7) > 0`. -/
theorem lowF_highF {i k : ZMod 7} (h : C.lowF i k ≠ 0) : C.highF i k = 0 := by
  by_contra h'
  have h1 := (C.lowF_ne_iff i k).1 h
  have h2 := (C.highF_ne_iff i k).1 h'
  have := vmin_le_vmax (C.term i k)
  linarith

/-- Two positions in the same block with nonzero low-end leading terms: the ratio of the values of
`F` has valuation zero, and its leading coefficient is the ratio of the low-end leading terms. -/
theorem red_ratio_low {i k i' k' : ZMod 7} (hterm : C.term i k = C.term i' k')
    (h : C.lowF i k ≠ 0) (h' : C.lowF i' k' ≠ 0) :
    ‖ι (C.F i k / C.F i' k')‖ = 1 ∧
      red (ι (C.F i k / C.F i' k')) = C.lowF i k / C.lowF i' k' := by
  obtain ⟨n1, r1⟩ := s5c_low_red C i k
  obtain ⟨n2, r2⟩ := s5c_low_red C i' k'
  rw [← hterm] at n2 r2
  have hF' : ι (C.F i' k') ≠ 0 := (map_ne_zero ι).2 (C.F_ne i' k')
  have ha := C.term_ne i k (lowIdx (C.term i k))
  have e1 := (s5c_red_ne_iff n1).1 (by rw [r1]; exact h)
  have e2 := (s5c_red_ne_iff n2).1 (by rw [r2]; exact h')
  obtain ⟨n3, r3⟩ := s5c_red_div e1 e2
  have heq : ι (C.F i k / C.F i' k') = ι (C.F i k) / C.term i k (lowIdx (C.term i k)) /
      (ι (C.F i' k') / C.term i k (lowIdx (C.term i k))) := by
    rw [map_div₀, div_div_div_cancel_right₀ ha]
  rw [heq]
  exact ⟨n3, by rw [r3, r1, r2]⟩

/-- Two positions in the same block with nonzero high-end leading terms: the ratio of the values
of `F' = 7/F` is given by the high-end leading terms. -/
theorem red_ratio_high {i k i' k' : ZMod 7} (hterm : C.term i k = C.term i' k')
    (h : C.highF i k ≠ 0) (h' : C.highF i' k' ≠ 0) :
    ‖ι (C.F i k / C.F i' k')‖ = 1 ∧
      red (ι (C.F i k / C.F i' k')) = C.highF i' k' / C.highF i k := by
  obtain ⟨n1, r1⟩ := s5c_high_red C i k
  obtain ⟨n2, r2⟩ := s5c_high_red C i' k'
  rw [← hterm] at n2 r2
  have hF : ι (7 / C.F i k) ≠ 0 := (map_ne_zero ι).2 (div_ne_zero (by norm_num) (C.F_ne i k))
  have ha := inv_ne_zero (C.term_ne i k (lowIdx fun j => (C.term i k j)⁻¹))
  have e1 := (s5c_red_ne_iff n1).1 (by rw [r1]; exact h)
  have e2 := (s5c_red_ne_iff n2).1 (by rw [r2]; exact h')
  obtain ⟨n3, r3⟩ := s5c_red_div e2 e1
  have hc : C.F i k / C.F i' k' = (7 / C.F i' k') / (7 / C.F i k) := by
    have := C.F_ne i k
    have := C.F_ne i' k'
    field_simp
  have heq : ι (C.F i k / C.F i' k') =
      ι (7 / C.F i' k') / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹ /
        (ι (7 / C.F i k) / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹) := by
    rw [hc, map_div₀, div_div_div_cancel_right₀ ha]
  rw [heq]
  exact ⟨n3, by rw [r3, r1, r2]⟩

/-- The low-end leading terms give the row ratio. -/
theorem rowEq_of_low {i i' k : ZMod 7} (hterm : C.term i k = C.term i' k)
    (h : C.lowF i k ≠ 0) {c : k7} (hc : c ≠ 0) (h' : C.lowF i' k = c * C.lowF i k) :
    C.RowEq i i' k c⁻¹ := by
  have h'' : C.lowF i' k ≠ 0 := by rw [h']; exact mul_ne_zero hc h
  obtain ⟨hn, hr⟩ := C.red_ratio_low hterm h h''
  refine ⟨hn, ?_⟩
  rw [hr, h']
  field_simp

/-- The high-end leading terms give the row ratio. -/
theorem rowEq_of_high {i i' k : ZMod 7} (hterm : C.term i k = C.term i' k)
    (h : C.highF i k ≠ 0) {c : k7} (hc : c ≠ 0) (h' : C.highF i' k = c * C.highF i k) :
    C.RowEq i i' k c := by
  have h'' : C.highF i' k ≠ 0 := by rw [h']; exact mul_ne_zero hc h
  obtain ⟨hn, hr⟩ := C.red_ratio_high hterm h h''
  refine ⟨hn, ?_⟩
  rw [hr, h']
  field_simp

/-- The low-end leading terms give the column ratio. -/
theorem colEq_of_low {i k k' : ZMod 7} (hterm : C.term i k = C.term i k')
    (h : C.lowF i k ≠ 0) {c : k7} (hc : c ≠ 0) (h' : C.lowF i k' = c * C.lowF i k) :
    C.ColEq i k k' c⁻¹ := by
  have h'' : C.lowF i k' ≠ 0 := by rw [h']; exact mul_ne_zero hc h
  obtain ⟨hn, hr⟩ := C.red_ratio_low hterm h h''
  refine ⟨hn, ?_⟩
  rw [hr, h']
  field_simp

/-- The high-end leading terms give the column ratio. -/
theorem colEq_of_high {i k k' : ZMod 7} (hterm : C.term i k = C.term i k')
    (h : C.highF i k ≠ 0) {c : k7} (hc : c ≠ 0) (h' : C.highF i k' = c * C.highF i k) :
    C.ColEq i k k' c := by
  have h'' : C.highF i k' ≠ 0 := by rw [h']; exact mul_ne_zero hc h
  obtain ⟨hn, hr⟩ := C.red_ratio_high hterm h h''
  refine ⟨hn, ?_⟩
  rw [hr, h']
  field_simp

/-! ### 3.2 The row-ratio condition for the third edge (§2 of part one of the four-base note) -/

/-- **Triple-repetition condition** (§2 of part one of the four-base note): if the ratio of two
rows of the third table has the same valuation and the same leading coefficient on several columns,
then the values are exactly equal (the parameter has `v(u) ≠ 0`, and the sixth roots are distinct
in the residue field), and the same row ratio occurs at most three times. -/
theorem rowEq_card_le {i i' : ZMod 7} (hii' : i ≠ i') {w : k7} (hw : w ≠ 0)
    {T : Finset (ZMod 7)} (h : ∀ k ∈ T, C.RowEq i i' k w) : T.card ≤ 3 := by
  rcases T.eq_empty_or_nonempty with hT | ⟨k₀, hk₀⟩
  · rw [hT]; simp
  obtain ⟨c, hc⟩ := s5c_rowEq_core C hw h hk₀
  have hp : RowsProp (petCoef C.P3.ρ) (C.P3.σ i) (C.P3.σ i') (T.map C.P3.τ.toEmbedding) := by
    refine ⟨c, fun t ht => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 ht
    exact (hc k hk).1
  have := petCoef_prop_card_le_three C.P3.ρ_cube (C.P3.σ.injective.ne hii') hp
  rwa [Finset.card_map] at this

/-- The equality case of the triple-repetition condition: the two rows must form all of `A` or all
of `D`, and the three positions are exactly `G`. -/
theorem rowEq_card_three {i i' : ZMod 7} (hii' : i ≠ i') {w : k7} (hw : w ≠ 0)
    {T : Finset (ZMod 7)} (h : ∀ k ∈ T, C.RowEq i i' k w) (h3 : T.card = 3) :
    ((i ∈ C.P3.rows petA ∧ i' ∈ C.P3.rows petA) ∨ (i ∈ C.P3.rows petD ∧ i' ∈ C.P3.rows petD)) ∧
      T = C.P3.cols petG := by
  obtain ⟨k₀, hk₀⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨c, hc⟩ := s5c_rowEq_core C hw h hk₀
  have hp : RowsProp (petCoef C.P3.ρ) (C.P3.σ i) (C.P3.σ i') (T.map C.P3.τ.toEmbedding) := by
    refine ⟨c, fun t ht => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 ht
    exact (hc k hk).1
  have hpair : (C.P3.σ i ∈ petA ∧ C.P3.σ i' ∈ petA) ∨ (C.P3.σ i ∈ petD ∧ C.P3.σ i' ∈ petD) := by
    obtain ⟨ρ₀, hρ₀, hρ⟩ := s5c_rho_cast C.P3.ρ_cube
    have hp' := hp
    rw [← hρ, petCoef_cast, rowsProp_cast_iff _ (s5c_petCoefZ_ne ρ₀ hρ₀)] at hp'
    obtain ⟨c0, hc0⟩ := hp'
    have hsub : T.map C.P3.τ.toEmbedding ⊆ Finset.univ.filter fun t =>
        petCoefZ ρ₀ (C.P3.σ i') t = c0 * petCoefZ ρ₀ (C.P3.σ i) t ∧
          patZ (C.P3.σ i) t - patZ (C.P3.σ i') t =
            patZ (C.P3.σ i) (C.P3.τ k₀) - patZ (C.P3.σ i') (C.P3.τ k₀) := by
      intro t ht
      have h1 := hc0 t ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, (hc k hk).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, h3] at hcard
    exact s5c_pair3Z ρ₀ hρ₀ _ _ _ (C.P3.σ.injective.ne hii') c0 hcard
  have hT := petCoef_pair_prop_eq_G C.P3.ρ_cube hpair (C.P3.σ.injective.ne hii') hp
    (by rw [Finset.card_map]; exact h3)
  refine ⟨?_, ?_⟩
  · rcases hpair with ⟨a, b⟩ | ⟨a, b⟩
    · left; exact ⟨by simp [PetPar.rows, a], by simp [PetPar.rows, b]⟩
    · right; exact ⟨by simp [PetPar.rows, a], by simp [PetPar.rows, b]⟩
  · ext k
    simp only [PetPar.cols, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hT, Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- Part one of the four-base note: the valuation difference of any two rows takes at most two
values (the valuation table of the third table, after removing row and column potentials, is
`v(u₃) σ` expanded along `3, 2, 2`). -/
theorem rowdiff_two (i i' k₁ k₂ k₃ : ZMod 7) :
    val (ι (C.F i k₁)) - val (ι (C.F i' k₁)) = val (ι (C.F i k₂)) - val (ι (C.F i' k₂)) ∨
    val (ι (C.F i k₁)) - val (ι (C.F i' k₁)) = val (ι (C.F i k₃)) - val (ι (C.F i' k₃)) ∨
    val (ι (C.F i k₂)) - val (ι (C.F i' k₂)) = val (ι (C.F i k₃)) - val (ι (C.F i' k₃)) := by
  simp only [s5c_val_F]
  have key : ∀ a b c D : ℤ, (a = 0 ∨ a = D) → (b = 0 ∨ b = D) → (c = 0 ∨ c = D) →
      a = b ∨ a = c ∨ b = c := by intros; omega
  rcases key _ _ _ _ (s5c_patdiff (C.P3.σ i) (C.P3.σ i') (C.P3.τ k₁))
    (s5c_patdiff (C.P3.σ i) (C.P3.σ i') (C.P3.τ k₂))
    (s5c_patdiff (C.P3.σ i) (C.P3.σ i') (C.P3.τ k₃)) with e | e | e
  · left
    have e' : ((patZ (C.P3.σ i) (C.P3.τ k₁) : ℤ) : ℝ) - patZ (C.P3.σ i') (C.P3.τ k₁) =
        (patZ (C.P3.σ i) (C.P3.τ k₂) : ℝ) - patZ (C.P3.σ i') (C.P3.τ k₂) := by exact_mod_cast e
    linear_combination C.P3.par * e'
  · right; left
    have e' : ((patZ (C.P3.σ i) (C.P3.τ k₁) : ℤ) : ℝ) - patZ (C.P3.σ i') (C.P3.τ k₁) =
        (patZ (C.P3.σ i) (C.P3.τ k₃) : ℝ) - patZ (C.P3.σ i') (C.P3.τ k₃) := by exact_mod_cast e
    linear_combination C.P3.par * e'
  · right; right
    have e' : ((patZ (C.P3.σ i) (C.P3.τ k₂) : ℤ) : ℝ) - patZ (C.P3.σ i') (C.P3.τ k₂) =
        (patZ (C.P3.σ i) (C.P3.τ k₃) : ℝ) - patZ (C.P3.σ i') (C.P3.τ k₃) := by exact_mod_cast e
    linear_combination C.P3.par * e'

/-- Consequence of the triple-repetition condition: three rows cannot have pairwise constant row
ratios on the same three columns (three rows and three columns cannot form a rank-one block). -/
theorem rowEq_three_false {i₁ i₂ i₃ : ZMod 7} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {T : Finset (ZMod 7)} (hT : T.card = 3) {w w' : k7} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (h2 : ∀ k ∈ T, C.RowEq i₁ i₂ k w) (h3 : ∀ k ∈ T, C.RowEq i₁ i₃ k w') : False := by
  obtain ⟨hp2, -⟩ := C.rowEq_card_three h12 hw h2 hT
  obtain ⟨hp3, -⟩ := C.rowEq_card_three h13 hw' h3 hT
  have hA : (C.P3.rows petA).card = 2 := by rw [C.P3.card_rows]; rfl
  have hD : (C.P3.rows petD).card = 2 := by rw [C.P3.card_rows]; rfl
  have excl : ∀ {i : ZMod 7}, i ∈ C.P3.rows petA → i ∈ C.P3.rows petD → False := by
    intro i ha hd
    simp only [PetPar.rows, Finset.mem_filter, Finset.mem_univ, true_and] at ha hd
    exact (pet_excl _).2.2 ⟨ha, hd⟩
  rcases hp2 with ⟨a1, a2⟩ | ⟨d1, d2⟩ <;> rcases hp3 with ⟨a1', a3⟩ | ⟨d1', d3⟩
  · exact three_in_two_false hA a1 a2 a3 h12 h13 h23
  · exact excl a1 d1'
  · exact excl a1' d1
  · exact three_in_two_false hD d1 d2 d3 h12 h13 h23

/-! ### 3.3 Swapping tables, entrywise inversion and duality -/

/-- Swapping the tables (in the four-base note, transposition can exchange the two tables):
`P1 ↔ P2`, and the third table is transposed. -/
noncomputable def swap : VConf where
  P1 := C.P2
  P2 := C.P1
  P3 := C.P3.T
  z := C.z
  fr := C.fc
  fc := C.fr
  hz := C.hz
  hfrc := fun k i => by rw [mul_comm]; exact C.hfrc i k
  sumF := fun k i => by
    rw [C.P3.T_Q i k]
    calc ∑ j, C.z j * C.P2.Q k j * C.P1.Q i j = ∑ j, C.z j * C.P1.Q i j * C.P2.Q k j :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = C.fr i * C.fc k * C.P3.Q i k := C.sumF i k
      _ = C.fc k * C.fr i * C.P3.Q i k := by ring

/-- The first table after swapping. -/
@[simp] theorem swap_P1 : C.swap.P1 = C.P2 := rfl
/-- The second table after swapping. -/
@[simp] theorem swap_P2 : C.swap.P2 = C.P1 := rfl
/-- After swapping, the third table is the transpose of the original third table. -/
@[simp] theorem swap_P3 : C.swap.P3 = C.P3.T := rfl
/-- Swapping does not change the common phase. -/
@[simp] theorem swap_z : C.swap.z = C.z := rfl
/-- Swapping does not change the common phase. -/
@[simp] theorem swap_zv : C.swap.zv = C.zv := rfl
/-- Swapping does not change the valuation of the common phase. -/
@[simp] theorem swap_β : C.swap.β = C.β := rfl

/-- Swapping transposes the product sums. -/
theorem swap_F (i k : ZMod 7) : C.swap.F k i = C.F i k :=
  Finset.sum_congr rfl fun j _ => by simp only [swap_z, swap_P1, swap_P2]; ring

/-- Swapping transposes the term vectors. -/
theorem swap_term (i k : ZMod 7) : C.swap.term k i = C.term i k := by
  funext j
  simp only [term, swap_z, swap_P1, swap_P2]
  ring

/-- Swapping transposes the low-end leading terms. -/
theorem swap_lowF (i k : ZMod 7) : C.swap.lowF k i = C.lowF i k := by
  simp only [lowF, swap_term, swap_P1, swap_P2]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Swapping transposes the high-end leading terms. -/
theorem swap_highF (i k : ZMod 7) : C.swap.highF k i = C.highF i k := by
  simp only [highF, swap_term, swap_P1, swap_P2]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Swapping turns column ratios into row ratios. -/
theorem swap_rowEq {k k' i : ZMod 7} {w : k7} : C.swap.RowEq k k' i w ↔ C.ColEq i k k' w := by
  simp only [RowEq, ColEq, swap_F]

/-- Swapping turns row ratios into column ratios. -/
theorem swap_colEq {k i i' : ZMod 7} {w : k7} : C.swap.ColEq k i i' w ↔ C.RowEq i i' k w := by
  simp only [RowEq, ColEq, swap_F]

/-- The triple-repetition condition for columns (the row condition after swapping). -/
theorem colEq_card_le {k k' : ZMod 7} (hkk' : k ≠ k') {w : k7} (hw : w ≠ 0)
    {I : Finset (ZMod 7)} (h : ∀ i ∈ I, C.ColEq i k k' w) : I.card ≤ 3 :=
  C.swap.rowEq_card_le hkk' hw fun i hi => C.swap_rowEq.2 (h i hi)

/-- The equality case of the column triple-repetition condition: the two columns form a complete
pair of the third table, and the three rows form its triple. -/
theorem colEq_card_three {k k' : ZMod 7} (hkk' : k ≠ k') {w : k7} (hw : w ≠ 0)
    {I : Finset (ZMod 7)} (h : ∀ i ∈ I, C.ColEq i k k' w) (h3 : I.card = 3) :
    ((k ∈ C.P3.cols petA ∧ k' ∈ C.P3.cols petA) ∨ (k ∈ C.P3.cols petD ∧ k' ∈ C.P3.cols petD)) ∧
      I = C.P3.rows petG :=
  C.swap.rowEq_card_three hkk' hw (fun i hi => C.swap_rowEq.2 (h i hi)) h3

/-- Three columns cannot have pairwise constant column ratios on the same three rows. -/
theorem colEq_three_false {k₁ k₂ k₃ : ZMod 7} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    {I : Finset (ZMod 7)} (hI : I.card = 3) {w w' : k7} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (h2 : ∀ i ∈ I, C.ColEq i k₁ k₂ w) (h3 : ∀ i ∈ I, C.ColEq i k₁ k₃ w') : False :=
  C.swap.rowEq_three_false h12 h13 h23 hI hw hw' (fun i hi => C.swap_rowEq.2 (h2 i hi))
    (fun i hi => C.swap_rowEq.2 (h3 i hi))

/-- **Sum of four cells** (§1 of part three of the four-base note): if the sum matrix of one
direction has opposite signs everywhere on two rows and three columns, and opposite signs column by
column on three rows and two columns, then the four cells cut out by these two rows and two columns
have the same depth and the sum of their four leading coefficients is nonzero; likewise for
`F' = 7/F` (on the bare table these four cells are a scalar multiple of `E` or `N`, with
`eᵀEe = 4`, `eᵀNe = 2(r² - r)`). -/
theorem four_cell {i i' k k' : ZMod 7} (hii' : i ≠ i') (hkk' : k ≠ k')
    {T I : Finset (ZMod 7)} (hT : T.card = 3) (hI : I.card = 3)
    (hrow : ∀ k'' ∈ T, C.RowEq i i' k'' (-1)) (hcol : ∀ i'' ∈ I, C.ColEq i'' k k' (-1)) :
    (val (ι (C.F i k')) = val (ι (C.F i k)) ∧ val (ι (C.F i' k)) = val (ι (C.F i k)) ∧
      val (ι (C.F i' k')) = val (ι (C.F i k))) ∧
    ‖ι ((C.F i k + C.F i k' + C.F i' k + C.F i' k') / C.F i k)‖ = 1 ∧
    ‖ι (((C.F i k)⁻¹ + (C.F i k')⁻¹ + (C.F i' k)⁻¹ + (C.F i' k')⁻¹) * C.F i k)‖ = 1 := by
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  obtain ⟨hpr, hTG⟩ := C.rowEq_card_three hii' hm1 hrow hT
  obtain ⟨hpc, hIG⟩ := C.colEq_card_three hkk' hm1 hcol hI
  have hpr' : (C.P3.σ i ∈ petA ∧ C.P3.σ i' ∈ petA) ∨ (C.P3.σ i ∈ petD ∧ C.P3.σ i' ∈ petD) := by
    simpa only [s5c_mem_rows] using hpr
  have hpc' : (C.P3.τ k ∈ petA ∧ C.P3.τ k' ∈ petA) ∨ (C.P3.τ k ∈ petD ∧ C.P3.τ k' ∈ petD) := by
    simpa only [s5c_mem_cols] using hpc
  obtain ⟨k0, hk0⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i0, hi0⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
  have hk0G : C.P3.τ k0 ∈ petG := s5c_mem_cols.1 (hTG ▸ hk0)
  have hi0G : C.P3.σ i0 ∈ petG := s5c_mem_rows.1 (hIG ▸ hi0)
  have hfr := s5c_fr_ne C
  have hfc := s5c_fc_ne C
  -- ratios of the row scalings and of the column scalings
  have ea : C.F i k0 / C.F i' k0 = C.fr i / C.fr i' := by
    rw [C.F_eq, C.F_eq]
    have hq : C.P3.Q i k0 = C.P3.Q i' k0 := s5c_pair_G _ _ hpr' hk0G
    rw [hq]
    have := C.P3.Q_ne_zero i' k0
    have := hfc k0
    have := hfr i'
    field_simp
  have eb : C.F i0 k / C.F i0 k' = C.fc k / C.fc k' := by
    rw [C.F_eq, C.F_eq]
    have hq : C.P3.Q i0 k = C.P3.Q i0 k' := by
      unfold PetPar.Q
      rw [petrescuMat_symm _ _ (C.P3.σ i0), petrescuMat_symm _ _ (C.P3.σ i0),
        s5c_pair_G _ _ hpc' hi0G]
    rw [hq]
    have := C.P3.Q_ne_zero i0 k'
    have := hfr i0
    have := hfc k'
    field_simp
  obtain ⟨ha1, ha2⟩ := hrow k0 hk0
  obtain ⟨hb1, hb2⟩ := hcol i0 hi0
  rw [ea] at ha1 ha2
  rw [eb] at hb1 hb2
  obtain ⟨ω, hω, e1, e2, e3⟩ := s5c_block (u := C.P3.u) C.P3.hr hpr' (C.P3.σ.injective.ne hii')
    hpc' (C.P3.τ.injective.ne hkk')
  obtain ⟨hωn, hωr⟩ := s5c_omega_red C.P3.hr hω
  have hω0 : ι ω ≠ 0 := fun h => by rw [h, norm_zero] at hωn; exact zero_ne_one hωn
  have hF0 := C.F_ne i k
  -- express three cells via `F i k`
  have f1 : C.F i k' = C.F i k * (C.fc k' / C.fc k * ω) := by
    rw [C.F_eq, C.F_eq]
    unfold PetPar.Q
    rw [e1]
    have := hfc k
    field_simp
  have f2 : C.F i' k = C.F i k * (C.fr i' / C.fr i * ω) := by
    rw [C.F_eq, C.F_eq]
    unfold PetPar.Q
    rw [e2]
    have := hfr i
    field_simp
  have f3 : C.F i' k' = C.F i k * (C.fr i' / C.fr i * (C.fc k' / C.fc k)) := by
    rw [C.F_eq, C.F_eq]
    unfold PetPar.Q
    rw [e3]
    have := hfr i
    have := hfc k
    field_simp
  -- reductions of the scaling ratios
  have hα : ι (C.fr i' / C.fr i) = (ι (C.fr i / C.fr i'))⁻¹ := by
    rw [← map_inv₀, inv_div]
  have hβ : ι (C.fc k' / C.fc k) = (ι (C.fc k / C.fc k'))⁻¹ := by
    rw [← map_inv₀, inv_div]
  have hαn : ‖ι (C.fr i' / C.fr i)‖ = 1 := by rw [hα, norm_inv, ha1, inv_one]
  have hβn : ‖ι (C.fc k' / C.fc k)‖ = 1 := by rw [hβ, norm_inv, hb1, inv_one]
  have hαr : red (ι (C.fr i' / C.fr i)) = -1 := by rw [hα, red_inv ha1, ha2]; norm_num
  have hβr : red (ι (C.fc k' / C.fc k)) = -1 := by rw [hβ, red_inv hb1, hb2]; norm_num
  have hα0 : ι (C.fr i' / C.fr i) ≠ 0 := fun h => by rw [h, norm_zero] at hαn; exact zero_ne_one hαn
  have hβ0 : ι (C.fc k' / C.fc k) ≠ 0 := fun h => by rw [h, norm_zero] at hβn; exact zero_ne_one hβn
  have hιF := (map_ne_zero ι).2 hF0
  have vu : ∀ {x : ℂ_[7]}, ‖x‖ = 1 → val x = 0 := fun {x} hx =>
    (val_eq_zero_iff (fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx)).2 hx
  have h2 : (2 : k7) ≠ 0 := s5c_k7_two_ne'
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [f1, map_mul, map_mul, val_mul hιF (mul_ne_zero hβ0 hω0), val_mul hβ0 hω0, vu hβn, vu hωn]
    ring
  · rw [f2, map_mul, map_mul, val_mul hιF (mul_ne_zero hα0 hω0), val_mul hα0 hω0, vu hαn, vu hωn]
    ring
  · rw [f3, map_mul, map_mul, val_mul hιF (mul_ne_zero hα0 hβ0), val_mul hα0 hβ0, vu hαn, vu hβn]
    ring
  · have e : (C.F i k + C.F i k' + C.F i' k + C.F i' k') / C.F i k =
        1 + C.fc k' / C.fc k * ω + C.fr i' / C.fr i * ω + C.fr i' / C.fr i * (C.fc k' / C.fc k) := by
      rw [f1, f2, f3]; field_simp
    rw [e, map_add, map_add, map_add, map_one, map_mul, map_mul, map_mul]
    have n1 : ‖ι (C.fc k' / C.fc k) * ι ω‖ = 1 := by rw [norm_mul, hβn, hωn, one_mul]
    have n2 : ‖ι (C.fr i' / C.fr i) * ι ω‖ = 1 := by rw [norm_mul, hαn, hωn, one_mul]
    have n3 : ‖ι (C.fr i' / C.fr i) * ι (C.fc k' / C.fc k)‖ = 1 := by rw [norm_mul, hαn, hβn, one_mul]
    have s1 : ‖(1 : ℂ_[7]) + ι (C.fc k' / C.fc k) * ι ω‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_one]) n1.le)
    have s2 : ‖(1 : ℂ_[7]) + ι (C.fc k' / C.fc k) * ι ω + ι (C.fr i' / C.fr i) * ι ω‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le s1 n2.le)
    have s3 : ‖(1 : ℂ_[7]) + ι (C.fc k' / C.fc k) * ι ω + ι (C.fr i' / C.fr i) * ι ω +
        ι (C.fr i' / C.fr i) * ι (C.fc k' / C.fc k)‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le s2 n3.le)
    refine (s5c_red_ne_iff s3).1 ?_
    rw [red_add s2 n3.le, red_add s1 n2.le, red_add (by rw [norm_one]) n1.le, red_one,
      red_mul hβn.le hωn.le, red_mul hαn.le hωn.le, red_mul hαn.le hβn.le, hαr, hβr]
    intro h
    apply hωr
    have : (2 : k7) * (1 - red (ι ω)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' h2
    · linear_combination -h'
  · have e : ((C.F i k)⁻¹ + (C.F i k')⁻¹ + (C.F i' k)⁻¹ + (C.F i' k')⁻¹) * C.F i k =
        1 + (C.fc k' / C.fc k * ω)⁻¹ + (C.fr i' / C.fr i * ω)⁻¹ +
          (C.fr i' / C.fr i * (C.fc k' / C.fc k))⁻¹ := by
      rw [f1, f2, f3]
      have hω' : ω ≠ 0 := fun h => hω0 (by rw [h, map_zero])
      have := hfr i; have := hfr i'; have := hfc k; have := hfc k'
      field_simp
    rw [e, map_add, map_add, map_add, map_one, map_inv₀, map_inv₀, map_inv₀, map_mul, map_mul,
      map_mul]
    have n1 : ‖(ι (C.fc k' / C.fc k) * ι ω)⁻¹‖ = 1 := by rw [norm_inv, norm_mul, hβn, hωn]; norm_num
    have n2 : ‖(ι (C.fr i' / C.fr i) * ι ω)⁻¹‖ = 1 := by rw [norm_inv, norm_mul, hαn, hωn]; norm_num
    have n3 : ‖(ι (C.fr i' / C.fr i) * ι (C.fc k' / C.fc k))⁻¹‖ = 1 := by
      rw [norm_inv, norm_mul, hαn, hβn]; norm_num
    have s1 : ‖(1 : ℂ_[7]) + (ι (C.fc k' / C.fc k) * ι ω)⁻¹‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_one]) n1.le)
    have s2 : ‖(1 : ℂ_[7]) + (ι (C.fc k' / C.fc k) * ι ω)⁻¹ + (ι (C.fr i' / C.fr i) * ι ω)⁻¹‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le s1 n2.le)
    have s3 : ‖(1 : ℂ_[7]) + (ι (C.fc k' / C.fc k) * ι ω)⁻¹ + (ι (C.fr i' / C.fr i) * ι ω)⁻¹ +
        (ι (C.fr i' / C.fr i) * ι (C.fc k' / C.fc k))⁻¹‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le s2 n3.le)
    refine (s5c_red_ne_iff s3).1 ?_
    have m1 : ‖ι (C.fc k' / C.fc k) * ι ω‖ = 1 := by rw [norm_mul, hβn, hωn, one_mul]
    have m2 : ‖ι (C.fr i' / C.fr i) * ι ω‖ = 1 := by rw [norm_mul, hαn, hωn, one_mul]
    have m3 : ‖ι (C.fr i' / C.fr i) * ι (C.fc k' / C.fc k)‖ = 1 := by
      rw [norm_mul, hαn, hβn, one_mul]
    rw [red_add s2 n3.le, red_add s1 n2.le, red_add (by rw [norm_one]) n1.le, red_one,
      red_inv m1, red_inv m2, red_inv m3, red_mul hβn.le hωn.le, red_mul hαn.le hωn.le,
      red_mul hαn.le hβn.le, hαr, hβr]
    have hw0 : red (ι ω) ≠ 0 := red_ne_zero_of_norm_eq_one hωn
    intro h
    apply hωr
    have : (2 : k7) * (red (ι ω) - 1) = 0 := by
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' h2
    · linear_combination h'

/-- The high-end form of the sum of four cells: if the high end does not vanish identically on this
`2 × 2` block, the sum of the four high-end leading terms is nonzero (the four cells have the same
depth, so all four high-end leading terms are nonzero, and their sum is the leading coefficient of
the sum of the four cells of `F'`). -/
theorem four_cell_high {i i' k k' : ZMod 7} (hii' : i ≠ i') (hkk' : k ≠ k')
    (hgi : SameGrp (C.P1.σ i) (C.P1.σ i')) (hgk : SameGrp (C.P2.σ k) (C.P2.σ k'))
    {T I : Finset (ZMod 7)} (hT : T.card = 3) (hI : I.card = 3)
    (hrow : ∀ k'' ∈ T, C.RowEq i i' k'' (-1)) (hcol : ∀ i'' ∈ I, C.ColEq i'' k k' (-1))
    (hne : C.highF i k ≠ 0 ∨ C.highF i k' ≠ 0 ∨ C.highF i' k ≠ 0 ∨ C.highF i' k' ≠ 0) :
    C.highF i k + C.highF i k' + C.highF i' k + C.highF i' k' ≠ 0 := by
  obtain ⟨⟨v1, v2, v3⟩, -, hsum⟩ := C.four_cell hii' hkk' hT hI hrow hcol
  have t1 : C.term i k' = C.term i k := (C.term_congr (s5c_sameGrp_refl _) hgk).symm
  have t2 : C.term i' k = C.term i k := (C.term_congr hgi (s5c_sameGrp_refl _)).symm
  have t3 : C.term i' k' = C.term i k := (C.term_congr hgi hgk).symm
  have hv : val (ι (C.F i k)) = 6 + vmax (C.term i k) := by
    rcases hne with h | h | h | h
    · exact (C.highF_ne_iff i k).1 h
    · have := (C.highF_ne_iff i k').1 h; rw [t1, v1] at this; exact this
    · have := (C.highF_ne_iff i' k).1 h; rw [t2, v2] at this; exact this
    · have := (C.highF_ne_iff i' k').1 h; rw [t3, v3] at this; exact this
  have h0 : C.highF i k ≠ 0 := (C.highF_ne_iff i k).2 hv
  obtain ⟨n1, r1⟩ := s5c_high_red C i k
  obtain ⟨n2, r2⟩ := s5c_high_red C i k'
  obtain ⟨n3, r3⟩ := s5c_high_red C i' k
  obtain ⟨n4, r4⟩ := s5c_high_red C i' k'
  rw [t1] at n2 r2
  rw [t2] at n3 r3
  rw [t3] at n4 r4
  have hb0 : (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹ ≠ 0 :=
    inv_ne_zero (C.term_ne _ _ _)
  have e1 : ‖ι (7 / C.F i k) / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹‖ = 1 :=
    (s5c_red_ne_iff n1).1 (by rw [r1]; exact h0)
  rw [← r1, ← r2, ← r3, ← r4, s5c_red_add4 n1 n2 n3 n4]
  have hF1 := C.F_ne i k
  have hF2 := C.F_ne i k'
  have hF3 := C.F_ne i' k
  have hF4 := C.F_ne i' k'
  have key : ι (7 / C.F i k) / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹ +
      ι (7 / C.F i k') / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹ +
      ι (7 / C.F i' k) / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹ +
      ι (7 / C.F i' k') / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹ =
      ι (((C.F i k)⁻¹ + (C.F i k')⁻¹ + (C.F i' k)⁻¹ + (C.F i' k')⁻¹) * C.F i k) *
        (ι (7 / C.F i k) / (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹) := by
    generalize (C.term i k (lowIdx fun j => (C.term i k j)⁻¹))⁻¹ = b0 at hb0 ⊢
    have i1 := (map_ne_zero ι).2 hF1
    have i2 := (map_ne_zero ι).2 hF2
    have i3 := (map_ne_zero ι).2 hF3
    have i4 := (map_ne_zero ι).2 hF4
    simp only [map_div₀, map_add, map_mul, map_inv₀]
    field_simp
  rw [key]
  exact red_ne_zero_of_norm_eq_one (by rw [norm_mul, hsum, e1, one_mul])

/-- The low-end form of the sum of four cells. -/
theorem four_cell_low {i i' k k' : ZMod 7} (hii' : i ≠ i') (hkk' : k ≠ k')
    (hgi : SameGrp (C.P1.σ i) (C.P1.σ i')) (hgk : SameGrp (C.P2.σ k) (C.P2.σ k'))
    {T I : Finset (ZMod 7)} (hT : T.card = 3) (hI : I.card = 3)
    (hrow : ∀ k'' ∈ T, C.RowEq i i' k'' (-1)) (hcol : ∀ i'' ∈ I, C.ColEq i'' k k' (-1))
    (hne : C.lowF i k ≠ 0 ∨ C.lowF i k' ≠ 0 ∨ C.lowF i' k ≠ 0 ∨ C.lowF i' k' ≠ 0) :
    C.lowF i k + C.lowF i k' + C.lowF i' k + C.lowF i' k' ≠ 0 := by
  obtain ⟨⟨v1, v2, v3⟩, hsum, -⟩ := C.four_cell hii' hkk' hT hI hrow hcol
  have t1 : C.term i k' = C.term i k := (C.term_congr (s5c_sameGrp_refl _) hgk).symm
  have t2 : C.term i' k = C.term i k := (C.term_congr hgi (s5c_sameGrp_refl _)).symm
  have t3 : C.term i' k' = C.term i k := (C.term_congr hgi hgk).symm
  have hv : val (ι (C.F i k)) = vmin (C.term i k) := by
    rcases hne with h | h | h | h
    · exact (C.lowF_ne_iff i k).1 h
    · have := (C.lowF_ne_iff i k').1 h; rw [t1, v1] at this; exact this
    · have := (C.lowF_ne_iff i' k).1 h; rw [t2, v2] at this; exact this
    · have := (C.lowF_ne_iff i' k').1 h; rw [t3, v3] at this; exact this
  have h0 : C.lowF i k ≠ 0 := (C.lowF_ne_iff i k).2 hv
  obtain ⟨n1, r1⟩ := s5c_low_red C i k
  obtain ⟨n2, r2⟩ := s5c_low_red C i k'
  obtain ⟨n3, r3⟩ := s5c_low_red C i' k
  obtain ⟨n4, r4⟩ := s5c_low_red C i' k'
  rw [t1] at n2 r2
  rw [t2] at n3 r3
  rw [t3] at n4 r4
  have ha0 : C.term i k (lowIdx (C.term i k)) ≠ 0 := C.term_ne _ _ _
  have e1 : ‖ι (C.F i k) / C.term i k (lowIdx (C.term i k))‖ = 1 :=
    (s5c_red_ne_iff n1).1 (by rw [r1]; exact h0)
  rw [← r1, ← r2, ← r3, ← r4, s5c_red_add4 n1 n2 n3 n4]
  have hF1 := C.F_ne i k
  have key : ι (C.F i k) / C.term i k (lowIdx (C.term i k)) +
      ι (C.F i k') / C.term i k (lowIdx (C.term i k)) +
      ι (C.F i' k) / C.term i k (lowIdx (C.term i k)) +
      ι (C.F i' k') / C.term i k (lowIdx (C.term i k)) =
      ι ((C.F i k + C.F i k' + C.F i' k + C.F i' k') / C.F i k) *
        (ι (C.F i k) / C.term i k (lowIdx (C.term i k))) := by
    generalize C.term i k (lowIdx (C.term i k)) = a0 at ha0 ⊢
    have i1 := (map_ne_zero ι).2 hF1
    simp only [map_div₀, map_add]
    field_simp
  rw [key]
  exact red_ne_zero_of_norm_eq_one (by rw [norm_mul, hsum, e1, one_mul])

/-- The common phase after entrywise inversion (including the root-of-unity factors) has absolute
value one. -/
theorem inv_hz (j : ZMod 7) :
    ‖(C.z j)⁻¹ * invFac C.P1.r (C.P1.τ j) * invFac C.P2.r (C.P2.τ j)‖ = 1 := by
  rw [norm_mul, norm_mul, norm_inv, C.hz, norm_invFac C.P1.hr, norm_invFac C.P2.hr]
  norm_num

/-- After entrywise inversion the row and column factors still satisfy `|fr fc|² = 7`. -/
theorem inv_hfrc (i k : ZMod 7) :
    ‖(starRingEnd ℂ (C.fr i) * invFac C.P3.r (C.P3.σ i) / invFac C.P1.r (C.P1.σ i)) *
      (starRingEnd ℂ (C.fc k) * invFac C.P3.r (C.P3.τ k) / invFac C.P2.r (C.P2.σ k))‖ ^ 2 = 7 := by
  have h := C.hfrc i k
  rw [norm_mul] at h
  simp only [norm_mul, norm_div, RCLike.norm_conj, norm_invFac C.P1.hr, norm_invFac C.P2.hr,
    norm_invFac C.P3.hr, div_one, mul_one]
  exact h

/-- The raw sum after entrywise inversion: `∑ⱼ (z_j)⁻¹ s s' P1⁻ P2⁻ = (7 / F) / (s₁ s₂)`. -/
private theorem s5c_inv_sum (C : VConf) (i k : ZMod 7) :
    ∑ j, (C.z j)⁻¹ * invFac C.P1.r (C.P1.τ j) * invFac C.P2.r (C.P2.τ j) * C.P1.inv.Q i j *
        C.P2.inv.Q k j =
      7 / C.F i k / (invFac C.P1.r (C.P1.σ i) * invFac C.P2.r (C.P2.σ k)) := by
  rw [← s5c_sum_inv C, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have q1 := C.P1.Q_inv i j
  have q2 := C.P2.Q_inv k j
  have s1 := invFac_ne_zero C.P1.hr (C.P1.σ i)
  have s1' := invFac_ne_zero C.P1.hr (C.P1.τ j)
  have s2 := invFac_ne_zero C.P2.hr (C.P2.σ k)
  have s2' := invFac_ne_zero C.P2.hr (C.P2.τ j)
  have e1 : C.P1.inv.Q i j =
      (C.P1.Q i j)⁻¹ / (invFac C.P1.r (C.P1.σ i) * invFac C.P1.r (C.P1.τ j)) := by
    rw [q1]; field_simp
  have e2 : C.P2.inv.Q k j =
      (C.P2.Q k j)⁻¹ / (invFac C.P2.r (C.P2.σ k) * invFac C.P2.r (C.P2.τ j)) := by
    rw [q2]; field_simp
  rw [e1, e2]
  have := C.z_ne j
  have := C.P1.Q_ne_zero i j
  have := C.P2.Q_ne_zero k j
  field_simp

/-- The product-sum identity after entrywise inversion: `∑ⱼ (z_j P1 P2)⁻¹ = conj F` (unimodular
phases); the row and column factors are then rearranged by the entrywise inversion formula
`PetPar.Q_inv`. -/
theorem inv_sumF (i k : ZMod 7) :
    ∑ j, (C.z j)⁻¹ * invFac C.P1.r (C.P1.τ j) * invFac C.P2.r (C.P2.τ j) * C.P1.inv.Q i j *
        C.P2.inv.Q k j =
      (starRingEnd ℂ (C.fr i) * invFac C.P3.r (C.P3.σ i) / invFac C.P1.r (C.P1.σ i)) *
        (starRingEnd ℂ (C.fc k) * invFac C.P3.r (C.P3.τ k) / invFac C.P2.r (C.P2.σ k)) *
        C.P3.inv.Q i k := by
  rw [s5c_inv_sum, ← s5c_conj_F C, C.F_eq, map_mul, map_mul,
    ← s5c_inv_eq_conj (C.P3.norm_Q i k), C.P3.Q_inv i k]
  have := invFac_ne_zero C.P1.hr (C.P1.σ i)
  have := invFac_ne_zero C.P2.hr (C.P2.σ k)
  field_simp

/-- Entrywise inversion (in the four-base note: inverting entrywise and then swapping `A, D` in each
of the two tables exchanges high and low): all three tables are replaced by their entrywise inverses
(`r ↦ r²`, labels relabelled by `invPerm`), and the common phase is inverted. -/
noncomputable def inv : VConf where
  P1 := C.P1.inv
  P2 := C.P2.inv
  P3 := C.P3.inv
  z := fun j => (C.z j)⁻¹ * invFac C.P1.r (C.P1.τ j) * invFac C.P2.r (C.P2.τ j)
  fr := fun i => starRingEnd ℂ (C.fr i) * invFac C.P3.r (C.P3.σ i) / invFac C.P1.r (C.P1.σ i)
  fc := fun k => starRingEnd ℂ (C.fc k) * invFac C.P3.r (C.P3.τ k) / invFac C.P2.r (C.P2.σ k)
  hz := C.inv_hz
  hfrc := C.inv_hfrc
  sumF := C.inv_sumF

/-- The first table after entrywise inversion. -/
@[simp] theorem inv_P1 : C.inv.P1 = C.P1.inv := rfl
/-- The second table after entrywise inversion. -/
@[simp] theorem inv_P2 : C.inv.P2 = C.P2.inv := rfl
/-- The third table after entrywise inversion. -/
@[simp] theorem inv_P3 : C.inv.P3 = C.P3.inv := rfl

/-- The valuation of the common phase changes sign (the root-of-unity factors are units in
`ℂ₇`). -/
theorem inv_β (j : ZMod 7) : C.inv.β j = -C.β j := by
  change val (ι ((C.z j)⁻¹ * invFac C.P1.r (C.P1.τ j) * invFac C.P2.r (C.P2.τ j))) =
    -val (ι (C.z j))
  have h1 := (map_ne_zero ι).2 (invFac_ne_zero C.P1.hr (C.P1.τ j))
  have h2 := (map_ne_zero ι).2 (invFac_ne_zero C.P2.hr (C.P2.τ j))
  have h0 := (map_ne_zero ι).2 (inv_ne_zero (C.z_ne j))
  rw [map_mul, map_mul, val_mul (mul_ne_zero h0 h1) h2, val_mul h0 h1,
    s5c_val_ι_invFac C.P1.hr, s5c_val_ι_invFac C.P2.hr, map_inv₀, val_inv]
  ring

/-- After entrywise inversion the valuation of the common phase changes sign. -/
theorem inv_zv_val (j : ZMod 7) : val (C.inv.zv j) = -val (C.zv j) := C.inv_β j

/-- Entrywise inversion turns `argmin β` into the original `argmax β`. -/
theorem inv_lowSet : lowSet C.inv.zv = highSet C.zv := lowSet_of_val_neg C.inv_zv_val
/-- Entrywise inversion turns `argmax β` into the original `argmin β`. -/
theorem inv_highSet : highSet C.inv.zv = lowSet C.zv := highSet_of_val_neg C.inv_zv_val
/-- After entrywise inversion, `min β` is the original `-max β`. -/
theorem inv_vmin : vmin C.inv.zv = -vmax C.zv := vmin_of_val_neg C.inv_zv_val
/-- After entrywise inversion, `max β` is the original `-min β`. -/
theorem inv_vmax : vmax C.inv.zv = -vmin C.zv := vmax_of_val_neg C.inv_zv_val

/-- The valuation of `F`: `F^{inv} = conj F / (root of unity) = 7 / F / (root of unity)`. -/
theorem inv_val_F (i k : ZMod 7) : val (ι (C.inv.F i k)) = 6 - val (ι (C.F i k)) := by
  have e : C.inv.F i k =
      7 / C.F i k / (invFac C.P1.r (C.P1.σ i) * invFac C.P2.r (C.P2.σ k)) := s5c_inv_sum C i k
  have h1 := (map_ne_zero ι).2 (invFac_ne_zero C.P1.hr (C.P1.σ i))
  have h2 := (map_ne_zero ι).2 (invFac_ne_zero C.P2.hr (C.P2.σ k))
  have hF := (map_ne_zero ι).2 (C.F_ne i k)
  rw [e, map_div₀, map_div₀, map_mul, ι_seven, val_div (div_ne_zero s5c_seven_ne hF)
    (mul_ne_zero h1 h2), val_div s5c_seven_ne hF, val_mul h1 h2, s5c_val_ι_invFac C.P1.hr,
    s5c_val_ι_invFac C.P2.hr, val_seven]
  ring

/-- The valuations of the terms change sign entrywise (`invPerm` swaps `A, D`, which negates
`patZ`). -/
theorem inv_term_val (i k j : ZMod 7) : val (C.inv.term i k j) = -val (C.term i k j) := by
  rw [C.inv.val_term, C.val_term, C.inv_β]
  have e1 : C.inv.P1.par = C.P1.par := rfl
  have e2 : C.inv.P2.par = C.P2.par := rfl
  have h1 : patZ (C.inv.P1.σ i) (C.inv.P1.τ j) = -patZ (C.P1.σ i) (C.P1.τ j) :=
    s5c_patZ_inv _ _
  have h2 : patZ (C.inv.P2.σ k) (C.inv.P2.τ j) = -patZ (C.P2.σ k) (C.P2.τ j) :=
    s5c_patZ_inv _ _
  rw [e1, e2, h1, h2]
  push_cast
  ring

/-- Entrywise inversion exchanges the low end and the high end (at nonzero positions). -/
theorem inv_lowF_ne (i k : ZMod 7) : C.inv.lowF i k ≠ 0 ↔ C.highF i k ≠ 0 := by
  rw [lowF_ne_iff, highF_ne_iff, inv_val_F, vmin_of_val_neg (C.inv_term_val i k)]
  constructor <;> intro h <;> linarith

/-- Entrywise inversion exchanges the high end and the low end (at nonzero positions). -/
theorem inv_highF_ne (i k : ZMod 7) : C.inv.highF i k ≠ 0 ↔ C.lowF i k ≠ 0 := by
  rw [highF_ne_iff, lowF_ne_iff, inv_val_F, vmax_of_val_neg (C.inv_term_val i k)]
  constructor <;> intro h <;> linarith

/-- If both labels lie outside the triple, the root-of-unity factor is one. -/
theorem inv_z_eq {j : ZMod 7} (h1 : C.P1.τ j ∉ petG) (h2 : C.P2.τ j ∉ petG) :
    C.inv.z j = (C.z j)⁻¹ := by
  change (C.z j)⁻¹ * invFac C.P1.r (C.P1.τ j) * invFac C.P2.r (C.P2.τ j) = (C.z j)⁻¹
  rw [invFac_of_not_G _ h1, invFac_of_not_G _ h2, mul_one, mul_one]

/-- Duality (end of §1 of part four of the four-base note: swap the two tables and invert at the
same time; §3 of part six: transposition exchanges forward and inverse and swaps `A, D` of both
tables): preserves the mixed orientation `(4, 2)` and exchanges the high and low ends. -/
noncomputable def dual : VConf := C.swap.inv

/-- Duality turns `argmin β` into the original `argmax β`. -/
theorem dual_lowSet : lowSet C.dual.zv = highSet C.zv := C.swap.inv_lowSet
/-- Duality turns `argmax β` into the original `argmin β`. -/
theorem dual_highSet : highSet C.dual.zv = lowSet C.zv := C.swap.inv_highSet
/-- After duality, `min β` is the original `-max β`. -/
theorem dual_vmin : vmin C.dual.zv = -vmax C.zv := C.swap.inv_vmin
/-- After duality, `max β` is the original `-min β`. -/
theorem dual_vmax : vmax C.dual.zv = -vmin C.zv := C.swap.inv_vmax

/-- The low end of the dual (after transposing) is the original high end (at nonzero
positions). -/
theorem dual_lowF_ne (i k : ZMod 7) : C.dual.lowF k i ≠ 0 ↔ C.highF i k ≠ 0 := by
  rw [dual, inv_lowF_ne, swap_highF]

/-- The high end of the dual (after transposing) is the original low end (at nonzero
positions). -/
theorem dual_highF_ne (i k : ZMod 7) : C.dual.highF k i ≠ 0 ↔ C.lowF i k ≠ 0 := by
  rw [dual, inv_highF_ne, swap_lowF]

/-- The first table of the dual. -/
@[simp] theorem dual_P1 : C.dual.P1 = C.P2.inv := rfl
/-- The second table of the dual. -/
@[simp] theorem dual_P2 : C.dual.P2 = C.P1.inv := rfl
/-- The third table of the dual. -/
@[simp] theorem dual_P3 : C.dual.P3 = C.P3.T.inv := rfl

end VConf

/-! ## 4. The contradiction for at most five directions (§5 of part three and §4 of part one of the
four-base note)

In the cell `(G, G)` the terms contain no parameter powers, and `term = zv`. The column vectors cut
out by the first table on the three `G` rows have only five directions: the three columns of the
triple, the common column `h` of `A`, and the common column `1` of `D` (§4 of part one). A table
with `ρ = 4` gives type `p` in the forward direction (any three directions independent) and type
`q` in the inverse direction (the five directions lie in a common two-dimensional space, any two
independent); for a table with `ρ = 2` it is the other way round. -/

/-- Direction representatives: the two columns of `A` give the same direction (denoted `3`), and the
two columns of `D` give the same direction (denoted `5`). -/
noncomputable def canon (g : ZMod 7) : ZMod 7 := if g ∈ petA then 3 else if g ∈ petD then 5 else g

/-! ### 4.0 Private auxiliary lemmas: finite checks for direction vectors -/

/-- The range `{0, 1, 2, 3, 5}` of direction labels. -/
private def s5c_D5 : Finset (ZMod 7) := {0, 1, 2, 3, 5}

private theorem s5c_canon_D5 : ∀ t ∈ (Finset.univ : Finset (ZMod 7)), canon t ∈ s5c_D5 := by
  decide

/-- On the `G` rows the two columns of `A` have the same coefficients, as do the two columns of
`D`. -/
private theorem s5c_canon_coef (ρ : k7) {g : ZMod 7} (hg : g ∈ petG) (t : ZMod 7) :
    petCoef ρ g t = petCoef ρ g (canon t) := by
  have hg' : ∀ g ∈ petG, g = 0 ∨ g = 1 ∨ g = 2 := by decide
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by revert t; decide
  rcases hg' g hg with rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem s5c_minorZ : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ b1 ∈ s5c_D5, ∀ b2 ∈ s5c_D5,
    b1 ≠ b2 → ∀ g ∈ petG, ∀ g' ∈ petG, g ≠ g' →
    petCoefZ ρ₀ g b1 * petCoefZ ρ₀ g' b2 ≠ petCoefZ ρ₀ g b2 * petCoefZ ρ₀ g' b1 := by
  decide

private theorem s5c_pow6Z : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ g ∈ (Finset.univ : Finset (ZMod 7)),
    ∀ t ∈ (Finset.univ : Finset (ZMod 7)), petCoefZ ρ₀ g t ^ 6 = 1 := by
  decide

private theorem s5c_phi2Z : ∀ t ∈ (Finset.univ : Finset (ZMod 7)),
    4 * petCoefZ 2 0 t + petCoefZ 2 1 t + 2 * petCoefZ 2 2 t = 0 := by
  decide

private theorem s5c_phi4Z : ∀ t ∈ (Finset.univ : Finset (ZMod 7)),
    4 * petCoefZ 4 0 t ^ 5 + petCoefZ 4 1 t ^ 5 + 2 * petCoefZ 4 2 t ^ 5 = 0 := by
  decide

private theorem s5c_det4Z : ∀ b1 ∈ s5c_D5, ∀ b2 ∈ s5c_D5, ∀ b3 ∈ s5c_D5, b1 ≠ b2 → b1 ≠ b3 →
    b2 ≠ b3 →
    petCoefZ 4 0 b1 * (petCoefZ 4 1 b2 * petCoefZ 4 2 b3 - petCoefZ 4 2 b2 * petCoefZ 4 1 b3) +
    petCoefZ 4 1 b1 * (petCoefZ 4 2 b2 * petCoefZ 4 0 b3 - petCoefZ 4 0 b2 * petCoefZ 4 2 b3) +
    petCoefZ 4 2 b1 * (petCoefZ 4 0 b2 * petCoefZ 4 1 b3 - petCoefZ 4 1 b2 * petCoefZ 4 0 b3) ≠ 0 := by
  decide

private theorem s5c_det2Z : ∀ b1 ∈ s5c_D5, ∀ b2 ∈ s5c_D5, ∀ b3 ∈ s5c_D5, b1 ≠ b2 → b1 ≠ b3 →
    b2 ≠ b3 →
    petCoefZ 2 0 b1 ^ 5 * (petCoefZ 2 1 b2 ^ 5 * petCoefZ 2 2 b3 ^ 5 -
      petCoefZ 2 2 b2 ^ 5 * petCoefZ 2 1 b3 ^ 5) +
    petCoefZ 2 1 b1 ^ 5 * (petCoefZ 2 2 b2 ^ 5 * petCoefZ 2 0 b3 ^ 5 -
      petCoefZ 2 0 b2 ^ 5 * petCoefZ 2 2 b3 ^ 5) +
    petCoefZ 2 2 b1 ^ 5 * (petCoefZ 2 0 b2 ^ 5 * petCoefZ 2 1 b3 ^ 5 -
      petCoefZ 2 1 b2 ^ 5 * petCoefZ 2 0 b3 ^ 5) ≠ 0 := by
  decide

private theorem s5c_cast2 {ρ : k7} (h : ρ = 2) : ρ = ZMod.castHom (dvd_refl 7) k7 2 := by
  rw [h]; exact (map_ofNat _ 2).symm

private theorem s5c_cast4 {ρ : k7} (h : ρ = 4) : ρ = ZMod.castHom (dvd_refl 7) k7 4 := by
  rw [h]; exact (map_ofNat _ 4).symm

/-- Two directions are independent on any two coordinates of `G` (`k7` version). -/
private theorem s5c_minor {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {b1 b2 g g' : ZMod 7}
    (hb1 : b1 ∈ s5c_D5) (hb2 : b2 ∈ s5c_D5) (hb : b1 ≠ b2) (hg : g ∈ petG) (hg' : g' ∈ petG)
    (hgg : g ≠ g') :
    petCoef ρ g b1 * petCoef ρ g' b2 - petCoef ρ g b2 * petCoef ρ g' b1 ≠ 0 := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  simp only [petCoef_cast, Matrix.map_apply, ← map_mul, ← map_sub]
  rw [map_ne_zero]
  exact sub_ne_zero.2 (s5c_minorZ ρ₀ hρ₀ b1 hb1 b2 hb2 hb g hg g' hg' hgg)

private theorem s5c_coef_inv {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) (g t : ZMod 7) :
    (petCoef ρ g t)⁻¹ = petCoef ρ g t ^ 5 := by
  have h6 : petCoef ρ g t ^ 6 = 1 := by
    obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
    rw [petCoef_cast, Matrix.map_apply, ← map_pow,
      s5c_pow6Z ρ₀ hρ₀ g (Finset.mem_univ _) t (Finset.mem_univ _), map_one]
  apply inv_eq_of_mul_eq_one_right
  calc petCoef ρ g t * petCoef ρ g t ^ 5 = petCoef ρ g t ^ 6 := by ring
    _ = 1 := h6

private theorem s5c_minor_inv {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {b1 b2 g g' : ZMod 7}
    (hb1 : b1 ∈ s5c_D5) (hb2 : b2 ∈ s5c_D5) (hb : b1 ≠ b2) (hg : g ∈ petG) (hg' : g' ∈ petG)
    (hgg : g ≠ g') :
    (petCoef ρ g b1)⁻¹ * (petCoef ρ g' b2)⁻¹ - (petCoef ρ g b2)⁻¹ * (petCoef ρ g' b1)⁻¹ ≠ 0 := by
  have hm := s5c_minor hρ hb1 hb2 hb hg hg' hgg
  intro h
  apply hm
  have e := sub_eq_zero.1 h
  rw [← mul_inv, ← mul_inv] at e
  rw [inv_inj.1 e, sub_self]

private theorem s5c_phi2 {ρ : k7} (hρ : ρ = 2) (t : ZMod 7) :
    4 * petCoef ρ 0 t + petCoef ρ 1 t + 2 * petCoef ρ 2 t = 0 := by
  rw [s5c_cast2 hρ, petCoef_cast]
  simp only [Matrix.map_apply]
  have := congrArg (ZMod.castHom (dvd_refl 7) k7) (s5c_phi2Z t (Finset.mem_univ t))
  simp only [map_add, map_mul, map_ofNat, map_zero] at this
  exact this

private theorem s5c_phi4inv {ρ : k7} (hρ : ρ = 4) (t : ZMod 7) :
    4 * (petCoef ρ 0 t)⁻¹ + (petCoef ρ 1 t)⁻¹ + 2 * (petCoef ρ 2 t)⁻¹ = 0 := by
  have hc : ρ ^ 2 + ρ + 1 = 0 := by
    rw [hρ]
    have h21 : ((21 : ℕ) : k7) = 0 := (k7_cast_eq_zero 21).2 (by norm_num)
    push_cast at h21
    linear_combination h21
  rw [s5c_coef_inv hc, s5c_coef_inv hc, s5c_coef_inv hc, s5c_cast4 hρ, petCoef_cast]
  simp only [Matrix.map_apply]
  have := congrArg (ZMod.castHom (dvd_refl 7) k7) (s5c_phi4Z t (Finset.mem_univ t))
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at this
  exact this

private theorem s5c_det4 {ρ : k7} (hρ : ρ = 4) {b1 b2 b3 : ZMod 7} (h1 : b1 ∈ s5c_D5)
    (h2 : b2 ∈ s5c_D5) (h3 : b3 ∈ s5c_D5) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3) :
    petCoef ρ 0 b1 * (petCoef ρ 1 b2 * petCoef ρ 2 b3 - petCoef ρ 2 b2 * petCoef ρ 1 b3) +
    petCoef ρ 1 b1 * (petCoef ρ 2 b2 * petCoef ρ 0 b3 - petCoef ρ 0 b2 * petCoef ρ 2 b3) +
    petCoef ρ 2 b1 * (petCoef ρ 0 b2 * petCoef ρ 1 b3 - petCoef ρ 1 b2 * petCoef ρ 0 b3) ≠ 0 := by
  rw [s5c_cast4 hρ, petCoef_cast]
  simp only [Matrix.map_apply, ← map_mul, ← map_sub, ← map_add]
  rw [map_ne_zero]
  exact s5c_det4Z b1 h1 b2 h2 b3 h3 h12 h13 h23

private theorem s5c_det2inv {ρ : k7} (hρ : ρ = 2) {b1 b2 b3 : ZMod 7} (h1 : b1 ∈ s5c_D5)
    (h2 : b2 ∈ s5c_D5) (h3 : b3 ∈ s5c_D5) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3) :
    (petCoef ρ 0 b1)⁻¹ * ((petCoef ρ 1 b2)⁻¹ * (petCoef ρ 2 b3)⁻¹ -
      (petCoef ρ 2 b2)⁻¹ * (petCoef ρ 1 b3)⁻¹) +
    (petCoef ρ 1 b1)⁻¹ * ((petCoef ρ 2 b2)⁻¹ * (petCoef ρ 0 b3)⁻¹ -
      (petCoef ρ 0 b2)⁻¹ * (petCoef ρ 2 b3)⁻¹) +
    (petCoef ρ 2 b1)⁻¹ * ((petCoef ρ 0 b2)⁻¹ * (petCoef ρ 1 b3)⁻¹ -
      (petCoef ρ 1 b2)⁻¹ * (petCoef ρ 0 b3)⁻¹) ≠ 0 := by
  have hc : ρ ^ 2 + ρ + 1 = 0 := by
    rw [hρ]
    have h7 : ((7 : ℕ) : k7) = 0 := (k7_cast_eq_zero 7).2 dvd_rfl
    push_cast at h7
    linear_combination h7
  simp only [s5c_coef_inv hc]
  rw [s5c_cast2 hρ, petCoef_cast]
  simp only [Matrix.map_apply, ← map_pow, ← map_mul, ← map_sub, ← map_add]
  rw [map_ne_zero]
  exact s5c_det2Z b1 h1 b2 h2 b3 h3 h12 h13 h23

/-- If a sum of two rank-one terms vanishes at two coordinates simultaneously, the coefficients
vanish. -/
private theorem s5c_two_rank1 {α β a1 b1 a2 b2 : k7} (hα : α ≠ 0) (hm : a1 * b2 - b1 * a2 ≠ 0)
    (e1 : α * a1 + β * b1 = 0) (e2 : α * a2 + β * b2 = 0) : False := by
  have : α * (a1 * b2 - b1 * a2) = 0 := by linear_combination b2 * e1 - b1 * e2
  rcases mul_eq_zero.1 this with h | h
  · exact hα h
  · exact hm h

/-- A sum of three rank-one terms (with pairwise independent left and right directions) cannot
vanish on two rows and two columns. -/
private theorem s5c_three_rank1 {wx wy wz px py pz px' py' pz' qx qy qz qx' qy' qz' : k7}
    (hwy : wy ≠ 0) (hmp : px' * py - py' * px ≠ 0) (hmq : qy * qz' - qz * qy' ≠ 0)
    (e1 : wx * px * qx + wy * py * qy + wz * pz * qz = 0)
    (e2 : wx * px * qx' + wy * py * qy' + wz * pz * qz' = 0)
    (e3 : wx * px' * qx + wy * py' * qy + wz * pz' * qz = 0)
    (e4 : wx * px' * qx' + wy * py' * qy' + wz * pz' * qz' = 0) : False := by
  have : wy * (px' * py - py' * px) * (qy * qz' - qz * qy') = 0 := by
    linear_combination (qz' * px') * e1 - (qz' * px) * e3 - (qz * px') * e2 + (qz * px) * e4
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact hwy h'
    · exact hmp h'
  · exact hmq h

/-- Cramer's rule (order three). -/
private theorem s5c_cramer {cx cy cz a0 a1 a2 b0 b1 b2 c0 c1 c2 : k7}
    (hdet : a0 * (b1 * c2 - b2 * c1) + a1 * (b2 * c0 - b0 * c2) + a2 * (b0 * c1 - b1 * c0) ≠ 0)
    (e0 : cx * a0 + cy * b0 + cz * c0 = 0) (e1 : cx * a1 + cy * b1 + cz * c1 = 0)
    (e2 : cx * a2 + cy * b2 + cz * c2 = 0) : cx = 0 := by
  have : cx * (a0 * (b1 * c2 - b2 * c1) + a1 * (b2 * c0 - b0 * c2) +
      a2 * (b0 * c1 - b1 * c0)) = 0 := by
    linear_combination (b1 * c2 - b2 * c1) * e0 + (b2 * c0 - b0 * c2) * e1 +
      (b0 * c1 - b1 * c0) * e2
  exact (mul_eq_zero.1 this).resolve_right hdet

private theorem s5c_k7_four_ne : (4 : k7) ≠ 0 := by
  intro h
  have : ((4 : ℕ) : k7) = 0 := by exact_mod_cast h
  rw [k7_cast_eq_zero] at this
  norm_num at this

private theorem s5c_k7_two_ne : (2 : k7) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : k7) = 0 := by exact_mod_cast h
  rw [k7_cast_eq_zero] at this
  norm_num at this

/-- If `4 a₀ + a₁ + 2 a₂ = 0` and not all terms vanish, at least two terms are nonzero. -/
private theorem s5c_rel_two {a0 a1 a2 : k7} (h : 4 * a0 + a1 + 2 * a2 = 0)
    (hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0) :
    (a0 ≠ 0 ∧ a1 ≠ 0) ∨ (a0 ≠ 0 ∧ a2 ≠ 0) ∨ (a1 ≠ 0 ∧ a2 ≠ 0) := by
  rcases hne with h0 | h0 | h0
  · by_cases e1 : a1 = 0
    · by_cases e2 : a2 = 0
      · exfalso
        apply h0
        have : 4 * a0 = 0 := by rw [e1, e2] at h; linear_combination h
        exact (mul_eq_zero.1 this).resolve_left s5c_k7_four_ne
      · exact Or.inr (Or.inl ⟨h0, e2⟩)
    · exact Or.inl ⟨h0, e1⟩
  · by_cases e0 : a0 = 0
    · by_cases e2 : a2 = 0
      · exfalso
        apply h0
        rw [e0, e2] at h; linear_combination h
      · exact Or.inr (Or.inr ⟨h0, e2⟩)
    · exact Or.inl ⟨e0, h0⟩
  · by_cases e0 : a0 = 0
    · by_cases e1 : a1 = 0
      · exfalso
        apply h0
        have : 2 * a2 = 0 := by rw [e0, e1] at h; linear_combination h
        exact (mul_eq_zero.1 this).resolve_left s5c_k7_two_ne
      · exact Or.inr (Or.inr ⟨e1, h0⟩)
    · exact Or.inr (Or.inl ⟨e0, h0⟩)

private theorem s5c_two_le_card {s : Finset (ZMod 7)} {a b : ZMod 7} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : 2 ≤ s.card := by
  have hsub : ({a, b} : Finset (ZMod 7)) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at this
  exact this

private theorem s5c_two_zeros {S : Finset (ZMod 7)} (hS : S.card = 3) {p : ZMod 7 → Prop}
    [DecidablePred p] (h : (S.filter p).card < 2) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ p a ∧ ¬ p b := by
  have := Finset.card_filter_add_card_filter_not (s := S) p
  have h2 : 1 < (S.filter fun x => ¬ p x).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  exact ⟨a, (Finset.mem_filter.1 ha).1, b, (Finset.mem_filter.1 hb).1, hab,
    (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩

private theorem s5c_row_split {S L H : Finset (ZMod 7)} (hS : S.card = 3) (hL : L ⊆ S)
    (hH : H ⊆ S) (hd : Disjoint L H) (hL1 : 1 ≤ L.card) (hH2 : 2 ≤ H.card) :
    L.card = 1 ∧ ∀ k ∈ S, k ∈ L ∨ k ∈ H := by
  have hu : (L ∪ H).card = L.card + H.card := Finset.card_union_of_disjoint hd
  have hsub : L ∪ H ⊆ S := Finset.union_subset hL hH
  have hle := Finset.card_le_card hsub
  refine ⟨by omega, fun k hk => ?_⟩
  have heq : L ∪ H = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq] at hk
  exact Finset.mem_union.1 hk

private theorem s5c_card_le_one_of {S T : Finset (ZMod 7)} (hS : S.card = 3) (hT : T ⊆ S)
    {a b : ZMod 7} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha' : a ∉ T) (hb' : b ∉ T) :
    T.card ≤ 1 := by
  have hsub : T ⊆ (S.erase a).erase b := fun x hx =>
    Finset.mem_erase.2 ⟨fun e => hb' (by rw [← e]; exact hx),
      Finset.mem_erase.2 ⟨fun e => ha' (by rw [← e]; exact hx), hT hx⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
    Finset.card_erase_of_mem ha, hS] at h1
  omega

private theorem s5c_third {S : Finset (ZMod 7)} (hS : S.card = 3) {a b : ZMod 7} (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≠ b) : ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
  have h1 : ((S.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hS]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  have hm : c ∈ (S.erase a).erase b := by rw [hc]; exact Finset.mem_singleton_self _
  obtain ⟨hcb, hm'⟩ := Finset.mem_erase.1 hm
  obtain ⟨hca, hcS⟩ := Finset.mem_erase.1 hm'
  exact ⟨c, hcS, hca, hcb⟩

private theorem s5c_patZ_D : ∀ g ∈ petD, ∀ k : ZMod 7,
    patZ g k = if k ∈ petD then -1 else 0 := by decide

/-- The coefficients of the `G` rows on the `D` columns are one. -/
private theorem s5c_coef_GD (ρ : k7) {g t : ZMod 7} (hg : g ∈ petG) (ht : t ∈ petD) :
    petCoef ρ g t = 1 := by
  have hg' : ∀ g ∈ petG, g = 0 ∨ g = 1 ∨ g = 2 := by decide
  have ht' : ∀ t ∈ petD, t = 5 ∨ t = 6 := by decide
  rcases hg' g hg with rfl | rfl | rfl <;> rcases ht' t ht with rfl | rfl <;> rfl

private theorem s5c_AD_neZ : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ g ∈ petA, ∀ t ∈ petD,
    ∀ t' ∈ petD, t ≠ t' → petCoefZ ρ₀ g t ≠ petCoefZ ρ₀ g t' := by
  intro ρ₀ hρ g hg t ht t' ht' htt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
  have hg' : ∀ g ∈ petA, g = 3 ∨ g = 4 := by decide
  have ht2 : ∀ t ∈ petD, t = 5 ∨ t = 6 := by decide
  rcases hρ with rfl | rfl <;> rcases hg' g hg with rfl | rfl <;>
    rcases ht2 t ht with rfl | rfl <;> rcases ht2 t' ht' with rfl | rfl <;>
    first | exact absurd rfl htt | decide

/-- The coefficients of an `A` row on the two `D` columns are distinct. -/
private theorem s5c_coef_AD_ne {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {g t t' : ZMod 7}
    (hg : g ∈ petA) (ht : t ∈ petD) (ht' : t' ∈ petD) (htt : t ≠ t') :
    petCoef ρ g t ≠ petCoef ρ g t' := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast, Matrix.map_apply, Matrix.map_apply]
  exact fun h => s5c_AD_neZ ρ₀ hρ₀ g hg t ht t' ht' htt ((ZMod.castHom (dvd_refl 7) k7).injective h)

private theorem s5c_G_cases : ∀ g ∈ petG, g = 0 ∨ g = 1 ∨ g = 2 := by decide


namespace VConf

variable (C : VConf)

/-- The left and right direction labels given by the common point `j` in the cell `(G, G)`. -/
noncomputable def lab (j : ZMod 7) : ZMod 7 × ZMod 7 := (canon (C.P1.τ j), canon (C.P2.τ j))

/-- The weights at the low end merged by direction (§5 of part three: merging takes place only in
the cell `(G, G)`). -/
noncomputable def wLow (ab : ZMod 7 × ZMod 7) : k7 :=
  ∑ j ∈ Finset.univ.filter (fun j => C.lab j = ab), lowVec C.zv j

/-- The weights at the high end merged by direction. -/
noncomputable def wHigh (ab : ZMod 7 × ZMod 7) : k7 :=
  ∑ j ∈ Finset.univ.filter (fun j => C.lab j = ab), highVec C.zv j

/-- The direction labels with nonzero low-end weight. -/
noncomputable def supL : Finset (ZMod 7 × ZMod 7) := Finset.univ.filter fun ab => C.wLow ab ≠ 0

/-- The direction labels with nonzero high-end weight. -/
noncomputable def supH : Finset (ZMod 7 × ZMod 7) := Finset.univ.filter fun ab => C.wHigh ab ≠ 0

/-- The hypotheses of §5 of part three: `β` is not constant, both ends have nonzero weights after
merging, there are at most five directions in total, and within each end the left directions are
pairwise distinct, as are the right directions. -/
def FiveHyp : Prop :=
  vmin C.zv < vmax C.zv ∧ C.supL.Nonempty ∧ C.supH.Nonempty ∧ C.supL.card + C.supH.card ≤ 5 ∧
    Set.InjOn Prod.fst (C.supL : Set (ZMod 7 × ZMod 7)) ∧
    Set.InjOn Prod.snd (C.supL : Set (ZMod 7 × ZMod 7)) ∧
    Set.InjOn Prod.fst (C.supH : Set (ZMod 7 × ZMod 7)) ∧
    Set.InjOn Prod.snd (C.supH : Set (ZMod 7 × ZMod 7))

/-- The positions with nonzero low end in row `i` of the cell `(G, G)`. -/
noncomputable def lowRow (i : ZMod 7) : Finset (ZMod 7) :=
  (C.P2.rows petG).filter fun k => C.lowF i k ≠ 0

/-- The positions with nonzero low end in column `k` of the cell `(G, G)`. -/
noncomputable def lowCol (k : ZMod 7) : Finset (ZMod 7) :=
  (C.P1.rows petG).filter fun i => C.lowF i k ≠ 0

/-- The positions with nonzero high end in row `i` of the cell `(G, G)`. -/
noncomputable def highRow (i : ZMod 7) : Finset (ZMod 7) :=
  (C.P2.rows petG).filter fun k => C.highF i k ≠ 0

/-- The positions with nonzero high end in column `k` of the cell `(G, G)`. -/
noncomputable def highCol (k : ZMod 7) : Finset (ZMod 7) :=
  (C.P1.rows petG).filter fun i => C.highF i k ≠ 0

/-! ### 4.1 Private auxiliary lemmas: leading terms in the cell `(G, G)` -/

private theorem s5c_term_GG (C : VConf) {i k : ZMod 7} (hi : C.P1.σ i ∈ petG)
    (hk : C.P2.σ k ∈ petG) : C.term i k = C.zv := by
  funext j
  simp only [term, zv, s5c_patZ_G _ hi, s5c_patZ_G _ hk, zpow_zero, mul_one]

private theorem s5c_supL_dir (C : VConf) {ab : ZMod 7 × ZMod 7} (h : ab ∈ C.supL) :
    ab.1 ∈ s5c_D5 ∧ ab.2 ∈ s5c_D5 := by
  have hw : C.wLow ab ≠ 0 := (Finset.mem_filter.1 h).2
  obtain ⟨j, hj⟩ : ∃ j, C.lab j = ab := by
    by_contra hno
    push Not at hno
    apply hw
    unfold wLow
    rw [Finset.filter_false_of_mem (fun j _ => hno j), Finset.sum_empty]
  rw [← hj]
  exact ⟨s5c_canon_D5 _ (Finset.mem_univ _), s5c_canon_D5 _ (Finset.mem_univ _)⟩

private theorem s5c_supH_dir (C : VConf) {ab : ZMod 7 × ZMod 7} (h : ab ∈ C.supH) :
    ab.1 ∈ s5c_D5 ∧ ab.2 ∈ s5c_D5 := by
  have hw : C.wHigh ab ≠ 0 := (Finset.mem_filter.1 h).2
  obtain ⟨j, hj⟩ : ∃ j, C.lab j = ab := by
    by_contra hno
    push Not at hno
    apply hw
    unfold wHigh
    rw [Finset.filter_false_of_mem (fun j _ => hno j), Finset.sum_empty]
  rw [← hj]
  exact ⟨s5c_canon_D5 _ (Finset.mem_univ _), s5c_canon_D5 _ (Finset.mem_univ _)⟩

private theorem s5c_val_low_GG (C : VConf) {i k : ZMod 7} (hi : C.P1.σ i ∈ petG)
    (hk : C.P2.σ k ∈ petG) (h : C.lowF i k ≠ 0) : val (ι (C.F i k)) = vmin C.zv := by
  rw [(C.lowF_ne_iff i k).1 h, s5c_term_GG C hi hk]

private theorem s5c_val_high_GG (C : VConf) {i k : ZMod 7} (hi : C.P1.σ i ∈ petG)
    (hk : C.P2.σ k ∈ petG) (h : C.highF i k ≠ 0) : val (ι (C.F i k)) = 6 + vmax C.zv := by
  rw [(C.highF_ne_iff i k).1 h, s5c_term_GG C hi hk]

/-- The contradiction when a row difference takes three distinct values (third edge,
`rowdiff_two`). -/
private theorem s5c_rowdiff_contra (C : VConf) {i i' k₁ k₂ k₃ : ZMod 7}
    (e1 : val (ι (C.F i k₁)) - val (ι (C.F i' k₁)) = -(6 + vmax C.zv - vmin C.zv))
    (e2 : val (ι (C.F i k₂)) - val (ι (C.F i' k₂)) = 6 + vmax C.zv - vmin C.zv)
    (e3 : val (ι (C.F i k₃)) - val (ι (C.F i' k₃)) = 0) : False := by
  have hw := vmin_le_vmax C.zv
  rcases C.rowdiff_two i i' k₁ k₂ k₃ with h | h | h <;> linarith

private theorem s5c_symm_mem (P : PetPar) {h : ZMod 7} (hh : h ∈ petG) :
    P.σ.symm h ∈ P.rows petG := s5c_mem_rows.2 (by rwa [Equiv.apply_symm_apply])

private theorem s5c_symm_ne (P : PetPar) {h h' : ZMod 7} (hh : h ≠ h') :
    P.σ.symm h ≠ P.σ.symm h' := P.σ.symm.injective.ne hh

/-- If `ρ₂ = 2`, every row of the low-end leading terms in the cell `(G, G)` satisfies
`4 a₀ + a₁ + 2 a₂ = 0`. -/
private theorem s5c_row_rel_low (C : VConf) (h2 : C.P2.ρ = 2) {i : ZMod 7}
    (hi : C.P1.σ i ∈ petG) :
    4 * C.lowF i (C.P2.σ.symm 0) + C.lowF i (C.P2.σ.symm 1) + 2 * C.lowF i (C.P2.σ.symm 2) = 0 := by
  unfold lowF
  rw [s5c_term_GG C hi (by rw [Equiv.apply_symm_apply]; decide),
    s5c_term_GG C hi (by rw [Equiv.apply_symm_apply]; decide),
    s5c_term_GG C hi (by rw [Equiv.apply_symm_apply]; decide)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [PetPar.coef, Equiv.apply_symm_apply]
  linear_combination (lowVec C.zv j * petCoef C.P1.ρ (C.P1.σ i) (C.P1.τ j)) *
    s5c_phi2 h2 (C.P2.τ j)

/-- If `ρ₁ = 2`, every column of the low-end leading terms satisfies the same relation. -/
private theorem s5c_col_rel_low (C : VConf) (h1 : C.P1.ρ = 2) {k : ZMod 7}
    (hk : C.P2.σ k ∈ petG) :
    4 * C.lowF (C.P1.σ.symm 0) k + C.lowF (C.P1.σ.symm 1) k + 2 * C.lowF (C.P1.σ.symm 2) k = 0 := by
  unfold lowF
  rw [s5c_term_GG C (by rw [Equiv.apply_symm_apply]; decide) hk,
    s5c_term_GG C (by rw [Equiv.apply_symm_apply]; decide) hk,
    s5c_term_GG C (by rw [Equiv.apply_symm_apply]; decide) hk]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [PetPar.coef, Equiv.apply_symm_apply]
  linear_combination (lowVec C.zv j * petCoef C.P2.ρ (C.P2.σ k) (C.P2.τ j)) *
    s5c_phi2 h1 (C.P1.τ j)

/-- If `ρ₂ = 4`, every row of the high-end leading terms satisfies the same relation (the inverse
direction is of type `q`). -/
private theorem s5c_row_rel_high (C : VConf) (h2 : C.P2.ρ = 4) {i : ZMod 7}
    (hi : C.P1.σ i ∈ petG) :
    4 * C.highF i (C.P2.σ.symm 0) + C.highF i (C.P2.σ.symm 1) +
      2 * C.highF i (C.P2.σ.symm 2) = 0 := by
  unfold highF
  rw [s5c_term_GG C hi (by rw [Equiv.apply_symm_apply]; decide),
    s5c_term_GG C hi (by rw [Equiv.apply_symm_apply]; decide),
    s5c_term_GG C hi (by rw [Equiv.apply_symm_apply]; decide)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [PetPar.coef, Equiv.apply_symm_apply]
  linear_combination (highVec C.zv j * (petCoef C.P1.ρ (C.P1.σ i) (C.P1.τ j))⁻¹) *
    s5c_phi4inv h2 (C.P2.τ j)

/-- If `ρ₁ = 4`, every column of the high-end leading terms satisfies the same relation. -/
private theorem s5c_col_rel_high (C : VConf) (h1 : C.P1.ρ = 4) {k : ZMod 7}
    (hk : C.P2.σ k ∈ petG) :
    4 * C.highF (C.P1.σ.symm 0) k + C.highF (C.P1.σ.symm 1) k +
      2 * C.highF (C.P1.σ.symm 2) k = 0 := by
  unfold highF
  rw [s5c_term_GG C (by rw [Equiv.apply_symm_apply]; decide) hk,
    s5c_term_GG C (by rw [Equiv.apply_symm_apply]; decide) hk,
    s5c_term_GG C (by rw [Equiv.apply_symm_apply]; decide) hk]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [PetPar.coef, Equiv.apply_symm_apply]
  linear_combination (highVec C.zv j * (petCoef C.P2.ρ (C.P2.σ k) (C.P2.τ j))⁻¹) *
    s5c_phi4inv h1 (C.P1.τ j)

/-- A nonzero row satisfying `4 a₀ + a₁ + 2 a₂ = 0` has at least two nonzero positions. -/
private theorem s5c_row_two (P : PetPar) {f : ZMod 7 → k7}
    (hrel : 4 * f (P.σ.symm 0) + f (P.σ.symm 1) + 2 * f (P.σ.symm 2) = 0)
    {k : ZMod 7} (hk : k ∈ P.rows petG) (hne : f k ≠ 0) :
    2 ≤ ((P.rows petG).filter fun k => f k ≠ 0).card := by
  have hne' : f (P.σ.symm 0) ≠ 0 ∨ f (P.σ.symm 1) ≠ 0 ∨ f (P.σ.symm 2) ≠ 0 := by
    rcases s5c_G_cases _ (s5c_mem_rows.1 hk) with e | e | e
    · left; rw [← e, Equiv.symm_apply_apply]; exact hne
    · right; left; rw [← e, Equiv.symm_apply_apply]; exact hne
    · right; right; rw [← e, Equiv.symm_apply_apply]; exact hne
  have m0 := s5c_symm_mem P (h := 0) (by decide)
  have m1 := s5c_symm_mem P (h := 1) (by decide)
  have m2 := s5c_symm_mem P (h := 2) (by decide)
  rcases s5c_rel_two hrel hne' with ⟨e0, e1⟩ | ⟨e0, e2⟩ | ⟨e1, e2⟩
  · exact s5c_two_le_card (Finset.mem_filter.2 ⟨m0, e0⟩) (Finset.mem_filter.2 ⟨m1, e1⟩)
      (s5c_symm_ne P (by decide))
  · exact s5c_two_le_card (Finset.mem_filter.2 ⟨m0, e0⟩) (Finset.mem_filter.2 ⟨m2, e2⟩)
      (s5c_symm_ne P (by decide))
  · exact s5c_two_le_card (Finset.mem_filter.2 ⟨m1, e1⟩) (Finset.mem_filter.2 ⟨m2, e2⟩)
      (s5c_symm_ne P (by decide))

/-- The high-end leading-term vector vanishes outside the highest layer. -/
private theorem s5c_highVec_zero {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {l : ZMod 7}
    (hl : l ∉ highSet x) : highVec x l = 0 := by
  by_contra hne
  have : l ∈ vsupp (highVec x) := by simp [vsupp, hne]
  rw [vsupp_highVec hx] at this
  exact hl this

/-- If the high-end leading terms at two points of the highest layer sum to zero, the two points
have opposite leading coefficients. -/
private theorem s5c_opp_of_high {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {j j' : ZMod 7}
    (hj : j ∈ highSet x) (hj' : j' ∈ highSet x)
    (hs : highVec x j + highVec x j' = 0) : ‖x j' / x j + 1‖ < 1 := by
  set l0 := lowIdx fun k => (x k)⁻¹
  have hinv : ∀ k, (x k)⁻¹ ≠ 0 := fun k => inv_ne_zero (hx k)
  have hl0 : val ((x l0)⁻¹) = -vmax x := by
    have := val_lowIdx hinv
    rw [vmin_inv hx] at this
    exact this
  have hn : ∀ m ∈ highSet x, ‖(x m)⁻¹ / (x l0)⁻¹‖ = 1 := by
    intro m hm
    rw [s5c_norm_one_iff_val (hinv m) (hinv l0), hl0, val_inv]
    rw [(Finset.mem_filter.1 hm).2]
  have e1 : highVec x j = red ((x j)⁻¹ / (x l0)⁻¹) := rfl
  have e2 : highVec x j' = red ((x j')⁻¹ / (x l0)⁻¹) := rfl
  have hq : x j' / x j = ((x j)⁻¹ / (x l0)⁻¹) / ((x j')⁻¹ / (x l0)⁻¹) := by
    have := hx j; have := hx j'; have := hx l0
    field_simp
  obtain ⟨hn3, hr3⟩ := s5c_red_div (hn j hj) (hn j' hj')
  rw [hq]
  have hne : red ((x j')⁻¹ / (x l0)⁻¹) ≠ 0 := red_ne_zero_of_norm_eq_one (hn j' hj')
  have hred : red (((x j)⁻¹ / (x l0)⁻¹) / ((x j')⁻¹ / (x l0)⁻¹)) = -1 := by
    rw [hr3, ← e1, ← e2]
    have : highVec x j = -highVec x j' := by linear_combination hs
    rw [this, neg_div, div_self (by rw [e2]; exact hne)]
  have hle : ‖((x j)⁻¹ / (x l0)⁻¹) / ((x j')⁻¹ / (x l0)⁻¹) + 1‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn3.le (by rw [norm_one]))
  rw [← red_eq_zero_iff hle, red_add hn3.le (by rw [norm_one]), hred, red_one]
  ring

/-- §5 of part three: write the leading-term matrices of the two ends as `R, S`; each is a sum of
outer products corresponding to distinct labels (on the `G` rows the two `A` columns have the same
coefficients, as do the two `D` columns). -/
theorem lowF_G_eq {i k : ZMod 7} (hi : C.P1.σ i ∈ petG) (hk : C.P2.σ k ∈ petG) :
    C.lowF i k = ∑ ab ∈ C.supL,
      C.wLow ab * petCoef C.P1.ρ (C.P1.σ i) ab.1 * petCoef C.P2.ρ (C.P2.σ k) ab.2 := by
  have e1 : C.lowF i k = ∑ j, lowVec C.zv j * petCoef C.P1.ρ (C.P1.σ i) (C.lab j).1 *
      petCoef C.P2.ρ (C.P2.σ k) (C.lab j).2 := by
    unfold lowF
    rw [s5c_term_GG C hi hk]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [lab, PetPar.coef]
    rw [← s5c_canon_coef _ hi, ← s5c_canon_coef _ hk]
  rw [e1, ← Finset.sum_fiberwise Finset.univ C.lab]
  symm
  rw [supL, Finset.sum_filter_of_ne (p := fun ab => C.wLow ab ≠ 0)
    (fun ab _ h h0 => h (by simp [h0]))]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [wLow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

/-- The high-end leading terms in the cell `(G, G)` merged by direction (as in `lowF_G_eq`, with
the inverse coefficients). -/
theorem highF_G_eq {i k : ZMod 7} (hi : C.P1.σ i ∈ petG) (hk : C.P2.σ k ∈ petG) :
    C.highF i k = ∑ ab ∈ C.supH,
      C.wHigh ab * (petCoef C.P1.ρ (C.P1.σ i) ab.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) ab.2)⁻¹ := by
  have e1 : C.highF i k = ∑ j, highVec C.zv j * (petCoef C.P1.ρ (C.P1.σ i) (C.lab j).1)⁻¹ *
      (petCoef C.P2.ρ (C.P2.σ k) (C.lab j).2)⁻¹ := by
    unfold highF
    rw [s5c_term_GG C hi hk]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [lab, PetPar.coef]
    rw [← s5c_canon_coef _ hi, ← s5c_canon_coef _ hk]
  rw [e1, ← Finset.sum_fiberwise Finset.univ C.lab]
  symm
  rw [supH, Finset.sum_filter_of_ne (p := fun ab => C.wHigh ab ≠ 0)
    (fun ab _ h h0 => h (by simp [h0]))]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [wHigh, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

/-- §5 of part three: with a single weight one obtains a nowhere-zero rank-one matrix, and the
corresponding three rows and three columns would be exactly of rank one in the third table,
violating the triple-repetition condition. (The coordinates of the direction vectors are all
nonzero; uses `rowEq_three_false`.) -/
theorem five_one_low (h : C.supL.card = 1) : False := by
  obtain ⟨ab, hab⟩ := Finset.card_eq_one.1 h
  have hw : C.wLow ab ≠ 0 := by
    have : ab ∈ C.supL := by rw [hab]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.1 this).2
  have hf : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.lowF i k =
      C.wLow ab * petCoef C.P1.ρ (C.P1.σ i) ab.1 * petCoef C.P2.ρ (C.P2.σ k) ab.2 := by
    intro i k hi hk
    rw [C.lowF_G_eq hi hk, hab, Finset.sum_singleton]
  have hG : ∀ h ∈ petG, C.P1.σ (C.P1.σ.symm h) ∈ petG := fun h hh => by
    rwa [Equiv.apply_symm_apply]
  have hp : ∀ i, petCoef C.P1.ρ (C.P1.σ i) ab.1 ≠ 0 := fun i => s5c_petCoef_ne C.P1.ρ_cube _ _
  have hq : ∀ k, petCoef C.P2.ρ (C.P2.σ k) ab.2 ≠ 0 := fun k => s5c_petCoef_ne C.P2.ρ_cube _ _
  have hrow : ∀ i', C.P1.σ i' ∈ petG → ∀ k ∈ C.P2.rows petG,
      C.RowEq (C.P1.σ.symm 0) i' k (petCoef C.P1.ρ (C.P1.σ i') ab.1 /
        petCoef C.P1.ρ (C.P1.σ (C.P1.σ.symm 0)) ab.1)⁻¹ := by
    intro i' hi' k hk
    have hk' := s5c_mem_rows.1 hk
    have h0 := hG 0 (by decide)
    refine C.rowEq_of_low (C.term_congr (Or.inl ⟨h0, hi'⟩) (s5c_sameGrp_refl _)) ?_
      (div_ne_zero (hp _) (hp _)) ?_
    · rw [hf _ _ h0 hk']
      exact mul_ne_zero (mul_ne_zero hw (hp _)) (hq _)
    · rw [hf _ _ hi' hk', hf _ _ h0 hk']
      have := hp (C.P1.σ.symm 0)
      field_simp
  exact C.rowEq_three_false (s5c_symm_ne C.P1 (by decide)) (s5c_symm_ne C.P1 (by decide))
    (s5c_symm_ne C.P1 (by decide)) (s5c_card_rows_G C.P2)
    (inv_ne_zero (div_ne_zero (hp _) (hp _))) (inv_ne_zero (div_ne_zero (hp _) (hp _)))
    (hrow _ (hG 1 (by decide))) (hrow _ (hG 2 (by decide)))

/-- A single high-end weight is likewise impossible (§5 of part three). -/
theorem five_one_high (h : C.supH.card = 1) : False := by
  obtain ⟨ab, hab⟩ := Finset.card_eq_one.1 h
  have hw : C.wHigh ab ≠ 0 := by
    have : ab ∈ C.supH := by rw [hab]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.1 this).2
  have hf : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.highF i k =
      C.wHigh ab * (petCoef C.P1.ρ (C.P1.σ i) ab.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) ab.2)⁻¹ := by
    intro i k hi hk
    rw [C.highF_G_eq hi hk, hab, Finset.sum_singleton]
  have hG : ∀ h ∈ petG, C.P1.σ (C.P1.σ.symm h) ∈ petG := fun h hh => by
    rwa [Equiv.apply_symm_apply]
  have hp : ∀ i, (petCoef C.P1.ρ (C.P1.σ i) ab.1)⁻¹ ≠ 0 := fun i =>
    inv_ne_zero (s5c_petCoef_ne C.P1.ρ_cube _ _)
  have hq : ∀ k, (petCoef C.P2.ρ (C.P2.σ k) ab.2)⁻¹ ≠ 0 := fun k =>
    inv_ne_zero (s5c_petCoef_ne C.P2.ρ_cube _ _)
  have hrow : ∀ i', C.P1.σ i' ∈ petG → ∀ k ∈ C.P2.rows petG,
      C.RowEq (C.P1.σ.symm 0) i' k ((petCoef C.P1.ρ (C.P1.σ i') ab.1)⁻¹ /
        (petCoef C.P1.ρ (C.P1.σ (C.P1.σ.symm 0)) ab.1)⁻¹) := by
    intro i' hi' k hk
    have hk' := s5c_mem_rows.1 hk
    have h0 := hG 0 (by decide)
    refine C.rowEq_of_high (C.term_congr (Or.inl ⟨h0, hi'⟩) (s5c_sameGrp_refl _)) ?_
      (div_ne_zero (hp _) (hp _)) ?_
    · rw [hf _ _ h0 hk']
      exact mul_ne_zero (mul_ne_zero hw (hp _)) (hq _)
    · rw [hf _ _ hi' hk', hf _ _ h0 hk']
      have := s5c_petCoef_ne C.P1.ρ_cube (C.P1.σ (C.P1.σ.symm 0)) ab.1
      have := s5c_petCoef_ne C.P1.ρ_cube (C.P1.σ i') ab.1
      have := s5c_petCoef_ne C.P2.ρ_cube (C.P2.σ k) ab.2
      field_simp
  exact C.rowEq_three_false (s5c_symm_ne C.P1 (by decide)) (s5c_symm_ne C.P1 (by decide))
    (s5c_symm_ne C.P1 (by decide)) (s5c_card_rows_G C.P2)
    (div_ne_zero (hp _) (hp _)) (div_ne_zero (hp _) (hp _))
    (hrow _ (hG 1 (by decide))) (hrow _ (hG 2 (by decide)))

/-- §5 of part three: for a sum of two terms, the left and right directions remain independent when
restricted to any two coordinates, so every row and every column has at least two nonzero entries
(third point of §4 of part one). -/
theorem five_two_low (h : C.supL.card = 2)
    (hf : Set.InjOn Prod.fst (C.supL : Set (ZMod 7 × ZMod 7)))
    (hs : Set.InjOn Prod.snd (C.supL : Set (ZMod 7 × ZMod 7))) :
    (∀ i ∈ C.P1.rows petG, 2 ≤ (C.lowRow i).card) ∧ ∀ k ∈ C.P2.rows petG, 2 ≤ (C.lowCol k).card := by
  obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.1 h
  have hx : x ∈ C.supL := by rw [hxy']; simp
  have hy : y ∈ C.supL := by rw [hxy']; simp
  have hwx : C.wLow x ≠ 0 := (Finset.mem_filter.1 hx).2
  have h1 : x.1 ≠ y.1 := fun e => hxy (hf hx hy e)
  have h2 : x.2 ≠ y.2 := fun e => hxy (hs hx hy e)
  obtain ⟨dx1, dx2⟩ := s5c_supL_dir C hx
  obtain ⟨dy1, dy2⟩ := s5c_supL_dir C hy
  have hf2 : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.lowF i k =
      C.wLow x * petCoef C.P1.ρ (C.P1.σ i) x.1 * petCoef C.P2.ρ (C.P2.σ k) x.2 +
      C.wLow y * petCoef C.P1.ρ (C.P1.σ i) y.1 * petCoef C.P2.ρ (C.P2.σ k) y.2 := by
    intro i k hi hk
    rw [C.lowF_G_eq hi hk, hxy', Finset.sum_pair hxy]
  constructor
  · intro i hi
    have hiG := s5c_mem_rows.1 hi
    by_contra hlt
    push Not at hlt
    obtain ⟨k1, hk1, k2, hk2, hk12, z1, z2⟩ := s5c_two_zeros (s5c_card_rows_G C.P2) hlt
    push Not at z1 z2
    rw [hf2 i k1 hiG (s5c_mem_rows.1 hk1)] at z1
    rw [hf2 i k2 hiG (s5c_mem_rows.1 hk2)] at z2
    exact s5c_two_rank1 (mul_ne_zero hwx (s5c_petCoef_ne C.P1.ρ_cube _ _))
      (s5c_minor C.P2.ρ_cube dx2 dy2 h2 (s5c_mem_rows.1 hk1) (s5c_mem_rows.1 hk2)
        (C.P2.σ.injective.ne hk12)) z1 z2
  · intro k hk
    have hkG := s5c_mem_rows.1 hk
    by_contra hlt
    push Not at hlt
    obtain ⟨i1, hi1, i2, hi2, hi12, z1, z2⟩ := s5c_two_zeros (s5c_card_rows_G C.P1) hlt
    push Not at z1 z2
    rw [hf2 i1 k (s5c_mem_rows.1 hi1) hkG] at z1
    rw [hf2 i2 k (s5c_mem_rows.1 hi2) hkG] at z2
    refine s5c_two_rank1 (β := C.wLow y * petCoef C.P2.ρ (C.P2.σ k) y.2)
      (mul_ne_zero hwx (s5c_petCoef_ne C.P2.ρ_cube (C.P2.σ k) x.2))
      (s5c_minor C.P1.ρ_cube dx1 dy1 h1 (s5c_mem_rows.1 hi1) (s5c_mem_rows.1 hi2)
        (C.P1.σ.injective.ne hi12)) ?_ ?_
    · linear_combination z1
    · linear_combination z2

/-- A high-end sum of two terms has at least two nonzero entries in every row and every column
(§5 of part three). -/
theorem five_two_high (h : C.supH.card = 2)
    (hf : Set.InjOn Prod.fst (C.supH : Set (ZMod 7 × ZMod 7)))
    (hs : Set.InjOn Prod.snd (C.supH : Set (ZMod 7 × ZMod 7))) :
    (∀ i ∈ C.P1.rows petG, 2 ≤ (C.highRow i).card) ∧
      ∀ k ∈ C.P2.rows petG, 2 ≤ (C.highCol k).card := by
  obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.1 h
  have hx : x ∈ C.supH := by rw [hxy']; simp
  have hy : y ∈ C.supH := by rw [hxy']; simp
  have hwx : C.wHigh x ≠ 0 := (Finset.mem_filter.1 hx).2
  have h1 : x.1 ≠ y.1 := fun e => hxy (hf hx hy e)
  have h2 : x.2 ≠ y.2 := fun e => hxy (hs hx hy e)
  obtain ⟨dx1, dx2⟩ := s5c_supH_dir C hx
  obtain ⟨dy1, dy2⟩ := s5c_supH_dir C hy
  have hf2 : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.highF i k =
      C.wHigh x * (petCoef C.P1.ρ (C.P1.σ i) x.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) x.2)⁻¹ +
      C.wHigh y * (petCoef C.P1.ρ (C.P1.σ i) y.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) y.2)⁻¹ := by
    intro i k hi hk
    rw [C.highF_G_eq hi hk, hxy', Finset.sum_pair hxy]
  constructor
  · intro i hi
    have hiG := s5c_mem_rows.1 hi
    by_contra hlt
    push Not at hlt
    obtain ⟨k1, hk1, k2, hk2, hk12, z1, z2⟩ := s5c_two_zeros (s5c_card_rows_G C.P2) hlt
    push Not at z1 z2
    rw [hf2 i k1 hiG (s5c_mem_rows.1 hk1)] at z1
    rw [hf2 i k2 hiG (s5c_mem_rows.1 hk2)] at z2
    exact s5c_two_rank1 (mul_ne_zero hwx (inv_ne_zero (s5c_petCoef_ne C.P1.ρ_cube _ _)))
      (s5c_minor_inv C.P2.ρ_cube dx2 dy2 h2 (s5c_mem_rows.1 hk1) (s5c_mem_rows.1 hk2)
        (C.P2.σ.injective.ne hk12)) z1 z2
  · intro k hk
    have hkG := s5c_mem_rows.1 hk
    by_contra hlt
    push Not at hlt
    obtain ⟨i1, hi1, i2, hi2, hi12, z1, z2⟩ := s5c_two_zeros (s5c_card_rows_G C.P1) hlt
    push Not at z1 z2
    rw [hf2 i1 k (s5c_mem_rows.1 hi1) hkG] at z1
    rw [hf2 i2 k (s5c_mem_rows.1 hi2) hkG] at z2
    refine s5c_two_rank1 (β := C.wHigh y * (petCoef C.P2.ρ (C.P2.σ k) y.2)⁻¹)
      (mul_ne_zero hwx (inv_ne_zero (s5c_petCoef_ne C.P2.ρ_cube (C.P2.σ k) x.2)))
      (s5c_minor_inv C.P1.ρ_cube dx1 dy1 h1 (s5c_mem_rows.1 hi1) (s5c_mem_rows.1 hi2)
        (C.P1.σ.injective.ne hi12)) ?_ ?_
    · linear_combination z1
    · linear_combination z2

/-- §5 of part three: for a sum of at most three terms, if the directions on one side are of type
`q` (rank two, every nonzero combination nonzero in at least two coordinates), then the matrix is
nonzero, since with three terms its rank is at least `2 + 2 - 3 = 1`; it has a row or a column with
at least two nonzero entries. At the low end the forward coefficients are used: the side with
`ρ = 2` is of type `q`. -/
theorem five_three_low (h : C.supL.card = 3)
    (hf : Set.InjOn Prod.fst (C.supL : Set (ZMod 7 × ZMod 7)))
    (hs : Set.InjOn Prod.snd (C.supL : Set (ZMod 7 × ZMod 7)))
    (hq : C.P1.ρ = 2 ∨ C.P2.ρ = 2) :
    (∃ i ∈ C.P1.rows petG, 2 ≤ (C.lowRow i).card) ∨
      ∃ k ∈ C.P2.rows petG, 2 ≤ (C.lowCol k).card := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.1 h
  have hx : x ∈ C.supL := by rw [hxyz]; simp
  have hy : y ∈ C.supL := by rw [hxyz]; simp
  have hz : z ∈ C.supL := by rw [hxyz]; simp
  have hwy : C.wLow y ≠ 0 := (Finset.mem_filter.1 hy).2
  have hxy1 : x.1 ≠ y.1 := fun e => hxy (hf hx hy e)
  have hyz2 : y.2 ≠ z.2 := fun e => hyz (hs hy hz e)
  obtain ⟨dx1, -⟩ := s5c_supL_dir C hx
  obtain ⟨dy1, dy2⟩ := s5c_supL_dir C hy
  obtain ⟨-, dz2⟩ := s5c_supL_dir C hz
  have hf3 : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.lowF i k =
      C.wLow x * petCoef C.P1.ρ (C.P1.σ i) x.1 * petCoef C.P2.ρ (C.P2.σ k) x.2 +
      C.wLow y * petCoef C.P1.ρ (C.P1.σ i) y.1 * petCoef C.P2.ρ (C.P2.σ k) y.2 +
      C.wLow z * petCoef C.P1.ρ (C.P1.σ i) z.1 * petCoef C.P2.ρ (C.P2.σ k) z.2 := by
    intro i k hi hk
    rw [C.lowF_G_eq hi hk, hxyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
    ring
  have hR : ∃ i ∈ C.P1.rows petG, ∃ k ∈ C.P2.rows petG, C.lowF i k ≠ 0 := by
    by_contra hno
    push Not at hno
    have g0 : C.P1.σ (C.P1.σ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
    have g1 : C.P1.σ (C.P1.σ.symm 1) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
    have h0 : C.P2.σ (C.P2.σ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
    have h1 : C.P2.σ (C.P2.σ.symm 1) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
    have e1 := hno _ (s5c_symm_mem C.P1 (h := 0) (by decide)) _ (s5c_symm_mem C.P2 (h := 0) (by decide))
    have e2 := hno _ (s5c_symm_mem C.P1 (h := 0) (by decide)) _ (s5c_symm_mem C.P2 (h := 1) (by decide))
    have e3 := hno _ (s5c_symm_mem C.P1 (h := 1) (by decide)) _ (s5c_symm_mem C.P2 (h := 0) (by decide))
    have e4 := hno _ (s5c_symm_mem C.P1 (h := 1) (by decide)) _ (s5c_symm_mem C.P2 (h := 1) (by decide))
    rw [hf3 _ _ g0 h0] at e1
    rw [hf3 _ _ g0 h1] at e2
    rw [hf3 _ _ g1 h0] at e3
    rw [hf3 _ _ g1 h1] at e4
    simp only [Equiv.apply_symm_apply] at e1 e2 e3 e4
    exact s5c_three_rank1 hwy
      (s5c_minor C.P1.ρ_cube (g := 1) (g' := 0) dx1 dy1 hxy1 (by decide) (by decide) (by decide))
      (s5c_minor C.P2.ρ_cube (g := 0) (g' := 1) dy2 dz2 hyz2 (by decide) (by decide) (by decide))
      e1 e2 e3 e4
  obtain ⟨i, hi, k, hk, hne⟩ := hR
  rcases hq with h1 | h2
  · right
    exact ⟨k, hk, s5c_row_two C.P1 (f := fun i => C.lowF i k)
      (s5c_col_rel_low C h1 (s5c_mem_rows.1 hk)) hi hne⟩
  · left
    exact ⟨i, hi, s5c_row_two C.P2 (f := fun k => C.lowF i k)
      (s5c_row_rel_low C h2 (s5c_mem_rows.1 hi)) hk hne⟩

/-- At the high end the inverse coefficients are used: the side with `ρ = 4` is of type `q`. -/
theorem five_three_high (h : C.supH.card = 3)
    (hf : Set.InjOn Prod.fst (C.supH : Set (ZMod 7 × ZMod 7)))
    (hs : Set.InjOn Prod.snd (C.supH : Set (ZMod 7 × ZMod 7)))
    (hq : C.P1.ρ = 4 ∨ C.P2.ρ = 4) :
    (∃ i ∈ C.P1.rows petG, 2 ≤ (C.highRow i).card) ∨
      ∃ k ∈ C.P2.rows petG, 2 ≤ (C.highCol k).card := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.1 h
  have hx : x ∈ C.supH := by rw [hxyz]; simp
  have hy : y ∈ C.supH := by rw [hxyz]; simp
  have hz : z ∈ C.supH := by rw [hxyz]; simp
  have hwy : C.wHigh y ≠ 0 := (Finset.mem_filter.1 hy).2
  have hxy1 : x.1 ≠ y.1 := fun e => hxy (hf hx hy e)
  have hyz2 : y.2 ≠ z.2 := fun e => hyz (hs hy hz e)
  obtain ⟨dx1, -⟩ := s5c_supH_dir C hx
  obtain ⟨dy1, dy2⟩ := s5c_supH_dir C hy
  obtain ⟨-, dz2⟩ := s5c_supH_dir C hz
  have hf3 : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.highF i k =
      C.wHigh x * (petCoef C.P1.ρ (C.P1.σ i) x.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) x.2)⁻¹ +
      C.wHigh y * (petCoef C.P1.ρ (C.P1.σ i) y.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) y.2)⁻¹ +
      C.wHigh z * (petCoef C.P1.ρ (C.P1.σ i) z.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) z.2)⁻¹ := by
    intro i k hi hk
    rw [C.highF_G_eq hi hk, hxyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
    ring
  have hR : ∃ i ∈ C.P1.rows petG, ∃ k ∈ C.P2.rows petG, C.highF i k ≠ 0 := by
    by_contra hno
    push Not at hno
    have g0 : C.P1.σ (C.P1.σ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
    have g1 : C.P1.σ (C.P1.σ.symm 1) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
    have h0 : C.P2.σ (C.P2.σ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
    have h1 : C.P2.σ (C.P2.σ.symm 1) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
    have e1 := hno _ (s5c_symm_mem C.P1 (h := 0) (by decide)) _ (s5c_symm_mem C.P2 (h := 0) (by decide))
    have e2 := hno _ (s5c_symm_mem C.P1 (h := 0) (by decide)) _ (s5c_symm_mem C.P2 (h := 1) (by decide))
    have e3 := hno _ (s5c_symm_mem C.P1 (h := 1) (by decide)) _ (s5c_symm_mem C.P2 (h := 0) (by decide))
    have e4 := hno _ (s5c_symm_mem C.P1 (h := 1) (by decide)) _ (s5c_symm_mem C.P2 (h := 1) (by decide))
    rw [hf3 _ _ g0 h0] at e1
    rw [hf3 _ _ g0 h1] at e2
    rw [hf3 _ _ g1 h0] at e3
    rw [hf3 _ _ g1 h1] at e4
    simp only [Equiv.apply_symm_apply] at e1 e2 e3 e4
    exact s5c_three_rank1 hwy
      (s5c_minor_inv C.P1.ρ_cube (g := 1) (g' := 0) dx1 dy1 hxy1 (by decide) (by decide) (by decide))
      (s5c_minor_inv C.P2.ρ_cube (g := 0) (g' := 1) dy2 dz2 hyz2 (by decide) (by decide) (by decide))
      e1 e2 e3 e4
  obtain ⟨i, hi, k, hk, hne⟩ := hR
  rcases hq with h1 | h2
  · right
    exact ⟨k, hk, s5c_row_two C.P1 (f := fun i => C.highF i k)
      (s5c_col_rel_high C h1 (s5c_mem_rows.1 hk)) hi hne⟩
  · left
    exact ⟨i, hi, s5c_row_two C.P2 (f := fun k => C.highF i k)
      (s5c_row_rel_high C h2 (s5c_mem_rows.1 hi)) hk hne⟩

/-- End of §5 of part three: finally only the case where the three-term side is `p ⊗ p` and the
two-term side is `q ⊗ q` remains. The three-term sum is invertible, so an invertible matrix
occupies exactly one cell in each row and each column, and the six remaining positions belong to
the other matrix. On the support of `R`, `v(F) = min β`; on the support of `S`,
`v(F) = v(7) + max β`. Hence the valuation difference of two rows takes the value zero and two
nonzero values that are negatives of each other. (Three terms at the low end: both tables have
`ρ = 4`.) -/
theorem five_pp_low (h3 : C.supL.card = 3) (h2 : C.supH.card = 2)
    (hLf : Set.InjOn Prod.fst (C.supL : Set (ZMod 7 × ZMod 7)))
    (hLs : Set.InjOn Prod.snd (C.supL : Set (ZMod 7 × ZMod 7)))
    (hHf : Set.InjOn Prod.fst (C.supH : Set (ZMod 7 × ZMod 7)))
    (hHs : Set.InjOn Prod.snd (C.supH : Set (ZMod 7 × ZMod 7)))
    (hρ1 : C.P1.ρ = 4) (hρ2 : C.P2.ρ = 4) : False := by
  obtain ⟨hHr, hHc⟩ := C.five_two_high h2 hHf hHs
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.1 h3
  have hx : x ∈ C.supL := by rw [hxyz]; simp
  have hy : y ∈ C.supL := by rw [hxyz]; simp
  have hz : z ∈ C.supL := by rw [hxyz]; simp
  have hwx : C.wLow x ≠ 0 := (Finset.mem_filter.1 hx).2
  have hxy2 : x.2 ≠ y.2 := fun e => hxy (hLs hx hy e)
  have hxz2 : x.2 ≠ z.2 := fun e => hxz (hLs hx hz e)
  have hyz2 : y.2 ≠ z.2 := fun e => hyz (hLs hy hz e)
  obtain ⟨-, dx2⟩ := s5c_supL_dir C hx
  obtain ⟨-, dy2⟩ := s5c_supL_dir C hy
  obtain ⟨-, dz2⟩ := s5c_supL_dir C hz
  have hf3 : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.lowF i k =
      C.wLow x * petCoef C.P1.ρ (C.P1.σ i) x.1 * petCoef C.P2.ρ (C.P2.σ k) x.2 +
      C.wLow y * petCoef C.P1.ρ (C.P1.σ i) y.1 * petCoef C.P2.ρ (C.P2.σ k) y.2 +
      C.wLow z * petCoef C.P1.ρ (C.P1.σ i) z.1 * petCoef C.P2.ρ (C.P2.σ k) z.2 := by
    intro i k hi hk
    rw [C.lowF_G_eq hi hk, hxyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
    ring
  have hRrow : ∀ i ∈ C.P1.rows petG, ∃ k ∈ C.P2.rows petG, C.lowF i k ≠ 0 := by
    intro i hi
    have hiG := s5c_mem_rows.1 hi
    by_contra hno
    push Not at hno
    have e : ∀ h ∈ petG,
        C.wLow x * petCoef C.P1.ρ (C.P1.σ i) x.1 * petCoef C.P2.ρ h x.2 +
        C.wLow y * petCoef C.P1.ρ (C.P1.σ i) y.1 * petCoef C.P2.ρ h y.2 +
        C.wLow z * petCoef C.P1.ρ (C.P1.σ i) z.1 * petCoef C.P2.ρ h z.2 = 0 := by
      intro h hh
      have := hno _ (s5c_symm_mem C.P2 hh)
      rwa [hf3 _ _ hiG (by rw [Equiv.apply_symm_apply]; exact hh), Equiv.apply_symm_apply] at this
    exact mul_ne_zero hwx (s5c_petCoef_ne C.P1.ρ_cube _ _)
      (s5c_cramer (s5c_det4 hρ2 dx2 dy2 dz2 hxy2 hxz2 hyz2) (e 0 (by decide)) (e 1 (by decide))
        (e 2 (by decide)))
  have hsplit : ∀ i ∈ C.P1.rows petG, (C.lowRow i).card = 1 ∧
      ∀ k ∈ C.P2.rows petG, k ∈ C.lowRow i ∨ k ∈ C.highRow i := by
    intro i hi
    obtain ⟨k, hk, hne⟩ := hRrow i hi
    refine s5c_row_split (s5c_card_rows_G C.P2) (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) ?_ ?_ (hHr i hi)
    · exact Finset.disjoint_left.2 fun k hk hk' =>
        (Finset.mem_filter.1 hk').2 (C.lowF_highF (Finset.mem_filter.1 hk).2)
    · exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, hne⟩⟩
  have g0 := s5c_symm_mem C.P1 (h := 0) (by decide)
  have g1 := s5c_symm_mem C.P1 (h := 1) (by decide)
  obtain ⟨c0, hc0⟩ := Finset.card_eq_one.1 (hsplit _ g0).1
  obtain ⟨c1, hc1⟩ := Finset.card_eq_one.1 (hsplit _ g1).1
  have hc0m : c0 ∈ C.lowRow (C.P1.σ.symm 0) := by rw [hc0]; exact Finset.mem_singleton_self _
  have hc1m : c1 ∈ C.lowRow (C.P1.σ.symm 1) := by rw [hc1]; exact Finset.mem_singleton_self _
  obtain ⟨hc0G, hc0ne⟩ := Finset.mem_filter.1 hc0m
  obtain ⟨hc1G, hc1ne⟩ := Finset.mem_filter.1 hc1m
  have hc01 : c0 ≠ c1 := by
    intro e
    rw [← e] at hc1ne
    have hle := s5c_card_le_one_of (T := C.highCol c0) (s5c_card_rows_G C.P1)
      (Finset.filter_subset _ _) g0 g1 (s5c_symm_ne C.P1 (by decide))
      (fun hm => (Finset.mem_filter.1 hm).2 (C.lowF_highF hc0ne))
      (fun hm => (Finset.mem_filter.1 hm).2 (C.lowF_highF hc1ne))
    have := hHc c0 hc0G
    omega
  obtain ⟨c2, hc2, hc20, hc21⟩ := s5c_third (s5c_card_rows_G C.P2) hc0G hc1G hc01
  have hS : ∀ {i c c'}, i ∈ C.P1.rows petG → C.lowRow i = {c'} → c ∈ C.P2.rows petG → c ≠ c' →
      C.highF i c ≠ 0 := by
    intro i c c' hi hl hc hcc
    rcases (hsplit i hi).2 c hc with h | h
    · rw [hl] at h; exact absurd (Finset.mem_singleton.1 h) hcc
    · exact (Finset.mem_filter.1 h).2
  have H10 := hS g1 hc1 hc0G hc01
  have H01 := hS g0 hc0 hc1G hc01.symm
  have H02 := hS g0 hc0 hc2 hc20
  have H12 := hS g1 hc1 hc2 hc21
  have gg0 := s5c_mem_rows.1 g0
  have gg1 := s5c_mem_rows.1 g1
  refine s5c_rowdiff_contra C (i := C.P1.σ.symm 0) (i' := C.P1.σ.symm 1) (k₁ := c0) (k₂ := c1)
    (k₃ := c2) ?_ ?_ ?_
  · rw [s5c_val_low_GG C gg0 (s5c_mem_rows.1 hc0G) hc0ne,
      s5c_val_high_GG C gg1 (s5c_mem_rows.1 hc0G) H10]
    ring
  · rw [s5c_val_high_GG C gg0 (s5c_mem_rows.1 hc1G) H01,
      s5c_val_low_GG C gg1 (s5c_mem_rows.1 hc1G) hc1ne]
  · rw [s5c_val_high_GG C gg0 (s5c_mem_rows.1 hc2) H02,
      s5c_val_high_GG C gg1 (s5c_mem_rows.1 hc2) H12]
    ring

/-- Likewise, three terms at the high end: both tables have `ρ = 2`. -/
theorem five_pp_high (h3 : C.supH.card = 3) (h2 : C.supL.card = 2)
    (hLf : Set.InjOn Prod.fst (C.supL : Set (ZMod 7 × ZMod 7)))
    (hLs : Set.InjOn Prod.snd (C.supL : Set (ZMod 7 × ZMod 7)))
    (hHf : Set.InjOn Prod.fst (C.supH : Set (ZMod 7 × ZMod 7)))
    (hHs : Set.InjOn Prod.snd (C.supH : Set (ZMod 7 × ZMod 7)))
    (hρ1 : C.P1.ρ = 2) (hρ2 : C.P2.ρ = 2) : False := by
  obtain ⟨hLr, hLc⟩ := C.five_two_low h2 hLf hLs
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.1 h3
  have hx : x ∈ C.supH := by rw [hxyz]; simp
  have hy : y ∈ C.supH := by rw [hxyz]; simp
  have hz : z ∈ C.supH := by rw [hxyz]; simp
  have hwx : C.wHigh x ≠ 0 := (Finset.mem_filter.1 hx).2
  have hxy2 : x.2 ≠ y.2 := fun e => hxy (hHs hx hy e)
  have hxz2 : x.2 ≠ z.2 := fun e => hxz (hHs hx hz e)
  have hyz2 : y.2 ≠ z.2 := fun e => hyz (hHs hy hz e)
  obtain ⟨-, dx2⟩ := s5c_supH_dir C hx
  obtain ⟨-, dy2⟩ := s5c_supH_dir C hy
  obtain ⟨-, dz2⟩ := s5c_supH_dir C hz
  have hf3 : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.highF i k =
      C.wHigh x * (petCoef C.P1.ρ (C.P1.σ i) x.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) x.2)⁻¹ +
      C.wHigh y * (petCoef C.P1.ρ (C.P1.σ i) y.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) y.2)⁻¹ +
      C.wHigh z * (petCoef C.P1.ρ (C.P1.σ i) z.1)⁻¹ * (petCoef C.P2.ρ (C.P2.σ k) z.2)⁻¹ := by
    intro i k hi hk
    rw [C.highF_G_eq hi hk, hxyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
    ring
  have hSrow : ∀ i ∈ C.P1.rows petG, ∃ k ∈ C.P2.rows petG, C.highF i k ≠ 0 := by
    intro i hi
    have hiG := s5c_mem_rows.1 hi
    by_contra hno
    push Not at hno
    have e : ∀ h ∈ petG,
        C.wHigh x * (petCoef C.P1.ρ (C.P1.σ i) x.1)⁻¹ * (petCoef C.P2.ρ h x.2)⁻¹ +
        C.wHigh y * (petCoef C.P1.ρ (C.P1.σ i) y.1)⁻¹ * (petCoef C.P2.ρ h y.2)⁻¹ +
        C.wHigh z * (petCoef C.P1.ρ (C.P1.σ i) z.1)⁻¹ * (petCoef C.P2.ρ h z.2)⁻¹ = 0 := by
      intro h hh
      have := hno _ (s5c_symm_mem C.P2 hh)
      rwa [hf3 _ _ hiG (by rw [Equiv.apply_symm_apply]; exact hh), Equiv.apply_symm_apply] at this
    exact mul_ne_zero hwx (inv_ne_zero (s5c_petCoef_ne C.P1.ρ_cube _ _))
      (s5c_cramer (s5c_det2inv hρ2 dx2 dy2 dz2 hxy2 hxz2 hyz2) (e 0 (by decide)) (e 1 (by decide))
        (e 2 (by decide)))
  have hsplit : ∀ i ∈ C.P1.rows petG, (C.highRow i).card = 1 ∧
      ∀ k ∈ C.P2.rows petG, k ∈ C.highRow i ∨ k ∈ C.lowRow i := by
    intro i hi
    obtain ⟨k, hk, hne⟩ := hSrow i hi
    refine s5c_row_split (s5c_card_rows_G C.P2) (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) ?_ ?_ (hLr i hi)
    · exact Finset.disjoint_left.2 fun k hk hk' =>
        (Finset.mem_filter.1 hk).2 (C.lowF_highF (Finset.mem_filter.1 hk').2)
    · exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, hne⟩⟩
  have hHL : ∀ {i k}, C.highF i k ≠ 0 → C.lowF i k = 0 := fun h => by
    by_contra h'; exact h (C.lowF_highF h')
  have g0 := s5c_symm_mem C.P1 (h := 0) (by decide)
  have g1 := s5c_symm_mem C.P1 (h := 1) (by decide)
  obtain ⟨c0, hc0⟩ := Finset.card_eq_one.1 (hsplit _ g0).1
  obtain ⟨c1, hc1⟩ := Finset.card_eq_one.1 (hsplit _ g1).1
  have hc0m : c0 ∈ C.highRow (C.P1.σ.symm 0) := by rw [hc0]; exact Finset.mem_singleton_self _
  have hc1m : c1 ∈ C.highRow (C.P1.σ.symm 1) := by rw [hc1]; exact Finset.mem_singleton_self _
  obtain ⟨hc0G, hc0ne⟩ := Finset.mem_filter.1 hc0m
  obtain ⟨hc1G, hc1ne⟩ := Finset.mem_filter.1 hc1m
  have hc01 : c0 ≠ c1 := by
    intro e
    rw [← e] at hc1ne
    have hle := s5c_card_le_one_of (T := C.lowCol c0) (s5c_card_rows_G C.P1)
      (Finset.filter_subset _ _) g0 g1 (s5c_symm_ne C.P1 (by decide))
      (fun hm => (Finset.mem_filter.1 hm).2 (hHL hc0ne))
      (fun hm => (Finset.mem_filter.1 hm).2 (hHL hc1ne))
    have := hLc c0 hc0G
    omega
  obtain ⟨c2, hc2, hc20, hc21⟩ := s5c_third (s5c_card_rows_G C.P2) hc0G hc1G hc01
  have hR : ∀ {i c c'}, i ∈ C.P1.rows petG → C.highRow i = {c'} → c ∈ C.P2.rows petG →
      c ≠ c' → C.lowF i c ≠ 0 := by
    intro i c c' hi hl hc hcc
    rcases (hsplit i hi).2 c hc with h | h
    · rw [hl] at h; exact absurd (Finset.mem_singleton.1 h) hcc
    · exact (Finset.mem_filter.1 h).2
  have L10 := hR g1 hc1 hc0G hc01
  have L01 := hR g0 hc0 hc1G hc01.symm
  have L02 := hR g0 hc0 hc2 hc20
  have L12 := hR g1 hc1 hc2 hc21
  have gg0 := s5c_mem_rows.1 g0
  have gg1 := s5c_mem_rows.1 g1
  refine s5c_rowdiff_contra C (i := C.P1.σ.symm 0) (i' := C.P1.σ.symm 1) (k₁ := c1) (k₂ := c0)
    (k₃ := c2) ?_ ?_ ?_
  · rw [s5c_val_low_GG C gg0 (s5c_mem_rows.1 hc1G) L01,
      s5c_val_high_GG C gg1 (s5c_mem_rows.1 hc1G) hc1ne]
    ring
  · rw [s5c_val_high_GG C gg0 (s5c_mem_rows.1 hc0G) hc0ne,
      s5c_val_low_GG C gg1 (s5c_mem_rows.1 hc0G) L10]
  · rw [s5c_val_low_GG C gg0 (s5c_mem_rows.1 hc2) L02,
      s5c_val_low_GG C gg1 (s5c_mem_rows.1 hc2) L12]
    ring

/-- If the other matrix is a sum of two terms, the supports cannot be disjoint: a row would have at
least two nonzero low-end positions and at least two nonzero high-end positions, while on the three
columns the low-end and high-end supports are disjoint. -/
theorem overlap_row {i : ZMod 7} (hl : 2 ≤ (C.lowRow i).card) (hh : 2 ≤ (C.highRow i).card) :
    False := by
  have hdisj : Disjoint (C.lowRow i) (C.highRow i) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact (Finset.mem_filter.1 hk').2 (C.lowF_highF (Finset.mem_filter.1 hk).2)
  have hsub : C.lowRow i ∪ C.highRow i ⊆ C.P2.rows petG :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, C.P2.card_rows] at this
  have h3 : petG.card = 3 := rfl
  omega

/-- A column cannot have at least two nonzero low-end positions and at least two nonzero high-end
positions (the supports cannot be disjoint). -/
theorem overlap_col {k : ZMod 7} (hl : 2 ≤ (C.lowCol k).card) (hh : 2 ≤ (C.highCol k).card) :
    False := by
  have hdisj : Disjoint (C.lowCol k) (C.highCol k) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_filter.1 hi').2 (C.lowF_highF (Finset.mem_filter.1 hi).2)
  have hsub : C.lowCol k ∪ C.highCol k ⊆ C.P1.rows petG :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, C.P1.card_rows] at this
  have h3 : petG.card = 3 := rfl
  omega

/-- **The contradiction for at most five directions** (§5 of part three of the four-base note).
Assembly: a single weight is already excluded; with at most five in total only `(2, 2)`, `(2, 3)`,
`(3, 2)` remain; if the three-term side has type `q`, its support overlaps that of the two-term
side, and otherwise we are in the case `p ⊗ p` against `q ⊗ q`. -/
theorem five_false (h : C.FiveHyp) : False := by
  obtain ⟨-, hL, hH, hcard, hLf, hLs, hHf, hHs⟩ := h
  have hL1 : C.supL.card ≠ 1 := fun h => C.five_one_low h
  have hH1 : C.supH.card ≠ 1 := fun h => C.five_one_high h
  have hL0 : 0 < C.supL.card := Finset.card_pos.2 hL
  have hH0 : 0 < C.supH.card := Finset.card_pos.2 hH
  have gi : C.P1.σ.symm 0 ∈ C.P1.rows petG := by simp [PetPar.rows, petG]
  rcases (by omega : (C.supL.card = 2 ∧ C.supH.card = 2) ∨ (C.supL.card = 2 ∧ C.supH.card = 3) ∨
      (C.supL.card = 3 ∧ C.supH.card = 2)) with ⟨h2, h2'⟩ | ⟨h2, h3⟩ | ⟨h3, h2⟩
  · exact C.overlap_row ((C.five_two_low h2 hLf hLs).1 _ gi) ((C.five_two_high h2' hHf hHs).1 _ gi)
  · have hlow := C.five_two_low h2 hLf hLs
    have key : (C.P1.ρ = 4 ∨ C.P2.ρ = 4) → False := fun hq => by
      rcases C.five_three_high h3 hHf hHs hq with ⟨i, hi, hr⟩ | ⟨k, hk, hc⟩
      · exact C.overlap_row (hlow.1 i hi) hr
      · exact C.overlap_col (hlow.2 k hk) hc
    rcases k7_cube_root C.P1.ρ_cube with r1 | r1
    · rcases k7_cube_root C.P2.ρ_cube with r2 | r2
      · exact C.five_pp_high h3 h2 hLf hLs hHf hHs r1 r2
      · exact key (Or.inr r2)
    · exact key (Or.inl r1)
  · have hhigh := C.five_two_high h2 hHf hHs
    have key : (C.P1.ρ = 2 ∨ C.P2.ρ = 2) → False := fun hq => by
      rcases C.five_three_low h3 hLf hLs hq with ⟨i, hi, hr⟩ | ⟨k, hk, hc⟩
      · exact C.overlap_row hr (hhigh.1 i hi)
      · exact C.overlap_col hc (hhigh.2 k hk)
    rcases k7_cube_root C.P1.ρ_cube with r1 | r1
    · exact key (Or.inl r1)
    · rcases k7_cube_root C.P2.ρ_cube with r2 | r2
      · exact key (Or.inr r2)
      · exact C.five_pp_low h3 h2 hLf hLs hHf hHs r1 r2

end VConf

/-! ## 5. Uniform restrictions for a common triple (part three of the four-base note,
`notes/petrescu-common-triple.md`)

**Proposition**: if the two incident edges at the common vertex give the same triple (`G₁ = G₂`),
then the two pairs coincide in reversed order (`A₁ = D₂`, `D₁ = A₂`), the two parameter depths are
equal, the seven common phases have the same valuation, and the two common phases of each pair have
the same leading coefficient. No assumption on the orientation is needed. -/

namespace VConf

variable (C : VConf)

/-- The conclusion of part three. -/
structure RevData : Prop where
  hA : C.P1.cols petA = C.P2.cols petD
  hD : C.P1.cols petD = C.P2.cols petA
  par : C.P1.par = C.P2.par
  βc : ∀ j j', C.β j = C.β j'
  leadA : ∀ j ∈ C.P1.cols petA, ∀ j' ∈ C.P1.cols petA, ‖ι (C.z j') / ι (C.z j) - 1‖ < 1
  leadD : ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, ‖ι (C.z j') / ι (C.z j) - 1‖ < 1

/-- Two interleaved pairs: `aa ∈ A₁ ∩ A₂`, `ad ∈ A₁ ∩ D₂`, `da ∈ D₁ ∩ A₂`, `dd ∈ D₁ ∩ D₂`. -/
def Interleaved (aa ad da dd : ZMod 7) : Prop :=
  aa ∈ C.P1.cols petA ∧ aa ∈ C.P2.cols petA ∧ ad ∈ C.P1.cols petA ∧ ad ∈ C.P2.cols petD ∧
    da ∈ C.P1.cols petD ∧ da ∈ C.P2.cols petA ∧ dd ∈ C.P1.cols petD ∧ dd ∈ C.P2.cols petD

/-- The three cases at the beginning of part three: if the triples coincide, the two pairs on the
remaining four points are interleaved, coincide in the same order, or coincide in reversed order. -/
theorem pair_cases (hG : C.P1.cols petG = C.P2.cols petG) :
    (∃ aa ad da dd, C.Interleaved aa ad da dd) ∨
      (C.P1.cols petA = C.P2.cols petA ∧ C.P1.cols petD = C.P2.cols petD) ∨
      (C.P1.cols petA = C.P2.cols petD ∧ C.P1.cols petD = C.P2.cols petA) := by
  have hA1 := s5c_card_cols_A C.P1
  have hA2 := s5c_card_cols_A C.P2
  have hD1 := s5c_card_cols_D C.P1
  have hD2 := s5c_card_cols_D C.P2
  have tA : ∀ x ∈ C.P1.cols petA, x ∈ C.P2.cols petA ∨ x ∈ C.P2.cols petD := by
    intro x hx
    rcases s5c_cols_cases C.P2 x with h | h | h
    · exact (s5c_cols_GA C.P1 (by rw [hG]; exact h) hx).elim
    · exact Or.inl h
    · exact Or.inr h
  have tD : ∀ x ∈ C.P1.cols petD, x ∈ C.P2.cols petA ∨ x ∈ C.P2.cols petD := by
    intro x hx
    rcases s5c_cols_cases C.P2 x with h | h | h
    · exact (s5c_cols_GD C.P1 (by rw [hG]; exact h) hx).elim
    · exact Or.inl h
    · exact Or.inr h
  have uA : ∀ x ∈ C.P2.cols petA, x ∈ C.P1.cols petA ∨ x ∈ C.P1.cols petD := by
    intro x hx
    rcases s5c_cols_cases C.P1 x with h | h | h
    · exact (s5c_cols_GA C.P2 (by rw [← hG]; exact h) hx).elim
    · exact Or.inl h
    · exact Or.inr h
  have uD : ∀ x ∈ C.P2.cols petD, x ∈ C.P1.cols petA ∨ x ∈ C.P1.cols petD := by
    intro x hx
    rcases s5c_cols_cases C.P1 x with h | h | h
    · exact (s5c_cols_GD C.P2 (by rw [← hG]; exact h) hx).elim
    · exact Or.inl h
    · exact Or.inr h
  have hle : (C.P1.cols petA ∩ C.P2.cols petA).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hA1.le
  rcases (by omega : (C.P1.cols petA ∩ C.P2.cols petA).card = 0 ∨
      (C.P1.cols petA ∩ C.P2.cols petA).card = 1 ∨
      (C.P1.cols petA ∩ C.P2.cols petA).card = 2) with h0 | h1 | h2
  · right; right
    have hdisj : ∀ x ∈ C.P1.cols petA, x ∉ C.P2.cols petA := fun x hx hx' => by
      rw [Finset.card_eq_zero] at h0
      have : x ∈ C.P1.cols petA ∩ C.P2.cols petA := Finset.mem_inter.2 ⟨hx, hx'⟩
      rw [h0] at this
      exact Finset.notMem_empty _ this
    have e1 : C.P1.cols petA = C.P2.cols petD := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; exact (tA x hx).resolve_left (hdisj x hx)
      · omega
    refine ⟨e1, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases tD x hx with h | h
      · exact h
      · rw [← e1] at h; exact (s5c_cols_AD C.P1 h hx).elim
    · omega
  · left
    obtain ⟨aa, haa⟩ := Finset.card_eq_one.1 h1
    have haa' : aa ∈ C.P1.cols petA ∩ C.P2.cols petA := by
      rw [haa]; exact Finset.mem_singleton_self _
    obtain ⟨haa1, haa2⟩ := Finset.mem_inter.1 haa'
    have uniq : ∀ x ∈ C.P1.cols petA, x ∈ C.P2.cols petA → x = aa := fun x h h' => by
      have : x ∈ C.P1.cols petA ∩ C.P2.cols petA := Finset.mem_inter.2 ⟨h, h'⟩
      rw [haa] at this
      exact Finset.mem_singleton.1 this
    obtain ⟨ad, had1, hadne⟩ := Finset.exists_mem_ne (by omega : 1 < (C.P1.cols petA).card) aa
    have had2 : ad ∈ C.P2.cols petD :=
      (tA ad had1).resolve_left fun h => hadne (uniq ad had1 h)
    obtain ⟨da, hda2, hdane⟩ := Finset.exists_mem_ne (by omega : 1 < (C.P2.cols petA).card) aa
    have hda1 : da ∈ C.P1.cols petD :=
      (uA da hda2).resolve_left fun h => hdane (uniq da h hda2)
    obtain ⟨dd, hdd2, hddne⟩ := Finset.exists_mem_ne (by omega : 1 < (C.P2.cols petD).card) ad
    have hdd1 : dd ∈ C.P1.cols petD := by
      refine (uD dd hdd2).resolve_left fun h => ?_
      have hne2 : dd ≠ aa := fun e => s5c_cols_AD C.P2 (by rw [← e] at haa2; exact haa2) hdd2
      exact three_in_two_false hA1 haa1 had1 h hadne.symm hne2.symm hddne.symm
    exact ⟨aa, ad, da, dd, haa1, haa2, had1, had2, hda1, hda2, hdd1, hdd2⟩
  · right; left
    have e1 : C.P1.cols petA = C.P2.cols petA := by
      have h' : C.P1.cols petA ∩ C.P2.cols petA = C.P1.cols petA :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h'' : C.P1.cols petA ∩ C.P2.cols petA = C.P2.cols petA :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← h', h'']
    refine ⟨e1, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases tD x hx with h | h
      · rw [← e1] at h; exact (s5c_cols_AD C.P1 h hx).elim
      · exact h
    · omega

/-- In the interleaved case the points outside the triple are exactly the four representatives. -/
theorem inter_points (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) (j : ZMod 7) :
    j ∈ C.P1.cols petG ∨ j = aa ∨ j = ad ∨ j = da ∨ j = dd := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  by_contra hne
  push Not at hne
  obtain ⟨hG1, ha, hb, hc, hd⟩ := hne
  rcases s5c_cols_cases C.P1 j with h | h | h
  · exact hG1 h
  · have hab : aa ≠ ad := fun e => s5c_cols_AD C.P2 (by rw [e] at h2; exact h2) h4
    exact three_in_two_false (s5c_card_cols_A C.P1) h1 h3 h hab (Ne.symm ha) (Ne.symm hb)
  · have hcd : da ≠ dd := fun e => s5c_cols_AD C.P2 (by rw [e] at h6; exact h6) h8
    exact three_in_two_false (s5c_card_cols_D C.P1) h5 h7 h hcd (Ne.symm hc) (Ne.symm hd)

/-- The four representatives of the interleaved case under swapping the tables: `ad` and `da` are
exchanged ("swapping the two tables excludes `β_da = b`"). -/
theorem swap_interleaved {aa ad da dd : ZMod 7} (hI : C.Interleaved aa ad da dd) :
    C.swap.Interleaved aa da ad dd := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  exact ⟨h2, h1, h6, h5, h4, h3, h8, h7⟩

/-- The four representatives of the interleaved case under entrywise inversion: `aa ↔ dd`,
`ad ↔ da` ("inverting gives"). -/
theorem inv_interleaved {aa ad da dd : ZMod 7} (hI : C.Interleaved aa ad da dd) :
    C.inv.Interleaved dd da ad aa := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  simp only [Interleaved, inv_P1, inv_P2, PetPar.inv_cols_A, PetPar.inv_cols_D]
  exact ⟨h7, h8, h5, h6, h3, h4, h1, h2⟩

/-- Entrywise inversion preserves "the triples coincide". -/
theorem inv_hG (hG : C.P1.cols petG = C.P2.cols petG) : C.inv.P1.cols petG = C.inv.P2.cols petG := by
  simp only [inv_P1, inv_P2, PetPar.inv_cols_G]
  exact hG

/-! ### 5.0 Private auxiliary lemmas (`s5c2_`): valuations, leading terms and row ratios on
blocks -/

private theorem s5c2_A_cases : ∀ g ∈ petA, g = 3 ∨ g = 4 := by decide
private theorem s5c2_D_cases : ∀ g ∈ petD, g = 5 ∨ g = 6 := by decide

private theorem s5c2_A_notD {g : ZMod 7} (h : g ∈ petA) : g ∉ petD :=
  fun h' => (pet_excl g).2.2 ⟨h, h'⟩
private theorem s5c2_D_notA {g : ZMod 7} (h : g ∈ petD) : g ∉ petA :=
  fun h' => (pet_excl g).2.2 ⟨h', h⟩
private theorem s5c2_G_notA {g : ZMod 7} (h : g ∈ petG) : g ∉ petA :=
  fun h' => (pet_excl g).1 ⟨h, h'⟩
private theorem s5c2_G_notD {g : ZMod 7} (h : g ∈ petG) : g ∉ petD :=
  fun h' => (pet_excl g).2.1 ⟨h, h'⟩

private theorem s5c2_patZ_eq (g t : ZMod 7) : (patZ g t : ℝ) =
    (if g ∈ petA ∧ t ∈ petA then 1 else 0) - (if g ∈ petD ∧ t ∈ petD then 1 else 0) := by
  have key : ∀ g t : ZMod 7, patZ g t =
      (if g ∈ petA ∧ t ∈ petA then 1 else 0) - (if g ∈ petD ∧ t ∈ petD then 1 else 0) := by
    decide
  rw [key g t]
  split_ifs <;> norm_num

private theorem s5c2_mem_highSet {x : ZMod 7 → ℂ_[7]} {j : ZMod 7} :
    j ∈ highSet x ↔ val (x j) = vmax x := by simp [highSet]

private theorem s5c2_mem_lowSet {x : ZMod 7 → ℂ_[7]} {j : ZMod 7} :
    j ∈ lowSet x ↔ val (x j) = vmin x := by simp [lowSet]

/-- A position strictly below another point is not in the highest layer. -/
private theorem s5c2_highSet_sub {x : ZMod 7 → ℂ_[7]} {S : Finset (ZMod 7)}
    (h : ∀ j ∉ S, ∃ j', val (x j) < val (x j')) : highSet x ⊆ S := by
  intro j hj
  by_contra hjS
  obtain ⟨j', hj'⟩ := h j hjS
  have h1 := val_le_vmax x j'
  have h2 := s5c2_mem_highSet.1 hj
  linarith

/-- A position strictly above another point is not in the lowest layer. -/
private theorem s5c2_lowSet_sub {x : ZMod 7 → ℂ_[7]} {S : Finset (ZMod 7)}
    (h : ∀ j ∉ S, ∃ j', val (x j') < val (x j)) : lowSet x ⊆ S := by
  intro j hj
  by_contra hjS
  obtain ⟨j', hj'⟩ := h j hjS
  have h1 := vmin_le_val x j'
  have h2 := s5c2_mem_lowSet.1 hj
  linarith

private theorem s5c2_mem_highSet_of {x : ZMod 7 → ℂ_[7]} {j : ZMod 7}
    (h : ∀ j', val (x j') ≤ val (x j)) : j ∈ highSet x :=
  s5c2_mem_highSet.2 (s5c_vmax_eq h ⟨j, rfl⟩).symm

private theorem s5c2_mem_lowSet_of {x : ZMod 7 → ℂ_[7]} {j : ZMod 7}
    (h : ∀ j', val (x j) ≤ val (x j')) : j ∈ lowSet x :=
  s5c2_mem_lowSet.2 (s5c_vmin_eq h ⟨j, rfl⟩).symm

private theorem s5c2_highVec_ne {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {j : ZMod 7}
    (hj : j ∈ highSet x) : highVec x j ≠ 0 := by
  have : j ∈ vsupp (highVec x) := by rw [vsupp_highVec hx]; exact hj
  simpa [vsupp] using this

private theorem s5c2_lowVec_ne {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {j : ZMod 7}
    (hj : j ∈ lowSet x) : lowVec x j ≠ 0 := by
  have : j ∈ vsupp (lowVec x) := by rw [vsupp_lowVec hx]; exact hj
  simpa [vsupp] using this

private theorem s5c2_lowVec_zero {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {l : ZMod 7}
    (hl : l ∉ lowSet x) : lowVec x l = 0 := by
  by_contra hne
  have : l ∈ vsupp (lowVec x) := by simp [vsupp, hne]
  rw [vsupp_lowVec hx] at this
  exact hl this

private theorem s5c2_highVec_zero {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {l : ZMod 7}
    (hl : l ∉ highSet x) : highVec x l = 0 := by
  by_contra hne
  have : l ∈ vsupp (highVec x) := by simp [vsupp, hne]
  rw [vsupp_highVec hx] at this
  exact hl this

private theorem s5c2_card4 {a b c d : ZMod 7} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset (ZMod 7)).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

private theorem s5c2_ne_of {P : PetPar} {k k' : ZMod 7} {a b : ZMod 7} (hk : P.σ k = a)
    (hk' : P.σ k' = b) (hab : a ≠ b) : k ≠ k' := fun h => hab (by rw [← hk, ← hk', h])

/-- The 49 entries of `petCoef`. -/
private theorem s5c2_pc (ρ : k7) :
    petCoef ρ 0 0 = -1 ∧
    petCoef ρ 0 1 = ρ ∧
    petCoef ρ 0 2 = 1 ∧
    petCoef ρ 0 3 = ρ ∧
    petCoef ρ 0 4 = ρ ∧
    petCoef ρ 0 5 = 1 ∧
    petCoef ρ 0 6 = 1 ∧
    petCoef ρ 1 0 = ρ ∧
    petCoef ρ 1 1 = -ρ ∧
    petCoef ρ 1 2 = ρ ^ 2 ∧
    petCoef ρ 1 3 = ρ ^ 2 ∧
    petCoef ρ 1 4 = ρ ^ 2 ∧
    petCoef ρ 1 5 = 1 ∧
    petCoef ρ 1 6 = 1 ∧
    petCoef ρ 2 0 = 1 ∧
    petCoef ρ 2 1 = ρ ^ 2 ∧
    petCoef ρ 2 2 = -ρ ^ 2 ∧
    petCoef ρ 2 3 = 1 ∧
    petCoef ρ 2 4 = 1 ∧
    petCoef ρ 2 5 = 1 ∧
    petCoef ρ 2 6 = 1 ∧
    petCoef ρ 3 0 = ρ ∧
    petCoef ρ 3 1 = ρ ^ 2 ∧
    petCoef ρ 3 2 = 1 ∧
    petCoef ρ 3 3 = 1 ∧
    petCoef ρ 3 4 = -1 ∧
    petCoef ρ 3 5 = ρ ^ 2 ∧
    petCoef ρ 3 6 = ρ ∧
    petCoef ρ 4 0 = ρ ∧
    petCoef ρ 4 1 = ρ ^ 2 ∧
    petCoef ρ 4 2 = 1 ∧
    petCoef ρ 4 3 = -1 ∧
    petCoef ρ 4 4 = 1 ∧
    petCoef ρ 4 5 = ρ ∧
    petCoef ρ 4 6 = ρ ^ 2 ∧
    petCoef ρ 5 0 = 1 ∧
    petCoef ρ 5 1 = 1 ∧
    petCoef ρ 5 2 = 1 ∧
    petCoef ρ 5 3 = ρ ^ 2 ∧
    petCoef ρ 5 4 = ρ ∧
    petCoef ρ 5 5 = 1 ∧
    petCoef ρ 5 6 = -1 ∧
    petCoef ρ 6 0 = 1 ∧
    petCoef ρ 6 1 = 1 ∧
    petCoef ρ 6 2 = 1 ∧
    petCoef ρ 6 3 = ρ ∧
    petCoef ρ 6 4 = ρ ^ 2 ∧
    petCoef ρ 6 5 = -1 ∧
    petCoef ρ 6 6 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Residual coefficients of the blocks `A × A`, `D × D`: the two rows of a pair are opposite on
the columns of that pair. -/
private theorem s5c2_coef_E (ρ : k7) {g g' t : ZMod 7}
    (hg : (g ∈ petA ∧ g' ∈ petA ∧ t ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD ∧ t ∈ petD))
    (hgg : g ≠ g') : petCoef ρ g' t = -1 * petCoef ρ g t := by
  obtain ⟨c00, c01, c02, c03, c04, c05, c06, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c23, c24, c25, c26, c30, c31, c32, c33, c34, c35, c36, c40, c41, c42, c43, c44, c45, c46, c50, c51, c52, c53, c54, c55, c56, c60, c61, c62, c63, c64, c65, c66⟩ := s5c2_pc ρ
  rcases hg with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rcases s5c2_A_cases g a with rfl | rfl <;> rcases s5c2_A_cases g' b with rfl | rfl <;>
      rcases s5c2_A_cases t c with rfl | rfl <;>
      first | exact absurd rfl hgg | (simp only [c00, c01, c02, c03, c04, c05, c06, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c23, c24, c25, c26, c30, c31, c32, c33, c34, c35, c36, c40, c41, c42, c43, c44, c45, c46, c50, c51, c52, c53, c54, c55, c56, c60, c61, c62, c63, c64, c65, c66]; ring)
  · rcases s5c2_D_cases g a with rfl | rfl <;> rcases s5c2_D_cases g' b with rfl | rfl <;>
      rcases s5c2_D_cases t c with rfl | rfl <;>
      first | exact absurd rfl hgg | (simp only [c00, c01, c02, c03, c04, c05, c06, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c23, c24, c25, c26, c30, c31, c32, c33, c34, c35, c36, c40, c41, c42, c43, c44, c45, c46, c50, c51, c52, c53, c54, c55, c56, c60, c61, c62, c63, c64, c65, c66]; ring)

/-- The two rows of a pair agree on the columns of the triple. -/
private theorem s5c2_coef_pairG (ρ : k7) {g g' t : ZMod 7}
    (hg : (g ∈ petA ∧ g' ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD)) (ht : t ∈ petG) :
    petCoef ρ g' t = 1 * petCoef ρ g t := by
  obtain ⟨c00, c01, c02, c03, c04, c05, c06, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c23, c24, c25, c26, c30, c31, c32, c33, c34, c35, c36, c40, c41, c42, c43, c44, c45, c46, c50, c51, c52, c53, c54, c55, c56, c60, c61, c62, c63, c64, c65, c66⟩ := s5c2_pc ρ
  rcases hg with ⟨a, b⟩ | ⟨a, b⟩
  · rcases s5c2_A_cases g a with rfl | rfl <;> rcases s5c2_A_cases g' b with rfl | rfl <;>
      rcases s5c_G_cases t ht with rfl | rfl | rfl <;> simp only [c00, c01, c02, c03, c04, c05, c06, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c23, c24, c25, c26, c30, c31, c32, c33, c34, c35, c36, c40, c41, c42, c43, c44, c45, c46, c50, c51, c52, c53, c54, c55, c56, c60, c61, c62, c63, c64, c65, c66] <;> ring
  · rcases s5c2_D_cases g a with rfl | rfl <;> rcases s5c2_D_cases g' b with rfl | rfl <;>
      rcases s5c_G_cases t ht with rfl | rfl | rfl <;> simp only [c00, c01, c02, c03, c04, c05, c06, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c23, c24, c25, c26, c30, c31, c32, c33, c34, c35, c36, c40, c41, c42, c43, c44, c45, c46, c50, c51, c52, c53, c54, c55, c56, c60, c61, c62, c63, c64, c65, c66] <;> ring

/-- `petCoef` is symmetric. -/
private theorem s5c2_coef_symm (ρ : k7) (g t : ZMod 7) : petCoef ρ g t = petCoef ρ t g := by
  have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by revert g; decide
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by revert t; decide
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The column version: two columns of a pair (the same pair as the rows) are opposite. -/
private theorem s5c2_coef_Ec (ρ : k7) {g t t' : ZMod 7}
    (h : (g ∈ petA ∧ t ∈ petA ∧ t' ∈ petA) ∨ (g ∈ petD ∧ t ∈ petD ∧ t' ∈ petD)) (htt : t ≠ t') :
    petCoef ρ g t' = -1 * petCoef ρ g t := by
  rw [s5c2_coef_symm ρ g t', s5c2_coef_symm ρ g t]
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact s5c2_coef_E ρ (Or.inl ⟨b, c, a⟩) htt
  · exact s5c2_coef_E ρ (Or.inr ⟨b, c, a⟩) htt

private theorem s5c2_GA_neZ : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ g ∈ petG, ∀ g' ∈ petG, g ≠ g' →
    ∀ t ∈ petA, petCoefZ ρ₀ g t * 1 ≠ petCoefZ ρ₀ g' t * 1 := by decide

/-- The coefficients `h = (ρ, ρ², 1)` of a `G` row on the `A` columns are pairwise distinct. -/
private theorem s5c2_coef_GA_ne {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {g g' t : ZMod 7}
    (hg : g ∈ petG) (hg' : g' ∈ petG) (hgg : g ≠ g') (ht : t ∈ petA) :
    petCoef ρ g t ≠ petCoef ρ g' t := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast, Matrix.map_apply, Matrix.map_apply]
  exact fun h => s5c2_GA_neZ ρ₀ hρ₀ g hg g' hg' hgg t ht
    (by rw [mul_one, mul_one]; exact (ZMod.castHom (dvd_refl 7) k7).injective h)

private theorem s5c2_pAA {g t : ZMod 7} (hg : g ∈ petA) (ht : t ∈ petA) : (patZ g t : ℝ) = 1 := by
  simp [s5c2_patZ_eq, hg, ht, s5c2_A_notD hg]
private theorem s5c2_pA0 {g t : ZMod 7} (hg : g ∈ petA) (ht : t ∉ petA) : (patZ g t : ℝ) = 0 := by
  simp [s5c2_patZ_eq, hg, ht, s5c2_A_notD hg]
private theorem s5c2_pDD {g t : ZMod 7} (hg : g ∈ petD) (ht : t ∈ petD) :
    (patZ g t : ℝ) = -1 := by
  simp [s5c2_patZ_eq, hg, ht, s5c2_D_notA hg]
private theorem s5c2_pD0 {g t : ZMod 7} (hg : g ∈ petD) (ht : t ∉ petD) : (patZ g t : ℝ) = 0 := by
  simp [s5c2_patZ_eq, hg, ht, s5c2_D_notA hg]
private theorem s5c2_pG0 {g t : ZMod 7} (hg : g ∈ petG) : (patZ g t : ℝ) = 0 := by
  simp [s5c2_patZ_eq, s5c2_G_notA hg, s5c2_G_notD hg]
private theorem s5c2_p0G {g t : ZMod 7} (ht : t ∈ petG) : (patZ g t : ℝ) = 0 := by
  simp [s5c2_patZ_eq, s5c2_G_notA ht, s5c2_G_notD ht]

/-- Maximal points and the highest layer (strictly lower outside `S`, at most `a` inside `S`). -/
private theorem s5c2_top {x : ZMod 7 → ℂ_[7]} {S : Finset (ZMod 7)} {a : ZMod 7}
    (hS : ∀ j ∈ S, val (x j) ≤ val (x a)) (hout : ∀ j ∉ S, val (x j) < val (x a)) :
    highSet x ⊆ S ∧ a ∈ highSet x := by
  have hmax : ∀ j, val (x j) ≤ val (x a) := fun j => by
    by_cases hj : j ∈ S
    · exact hS j hj
    · exact (hout j hj).le
  exact ⟨s5c2_highSet_sub fun j hj => ⟨a, hout j hj⟩, s5c2_mem_highSet_of hmax⟩

/-- Minimal points and the lowest layer. -/
private theorem s5c2_bot {x : ZMod 7 → ℂ_[7]} {S : Finset (ZMod 7)} {a : ZMod 7}
    (hS : ∀ j ∈ S, val (x a) ≤ val (x j)) (hout : ∀ j ∉ S, val (x a) < val (x j)) :
    lowSet x ⊆ S ∧ a ∈ lowSet x := by
  have hmin : ∀ j, val (x a) ≤ val (x j) := fun j => by
    by_cases hj : j ∈ S
    · exact hS j hj
    · exact (hout j hj).le
  exact ⟨s5c2_lowSet_sub fun j hj => ⟨a, hout j hj⟩, s5c2_mem_lowSet_of hmin⟩

/-- The valuation of a term (for given parameter powers at the two places). -/
private theorem s5c2_vt' (C : VConf) {i k j : ZMod 7} {x y : ℝ}
    (hx : (patZ (C.P1.σ i) (C.P1.τ j) : ℝ) = x) (hy : (patZ (C.P2.σ k) (C.P2.τ j) : ℝ) = y) :
    val (C.term i k j) = C.β j + C.P1.par * x + C.P2.par * y := by
  rw [C.val_term, hx, hy]

/-- The contradiction for the same row ratio on four columns (with pairwise distinct row labels in
the second table). -/
private theorem s5c2_four_σ (C : VConf) {i i' : ZMod 7} (hii' : i ≠ i') {w : k7} (hw : w ≠ 0)
    {a b c d va vb vc vd : ZMod 7} (ha' : C.P2.σ a = va) (hb' : C.P2.σ b = vb)
    (hc' : C.P2.σ c = vc) (hd' : C.P2.σ d = vd)
    (hv : va ≠ vb ∧ va ≠ vc ∧ va ≠ vd ∧ vb ≠ vc ∧ vb ≠ vd ∧ vc ≠ vd)
    (ha : C.RowEq i i' a w) (hb : C.RowEq i i' b w) (hc : C.RowEq i i' c w)
    (hd : C.RowEq i i' d w) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hv
  have := C.rowEq_card_le hii' hw (T := {a, b, c, d}) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption)
  rw [s5c2_card4 (s5c2_ne_of ha' hb' n1) (s5c2_ne_of ha' hc' n2) (s5c2_ne_of ha' hd' n3)
    (s5c2_ne_of hb' hc' n4) (s5c2_ne_of hb' hd' n5) (s5c2_ne_of hc' hd' n6)] at this
  omega

private theorem s5c2_cube_inv {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) : ρ⁻¹ = ρ ^ 2 ∧ (ρ ^ 2)⁻¹ = ρ := by
  constructor
  · exact inv_eq_of_mul_eq_one_right (by linear_combination (ρ - 1) * hρ)
  · exact inv_eq_of_mul_eq_one_right (by linear_combination (ρ - 1) * hρ)

/-- The block `N` (`A` rows and `D` columns, or `D` rows and `A` columns): the two rows of a pair
have sum `-1` and sum of inverses `-1` in each column. -/
private theorem s5c2_coef_N {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {g g' t : ZMod 7}
    (h : (g ∈ petA ∧ g' ∈ petA ∧ t ∈ petD) ∨ (g ∈ petD ∧ g' ∈ petD ∧ t ∈ petA)) (hgg : g ≠ g') :
    petCoef ρ g t + petCoef ρ g' t = -1 ∧ (petCoef ρ g t)⁻¹ + (petCoef ρ g' t)⁻¹ = -1 := by
  obtain ⟨i1, i2⟩ := s5c2_cube_inv hρ
  obtain ⟨c00, c01, c02, c03, c04, c05, c06, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c23, c24, c25, c26, c30, c31, c32, c33, c34, c35, c36, c40, c41, c42, c43, c44, c45, c46, c50, c51, c52, c53, c54, c55, c56, c60, c61, c62, c63, c64, c65, c66⟩ := s5c2_pc ρ
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rcases s5c2_A_cases g a with rfl | rfl <;> rcases s5c2_A_cases g' b with rfl | rfl <;>
      rcases s5c2_D_cases t c with rfl | rfl <;>
      first | exact absurd rfl hgg |
        (simp only [c00, c01, c02, c03, c04, c05, c06, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c23, c24, c25, c26, c30, c31, c32, c33, c34, c35, c36, c40, c41, c42, c43, c44, c45, c46, c50, c51, c52, c53, c54, c55, c56, c60, c61, c62, c63, c64, c65, c66, i1, i2]; exact ⟨by linear_combination hρ, by linear_combination hρ⟩)
  · rcases s5c2_D_cases g a with rfl | rfl <;> rcases s5c2_D_cases g' b with rfl | rfl <;>
      rcases s5c2_A_cases t c with rfl | rfl <;>
      first | exact absurd rfl hgg |
        (simp only [c00, c01, c02, c03, c04, c05, c06, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c23, c24, c25, c26, c30, c31, c32, c33, c34, c35, c36, c40, c41, c42, c43, c44, c45, c46, c50, c51, c52, c53, c54, c55, c56, c60, c61, c62, c63, c64, c65, c66, i1, i2]; exact ⟨by linear_combination hρ, by linear_combination hρ⟩)

/-- If the highest layer is contained in `{a}`, it equals `{a}`. -/
private theorem s5c2_mem_of_sub_single {x : ZMod 7 → ℂ_[7]} {a : ZMod 7} (h : highSet x ⊆ {a}) :
    a ∈ highSet x := by
  obtain ⟨j, hj⟩ := exists_val_eq_vmax x
  have hm : j ∈ highSet x := s5c2_mem_highSet.2 hj
  rw [← Finset.mem_singleton.1 (h hm)]
  exact hm

/-- If the highest layer is contained in `{a, b}`, the high-end leading term of `a` or of `b` is
nonzero. -/
private theorem s5c2_pair_high_ne {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {a b : ZMod 7}
    (h : highSet x ⊆ {a, b}) : highVec x a ≠ 0 ∨ highVec x b ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_val_eq_vmax x
  have hm : j ∈ highSet x := s5c2_mem_highSet.2 hj
  have := h hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e
  · left; rw [← e]; exact s5c2_highVec_ne hx hm
  · right; rw [← e]; exact s5c2_highVec_ne hx hm

/-- The low-end version. -/
private theorem s5c2_pair_low_ne {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {a b : ZMod 7}
    (h : lowSet x ⊆ {a, b}) : lowVec x a ≠ 0 ∨ lowVec x b ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_val_eq_vmin x
  have hm : j ∈ lowSet x := s5c2_mem_lowSet.2 hj
  have := h hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e
  · left; rw [← e]; exact s5c2_lowVec_ne hx hm
  · right; rw [← e]; exact s5c2_lowVec_ne hx hm

private theorem s5c2_pz_le {g t : ZMod 7} (ht : t ∉ petA) : (patZ g t : ℝ) ≤ 0 := by
  rw [s5c2_patZ_eq, if_neg (fun h : g ∈ petA ∧ t ∈ petA => ht h.2)]
  split_ifs <;> norm_num

private theorem s5c2_pz_ge {g t : ZMod 7} (ht : t ∈ petA) : 0 ≤ (patZ g t : ℝ) := by
  rw [s5c2_patZ_eq, if_neg (fun h : g ∈ petD ∧ t ∈ petD => s5c2_A_notD ht h.2)]
  split_ifs <;> norm_num

private theorem s5c2_patZ_colZ : ∀ g t t' : ZMod 7,
    ((t ∈ petA ∧ t' ∈ petA) ∨ (t ∈ petD ∧ t' ∈ petD) ∨ (t ∈ petG ∧ t' ∈ petG)) →
    patZ g t = patZ g t' := by decide

/-- Two columns of the same pair have the same parameter power. -/
private theorem s5c2_patZ_col {g t t' : ZMod 7}
    (h : (t ∈ petA ∧ t' ∈ petA) ∨ (t ∈ petD ∧ t' ∈ petD) ∨ (t ∈ petG ∧ t' ∈ petG)) :
    patZ g t = patZ g t' := s5c2_patZ_colZ g t t' h

private theorem s5c2_mem_highSet_of_ne {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {j : ZMod 7}
    (h : highVec x j ≠ 0) : j ∈ highSet x := by
  rw [← vsupp_highVec hx]; simp [vsupp, h]

private theorem s5c2_mem_lowSet_of_ne {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {j : ZMod 7}
    (h : lowVec x j ≠ 0) : j ∈ lowSet x := by
  rw [← vsupp_lowVec hx]; simp [vsupp, h]

/-- The ratio of the high-end leading terms of two points in the highest layer. -/
private theorem s5c2_highVec_ratio {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {j j' : ZMod 7}
    (hj : j ∈ highSet x) (hj' : j' ∈ highSet x) :
    highVec x j' = highVec x j * red (x j / x j') := by
  have hinv : ∀ k, (fun k => (x k)⁻¹) k ≠ 0 := fun k => inv_ne_zero (hx k)
  have hL : ∀ m ∈ highSet x, m ∈ lowSet (fun k => (x k)⁻¹) := fun m hm => by
    rw [s5c2_mem_lowSet, vmin_inv hx, val_inv, s5c2_mem_highSet.1 hm]
  have := lowVec_ratio hinv (hL j hj) (hL j' hj')
  unfold highVec
  rw [this]
  congr 2
  have := hx j; have := hx j'
  field_simp

/-- The ratio of the low-end leading terms of two points in the lowest layer. -/
private theorem s5c2_lowVec_ratio {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0) {j j' : ZMod 7}
    (hj : j ∈ lowSet x) (hj' : j' ∈ lowSet x) :
    lowVec x j' = lowVec x j * red (x j' / x j) := lowVec_ratio hx hj hj'

private theorem s5c2_DA_neZ : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ t ∈ petA,
    ∀ t' ∈ petA, t ≠ t' → ∀ g ∈ petD, petCoefZ ρ₀ g t * 1 ≠ petCoefZ ρ₀ g t' * 1 := by decide

/-- The coefficients of a `D` row on the two `A` columns are distinct. -/
private theorem s5c2_coef_DA_ne {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {g t t' : ZMod 7}
    (hg : g ∈ petD) (ht : t ∈ petA) (ht' : t' ∈ petA) (htt : t ≠ t') :
    petCoef ρ g t ≠ petCoef ρ g t' := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast, Matrix.map_apply, Matrix.map_apply]
  exact fun h => s5c2_DA_neZ ρ₀ hρ₀ t ht t' ht' htt g hg
    (by rw [mul_one, mul_one]; exact (ZMod.castHom (dvd_refl 7) k7).injective h)

private theorem s5c2_detZ : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ g ∈ petD, ∀ g' ∈ petD,
    ∀ t ∈ petA, ∀ t' ∈ petA, g ≠ g' → t ≠ t' →
    petCoefZ ρ₀ g t * petCoefZ ρ₀ g' t' ≠ petCoefZ ρ₀ g t' * petCoefZ ρ₀ g' t := by decide

/-- The determinant of the block `N` is nonzero (inverse form). -/
private theorem s5c2_coef_det {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {g g' t t' : ZMod 7}
    (hg : g ∈ petD) (hg' : g' ∈ petD) (ht : t ∈ petA) (ht' : t' ∈ petA) (hgg : g ≠ g')
    (htt : t ≠ t') :
    (petCoef ρ g t)⁻¹ * (petCoef ρ g' t')⁻¹ - (petCoef ρ g t')⁻¹ * (petCoef ρ g' t)⁻¹ ≠ 0 := by
  have hm : petCoef ρ g t * petCoef ρ g' t' ≠ petCoef ρ g t' * petCoef ρ g' t := by
    obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
    rw [petCoef_cast]
    simp only [Matrix.map_apply, ← map_mul]
    exact fun h => s5c2_detZ ρ₀ hρ₀ g hg g' hg' t ht t' ht' hgg htt
      ((ZMod.castHom (dvd_refl 7) k7).injective h)
  have h1 := s5c_petCoef_ne hρ g t
  have h2 := s5c_petCoef_ne hρ g' t'
  have h3 := s5c_petCoef_ne hρ g t'
  have h4 := s5c_petCoef_ne hρ g' t
  intro h
  apply hm
  have e : (petCoef ρ g t * petCoef ρ g' t')⁻¹ = (petCoef ρ g t' * petCoef ρ g' t)⁻¹ := by
    rw [mul_inv, mul_inv]; linear_combination h
  exact inv_inj.1 e

/-- Ratio of terms: if two points lie in the same block in both tables, the ratio of the terms is
the ratio of the common phases. -/
private theorem s5c2_term_div (C : VConf) {i k j j' : ZMod 7}
    (h1 : patZ (C.P1.σ i) (C.P1.τ j) = patZ (C.P1.σ i) (C.P1.τ j'))
    (h2 : patZ (C.P2.σ k) (C.P2.τ j) = patZ (C.P2.σ k) (C.P2.τ j')) :
    C.term i k j / C.term i k j' = C.zv j / C.zv j' := by
  simp only [term, zv, h1, h2]
  have := (map_ne_zero ι).2 (C.z_ne j')
  have hu1 := zpow_ne_zero (patZ (C.P1.σ i) (C.P1.τ j')) (s5c_ιu_ne C.P1)
  have hu2 := zpow_ne_zero (patZ (C.P2.σ k) (C.P2.τ j')) (s5c_ιu_ne C.P2)
  field_simp

/-- Equal leading coefficients (`‖x - 1‖ < 1`) give absolute value one and reduction one. -/
private theorem s5c2_red_of_lead {x : ℂ_[7]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 ∧ red x = 1 := by
  have h1 : ‖x - 1‖ ≠ ‖(1 : ℂ_[7])‖ := by rw [norm_one]; exact h.ne
  have hn : ‖x‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
    rw [show x - 1 + 1 = x by ring, norm_one, max_eq_right h.le] at this
    exact this
  refine ⟨hn, ?_⟩
  have := (red_eq_zero_iff h.le).2 h
  rw [red_sub hn.le (by rw [norm_one]), red_one] at this
  exact sub_eq_zero.1 this

/-- The relation "equal leading coefficients" is symmetric. -/
private theorem s5c2_lead_symm {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖y / x - 1‖ < 1) :
    ‖x / y - 1‖ < 1 := by
  obtain ⟨hn, -⟩ := s5c2_red_of_lead h
  have e : x / y - 1 = -((y / x - 1) / (y / x)) := by field_simp; ring
  rw [e, norm_neg, norm_div, hn, div_one]
  exact h

/-- Opposite leading coefficients (`‖x + 1‖ < 1`) give absolute value one and reduction `-1`. -/
private theorem s5c2_red_of_opp {x : ℂ_[7]} (h : ‖x + 1‖ < 1) : ‖x‖ = 1 ∧ red x = -1 := by
  have h' : ‖(-x) - 1‖ < 1 := by rw [show -x - 1 = -(x + 1) by ring, norm_neg]; exact h
  obtain ⟨hn, hr⟩ := s5c2_red_of_lead h'
  rw [norm_neg] at hn
  refine ⟨hn, ?_⟩
  rw [red_neg hn.le] at hr
  linear_combination -hr

private theorem s5c2_rho_sub_ne {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) : ρ ^ 2 - ρ ≠ 0 := by
  intro h
  have h0 : ρ * (ρ - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · rw [h1] at hρ; norm_num at hρ
  · have : ρ = 1 := by linear_combination h1
    rw [this] at hρ
    exact s5c_k7_three_ne (by linear_combination hρ)

private theorem s5c2_colG_neZ : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ g ∈ petG, ∀ g' ∈ petG, g ≠ g' →
    ∀ t ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 7)), petCoefZ ρ₀ g t * 1 ≠ petCoefZ ρ₀ g' t * 1 := by
  decide

private theorem s5c2_notD_mem : ∀ t : ZMod 7, t ∉ petD → t ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 7)) := by
  decide

/-- The coefficients of the three `G` rows on a non-`D` column are pairwise distinct. -/
private theorem s5c2_coef_colG_ne {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {g g' t : ZMod 7}
    (hg : g ∈ petG) (hg' : g' ∈ petG) (hgg : g ≠ g') (ht : t ∉ petD) :
    petCoef ρ g t ≠ petCoef ρ g' t := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast, Matrix.map_apply, Matrix.map_apply]
  exact fun h => s5c2_colG_neZ ρ₀ hρ₀ g hg g' hg' hgg t (s5c2_notD_mem t ht)
    (by rw [mul_one, mul_one]; exact (ZMod.castHom (dvd_refl 7) k7).injective h)

private theorem s5c2_F5aZ : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ t ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 7)),
    ∀ t' ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 7)), t ≠ t' → (t ∉ petG ∨ t' ∉ petG) →
    petCoefZ ρ₀ 5 t * petCoefZ ρ₀ 6 t' ≠ petCoefZ ρ₀ 5 t' * petCoefZ ρ₀ 6 t := by decide

private theorem s5c2_F5bZ : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ t ∈ ({0, 1, 2, 5, 6} : Finset (ZMod 7)),
    ∀ t' ∈ ({0, 1, 2, 5, 6} : Finset (ZMod 7)), t ≠ t' → (t ∉ petG ∨ t' ∉ petG) →
    petCoefZ ρ₀ 3 t * petCoefZ ρ₀ 4 t' ≠ petCoefZ ρ₀ 3 t' * petCoefZ ρ₀ 4 t := by decide

private theorem s5c2_F7Z : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ g ∈ petG, ∀ t ∈ petG, ∀ t' ∈ petG,
    t ≠ t' → petCoefZ ρ₀ g t * petCoefZ ρ₀ 3 t' ≠ petCoefZ ρ₀ g t' * petCoefZ ρ₀ 3 t := by decide

private theorem s5c2_notA_mem : ∀ t : ZMod 7, t ∉ petA → t ∈ ({0, 1, 2, 5, 6} : Finset (ZMod 7)) := by
  decide

/-- If the two `D` rows are proportional on two non-`D` columns, both columns lie in the
triple. -/
private theorem s5c2_F5a {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {t t' : ZMod 7} (ht : t ∉ petD)
    (ht' : t' ∉ petD) (htt : t ≠ t')
    (h : petCoef ρ 5 t * petCoef ρ 6 t' = petCoef ρ 5 t' * petCoef ρ 6 t) : t ∈ petG ∧ t' ∈ petG := by
  by_contra hno
  rw [not_and_or] at hno
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast] at h
  simp only [Matrix.map_apply, ← map_mul] at h
  exact s5c2_F5aZ ρ₀ hρ₀ t (s5c2_notD_mem t ht) t' (s5c2_notD_mem t' ht') htt hno
    ((ZMod.castHom (dvd_refl 7) k7).injective h)

/-- If the two `A` rows are proportional on two non-`A` columns, both columns lie in the
triple. -/
private theorem s5c2_F5b {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {t t' : ZMod 7} (ht : t ∉ petA)
    (ht' : t' ∉ petA) (htt : t ≠ t')
    (h : petCoef ρ 3 t * petCoef ρ 4 t' = petCoef ρ 3 t' * petCoef ρ 4 t) : t ∈ petG ∧ t' ∈ petG := by
  by_contra hno
  rw [not_and_or] at hno
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast] at h
  simp only [Matrix.map_apply, ← map_mul] at h
  exact s5c2_F5bZ ρ₀ hρ₀ t (s5c2_notA_mem t ht) t' (s5c2_notA_mem t' ht') htt hno
    ((ZMod.castHom (dvd_refl 7) k7).injective h)

/-- For fixed `g`, the three values `M_{gt}/h_t` are pairwise distinct. -/
private theorem s5c2_F7 {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {g t t' : ZMod 7} (hg : g ∈ petG)
    (ht : t ∈ petG) (ht' : t' ∈ petG) (htt : t ≠ t') :
    petCoef ρ g t * petCoef ρ 3 t' ≠ petCoef ρ g t' * petCoef ρ 3 t := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast]
  simp only [Matrix.map_apply, ← map_mul]
  exact fun h => s5c2_F7Z ρ₀ hρ₀ g hg t ht t' ht' htt ((ZMod.castHom (dvd_refl 7) k7).injective h)

private theorem s5c2_F8Z : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ t ∈ petG, ∀ t' ∈ petG, t ≠ t' →
    petCoefZ ρ₀ 3 t + petCoefZ ρ₀ 3 t' ≠ 0 := by decide

/-- The sum of two distinct coordinates of `h` is nonzero. -/
private theorem s5c2_F8 {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {t t' : ZMod 7} (ht : t ∈ petG)
    (ht' : t' ∈ petG) (htt : t ≠ t') : petCoef ρ 3 t + petCoef ρ 3 t' ≠ 0 := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast]
  simp only [Matrix.map_apply, ← map_add]
  rw [map_ne_zero]
  exact s5c2_F8Z ρ₀ hρ₀ t ht t' ht' htt

private theorem s5c2_F9Z : ∀ ρ₀ ∈ ({2, 4} : Finset (ZMod 7)), ∀ t ∈ petG, ∀ t' ∈ petG, t ≠ t' →
    ∀ g ∈ petG, ∀ g' ∈ petG, g ≠ g' →
    petCoefZ ρ₀ 3 t * petCoefZ ρ₀ g t ^ 5 + petCoefZ ρ₀ 3 t' * petCoefZ ρ₀ g t' ^ 5 ≠
      petCoefZ ρ₀ 3 t * petCoefZ ρ₀ g' t ^ 5 + petCoefZ ρ₀ 3 t' * petCoefZ ρ₀ g' t' ^ 5 := by decide

/-- The three values `h_t/M_{gt} + h_{t'}/M_{gt'}` for `g ∈ G` are pairwise distinct (§3 of part
seven of the four-base note). -/
private theorem s5c2_F9 {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {t t' g g' : ZMod 7} (ht : t ∈ petG)
    (ht' : t' ∈ petG) (htt : t ≠ t') (hg : g ∈ petG) (hg' : g' ∈ petG) (hgg : g ≠ g') :
    petCoef ρ 3 t * (petCoef ρ g t)⁻¹ + petCoef ρ 3 t' * (petCoef ρ g t')⁻¹ ≠
      petCoef ρ 3 t * (petCoef ρ g' t)⁻¹ + petCoef ρ 3 t' * (petCoef ρ g' t')⁻¹ := by
  simp only [s5c_coef_inv hρ]
  obtain ⟨ρ₀, hρ₀, rfl⟩ := s5c_rho_cast hρ
  rw [petCoef_cast]
  simp only [Matrix.map_apply, ← map_pow, ← map_mul, ← map_add]
  exact fun h => s5c2_F9Z ρ₀ hρ₀ t ht t' ht' htt g hg g' hg' hgg
    ((ZMod.castHom (dvd_refl 7) k7).injective h)

/-- The contradiction for the same column ratio on four rows (with pairwise distinct row labels in
the first table). -/
private theorem s5c2_four_col_σ (C : VConf) {k k' : ZMod 7} (hkk' : k ≠ k') {w : k7} (hw : w ≠ 0)
    {a b c d va vb vc vd : ZMod 7} (ha' : C.P1.σ a = va) (hb' : C.P1.σ b = vb)
    (hc' : C.P1.σ c = vc) (hd' : C.P1.σ d = vd)
    (hv : va ≠ vb ∧ va ≠ vc ∧ va ≠ vd ∧ vb ≠ vc ∧ vb ≠ vd ∧ vc ≠ vd)
    (ha : C.ColEq a k k' w) (hb : C.ColEq b k k' w) (hc : C.ColEq c k k' w)
    (hd : C.ColEq d k k' w) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hv
  have := C.colEq_card_le hkk' hw (I := {a, b, c, d}) (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption)
  rw [s5c2_card4 (s5c2_ne_of ha' hb' n1) (s5c2_ne_of ha' hc' n2) (s5c2_ne_of ha' hd' n3)
    (s5c2_ne_of hb' hc' n4) (s5c2_ne_of hb' hd' n5) (s5c2_ne_of hc' hd' n6)] at this
  omega

private theorem s5c2_norm_lt_of_val {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) (h : val x < val y) :
    ‖y‖ < ‖x‖ :=
  lt_of_not_ge fun h' => absurd ((val_le_val_iff hy hx).2 h') (not_le.2 h)

private theorem s5c2_norm_eq_of_val {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) (h : val x = val y) :
    ‖x‖ = ‖y‖ :=
  le_antisymm ((val_le_val_iff hy hx).1 h.symm.le) ((val_le_val_iff hx hy).1 h.le)

/-- The sum of the two `D` rows (complex version): two on the columns of the triple, `-1` on the
`A` columns, zero on the `D` columns. -/
private theorem s5c2_pm56 {r u : ℂ} (hr : r ^ 2 + r + 1 = 0) {t : ZMod 7} :
    (t ∈ petG → petrescuMat r u 5 t + petrescuMat r u 6 t = 2) ∧
    (t ∈ petA → petrescuMat r u 5 t + petrescuMat r u 6 t = -1) ∧
    (t ∈ petD → petrescuMat r u 5 t + petrescuMat r u 6 t = 0) := by
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5c_pm r u
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by revert t; decide
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first
    | exact absurd h (by decide)
    | (simp only [p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66]
       first | linear_combination hr | (norm_num; done) | ring)

private theorem s5c2_MinvZ : ∀ g ∈ petG, ∀ t ∈ petG,
    petCoefZ 4 g t ^ 5 * 3 = petCoefZ 4 3 g ^ 5 + petCoefZ 4 3 t ^ 5 := by decide

/-- The entrywise inverse of the `3 × 3` block for `ρ = 4`: `(M⁻)_{gt} = (h_g⁻¹ + h_t⁻¹)/3`. -/
private theorem s5c2_Minv {ρ : k7} (hρ : ρ = 4) {g t : ZMod 7} (hg : g ∈ petG) (ht : t ∈ petG) :
    (petCoef ρ g t)⁻¹ * 3 = (petCoef ρ 3 g)⁻¹ + (petCoef ρ 3 t)⁻¹ := by
  have hc : ρ ^ 2 + ρ + 1 = 0 := by
    rw [hρ]
    have h21 : ((21 : ℕ) : k7) = 0 := (k7_cast_eq_zero 21).2 (by norm_num)
    push_cast at h21
    linear_combination h21
  rw [s5c_coef_inv hc, s5c_coef_inv hc, s5c_coef_inv hc, s5c_cast4 hρ, petCoef_cast]
  simp only [Matrix.map_apply]
  have := congrArg (ZMod.castHom (dvd_refl 7) k7) (s5c2_MinvZ g hg t ht)
  simp only [map_add, map_mul, map_pow, map_ofNat] at this
  exact this

/-- If the valuation is constant, the high-end and low-end leading terms are mutually inverse (up to
a common constant). -/
private theorem s5c2_hv_lv {x : ZMod 7 → ℂ_[7]} (hx : ∀ k, x k ≠ 0)
    (hc : ∀ j j', val (x j) = val (x j')) :
    ∃ κ : k7, κ ≠ 0 ∧ ∀ j, highVec x j = κ * (lowVec x j)⁻¹ := by
  have hL : ∀ j, j ∈ lowSet x := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin x
    exact s5c2_mem_lowSet.2 ((hc j j1).trans hj1)
  have hH : ∀ j, j ∈ highSet x := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmax x
    exact s5c2_mem_highSet.2 ((hc j j1).trans hj1)
  refine ⟨highVec x 0 * lowVec x 0, mul_ne_zero (s5c2_highVec_ne hx (hH 0))
    (s5c2_lowVec_ne hx (hL 0)), fun j => ?_⟩
  have e1 := s5c2_highVec_ratio hx (hH 0) (hH j)
  have e2 := s5c2_lowVec_ratio hx (hL 0) (hL j)
  have hn : ‖x j / x 0‖ = 1 := (s5c_norm_one_iff_val (hx j) (hx 0)).2 (hc j 0)
  have hinv : red (x 0 / x j) = (red (x j / x 0))⁻¹ := by
    rw [show x 0 / x j = (x j / x 0)⁻¹ by rw [inv_div], red_inv hn]
  have hr0 : red (x j / x 0) ≠ 0 := red_ne_zero_of_norm_eq_one hn
  have hl0 := s5c2_lowVec_ne hx (hL 0)
  rw [e1, e2, hinv, mul_inv]
  field_simp

/-- The valuation of a term (block form). -/
private theorem s5c2_vt (C : VConf) (i k j : ZMod 7) : val (C.term i k j) = C.β j +
    ((if C.P1.σ i ∈ petA ∧ C.P1.τ j ∈ petA then C.P1.par else 0) -
      (if C.P1.σ i ∈ petD ∧ C.P1.τ j ∈ petD then C.P1.par else 0)) +
    ((if C.P2.σ k ∈ petA ∧ C.P2.τ j ∈ petA then C.P2.par else 0) -
      (if C.P2.σ k ∈ petD ∧ C.P2.τ j ∈ petD then C.P2.par else 0)) := by
  rw [C.val_term, s5c2_patZ_eq, s5c2_patZ_eq]
  split_ifs <;> ring

/-- The high-end leading term only involves terms in the highest layer. -/
private theorem s5c2_highF_sub (C : VConf) {i k : ZMod 7} {S : Finset (ZMod 7)}
    (hS : highSet (C.term i k) ⊆ S) :
    C.highF i k = ∑ j ∈ S, highVec (C.term i k) j * (C.P1.coef i j)⁻¹ * (C.P2.coef k j)⁻¹ := by
  unfold highF
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
  rw [s5c2_highVec_zero (C.term_ne i k) fun h => hj (hS h)]
  ring

/-- The low-end leading term only involves terms in the lowest layer. -/
private theorem s5c2_lowF_sub (C : VConf) {i k : ZMod 7} {S : Finset (ZMod 7)}
    (hS : lowSet (C.term i k) ⊆ S) :
    C.lowF i k = ∑ j ∈ S, lowVec (C.term i k) j * C.P1.coef i j * C.P2.coef k j := by
  unfold lowF
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
  rw [s5c2_lowVec_zero (C.term_ne i k) fun h => hj (hS h)]
  ring

/-- If on the highest layer the ratio of the coefficients of two rows of the first table is
constantly `ε`, the high end gives the row ratio `ε⁻¹`. -/
private theorem s5c2_rowEq_high (C : VConf) {i i' k : ZMod 7}
    (ht : C.term i k = C.term i' k) {ε : k7} (hε : ε ≠ 0)
    (hc : ∀ j ∈ highSet (C.term i k), C.P1.coef i' j = ε * C.P1.coef i j)
    (h : C.highF i k ≠ 0) : C.RowEq i i' k ε⁻¹ := by
  refine C.rowEq_of_high ht h (inv_ne_zero hε) ?_
  have e1 := s5c2_highF_sub C (i := i') (k := k) (S := highSet (C.term i k)) (by rw [← ht])
  rw [e1, s5c2_highF_sub C (subset_refl (highSet (C.term i k))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hc j hj, ← ht, mul_inv]
  ring

/-- The low-end version. -/
private theorem s5c2_rowEq_low (C : VConf) {i i' k : ZMod 7}
    (ht : C.term i k = C.term i' k) {ε : k7} (hε : ε ≠ 0)
    (hc : ∀ j ∈ lowSet (C.term i k), C.P1.coef i' j = ε * C.P1.coef i j)
    (h : C.lowF i k ≠ 0) : C.RowEq i i' k ε⁻¹ := by
  refine C.rowEq_of_low ht h hε ?_
  have e1 := s5c2_lowF_sub C (i := i') (k := k) (S := lowSet (C.term i k)) (by rw [← ht])
  rw [e1, s5c2_lowF_sub C (subset_refl (lowSet (C.term i k))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hc j hj, ← ht]
  ring

/-- The high-end version for columns (by swapping the tables). -/
private theorem s5c2_colEq_high (C : VConf) {i k k' : ZMod 7}
    (ht : C.term i k = C.term i k') {ε : k7} (hε : ε ≠ 0)
    (hc : ∀ j ∈ highSet (C.term i k), C.P2.coef k' j = ε * C.P2.coef k j)
    (h : C.highF i k ≠ 0) : C.ColEq i k k' ε⁻¹ := by
  rw [← C.swap_rowEq]
  refine s5c2_rowEq_high C.swap (by rw [swap_term, swap_term]; exact ht) hε ?_
    (by rw [swap_highF]; exact h)
  rw [swap_term]
  exact hc

/-- The low-end version for columns (by swapping the tables). -/
private theorem s5c2_colEq_low (C : VConf) {i k k' : ZMod 7}
    (ht : C.term i k = C.term i k') {ε : k7} (hε : ε ≠ 0)
    (hc : ∀ j ∈ lowSet (C.term i k), C.P2.coef k' j = ε * C.P2.coef k j)
    (h : C.lowF i k ≠ 0) : C.ColEq i k k' ε⁻¹ := by
  rw [← C.swap_rowEq]
  refine s5c2_rowEq_low C.swap (by rw [swap_term, swap_term]; exact ht) hε ?_
    (by rw [swap_lowF]; exact h)
  rw [swap_term]
  exact hc

/-- Two rows of the same pair: if the highest layer lies only on the columns of that pair, the high
end gives opposite signs. -/
private theorem s5c2_row_neg_high (C : VConf) {i i' k : ZMod 7}
    (hp : (C.P1.σ i ∈ petA ∧ C.P1.σ i' ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.σ i' ∈ petD))
    (hii : C.P1.σ i ≠ C.P1.σ i')
    (hH : ∀ j ∈ highSet (C.term i k),
      (C.P1.σ i ∈ petA ∧ C.P1.τ j ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.τ j ∈ petD))
    (h : C.highF i k ≠ 0) : C.RowEq i i' k (-1) := by
  have hsg : SameGrp (C.P1.σ i) (C.P1.σ i') := by
    rcases hp with hp | hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  have := s5c2_rowEq_high C (C.term_congr hsg (s5c_sameGrp_refl _)) (neg_ne_zero.2 one_ne_zero)
    (fun j hj => by
      unfold PetPar.coef
      refine s5c2_coef_E _ ?_ hii
      rcases hH j hj with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hp with ⟨c, d⟩ | ⟨c, d⟩
      · exact Or.inl ⟨a, d, b⟩
      · exact absurd c (s5c2_A_notD a |>.elim)
      · exact absurd c (s5c2_D_notA a)
      · exact Or.inr ⟨a, d, b⟩) h
  rwa [inv_neg, inv_one] at this

/-- The low-end version. -/
private theorem s5c2_row_neg_low (C : VConf) {i i' k : ZMod 7}
    (hp : (C.P1.σ i ∈ petA ∧ C.P1.σ i' ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.σ i' ∈ petD))
    (hii : C.P1.σ i ≠ C.P1.σ i')
    (hL : ∀ j ∈ lowSet (C.term i k),
      (C.P1.σ i ∈ petA ∧ C.P1.τ j ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.τ j ∈ petD))
    (h : C.lowF i k ≠ 0) : C.RowEq i i' k (-1) := by
  have hsg : SameGrp (C.P1.σ i) (C.P1.σ i') := by
    rcases hp with hp | hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  have := s5c2_rowEq_low C (C.term_congr hsg (s5c_sameGrp_refl _)) (neg_ne_zero.2 one_ne_zero)
    (fun j hj => by
      unfold PetPar.coef
      refine s5c2_coef_E _ ?_ hii
      rcases hL j hj with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hp with ⟨c, d⟩ | ⟨c, d⟩
      · exact Or.inl ⟨a, d, b⟩
      · exact absurd c (s5c2_A_notD a |>.elim)
      · exact absurd c (s5c2_D_notA a)
      · exact Or.inr ⟨a, d, b⟩) h
  rwa [inv_neg, inv_one] at this

/-- The high-end version for columns. -/
private theorem s5c2_col_neg_high (C : VConf) {i k k' : ZMod 7}
    (hp : (C.P2.σ k ∈ petA ∧ C.P2.σ k' ∈ petA) ∨ (C.P2.σ k ∈ petD ∧ C.P2.σ k' ∈ petD))
    (hkk : C.P2.σ k ≠ C.P2.σ k')
    (hH : ∀ j ∈ highSet (C.term i k),
      (C.P2.σ k ∈ petA ∧ C.P2.τ j ∈ petA) ∨ (C.P2.σ k ∈ petD ∧ C.P2.τ j ∈ petD))
    (h : C.highF i k ≠ 0) : C.ColEq i k k' (-1) := by
  rw [← C.swap_rowEq]
  refine s5c2_row_neg_high C.swap hp hkk ?_ (by rw [swap_highF]; exact h)
  rw [swap_term]
  exact hH

/-- The low-end version for columns. -/
private theorem s5c2_col_neg_low (C : VConf) {i k k' : ZMod 7}
    (hp : (C.P2.σ k ∈ petA ∧ C.P2.σ k' ∈ petA) ∨ (C.P2.σ k ∈ petD ∧ C.P2.σ k' ∈ petD))
    (hkk : C.P2.σ k ≠ C.P2.σ k')
    (hL : ∀ j ∈ lowSet (C.term i k),
      (C.P2.σ k ∈ petA ∧ C.P2.τ j ∈ petA) ∨ (C.P2.σ k ∈ petD ∧ C.P2.τ j ∈ petD))
    (h : C.lowF i k ≠ 0) : C.ColEq i k k' (-1) := by
  rw [← C.swap_rowEq]
  refine s5c2_row_neg_low C.swap hp hkk ?_ (by rw [swap_lowF]; exact h)
  rw [swap_term]
  exact hL

/-- If the labelling is injective, the merged low-end weight is the low-end leading term. -/
private theorem s5c2_wLow_lab (C : VConf) (hinj : Function.Injective C.lab) (j : ZMod 7) :
    C.wLow (C.lab j) = lowVec C.zv j := by
  unfold wLow
  rw [show Finset.univ.filter (fun j' => C.lab j' = C.lab j) = {j} by
    ext j'; simp [hinj.eq_iff], Finset.sum_singleton]

private theorem s5c2_wHigh_lab (C : VConf) (hinj : Function.Injective C.lab) (j : ZMod 7) :
    C.wHigh (C.lab j) = highVec C.zv j := by
  unfold wHigh
  rw [show Finset.univ.filter (fun j' => C.lab j' = C.lab j) = {j} by
    ext j'; simp [hinj.eq_iff], Finset.sum_singleton]

private theorem s5c2_supL_eq (C : VConf) (hinj : Function.Injective C.lab) :
    C.supL = (lowSet C.zv).image C.lab := by
  ext ab
  simp only [supL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨j, hj⟩ : ∃ j, C.lab j = ab := by
      by_contra hno
      push Not at hno
      apply hw
      unfold wLow
      rw [Finset.filter_false_of_mem (fun j _ => hno j), Finset.sum_empty]
    refine ⟨j, ?_, hj⟩
    rw [← hj, s5c2_wLow_lab C hinj] at hw
    rw [← vsupp_lowVec C.zv_ne]
    simpa [vsupp] using hw
  · rintro ⟨j, hj, rfl⟩
    rw [s5c2_wLow_lab C hinj]
    exact s5c2_lowVec_ne C.zv_ne hj

private theorem s5c2_supH_eq (C : VConf) (hinj : Function.Injective C.lab) :
    C.supH = (highSet C.zv).image C.lab := by
  ext ab
  simp only [supH, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨j, hj⟩ : ∃ j, C.lab j = ab := by
      by_contra hno
      push Not at hno
      apply hw
      unfold wHigh
      rw [Finset.filter_false_of_mem (fun j _ => hno j), Finset.sum_empty]
    refine ⟨j, ?_, hj⟩
    rw [← hj, s5c2_wHigh_lab C hinj] at hw
    rw [← vsupp_highVec C.zv_ne]
    simpa [vsupp] using hw
  · rintro ⟨j, hj, rfl⟩
    rw [s5c2_wHigh_lab C hinj]
    exact s5c2_highVec_ne C.zv_ne hj

private theorem s5c2_canonG {g : ZMod 7} (hg : g ∈ petG) : canon g = g := by
  simp [canon, s5c2_G_notA hg, s5c2_G_notD hg]
private theorem s5c2_canonA {g : ZMod 7} (hg : g ∈ petA) : canon g = 3 := by
  simp [canon, hg]
private theorem s5c2_canonD {g : ZMod 7} (hg : g ∈ petD) : canon g = 5 := by
  simp [canon, s5c2_D_notA hg, hg]

/-- If the valuation is not constant, the lowest and highest layers are disjoint. -/
private theorem s5c2_disj_LT {x : ZMod 7 → ℂ_[7]} (h : vmin x < vmax x) :
    Disjoint (lowSet x) (highSet x) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [← s5c2_mem_lowSet.1 h1, ← s5c2_mem_highSet.1 h2] at h
  exact lt_irrefl _ h

/-- Gluing injectivity: injective on `S` with values in the triple, plus one more point with value
outside the triple. -/
private theorem s5c2_injOn_aux {f : ZMod 7 → ZMod 7} {S : Finset (ZMod 7)} {a c : ZMod 7}
    (hc : c ∉ petG) (hfa : f a = c) (hfG : ∀ j ∈ S, f j ∈ petG)
    (hinj : ∀ j ∈ S, ∀ j' ∈ S, f j = f j' → j = j') :
    ∀ j ∈ insert a S, ∀ j' ∈ insert a S, f j = f j' → j = j' := by
  intro j hj j' hj' he
  rcases Finset.mem_insert.1 hj with e | e <;> rcases Finset.mem_insert.1 hj' with e' | e'
  · rw [e, e']
  · rw [e, hfa] at he
    exact absurd (he ▸ hfG j' e') hc
  · rw [e', hfa] at he
    exact absurd (he.symm ▸ hfG j e) hc
  · exact hinj j e j' e' he

/-- If the valuation is constant, the lowest layer is everything. -/
private theorem s5c2_lowSet_univ {x : ZMod 7 → ℂ_[7]} (h : vmax x ≤ vmin x) :
    lowSet x = Finset.univ := by
  ext j
  simp only [Finset.mem_univ, iff_true]
  exact s5c2_mem_lowSet.2 (le_antisymm ((val_le_vmax x j).trans h) (vmin_le_val x j))

private theorem s5c2_canon_eq {g g' : ZMod 7} (h : canon g = canon g') :
    (g ∈ petG ∧ g' ∈ petG ∧ g = g') ∨ (g ∈ petA ∧ g' ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD) := by
  rcases pet_groups g with hg | hg | hg <;> rcases pet_groups g' with hg' | hg' | hg'
  · left; rw [s5c2_canonG hg, s5c2_canonG hg'] at h; exact ⟨hg, hg', h⟩
  · rw [s5c2_canonG hg, s5c2_canonA hg'] at h; rw [h] at hg; exact absurd hg (by decide)
  · rw [s5c2_canonG hg, s5c2_canonD hg'] at h; rw [h] at hg; exact absurd hg (by decide)
  · rw [s5c2_canonA hg, s5c2_canonG hg'] at h; rw [← h] at hg'; exact absurd hg' (by decide)
  · right; left; exact ⟨hg, hg'⟩
  · rw [s5c2_canonA hg, s5c2_canonD hg'] at h; exact absurd h (by decide)
  · rw [s5c2_canonD hg, s5c2_canonG hg'] at h; rw [← h] at hg'; exact absurd hg' (by decide)
  · rw [s5c2_canonD hg, s5c2_canonA hg'] at h; exact absurd h (by decide)
  · right; right; exact ⟨hg, hg'⟩

private theorem s5c2_canon_same {g g' : ZMod 7}
    (h : (g ∈ petA ∧ g' ∈ petA) ∨ (g ∈ petD ∧ g' ∈ petD)) : canon g = canon g' := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [s5c2_canonA a, s5c2_canonA b]
  · rw [s5c2_canonD a, s5c2_canonD b]

/-- The structure of the direction labels when the two pairs coincide (in the same or the reversed
order). -/
private theorem s5c2_lab_struct (C : VConf) (hG : C.P1.cols petG = C.P2.cols petG)
    (hAD : (C.P1.cols petA = C.P2.cols petA ∧ C.P1.cols petD = C.P2.cols petD) ∨
      (C.P1.cols petA = C.P2.cols petD ∧ C.P1.cols petD = C.P2.cols petA)) :
    (∀ j j', C.lab j = C.lab j' → j = j' ∨ (C.P1.τ j ∈ petA ∧ C.P1.τ j' ∈ petA) ∨
        (C.P1.τ j ∈ petD ∧ C.P1.τ j' ∈ petD)) ∧
    (∀ j j', ((C.P1.τ j ∈ petA ∧ C.P1.τ j' ∈ petA) ∨ (C.P1.τ j ∈ petD ∧ C.P1.τ j' ∈ petD)) →
        C.lab j = C.lab j') ∧
    (∀ j j', (C.lab j).1 = (C.lab j').1 → C.lab j = C.lab j') ∧
    (∀ j j', (C.lab j).2 = (C.lab j').2 → C.lab j = C.lab j') ∧
    (Finset.univ.image C.lab).card ≤ 5 := by
  have tG : ∀ j, C.P1.τ j ∈ petG ↔ C.P2.τ j ∈ petG := fun j => by
    have := Finset.ext_iff.1 hG j
    simpa only [s5c_mem_cols] using this
  have tAD : ∀ j j', (((C.P1.τ j ∈ petA ∧ C.P1.τ j' ∈ petA) ∨ (C.P1.τ j ∈ petD ∧ C.P1.τ j' ∈ petD)) ↔
      ((C.P2.τ j ∈ petA ∧ C.P2.τ j' ∈ petA) ∨ (C.P2.τ j ∈ petD ∧ C.P2.τ j' ∈ petD))) := by
    intro j j'
    rcases hAD with ⟨hA, hD⟩ | ⟨hA, hD⟩
    · have tA : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petA := fun j => by
        have := Finset.ext_iff.1 hA j
        simpa only [s5c_mem_cols] using this
      have tD : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petD := fun j => by
        have := Finset.ext_iff.1 hD j
        simpa only [s5c_mem_cols] using this
      rw [tA, tA, tD, tD]
    · have tA : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
        have := Finset.ext_iff.1 hA j
        simpa only [s5c_mem_cols] using this
      have tD : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petA := fun j => by
        have := Finset.ext_iff.1 hD j
        simpa only [s5c_mem_cols] using this
      rw [tA, tA, tD, tD]
      tauto
  have same : ∀ j j', ((C.P1.τ j ∈ petA ∧ C.P1.τ j' ∈ petA) ∨ (C.P1.τ j ∈ petD ∧ C.P1.τ j' ∈ petD)) →
      C.lab j = C.lab j' := fun j j' h => by
    simp only [lab]
    rw [s5c2_canon_same h, s5c2_canon_same ((tAD j j').1 h)]
  have hf : ∀ j j', (C.lab j).1 = (C.lab j').1 → j = j' ∨
      (C.P1.τ j ∈ petA ∧ C.P1.τ j' ∈ petA) ∨ (C.P1.τ j ∈ petD ∧ C.P1.τ j' ∈ petD) := by
    intro j j' h
    rcases s5c2_canon_eq h with ⟨-, -, e⟩ | e | e
    · exact Or.inl (C.P1.τ.injective e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  refine ⟨fun j j' h => hf j j' (congrArg Prod.fst h), same, fun j j' h => ?_, fun j j' h => ?_, ?_⟩
  · rcases hf j j' h with e | e | e
    · rw [e]
    · exact same j j' (Or.inl e)
    · exact same j j' (Or.inr e)
  · rcases s5c2_canon_eq h with ⟨-, -, e⟩ | e | e
    · rw [C.P2.τ.injective e]
    · exact same j j' ((tAD j j').2 (Or.inl e))
    · exact same j j' ((tAD j j').2 (Or.inr e))
  · obtain ⟨a, ha⟩ : ∃ a, C.P1.τ a = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
    obtain ⟨d, hd⟩ : ∃ d, C.P1.τ d = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
    have hsub : Finset.univ.image C.lab ⊆ (insert a (insert d (C.P1.cols petG))).image C.lab := by
      intro ab hab
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hab
      rcases pet_groups (C.P1.τ j) with h | h | h
      · exact Finset.mem_image.2 ⟨j, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (s5c_mem_cols.2 h)), rfl⟩
      · exact Finset.mem_image.2 ⟨a, Finset.mem_insert_self _ _,
          same a j (Or.inl ⟨by rw [ha]; decide, h⟩)⟩
      · exact Finset.mem_image.2 ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          same d j (Or.inr ⟨by rw [hd]; decide, h⟩)⟩
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_image_le (s := insert a (insert d (C.P1.cols petG))) (f := C.lab)
    have c3 := Finset.card_insert_le a (insert d (C.P1.cols petG))
    have c4 := Finset.card_insert_le d (C.P1.cols petG)
    rw [s5c_card_cols_G] at c4
    omega

private theorem s5c2_supL_sub (C : VConf) : C.supL ⊆ (lowSet C.zv).image C.lab := by
  intro ab hab
  have hw : C.wLow ab ≠ 0 := (Finset.mem_filter.1 hab).2
  unfold wLow at hw
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact Finset.mem_image.2 ⟨j, s5c2_mem_lowSet_of_ne C.zv_ne hne, (Finset.mem_filter.1 hj).2⟩

private theorem s5c2_supH_sub (C : VConf) : C.supH ⊆ (highSet C.zv).image C.lab := by
  intro ab hab
  have hw : C.wHigh ab ≠ 0 := (Finset.mem_filter.1 hab).2
  unfold wHigh at hw
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact Finset.mem_image.2 ⟨j, s5c2_mem_highSet_of_ne C.zv_ne hne, (Finset.mem_filter.1 hj).2⟩

/-- Assembling the hypotheses of §5. -/
private theorem s5c2_five_of (C : VConf)
    (hf : ∀ j j', (C.lab j).1 = (C.lab j').1 → C.lab j = C.lab j')
    (hs : ∀ j j', (C.lab j).2 = (C.lab j').2 → C.lab j = C.lab j')
    (hcard : (Finset.univ.image C.lab).card ≤ 5)
    (hnc : vmin C.zv < vmax C.zv) (hL : C.supL.Nonempty) (hH : C.supH.Nonempty)
    (hsep : ∀ j ∈ lowSet C.zv, ∀ j' ∈ highSet C.zv, C.lab j ≠ C.lab j') : C.FiveHyp := by
  have sL := s5c2_supL_sub C
  have sH := s5c2_supH_sub C
  have hdisj : Disjoint ((lowSet C.zv).image C.lab) ((highSet C.zv).image C.lab) := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j', hj', e⟩ := Finset.mem_image.1 h2
    exact hsep j hj j' hj' e.symm
  have hsub : (lowSet C.zv).image C.lab ∪ (highSet C.zv).image C.lab ⊆
      Finset.univ.image C.lab :=
    Finset.union_subset (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _))
  have c1 := Finset.card_le_card sL
  have c2 := Finset.card_le_card sH
  have c3 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at c3
  have inj1 : ∀ S : Finset (ZMod 7 × ZMod 7), S ⊆ Finset.univ.image C.lab →
      Set.InjOn Prod.fst (S : Set (ZMod 7 × ZMod 7)) := by
    intro S hS ab hab ab' hab' he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hS (Finset.mem_coe.1 hab))
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 (hS (Finset.mem_coe.1 hab'))
    exact hf j j' he
  have inj2 : ∀ S : Finset (ZMod 7 × ZMod 7), S ⊆ Finset.univ.image C.lab →
      Set.InjOn Prod.snd (S : Set (ZMod 7 × ZMod 7)) := by
    intro S hS ab hab ab' hab' he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hS (Finset.mem_coe.1 hab))
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 (hS (Finset.mem_coe.1 hab'))
    exact hs j j' he
  have hLu : C.supL ⊆ Finset.univ.image C.lab :=
    sL.trans (Finset.image_subset_image (Finset.subset_univ _))
  have hHu : C.supH ⊆ Finset.univ.image C.lab :=
    sH.trans (Finset.image_subset_image (Finset.subset_univ _))
  exact ⟨hnc, hL, hH, by omega, inj1 _ hLu, inj2 _ hLu, inj1 _ hHu, inj2 _ hHu⟩

/-- Merged weights: a fibre consisting of a single point. -/
private theorem s5c2_wLow_single (C : VConf) {j : ZMod 7}
    (hfib : Finset.univ.filter (fun j' => C.lab j' = C.lab j) = {j}) :
    C.wLow (C.lab j) = lowVec C.zv j := by
  unfold wLow; rw [hfib, Finset.sum_singleton]

private theorem s5c2_wHigh_single (C : VConf) {j : ZMod 7}
    (hfib : Finset.univ.filter (fun j' => C.lab j' = C.lab j) = {j}) :
    C.wHigh (C.lab j) = highVec C.zv j := by
  unfold wHigh; rw [hfib, Finset.sum_singleton]

/-- Merged weights: a fibre consisting of a pair with equal leading coefficients, the whole pair
lying in the lowest layer. -/
private theorem s5c2_wLow_pair (C : VConf) {X : Finset (ZMod 7)} {j : ZMod 7}
    (hfib : Finset.univ.filter (fun j' => C.lab j' = C.lab j) = X) (hX2 : X.card = 2)
    (hsub : X ⊆ lowSet C.zv) (hlead : ∀ a ∈ X, ∀ a' ∈ X, ‖ι (C.z a') / ι (C.z a) - 1‖ < 1) :
    C.wLow (C.lab j) ≠ 0 := by
  obtain ⟨a, a', haa', rfl⟩ := Finset.card_eq_two.1 hX2
  have ha : a ∈ ({a, a'} : Finset (ZMod 7)) := Finset.mem_insert_self _ _
  have ha' : a' ∈ ({a, a'} : Finset (ZMod 7)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  unfold wLow
  rw [hfib, Finset.sum_pair haa', s5c2_lowVec_ratio C.zv_ne (hsub ha) (hsub ha'),
    show C.zv a' / C.zv a = ι (C.z a') / ι (C.z a) from rfl,
    (s5c2_red_of_lead (hlead a ha a' ha')).2]
  have h0 := s5c2_lowVec_ne C.zv_ne (hsub ha)
  intro h
  have : (2 : k7) * lowVec C.zv a = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · exact s5c_k7_two_ne' h'
  · exact h0 h'

private theorem s5c2_wHigh_pair (C : VConf) {X : Finset (ZMod 7)} {j : ZMod 7}
    (hfib : Finset.univ.filter (fun j' => C.lab j' = C.lab j) = X) (hX2 : X.card = 2)
    (hsub : X ⊆ highSet C.zv) (hlead : ∀ a ∈ X, ∀ a' ∈ X, ‖ι (C.z a') / ι (C.z a) - 1‖ < 1) :
    C.wHigh (C.lab j) ≠ 0 := by
  obtain ⟨a, a', haa', rfl⟩ := Finset.card_eq_two.1 hX2
  have ha : a ∈ ({a, a'} : Finset (ZMod 7)) := Finset.mem_insert_self _ _
  have ha' : a' ∈ ({a, a'} : Finset (ZMod 7)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  unfold wHigh
  rw [hfib, Finset.sum_pair haa', s5c2_highVec_ratio C.zv_ne (hsub ha) (hsub ha'),
    show C.zv a / C.zv a' = ι (C.z a) / ι (C.z a') from rfl,
    (s5c2_red_of_lead (hlead a' ha' a ha)).2]
  have h0 := s5c2_highVec_ne C.zv_ne (hsub ha)
  intro h
  have : (2 : k7) * highVec C.zv a = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · exact s5c_k7_two_ne' h'
  · exact h0 h'

/-- Fibres: equal labels means the same block (a single point within the triple, the whole pair
for a pair). -/
private theorem s5c2_fib (C : VConf)
    (hcls : ∀ j j', C.lab j = C.lab j' → j = j' ∨ (C.P1.τ j ∈ petA ∧ C.P1.τ j' ∈ petA) ∨
        (C.P1.τ j ∈ petD ∧ C.P1.τ j' ∈ petD))
    (hsame : ∀ j j', ((C.P1.τ j ∈ petA ∧ C.P1.τ j' ∈ petA) ∨
        (C.P1.τ j ∈ petD ∧ C.P1.τ j' ∈ petD)) → C.lab j = C.lab j') (j : ZMod 7) :
    (C.P1.τ j ∈ petG ∧ Finset.univ.filter (fun j' => C.lab j' = C.lab j) = {j}) ∨
    (C.P1.τ j ∈ petA ∧ Finset.univ.filter (fun j' => C.lab j' = C.lab j) = C.P1.cols petA) ∨
    (C.P1.τ j ∈ petD ∧ Finset.univ.filter (fun j' => C.lab j' = C.lab j) = C.P1.cols petD) := by
  rcases pet_groups (C.P1.τ j) with h | h | h
  · refine Or.inl ⟨h, ?_⟩
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro e
      rcases hcls j' j e with e' | e' | e'
      · exact e'
      · exact absurd e'.2 (s5c2_G_notA h)
      · exact absurd e'.2 (s5c2_G_notD h)
    · rintro rfl; rfl
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s5c_mem_cols]
    constructor
    · intro e
      rcases hcls j' j e with e' | e' | e'
      · rw [e']; exact h
      · exact e'.1
      · exact absurd h (s5c2_D_notA e'.2)
    · intro h'; exact hsame j' j (Or.inl ⟨h', h⟩)
  · refine Or.inr (Or.inr ⟨h, ?_⟩)
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s5c_mem_cols]
    constructor
    · intro e
      rcases hcls j' j e with e' | e' | e'
      · rw [e']; exact h
      · exact absurd e'.2 (s5c2_D_notA h)
      · exact e'.1
    · intro h'; exact hsame j' j (Or.inr ⟨h', h⟩)

/-- Same depth and reduced ratio `-1`: opposite leading coefficients (in both directions). -/
private theorem s5c2_opp {x y : ℂ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) (hv : val x = val y)
    (hr : red (y / x) = -1) : ‖y / x + 1‖ < 1 ∧ ‖x / y + 1‖ < 1 := by
  have hn : ‖y / x‖ = 1 := (s5c_norm_one_iff_val hy hx).2 hv.symm
  have hn' : ‖x / y‖ = 1 := (s5c_norm_one_iff_val hx hy).2 hv
  have hr' : red (x / y) = -1 := by
    rw [show x / y = (y / x)⁻¹ by rw [inv_div], red_inv hn, hr]; norm_num
  constructor
  · rw [← red_eq_zero_iff ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hn.le (by rw [norm_one]))), red_add hn.le (by rw [norm_one]), hr, red_one]
    ring
  · rw [← red_eq_zero_iff ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hn'.le (by rw [norm_one]))), red_add hn'.le (by rw [norm_one]), hr', red_one]
    ring

/-- The merged low-end weight vanishes on a pair: the lowest layer is exactly this pair, with
opposite leading coefficients. -/
private theorem s5c2_low_zero (C : VConf) {X : Finset (ZMod 7)} (hX2 : X.card = 2)
    (hfib : ∀ j ∈ X, Finset.univ.filter (fun j' => C.lab j' = C.lab j) = X)
    (hLX : lowSet C.zv ⊆ X) (hw : ∀ j ∈ X, C.wLow (C.lab j) = 0) :
    lowSet C.zv = X ∧ ∀ j ∈ X, ∀ j' ∈ X, j ≠ j' → ‖ι (C.z j') / ι (C.z j) + 1‖ < 1 := by
  obtain ⟨a, a', haa', rfl⟩ := Finset.card_eq_two.1 hX2
  have ha : a ∈ ({a, a'} : Finset (ZMod 7)) := Finset.mem_insert_self _ _
  have ha' : a' ∈ ({a, a'} : Finset (ZMod 7)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hs : lowVec C.zv a + lowVec C.zv a' = 0 := by
    have := hw a ha
    unfold wLow at this
    rwa [hfib a ha, Finset.sum_pair haa'] at this
  obtain ⟨j0, hj0⟩ := exists_val_eq_vmin C.zv
  have hj0L := s5c2_mem_lowSet.2 hj0
  have both : a ∈ lowSet C.zv ∧ a' ∈ lowSet C.zv := by
    have hm := hLX hj0L
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e
    · rw [e] at hj0L
      refine ⟨hj0L, ?_⟩
      by_contra h'
      rw [s5c2_lowVec_zero C.zv_ne h', add_zero] at hs
      exact s5c2_lowVec_ne C.zv_ne hj0L hs
    · rw [e] at hj0L
      refine ⟨?_, hj0L⟩
      by_contra h'
      rw [s5c2_lowVec_zero C.zv_ne h', zero_add] at hs
      exact s5c2_lowVec_ne C.zv_ne hj0L hs
  refine ⟨Finset.Subset.antisymm hLX fun x hx => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e <;> rw [e]
    · exact both.1
    · exact both.2
  · have hr : red (C.zv a' / C.zv a) = -1 := by
      rw [s5c2_lowVec_ratio C.zv_ne both.1 both.2] at hs
      have h0 := s5c2_lowVec_ne C.zv_ne both.1
      have : lowVec C.zv a * (1 + red (C.zv a' / C.zv a)) = 0 := by linear_combination hs
      linear_combination ((mul_eq_zero.1 this).resolve_left h0)
    have hv : val (C.zv a) = val (C.zv a') := by
      rw [s5c2_mem_lowSet.1 both.1, s5c2_mem_lowSet.1 both.2]
    obtain ⟨o1, o2⟩ := s5c2_opp (C.zv_ne a) (C.zv_ne a') hv hr
    intro j hj j' hj' hjj'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hj'
    rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact absurd rfl hjj'
    · exact o1
    · exact o2
    · exact absurd rfl hjj'

/-- The merged high-end weight vanishes on a pair: the highest layer is exactly this pair, with
opposite leading coefficients. -/
private theorem s5c2_high_zero (C : VConf) {X : Finset (ZMod 7)} (hX2 : X.card = 2)
    (hfib : ∀ j ∈ X, Finset.univ.filter (fun j' => C.lab j' = C.lab j) = X)
    (hTX : highSet C.zv ⊆ X) (hw : ∀ j ∈ X, C.wHigh (C.lab j) = 0) :
    highSet C.zv = X ∧ ∀ j ∈ X, ∀ j' ∈ X, j ≠ j' → ‖ι (C.z j') / ι (C.z j) + 1‖ < 1 := by
  obtain ⟨a, a', haa', rfl⟩ := Finset.card_eq_two.1 hX2
  have ha : a ∈ ({a, a'} : Finset (ZMod 7)) := Finset.mem_insert_self _ _
  have ha' : a' ∈ ({a, a'} : Finset (ZMod 7)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hs : highVec C.zv a + highVec C.zv a' = 0 := by
    have := hw a ha
    unfold wHigh at this
    rwa [hfib a ha, Finset.sum_pair haa'] at this
  obtain ⟨j0, hj0⟩ := exists_val_eq_vmax C.zv
  have hj0T := s5c2_mem_highSet.2 hj0
  have both : a ∈ highSet C.zv ∧ a' ∈ highSet C.zv := by
    have hm := hTX hj0T
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e
    · rw [e] at hj0T
      refine ⟨hj0T, ?_⟩
      by_contra h'
      rw [s5c2_highVec_zero C.zv_ne h', add_zero] at hs
      exact s5c2_highVec_ne C.zv_ne hj0T hs
    · rw [e] at hj0T
      refine ⟨?_, hj0T⟩
      by_contra h'
      rw [s5c2_highVec_zero C.zv_ne h', zero_add] at hs
      exact s5c2_highVec_ne C.zv_ne hj0T hs
  refine ⟨Finset.Subset.antisymm hTX fun x hx => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e <;> rw [e]
    · exact both.1
    · exact both.2
  · have hr : red (C.zv a / C.zv a') = -1 := by
      rw [s5c2_highVec_ratio C.zv_ne both.1 both.2] at hs
      have h0 := s5c2_highVec_ne C.zv_ne both.1
      have : highVec C.zv a * (1 + red (C.zv a / C.zv a')) = 0 := by linear_combination hs
      linear_combination ((mul_eq_zero.1 this).resolve_left h0)
    have hv : val (C.zv a') = val (C.zv a) := by
      rw [s5c2_mem_highSet.1 both.1, s5c2_mem_highSet.1 both.2]
    obtain ⟨o1, o2⟩ := s5c2_opp (C.zv_ne a') (C.zv_ne a) hv hr
    intro j hj j' hj' hjj'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hj'
    rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact absurd rfl hjj'
    · exact o2
    · exact o1
    · exact absurd rfl hjj'

private theorem s5c2_lead_of {x : ℂ_[7]} (hn : ‖x‖ = 1) (hr : red x = 1) : ‖x - 1‖ < 1 := by
  have hle : ‖x - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn.le (by rw [norm_neg, norm_one]))
  rw [← red_eq_zero_iff hle, red_sub hn.le (by rw [norm_one]), hr, red_one, sub_self]

/-- If the leading coefficients differ (or the depths differ), the high-end leading terms of two
points in the same block are distinct (at least one point lies in the highest layer). -/
private theorem s5c2_hv_ne (C : VConf) {i k j j' : ZMod 7}
    (h1 : patZ (C.P1.σ i) (C.P1.τ j) = patZ (C.P1.σ i) (C.P1.τ j'))
    (h2 : patZ (C.P2.σ k) (C.P2.τ j) = patZ (C.P2.σ k) (C.P2.τ j'))
    (hnl : ¬ ‖ι (C.z j') / ι (C.z j) - 1‖ < 1)
    (hm : j ∈ highSet (C.term i k) ∨ j' ∈ highSet (C.term i k)) :
    highVec (C.term i k) j ≠ highVec (C.term i k) j' := by
  have hx := C.term_ne i k
  by_cases m1 : j ∈ highSet (C.term i k) <;> by_cases m2 : j' ∈ highSet (C.term i k)
  · intro heq
    have e := s5c2_highVec_ratio hx m1 m2
    rw [s5c2_term_div C h1 h2, ← heq] at e
    have h0 := s5c2_highVec_ne hx m1
    have hr : red (C.zv j / C.zv j') = 1 := by
      have : highVec (C.term i k) j * (red (C.zv j / C.zv j') - 1) = 0 := by linear_combination -e
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)
    have hv : val (C.zv j) = val (C.zv j') := by
      have v1 := s5c2_mem_highSet.1 m1
      have v2 := s5c2_mem_highSet.1 m2
      rw [C.val_term, h1, h2] at v1
      rw [C.val_term] at v2
      have := v1.trans v2.symm
      rw [← C.β_eq, ← C.β_eq]
      linarith
    have hn : ‖C.zv j / C.zv j'‖ = 1 := (s5c_norm_one_iff_val (C.zv_ne j) (C.zv_ne j')).2 hv
    exact hnl (s5c2_lead_symm (C.zv_ne j') (C.zv_ne j) (s5c2_lead_of hn hr))
  · rw [s5c2_highVec_zero hx m2]; exact s5c2_highVec_ne hx m1
  · rw [s5c2_highVec_zero hx m1]; exact (s5c2_highVec_ne hx m2).symm
  · exact (hm.elim m1 m2).elim

/-- The contradiction for the same row ratio on four columns (triple-repetition condition). -/
private theorem s5c2_four (C : VConf) {i i' : ZMod 7} (hii' : i ≠ i') {w : k7} (hw : w ≠ 0)
    {a b c d : ZMod 7} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (ha : C.RowEq i i' a w) (hb : C.RowEq i i' b w) (hc : C.RowEq i i' c w)
    (hd : C.RowEq i i' d w) : False := by
  have := C.rowEq_card_le hii' hw (T := {a, b, c, d}) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption)
  rw [s5c2_card4 hab hac had hbc hbd hcd] at this
  omega

/-! ### 5.1 Two interleaved pairs (§2 of part three) -/

/-- §2 of part three: if `β_aa = b`, the highest support of `(A, A)` is the single point `aa`, and
its two columns give opposite signs. The highest support of `(A, G)` contains `aa` and at most also
`ad`; its high end is `e` times a nonzero row, which is a combination of `h₂⁻` and `1` and hence
nonzero in at least two places. This gives the same row ratio four times, a contradiction. -/
theorem inter_aa_lt (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) : C.β aa < vmax C.zv := by
  refine lt_of_le_of_ne (C.β_le_vmax aa) fun haa => ?_
  have hpts := C.inter_points hG hI
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  have aA1 := s5c_mem_cols.1 h1
  have aA2 := s5c_mem_cols.1 h2
  have bA1 := s5c_mem_cols.1 h3
  have bD2 := s5c_mem_cols.1 h4
  have cD1 := s5c_mem_cols.1 h5
  have cA2 := s5c_mem_cols.1 h6
  have dD1 := s5c_mem_cols.1 h7
  have dD2 := s5c_mem_cols.1 h8
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have hb : ∀ j, C.β j ≤ C.β aa := fun j => haa ▸ C.β_le_vmax j
  have hGj : ∀ j ∈ C.P1.cols petG, C.P1.τ j ∈ petG ∧ C.P2.τ j ∈ petG := fun j hj =>
    ⟨s5c_mem_cols.1 hj, s5c_mem_cols.1 (hG ▸ hj)⟩
  have hab : aa ≠ ad := fun e => s5c_cols_AD C.P2 (e ▸ h2) h4
  obtain ⟨i, hi⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i', hi'⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k0, hk0⟩ : ∃ k, C.P2.σ k = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k1, hk1⟩ : ∃ k, C.P2.σ k = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k2, hk2⟩ : ∃ k, C.P2.σ k = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hiA : C.P1.σ i ∈ petA := by rw [hi]; decide
  have hii' : i ≠ i' := s5c2_ne_of hi hi' (by decide)
  have hsi : SameGrp (C.P1.σ i) (C.P1.σ i') := Or.inr (Or.inl ⟨hiA, by rw [hi']; decide⟩)
  have hcA : ∀ j, C.P1.τ j ∈ petA → C.P1.coef i' j = -1 * C.P1.coef i j := fun j hj => by
    unfold PetPar.coef
    rw [hi, hi']
    exact s5c2_coef_E _ (Or.inl ⟨by decide, by decide, hj⟩) (by decide)
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  -- the cell `(A, A)`: the highest layer consists only of `aa`
  have hAA : ∀ k, C.P2.σ k ∈ petA → C.RowEq i i' k (-1) := by
    intro k hkA
    obtain ⟨hH, haH⟩ := s5c2_top (x := C.term i k) (S := {aa}) (a := aa)
      (fun j hj => by rw [Finset.mem_singleton.1 hj]) (fun j hj => by
        rw [s5c2_vt' C (s5c2_pAA hiA aA1) (s5c2_pAA hkA aA2)]
        rcases hpts j with hjG | hj' | hj' | hj' | hj'
        · rw [s5c2_vt' C (s5c2_p0G (hGj j hjG).1) (s5c2_p0G (hGj j hjG).2)]
          linarith [hb j]
        · rw [hj'] at hj; simp at hj
        · rw [hj', s5c2_vt' C (s5c2_pAA hiA bA1) (s5c2_pA0 hkA (s5c2_D_notA bD2))]
          linarith [hb ad]
        · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pAA hkA cA2)]
          linarith [hb da]
        · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA dD1)) (s5c2_pA0 hkA (s5c2_D_notA dD2))]
          linarith [hb dd])
    have hne : C.highF i k ≠ 0 := by
      rw [s5c2_highF_sub C hH, Finset.sum_singleton]
      exact mul_ne_zero (mul_ne_zero (s5c2_highVec_ne (C.term_ne i k) haH)
        (inv_ne_zero (s5c_coef1_ne C i aa))) (inv_ne_zero (s5c_coef2_ne C k aa))
    have := s5c2_rowEq_high C (C.term_congr hsi (s5c_sameGrp_refl _)) hm1
      (fun j hj => by rw [Finset.mem_singleton.1 (hH hj)]; exact hcA aa aA1) hne
    rwa [inv_neg, inv_one] at this
  -- the cell `(A, G)`: the highest layer contains `aa` and is contained in `{aa, ad}`
  have hAG : ∀ k, C.P2.σ k ∈ petG →
      highSet (C.term i k) ⊆ {aa, ad} ∧ aa ∈ highSet (C.term i k) := by
    intro k hkG
    refine s5c2_top (fun j hj => ?_) (fun j hj => ?_)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj
      · rw [hj]
      · rw [hj, s5c2_vt' C (s5c2_pAA hiA aA1) (s5c2_pG0 hkG),
          s5c2_vt' C (s5c2_pAA hiA bA1) (s5c2_pG0 hkG)]
        linarith [hb ad]
    · rw [s5c2_vt' C (s5c2_pAA hiA aA1) (s5c2_pG0 hkG)]
      rcases hpts j with hjG | hj' | hj' | hj' | hj'
      · rw [s5c2_vt' C (s5c2_p0G (hGj j hjG).1) (s5c2_pG0 hkG)]
        linarith [hb j]
      · rw [hj'] at hj; simp at hj
      · rw [hj'] at hj; simp at hj
      · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pG0 hkG)]
        linarith [hb da]
      · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA dD1)) (s5c2_pG0 hkG)]
        linarith [hb dd]
  have hAGr : ∀ k, C.P2.σ k ∈ petG → C.highF i k ≠ 0 → C.RowEq i i' k (-1) := by
    intro k hkG hne
    have := s5c2_rowEq_high C (C.term_congr hsi (s5c_sameGrp_refl _)) hm1
      (fun j hj => by
        have hj' := (hAG k hkG).1 hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
        rcases hj' with hj' | hj' <;> rw [hj']
        · exact hcA _ aA1
        · exact hcA _ bA1) hne
    rwa [inv_neg, inv_one] at this
  have e1 : C.P1.coef i ad = -1 * C.P1.coef i aa := by
    unfold PetPar.coef
    exact s5c2_coef_Ec _ (Or.inl ⟨hiA, aA1, bA1⟩) (C.P1.τ.injective.ne hab)
  have hval : ∀ k, C.P2.σ k ∈ petG → C.highF i k = (C.P1.coef i aa)⁻¹ *
      (highVec (C.term i k) aa * (C.P2.coef k aa)⁻¹ - highVec (C.term i k) ad) := by
    intro k hkG
    rw [s5c2_highF_sub C (hAG k hkG).1, Finset.sum_pair hab, e1,
      show C.P2.coef k ad = 1 from s5c_coef_GD _ hkG bD2]
    have := s5c_coef1_ne C i aa
    field_simp
    ring
  have two : ∀ k k', C.P2.σ k ∈ petG → C.P2.σ k' ∈ petG → C.P2.σ k ≠ C.P2.σ k' →
      C.highF i k ≠ 0 ∨ C.highF i k' ≠ 0 := by
    intro k k' hk hk' hkk'
    by_contra hno
    push Not at hno
    obtain ⟨z1, z2⟩ := hno
    have ht : C.term i k' = C.term i k := C.term_congr (s5c_sameGrp_refl _) (Or.inl ⟨hk', hk⟩)
    rw [hval k hk] at z1
    rw [hval k' hk', ht] at z2
    have hc0 := inv_ne_zero (s5c_coef1_ne C i aa)
    have z1' := (mul_eq_zero.1 z1).resolve_left hc0
    have z2' := (mul_eq_zero.1 z2).resolve_left hc0
    have hv0 := s5c2_highVec_ne (C.term_ne i k) (hAG k hk).2
    have : highVec (C.term i k) aa * ((C.P2.coef k aa)⁻¹ - (C.P2.coef k' aa)⁻¹) = 0 := by
      linear_combination z1' - z2'
    rcases mul_eq_zero.1 this with h | h
    · exact hv0 h
    · exact s5c2_coef_GA_ne C.P2.ρ_cube hk hk' hkk' aA2 (inv_inj.1 (sub_eq_zero.1 h))
  have g0 : C.P2.σ k0 ∈ petG := by rw [hk0]; decide
  have g1 : C.P2.σ k1 ∈ petG := by rw [hk1]; decide
  have g2 : C.P2.σ k2 ∈ petG := by rw [hk2]; decide
  have r3 := hAA k3 (by rw [hk3]; decide)
  have r4 := hAA k4 (by rw [hk4]; decide)
  rcases two k0 k1 g0 g1 (by rw [hk0, hk1]; decide) with n0 | n1
  · rcases two k1 k2 g1 g2 (by rw [hk1, hk2]; decide) with n1 | n2
    · exact C.s5c2_four_σ hii' hm1 hk3 hk4 hk0 hk1 (by decide) r3 r4 (hAGr k0 g0 n0)
        (hAGr k1 g1 n1)
    · exact C.s5c2_four_σ hii' hm1 hk3 hk4 hk0 hk2 (by decide) r3 r4 (hAGr k0 g0 n0)
        (hAGr k2 g2 n2)
  · rcases two k0 k2 g0 g2 (by rw [hk0, hk2]; decide) with n0 | n2
    · exact C.s5c2_four_σ hii' hm1 hk3 hk4 hk0 hk1 (by decide) r3 r4 (hAGr k0 g0 n0)
        (hAGr k1 g1 n1)
    · exact C.s5c2_four_σ hii' hm1 hk3 hk4 hk1 hk2 (by decide) r3 r4 (hAGr k1 g1 n1)
        (hAGr k2 g2 n2)

/-- §2 of part three: suppose `β_ad = b`. The highest support of `(A, G)` is only `ad`, so it gives
three opposite signs. In `(A, A)` the highest support must contain `da`: otherwise only `aa, ad` are
involved, and the right vectors they give are `e` and a row of `N₂⁻`, which are independent and
would give at least one more opposite sign. Hence `β_da + d ≥ b + c` and
`β_da + d ≥ β_aa + c + d`. -/
theorem inter_ad_top (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) (had : C.β ad = vmax C.zv) (haa : C.β aa < vmax C.zv) :
    vmax C.zv + C.P1.par ≤ C.β da + C.P2.par ∧
      C.β aa + C.P1.par + C.P2.par ≤ C.β da + C.P2.par := by
  have hpts := C.inter_points hG hI
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  have aA1 := s5c_mem_cols.1 h1
  have aA2 := s5c_mem_cols.1 h2
  have bA1 := s5c_mem_cols.1 h3
  have bD2 := s5c_mem_cols.1 h4
  have cD1 := s5c_mem_cols.1 h5
  have cA2 := s5c_mem_cols.1 h6
  have dD1 := s5c_mem_cols.1 h7
  have dD2 := s5c_mem_cols.1 h8
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  rw [← had]
  rw [← had] at haa
  have hb : ∀ j, C.β j ≤ C.β ad := fun j => had ▸ C.β_le_vmax j
  have hGj : ∀ j ∈ C.P1.cols petG, C.P1.τ j ∈ petG ∧ C.P2.τ j ∈ petG := fun j hj =>
    ⟨s5c_mem_cols.1 hj, s5c_mem_cols.1 (hG ▸ hj)⟩
  have hab : aa ≠ ad := fun e => s5c_cols_AD C.P2 (e ▸ h2) h4
  obtain ⟨i, hi⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i', hi'⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k0, hk0⟩ : ∃ k, C.P2.σ k = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k1, hk1⟩ : ∃ k, C.P2.σ k = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k2, hk2⟩ : ∃ k, C.P2.σ k = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hiA : C.P1.σ i ∈ petA := by rw [hi]; decide
  have hii' : i ≠ i' := s5c2_ne_of hi hi' (by decide)
  have hp : (C.P1.σ i ∈ petA ∧ C.P1.σ i' ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.σ i' ∈ petD) :=
    Or.inl ⟨hiA, by rw [hi']; decide⟩
  have hσ : C.P1.σ i ≠ C.P1.σ i' := by rw [hi, hi']; decide
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have k3A : C.P2.σ k3 ∈ petA := by rw [hk3]; decide
  have k4A : C.P2.σ k4 ∈ petA := by rw [hk4]; decide
  -- the cell `(A, G)`: the highest layer consists only of `ad`
  have hAG : ∀ k, C.P2.σ k ∈ petG → C.RowEq i i' k (-1) := by
    intro k hkG
    obtain ⟨hH, hdH⟩ := s5c2_top (x := C.term i k) (S := {ad}) (a := ad)
      (fun j hj => by rw [Finset.mem_singleton.1 hj]) (fun j hj => by
        rw [s5c2_vt' C (s5c2_pAA hiA bA1) (s5c2_pG0 hkG)]
        rcases hpts j with hjG | hj' | hj' | hj' | hj'
        · rw [s5c2_vt' C (s5c2_p0G (hGj j hjG).1) (s5c2_pG0 hkG)]
          linarith [hb j]
        · rw [hj', s5c2_vt' C (s5c2_pAA hiA aA1) (s5c2_pG0 hkG)]
          linarith
        · rw [hj'] at hj; simp at hj
        · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pG0 hkG)]
          linarith [hb da]
        · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA dD1)) (s5c2_pG0 hkG)]
          linarith [hb dd])
    have hne : C.highF i k ≠ 0 := by
      rw [s5c2_highF_sub C hH, Finset.sum_singleton]
      exact mul_ne_zero (mul_ne_zero (s5c2_highVec_ne (C.term_ne i k) hdH)
        (inv_ne_zero (s5c_coef1_ne C i ad))) (inv_ne_zero (s5c_coef2_ne C k ad))
    exact s5c2_row_neg_high C hp hσ
      (fun j hj => by rw [Finset.mem_singleton.1 (hH hj)]; exact Or.inl ⟨hiA, bA1⟩) hne
  by_contra hcon
  have hda : C.β da + C.P2.par < C.β ad + C.P1.par ∨
      C.β da + C.P2.par < C.β aa + C.P1.par + C.P2.par := by
    by_contra h
    push Not at h
    exact hcon ⟨h.1, h.2⟩
  -- the cell `(A, A)`: the highest layer is contained in `{aa, ad}`
  have hAA : ∀ k, C.P2.σ k ∈ petA → highSet (C.term i k) ⊆ {aa, ad} := by
    intro k hkA
    refine s5c2_highSet_sub fun j hj => ?_
    rcases hpts j with hjG | hj' | hj' | hj' | hj'
    · refine ⟨ad, ?_⟩
      rw [s5c2_vt' C (s5c2_p0G (hGj j hjG).1) (s5c2_p0G (hGj j hjG).2),
        s5c2_vt' C (s5c2_pAA hiA bA1) (s5c2_pA0 hkA (s5c2_D_notA bD2))]
      linarith [hb j]
    · rw [hj'] at hj; simp at hj
    · rw [hj'] at hj; simp at hj
    · rw [hj']
      rcases hda with hda | hda
      · refine ⟨ad, ?_⟩
        rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pAA hkA cA2),
          s5c2_vt' C (s5c2_pAA hiA bA1) (s5c2_pA0 hkA (s5c2_D_notA bD2))]
        linarith
      · refine ⟨aa, ?_⟩
        rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pAA hkA cA2),
          s5c2_vt' C (s5c2_pAA hiA aA1) (s5c2_pAA hkA aA2)]
        linarith
    · refine ⟨ad, ?_⟩
      rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA dD1)) (s5c2_pA0 hkA (s5c2_D_notA dD2)),
        s5c2_vt' C (s5c2_pAA hiA bA1) (s5c2_pA0 hkA (s5c2_D_notA bD2))]
      linarith [hb dd]
  have hAAr : ∀ k, C.P2.σ k ∈ petA → C.highF i k ≠ 0 → C.RowEq i i' k (-1) := by
    intro k hkA hne
    refine s5c2_row_neg_high C hp hσ (fun j hj => ?_) hne
    have hj' := hAA k hkA hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
    rcases hj' with hj' | hj' <;> rw [hj']
    · exact Or.inl ⟨hiA, aA1⟩
    · exact Or.inl ⟨hiA, bA1⟩
  have ht34 : C.term i k4 = C.term i k3 :=
    C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inl ⟨k4A, k3A⟩))
  have f3 := s5c2_highF_sub C (hAA k3 k3A)
  have f4 := s5c2_highF_sub C (hAA k4 k4A)
  rw [Finset.sum_pair hab] at f3 f4
  rw [ht34] at f4
  have e1 : C.P1.coef i ad = -1 * C.P1.coef i aa := by
    unfold PetPar.coef
    exact s5c2_coef_Ec _ (Or.inl ⟨hiA, aA1, bA1⟩) (C.P1.τ.injective.ne hab)
  have e2 : C.P2.coef k4 aa = -1 * C.P2.coef k3 aa := by
    unfold PetPar.coef
    rw [hk3, hk4]
    exact s5c2_coef_E _ (Or.inl ⟨by decide, by decide, aA2⟩) (by decide)
  have e3 : (C.P2.coef k3 ad)⁻¹ + (C.P2.coef k4 ad)⁻¹ = -1 := by
    unfold PetPar.coef
    rw [hk3, hk4]
    exact (s5c2_coef_N C.P2.ρ_cube (Or.inl ⟨by decide, by decide, bD2⟩) (by decide)).2
  have hxy := s5c2_pair_high_ne (C.term_ne i k3) (hAA k3 k3A)
  have two : C.highF i k3 ≠ 0 ∨ C.highF i k4 ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨z3, z4⟩ := hno
    rw [f3, e1] at z3
    rw [f4, e1, e2] at z4
    have ha0 := s5c_coef1_ne C i aa
    have hp0 := s5c_coef2_ne C k3 aa
    have hq3 := s5c_coef2_ne C k3 ad
    have hq4 := s5c_coef2_ne C k4 ad
    generalize highVec (C.term i k3) aa = x at z3 z4 hxy
    generalize highVec (C.term i k3) ad = y at z3 z4 hxy
    have hy : y = 0 := by
      have : y * ((C.P1.coef i aa)⁻¹ * ((C.P2.coef k3 ad)⁻¹ + (C.P2.coef k4 ad)⁻¹)) = 0 := by
        simp only [mul_inv, inv_neg, inv_one] at z3 z4
        linear_combination -(z3 + z4)
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · rw [e3] at h
        exact absurd h (mul_ne_zero (inv_ne_zero ha0) hm1)
    rw [hy] at z3 hxy
    have : x * ((C.P1.coef i aa)⁻¹ * (C.P2.coef k3 aa)⁻¹) = 0 := by linear_combination z3
    rcases mul_eq_zero.1 this with h | h
    · exact hxy.elim (fun h' => h' h) (fun h' => h' rfl)
    · exact mul_ne_zero (inv_ne_zero ha0) (inv_ne_zero hp0) h
  have g0 : C.P2.σ k0 ∈ petG := by rw [hk0]; decide
  have g1 : C.P2.σ k1 ∈ petG := by rw [hk1]; decide
  have g2 : C.P2.σ k2 ∈ petG := by rw [hk2]; decide
  rcases two with n3 | n4
  · exact C.s5c2_four_σ hii' hm1 hk0 hk1 hk2 hk3 (by decide) (hAG k0 g0) (hAG k1 g1) (hAG k2 g2)
      (hAAr k3 k3A n3)
  · exact C.s5c2_four_σ hii' hm1 hk0 hk1 hk2 hk4 (by decide) (hAG k0 g0) (hAG k1 g1) (hAG k2 g2)
      (hAAr k4 k4A n4)

/-- §2 of part three: hence the highest support of `(G, A)` is exactly `da`, and all three rows
have opposite signs column by column. However, the high end of `(A, A)` is nonzero and its sum of
four cells vanishes (it comes from a nonempty subset of `eeᵀ`, `e n₂ᵀ`, `n₁ eᵀ`, each with total
sum zero, and these are linearly independent), contradicting §1 (`four_cell_high`). -/
theorem inter_ad_false (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) (had : C.β ad = vmax C.zv) (haa : C.β aa < vmax C.zv)
    (h1 : vmax C.zv + C.P1.par ≤ C.β da + C.P2.par)
    (h2 : C.β aa + C.P1.par + C.P2.par ≤ C.β da + C.P2.par) : False := by
  have hpts := C.inter_points hG hI
  obtain ⟨g1', g2', g3', g4', g5', g6', g7', g8'⟩ := hI
  have aA1 := s5c_mem_cols.1 g1'
  have aA2 := s5c_mem_cols.1 g2'
  have bA1 := s5c_mem_cols.1 g3'
  have bD2 := s5c_mem_cols.1 g4'
  have cD1 := s5c_mem_cols.1 g5'
  have cA2 := s5c_mem_cols.1 g6'
  have dD1 := s5c_mem_cols.1 g7'
  have dD2 := s5c_mem_cols.1 g8'
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  rw [← had] at haa h1
  have hb : ∀ j, C.β j ≤ C.β ad := fun j => had ▸ C.β_le_vmax j
  have hGj : ∀ j ∈ C.P1.cols petG, C.P1.τ j ∈ petG ∧ C.P2.τ j ∈ petG := fun j hj =>
    ⟨s5c_mem_cols.1 hj, s5c_mem_cols.1 (hG ▸ hj)⟩
  have hab : aa ≠ ad := fun e => s5c_cols_AD C.P2 (e ▸ g2') g4'
  have hac : aa ≠ da := fun e => s5c_cols_AD C.P1 (e ▸ g1') g5'
  have hbc : ad ≠ da := fun e => s5c_cols_AD C.P1 (e ▸ g3') g5'
  obtain ⟨i, hi⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i', hi'⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hiA : C.P1.σ i ∈ petA := by rw [hi]; decide
  have hi'A : C.P1.σ i' ∈ petA := by rw [hi']; decide
  have hii' : i ≠ i' := s5c2_ne_of hi hi' (by decide)
  have hp : (C.P1.σ i ∈ petA ∧ C.P1.σ i' ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.σ i' ∈ petD) :=
    Or.inl ⟨hiA, hi'A⟩
  have hσ : C.P1.σ i ≠ C.P1.σ i' := by rw [hi, hi']; decide
  have k3A : C.P2.σ k3 ∈ petA := by rw [hk3]; decide
  have k4A : C.P2.σ k4 ∈ petA := by rw [hk4]; decide
  have hk34 : k3 ≠ k4 := s5c2_ne_of hk3 hk4 (by decide)
  have hpk : (C.P2.σ k3 ∈ petA ∧ C.P2.σ k4 ∈ petA) ∨ (C.P2.σ k3 ∈ petD ∧ C.P2.σ k4 ∈ petD) :=
    Or.inl ⟨k3A, k4A⟩
  have hσk : C.P2.σ k3 ≠ C.P2.σ k4 := by rw [hk3, hk4]; decide
  -- the cell `(A, G)`: the highest layer consists only of `ad`, with three columns of opposite
  -- signs
  have hAG : ∀ k ∈ C.P2.rows petG, C.RowEq i i' k (-1) := by
    intro k hk
    have hkG := s5c_mem_rows.1 hk
    obtain ⟨hH, hdH⟩ := s5c2_top (x := C.term i k) (S := {ad}) (a := ad)
      (fun j hj => by rw [Finset.mem_singleton.1 hj]) (fun j hj => by
        rw [s5c2_vt' C (s5c2_pAA hiA bA1) (s5c2_pG0 hkG)]
        rcases hpts j with hjG | hj' | hj' | hj' | hj'
        · rw [s5c2_vt' C (s5c2_p0G (hGj j hjG).1) (s5c2_pG0 hkG)]
          linarith [hb j]
        · rw [hj', s5c2_vt' C (s5c2_pAA hiA aA1) (s5c2_pG0 hkG)]
          linarith
        · rw [hj'] at hj; simp at hj
        · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pG0 hkG)]
          linarith [hb da]
        · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA dD1)) (s5c2_pG0 hkG)]
          linarith [hb dd])
    have hne : C.highF i k ≠ 0 := by
      rw [s5c2_highF_sub C hH, Finset.sum_singleton]
      exact mul_ne_zero (mul_ne_zero (s5c2_highVec_ne (C.term_ne i k) hdH)
        (inv_ne_zero (s5c_coef1_ne C i ad))) (inv_ne_zero (s5c_coef2_ne C k ad))
    exact s5c2_row_neg_high C hp hσ
      (fun j hj => by rw [Finset.mem_singleton.1 (hH hj)]; exact Or.inl ⟨hiA, bA1⟩) hne
  -- the cell `(G, A)`: the highest layer consists only of `da`, with three rows of opposite signs
  -- column by column
  have hGA : ∀ x ∈ C.P1.rows petG, C.ColEq x k3 k4 (-1) := by
    intro x hx
    have hxG := s5c_mem_rows.1 hx
    obtain ⟨hH, hdH⟩ := s5c2_top (x := C.term x k3) (S := {da}) (a := da)
      (fun j hj => by rw [Finset.mem_singleton.1 hj]) (fun j hj => by
        rw [s5c2_vt' C (s5c2_pG0 hxG) (s5c2_pAA k3A cA2)]
        rcases hpts j with hjG | hj' | hj' | hj' | hj'
        · rw [s5c2_vt' C (s5c2_pG0 hxG) (s5c2_p0G (hGj j hjG).2)]
          linarith [hb j]
        · rw [hj', s5c2_vt' C (s5c2_pG0 hxG) (s5c2_pAA k3A aA2)]
          linarith
        · rw [hj', s5c2_vt' C (s5c2_pG0 hxG) (s5c2_pA0 k3A (s5c2_D_notA bD2))]
          linarith
        · rw [hj'] at hj; simp at hj
        · rw [hj', s5c2_vt' C (s5c2_pG0 hxG) (s5c2_pA0 k3A (s5c2_D_notA dD2))]
          linarith [hb dd])
    have hne : C.highF x k3 ≠ 0 := by
      rw [s5c2_highF_sub C hH, Finset.sum_singleton]
      exact mul_ne_zero (mul_ne_zero (s5c2_highVec_ne (C.term_ne x k3) hdH)
        (inv_ne_zero (s5c_coef1_ne C x da))) (inv_ne_zero (s5c_coef2_ne C k3 da))
    exact s5c2_col_neg_high C hpk hσk
      (fun j hj => by rw [Finset.mem_singleton.1 (hH hj)]; exact Or.inl ⟨k3A, cA2⟩) hne
  -- the cell `(A, A)`: the highest layer is contained in `{aa, ad, da}`
  obtain ⟨hS, -⟩ := s5c2_top (x := C.term i k3) (S := {aa, ad, da}) (a := da)
    (fun j hj => by
      rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pAA k3A cA2)]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj <;> rw [hj]
      · rw [s5c2_vt' C (s5c2_pAA hiA aA1) (s5c2_pAA k3A aA2)]
        linarith
      · rw [s5c2_vt' C (s5c2_pAA hiA bA1) (s5c2_pA0 k3A (s5c2_D_notA bD2))]
        linarith
      · rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pAA k3A cA2)])
    (fun j hj => by
      rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pAA k3A cA2)]
      rcases hpts j with hjG | hj' | hj' | hj' | hj'
      · rw [s5c2_vt' C (s5c2_p0G (hGj j hjG).1) (s5c2_p0G (hGj j hjG).2)]
        linarith [hb j]
      · rw [hj'] at hj; simp at hj
      · rw [hj'] at hj; simp at hj
      · rw [hj'] at hj; simp at hj
      · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA dD1)) (s5c2_pA0 k3A (s5c2_D_notA dD2))]
        linarith [hb dd])
  have t1 : C.term i k4 = C.term i k3 :=
    C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inl ⟨k4A, k3A⟩))
  have t2 : C.term i' k3 = C.term i k3 :=
    C.term_congr (Or.inr (Or.inl ⟨hi'A, hiA⟩)) (s5c_sameGrp_refl _)
  have t3 : C.term i' k4 = C.term i k3 :=
    C.term_congr (Or.inr (Or.inl ⟨hi'A, hiA⟩)) (Or.inr (Or.inl ⟨k4A, k3A⟩))
  have F : ∀ x k, C.term x k = C.term i k3 → C.highF x k =
      highVec (C.term i k3) aa * (C.P1.coef x aa)⁻¹ * (C.P2.coef k aa)⁻¹ +
        (highVec (C.term i k3) ad * (C.P1.coef x ad)⁻¹ * (C.P2.coef k ad)⁻¹ +
          highVec (C.term i k3) da * (C.P1.coef x da)⁻¹ * (C.P2.coef k da)⁻¹) := by
    intro x k ht
    rw [s5c2_highF_sub C (S := {aa, ad, da}) (by rw [ht]; exact hS), ht,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
  have ca' : C.P1.coef i' aa = -1 * C.P1.coef i aa := by
    unfold PetPar.coef; exact s5c2_coef_E _ (Or.inl ⟨hiA, hi'A, aA1⟩) hσ
  have cb' : C.P1.coef i' ad = -1 * C.P1.coef i ad := by
    unfold PetPar.coef; exact s5c2_coef_E _ (Or.inl ⟨hiA, hi'A, bA1⟩) hσ
  have cd' : C.P2.coef k4 da = -1 * C.P2.coef k3 da := by
    unfold PetPar.coef; exact s5c2_coef_E _ (Or.inl ⟨k3A, k4A, cA2⟩) hσk
  have cN : (C.P1.coef i da)⁻¹ + (C.P1.coef i' da)⁻¹ = -1 := by
    unfold PetPar.coef; exact (s5c2_coef_N C.P1.ρ_cube (Or.inl ⟨hiA, hi'A, cD1⟩) hσ).2
  have hsum : C.highF i k3 + C.highF i k4 + C.highF i' k3 + C.highF i' k4 = 0 := by
    rw [F i k3 rfl, F i k4 t1, F i' k3 t2, F i' k4 t3, ca', cb', cd']
    simp only [mul_inv, inv_neg, inv_one]
    ring
  have hcol : C.highF i k3 + C.highF i' k3 =
      -(highVec (C.term i k3) da * (C.P2.coef k3 da)⁻¹) := by
    rw [F i k3 rfl, F i' k3 t2, ca', cb']
    simp only [mul_inv, inv_neg, inv_one]
    linear_combination (highVec (C.term i k3) da * (C.P2.coef k3 da)⁻¹) * cN
  have hdH : da ∈ highSet (C.term i k3) := by
    refine s5c2_mem_highSet_of fun j => ?_
    rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pAA k3A cA2)]
    rcases hpts j with hjG | hj' | hj' | hj' | hj'
    · rw [s5c2_vt' C (s5c2_p0G (hGj j hjG).1) (s5c2_p0G (hGj j hjG).2)]
      linarith [hb j]
    · rw [hj', s5c2_vt' C (s5c2_pAA hiA aA1) (s5c2_pAA k3A aA2)]
      linarith
    · rw [hj', s5c2_vt' C (s5c2_pAA hiA bA1) (s5c2_pA0 k3A (s5c2_D_notA bD2))]
      linarith
    · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA cD1)) (s5c2_pAA k3A cA2)]
    · rw [hj', s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA dD1)) (s5c2_pA0 k3A (s5c2_D_notA dD2))]
      linarith [hb dd]
  have hne : C.highF i k3 ≠ 0 ∨ C.highF i k4 ≠ 0 ∨ C.highF i' k3 ≠ 0 ∨ C.highF i' k4 ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨z1, -, z3, -⟩ := hno
    rw [z1, z3, zero_add] at hcol
    have := neg_eq_zero.1 hcol.symm
    rcases mul_eq_zero.1 this with h | h
    · exact s5c2_highVec_ne (C.term_ne i k3) hdH h
    · exact inv_ne_zero (s5c_coef2_ne C k3 da) h
  exact C.four_cell_high hii' hk34 (Or.inr (Or.inl ⟨hiA, hi'A⟩)) (Or.inr (Or.inl ⟨k3A, k4A⟩))
    (s5c_card_rows_G C.P2) (s5c_card_rows_G C.P1) hAG hGA hne hsum

/-- §2 of part three: `β_ad ≠ max β` (from `inter_ad_top` and `inter_ad_false`). -/
theorem inter_ad_lt (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) : C.β ad < vmax C.zv := by
  have haa := C.inter_aa_lt hG hI
  refine lt_of_le_of_ne (C.β_le_vmax ad) fun had => ?_
  obtain ⟨h1, h2⟩ := C.inter_ad_top hG hI had haa
  exact C.inter_ad_false hG hI had haa h1 h2

/-- §2 of part three: swapping the two tables excludes `β_da = b`. -/
theorem inter_da_lt (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) : C.β da < vmax C.zv :=
  C.swap.inter_ad_lt hG.symm (C.swap_interleaved hI)

/-- `T = argmax β ⊆ G ∪ {dd}`. -/
theorem inter_high (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) : highSet C.zv ⊆ insert dd (C.P1.cols petG) := by
  intro j hj
  have hjmax : C.β j = vmax C.zv := (Finset.mem_filter.1 hj).2
  rcases C.inter_points hG hI j with h | rfl | rfl | rfl | rfl
  · exact Finset.mem_insert_of_mem h
  · exact absurd hjmax (C.inter_aa_lt hG hI).ne
  · exact absurd hjmax (C.inter_ad_lt hG hI).ne
  · exact absurd hjmax (C.inter_da_lt hG hI).ne
  · exact Finset.mem_insert_self _ _

/-- Inverting gives `L = argmin β ⊆ G ∪ {aa}`. -/
theorem inter_low (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) : lowSet C.zv ⊆ insert aa (C.P1.cols petG) := by
  have h := C.inv.inter_high (C.inv_hG hG) (C.inv_interleaved hI)
  rw [C.inv_highSet] at h
  simpa only [inv_P1, PetPar.inv_cols_G] using h

/-- End of §2 of part three: the two ends are disjoint, `L, T` have total size at most five, and
within each support the directions on the two sides are pairwise distinct; that is, the hypotheses
of §5 hold. -/
theorem inter_five (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) (hL : lowSet C.zv ⊆ insert aa (C.P1.cols petG))
    (hT : highSet C.zv ⊆ insert dd (C.P1.cols petG)) : C.FiveHyp := by
  have hpts := C.inter_points hG hI
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  have aA1 := s5c_mem_cols.1 h1
  have aA2 := s5c_mem_cols.1 h2
  have bA1 := s5c_mem_cols.1 h3
  have bD2 := s5c_mem_cols.1 h4
  have cD1 := s5c_mem_cols.1 h5
  have cA2 := s5c_mem_cols.1 h6
  have dD1 := s5c_mem_cols.1 h7
  have dD2 := s5c_mem_cols.1 h8
  have hGj : ∀ j ∈ C.P1.cols petG, C.P1.τ j ∈ petG ∧ C.P2.τ j ∈ petG := fun j hj =>
    ⟨s5c_mem_cols.1 hj, s5c_mem_cols.1 (hG ▸ hj)⟩
  have labG : ∀ j ∈ C.P1.cols petG, C.lab j = (C.P1.τ j, C.P2.τ j) := fun j hj => by
    simp only [lab, s5c2_canonG (hGj j hj).1, s5c2_canonG (hGj j hj).2]
  have laba : C.lab aa = (3, 3) := by simp only [lab, s5c2_canonA aA1, s5c2_canonA aA2]
  have labb : C.lab ad = (3, 5) := by simp only [lab, s5c2_canonA bA1, s5c2_canonD bD2]
  have labc : C.lab da = (5, 3) := by simp only [lab, s5c2_canonD cD1, s5c2_canonA cA2]
  have labd : C.lab dd = (5, 5) := by simp only [lab, s5c2_canonD dD1, s5c2_canonD dD2]
  have key : ∀ j, (j ∈ C.P1.cols petG ∧ C.lab j = (C.P1.τ j, C.P2.τ j)) ∨
      (j = aa ∧ C.lab j = (3, 3)) ∨ (j = ad ∧ C.lab j = (3, 5)) ∨ (j = da ∧ C.lab j = (5, 3)) ∨
      (j = dd ∧ C.lab j = (5, 5)) := by
    intro j
    rcases hpts j with hj | hj | hj | hj | hj
    · exact Or.inl ⟨hj, labG j hj⟩
    · exact Or.inr (Or.inl ⟨hj, hj ▸ laba⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hj, hj ▸ labb⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, hj ▸ labc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hj, hj ▸ labd⟩)))
  have hinj : Function.Injective C.lab := by
    let dec : ZMod 7 × ZMod 7 → ZMod 7 := fun ab =>
      if ab.1 ∈ petG then C.P1.τ.symm ab.1 else if ab = (3, 3) then aa else if ab = (3, 5) then ad
        else if ab = (5, 3) then da else dd
    refine Function.LeftInverse.injective (g := dec) fun j => ?_
    rcases key j with ⟨hj, e⟩ | ⟨hj, e⟩ | ⟨hj, e⟩ | ⟨hj, e⟩ | ⟨hj, e⟩
    · show dec (C.lab j) = j
      rw [e]
      show (if C.P1.τ j ∈ petG then C.P1.τ.symm (C.P1.τ j) else _) = j
      rw [if_pos (hGj j hj).1, Equiv.symm_apply_apply]
    · show dec (C.lab j) = j
      rw [e, hj]
      show (if (3 : ZMod 7) ∈ petG then _ else if ((3, 3) : ZMod 7 × ZMod 7) = (3, 3) then aa
        else _) = aa
      rw [if_neg (show (3 : ZMod 7) ∉ petG by decide), if_pos rfl]
    · show dec (C.lab j) = j
      rw [e, hj]
      show (if (3 : ZMod 7) ∈ petG then _ else if ((3, 5) : ZMod 7 × ZMod 7) = (3, 3) then aa
        else if ((3, 5) : ZMod 7 × ZMod 7) = (3, 5) then ad else _) = ad
      rw [if_neg (show (3 : ZMod 7) ∉ petG by decide),
        if_neg (show ((3, 5) : ZMod 7 × ZMod 7) ≠ (3, 3) by decide), if_pos rfl]
    · show dec (C.lab j) = j
      rw [e, hj]
      show (if (5 : ZMod 7) ∈ petG then _ else if ((5, 3) : ZMod 7 × ZMod 7) = (3, 3) then aa
        else if ((5, 3) : ZMod 7 × ZMod 7) = (3, 5) then ad
        else if ((5, 3) : ZMod 7 × ZMod 7) = (5, 3) then da else dd) = da
      rw [if_neg (show (5 : ZMod 7) ∉ petG by decide),
        if_neg (show ((5, 3) : ZMod 7 × ZMod 7) ≠ (3, 3) by decide),
        if_neg (show ((5, 3) : ZMod 7 × ZMod 7) ≠ (3, 5) by decide), if_pos rfl]
    · show dec (C.lab j) = j
      rw [e, hj]
      show (if (5 : ZMod 7) ∈ petG then _ else if ((5, 5) : ZMod 7 × ZMod 7) = (3, 3) then aa
        else if ((5, 5) : ZMod 7 × ZMod 7) = (3, 5) then ad
        else if ((5, 5) : ZMod 7 × ZMod 7) = (5, 3) then da else dd) = dd
      rw [if_neg (show (5 : ZMod 7) ∉ petG by decide),
        if_neg (show ((5, 5) : ZMod 7 × ZMod 7) ≠ (3, 3) by decide),
        if_neg (show ((5, 5) : ZMod 7 × ZMod 7) ≠ (3, 5) by decide),
        if_neg (show ((5, 5) : ZMod 7 × ZMod 7) ≠ (5, 3) by decide)]
  have hnc : vmin C.zv < vmax C.zv := by
    by_contra hle
    push Not at hle
    have hu := s5c2_lowSet_univ hle
    have hc := Finset.card_le_card hL
    rw [hu, Finset.card_univ, ZMod.card] at hc
    have := Finset.card_insert_le aa (C.P1.cols petG)
    rw [s5c_card_cols_G] at this
    omega
  have hdisj := s5c2_disj_LT hnc
  have hLne : (lowSet C.zv).Nonempty := by
    obtain ⟨j, hj⟩ := exists_val_eq_vmin C.zv
    exact ⟨j, s5c2_mem_lowSet.2 hj⟩
  have hHne : (highSet C.zv).Nonempty := by
    obtain ⟨j, hj⟩ := exists_val_eq_vmax C.zv
    exact ⟨j, s5c2_mem_highSet.2 hj⟩
  have f1G : ∀ j ∈ C.P1.cols petG, (C.lab j).1 = C.P1.τ j := fun j hj => by rw [labG j hj]
  have f2G : ∀ j ∈ C.P1.cols petG, (C.lab j).2 = C.P2.τ j := fun j hj => by rw [labG j hj]
  have i1 : ∀ j ∈ C.P1.cols petG, ∀ j' ∈ C.P1.cols petG, (C.lab j).1 = (C.lab j').1 → j = j' :=
    fun j hj j' hj' he => C.P1.τ.injective (by rw [← f1G j hj, ← f1G j' hj', he])
  have i2 : ∀ j ∈ C.P1.cols petG, ∀ j' ∈ C.P1.cols petG, (C.lab j).2 = (C.lab j').2 → j = j' :=
    fun j hj j' hj' he => C.P2.τ.injective (by rw [← f2G j hj, ← f2G j' hj', he])
  have g1 : ∀ j ∈ C.P1.cols petG, (C.lab j).1 ∈ petG := fun j hj => by
    rw [f1G j hj]; exact (hGj j hj).1
  have g2 : ∀ j ∈ C.P1.cols petG, (C.lab j).2 ∈ petG := fun j hj => by
    rw [f2G j hj]; exact (hGj j hj).2
  have n3 : (3 : ZMod 7) ∉ petG := by decide
  have n5 : (5 : ZMod 7) ∉ petG := by decide
  have La1 := s5c2_injOn_aux (f := fun j => (C.lab j).1) (a := aa) n3 (by simp only [laba]) g1 i1
  have La2 := s5c2_injOn_aux (f := fun j => (C.lab j).2) (a := aa) n3 (by simp only [laba]) g2 i2
  have Ld1 := s5c2_injOn_aux (f := fun j => (C.lab j).1) (a := dd) n5 (by simp only [labd]) g1 i1
  have Ld2 := s5c2_injOn_aux (f := fun j => (C.lab j).2) (a := dd) n5 (by simp only [labd]) g2 i2
  rw [FiveHyp, s5c2_supL_eq C hinj, s5c2_supH_eq C hinj,
    Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
  refine ⟨hnc, hLne.image _, hHne.image _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : lowSet C.zv ∪ highSet C.zv ⊆ insert aa (insert dd (C.P1.cols petG)) := by
      intro j hj
      rcases Finset.mem_union.1 hj with hj | hj
      · rcases Finset.mem_insert.1 (hL hj) with e | e
        · exact Finset.mem_insert.2 (Or.inl e)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem e)
      · exact Finset.mem_insert_of_mem (hT hj)
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_insert_le aa (insert dd (C.P1.cols petG))
    have c3 := Finset.card_insert_le dd (C.P1.cols petG)
    rw [s5c_card_cols_G] at c3
    omega
  · intro ab hab ab' hab' he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hab)
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hab')
    rw [La1 j (hL hj) j' (hL hj') he]
  · intro ab hab ab' hab' he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hab)
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hab')
    rw [La2 j (hL hj) j' (hL hj') he]
  · intro ab hab ab' hab' he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hab)
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hab')
    rw [Ld1 j (hT hj) j' (hT hj') he]
  · intro ab hab ab' hab' he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hab)
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hab')
    rw [Ld2 j (hT hj) j' (hT hj') he]

/-- **Two interleaved pairs are impossible** (§2 of part three, together with §5). -/
theorem interleaved_false (hG : C.P1.cols petG = C.P2.cols petG) {aa ad da dd : ZMod 7}
    (hI : C.Interleaved aa ad da dd) : False :=
  C.five_false (C.inter_five hG hI (C.inter_low hG hI) (C.inter_high hG hI))

/-! ### 5.2 Two pairs coinciding in the same order (§3 of part three) -/

/-- First half of equation (1) of §3 of part three (the part involving `c`): if
`max_A β + c > max β`, then the highest supports of `(A,G)`, `(A,D)`, `(A,A)` are all the same
highest layer inside `A`, which in total gives four columns with opposite signs. -/
theorem same_maxA (hG : C.P1.cols petG = C.P2.cols petG)
    (hA : C.P1.cols petA = C.P2.cols petA) (hD : C.P1.cols petD = C.P2.cols petD) :
    ∀ j ∈ C.P1.cols petA, C.β j + C.P1.par ≤ vmax C.zv := by
  by_contra hno
  push Not at hno
  obtain ⟨j0, hj0A, hj0⟩ := hno
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have hb : ∀ j, C.β j ≤ vmax C.zv := C.β_le_vmax
  have tA : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hA j
    simpa only [s5c_mem_cols] using this
  obtain ⟨a1, ha1⟩ : ∃ a, C.P1.τ a = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨a2, ha2⟩ : ∃ a, C.P1.τ a = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have a1A : C.P1.τ a1 ∈ petA := by rw [ha1]; decide
  have a2A : C.P1.τ a2 ∈ petA := by rw [ha2]; decide
  have a1A' := (tA a1).1 a1A
  have a2A' := (tA a2).1 a2A
  have h12 : a1 ≠ a2 := fun e => by rw [e, ha2] at ha1; exact absurd ha1 (by decide)
  have hA1 : ∀ j, C.P1.τ j ∈ petA → j = a1 ∨ j = a2 := fun j hj => by
    rcases s5c2_A_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans ha1.symm)
    · right; exact C.P1.τ.injective (e.trans ha2.symm)
  have j0A := s5c_mem_cols.1 hj0A
  obtain ⟨i, hi⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i', hi'⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k0, hk0⟩ : ∃ k, C.P2.σ k = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k1, hk1⟩ : ∃ k, C.P2.σ k = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k2, hk2⟩ : ∃ k, C.P2.σ k = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hiA : C.P1.σ i ∈ petA := by rw [hi]; decide
  have hii' : i ≠ i' := s5c2_ne_of hi hi' (by decide)
  have hp : (C.P1.σ i ∈ petA ∧ C.P1.σ i' ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.σ i' ∈ petD) :=
    Or.inl ⟨hiA, by rw [hi']; decide⟩
  have hσ : C.P1.σ i ≠ C.P1.σ i' := by rw [hi, hi']; decide
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  -- the highest layer of each block is contained in `A₁ = {a1, a2}`
  have hH : ∀ k, highSet (C.term i k) ⊆ {a1, a2} := fun k => s5c2_highSet_sub fun j hj => ⟨j0, by
    have hjA : C.P1.τ j ∉ petA := fun h => by
      rcases hA1 j h with e | e <;> simp [e] at hj
    have e1 : val (C.term i k j) ≤ C.β j := by
      rw [C.val_term, s5c2_pA0 hiA hjA]
      have := mul_nonpos_of_nonneg_of_nonpos hc2.le
        (s5c2_pz_le (g := C.P2.σ k) (fun h => hjA ((tA j).2 h)))
      linarith
    have e2 : C.β j0 + C.P1.par ≤ val (C.term i k j0) := by
      rw [C.val_term, s5c2_pAA hiA j0A]
      have := mul_nonneg hc2.le (s5c2_pz_ge (g := C.P2.σ k) ((tA j0).1 j0A))
      linarith
    linarith [hb j]⟩
  have hHA : ∀ k, ∀ j ∈ highSet (C.term i k),
      (C.P1.σ i ∈ petA ∧ C.P1.τ j ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.τ j ∈ petD) := by
    intro k j hj
    have := hH k hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e <;> rw [e]
    · exact Or.inl ⟨hiA, a1A⟩
    · exact Or.inl ⟨hiA, a2A⟩
  have R : ∀ k, C.highF i k ≠ 0 → C.RowEq i i' k (-1) := fun k hne =>
    s5c2_row_neg_high C hp hσ (hHA k) hne
  have e1 : C.P1.coef i a2 = -1 * C.P1.coef i a1 := by
    unfold PetPar.coef
    exact s5c2_coef_Ec _ (Or.inl ⟨hiA, a1A, a2A⟩) (C.P1.τ.injective.ne h12)
  have F : ∀ k, C.highF i k = (C.P1.coef i a1)⁻¹ * (highVec (C.term i k) a1 *
      (C.P2.coef k a1)⁻¹ - highVec (C.term i k) a2 * (C.P2.coef k a2)⁻¹) := by
    intro k
    rw [s5c2_highF_sub C (hH k), Finset.sum_pair h12, e1]
    simp only [mul_inv, inv_neg, inv_one]
    ring
  have hc0 := inv_ne_zero (s5c_coef1_ne C i a1)
  have pz1 : ∀ k, patZ (C.P2.σ k) (C.P2.τ a1) = patZ (C.P2.σ k) (C.P2.τ a2) := fun k =>
    s5c2_patZ_col (Or.inl ⟨a1A', a2A'⟩)
  have pz0 : patZ (C.P1.σ i) (C.P1.τ a1) = patZ (C.P1.σ i) (C.P1.τ a2) :=
    s5c2_patZ_col (Or.inl ⟨a1A, a2A⟩)
  have g0 : C.P2.σ k0 ∈ petG := by rw [hk0]; decide
  by_cases hxy : highVec (C.term i k0) a1 = highVec (C.term i k0) a2
  · -- equal coordinates: `(A, A)` and `(A, D)` each give two columns with opposite signs
    have hx0 : highVec (C.term i k0) a1 ≠ 0 := by
      rcases s5c2_pair_high_ne (C.term_ne i k0) (hH k0) with h | h
      · exact h
      · rw [hxy]; exact h
    have m1 := s5c2_mem_highSet_of_ne (C.term_ne i k0) hx0
    have m2 := s5c2_mem_highSet_of_ne (C.term_ne i k0) (hxy ▸ hx0)
    have hr : red (C.zv a1 / C.zv a2) = 1 := by
      have := s5c2_highVec_ratio (C.term_ne i k0) m1 m2
      rw [← hxy, s5c2_term_div C pz0 (pz1 k0)] at this
      have h' : highVec (C.term i k0) a1 * (red (C.zv a1 / C.zv a2) - 1) = 0 := by
        linear_combination -this
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hx0)
    have hβ : C.β a1 = C.β a2 := by
      have v1 := s5c2_mem_highSet.1 m1
      have v2 := s5c2_mem_highSet.1 m2
      rw [C.val_term] at v1 v2
      rw [pz0, pz1 k0] at v1
      linarith
    have both : ∀ k, highVec (C.term i k) a2 = highVec (C.term i k) a1 ∧
        highVec (C.term i k) a1 ≠ 0 := by
      intro k
      have hv : val (C.term i k a1) = val (C.term i k a2) := by
        rw [C.val_term, C.val_term, pz0, pz1 k, hβ]
      have mm : a1 ∈ highSet (C.term i k) ∧ a2 ∈ highSet (C.term i k) := by
        rcases s5c2_pair_high_ne (C.term_ne i k) (hH k) with h | h
        · have m := s5c2_mem_highSet_of_ne (C.term_ne i k) h
          exact ⟨m, s5c2_mem_highSet.2 (hv ▸ s5c2_mem_highSet.1 m)⟩
        · have m := s5c2_mem_highSet_of_ne (C.term_ne i k) h
          exact ⟨s5c2_mem_highSet.2 (hv.symm ▸ s5c2_mem_highSet.1 m), m⟩
      refine ⟨?_, s5c2_highVec_ne (C.term_ne i k) mm.1⟩
      rw [s5c2_highVec_ratio (C.term_ne i k) mm.1 mm.2, s5c2_term_div C pz0 (pz1 k), hr, mul_one]
    have F2 : ∀ k, C.highF i k = (C.P1.coef i a1)⁻¹ * highVec (C.term i k) a1 *
        ((C.P2.coef k a1)⁻¹ - (C.P2.coef k a2)⁻¹) := fun k => by
      rw [F k, (both k).1]; ring
    have nz : ∀ k, C.P2.coef k a1 ≠ C.P2.coef k a2 → C.highF i k ≠ 0 := fun k hk => by
      rw [F2 k]
      refine mul_ne_zero (mul_ne_zero hc0 (both k).2) fun h => hk ?_
      exact inv_inj.1 (sub_eq_zero.1 h)
    have t12 : C.P2.τ a1 ≠ C.P2.τ a2 := C.P2.τ.injective.ne h12
    have nA : ∀ k, C.P2.σ k ∈ petA → C.P2.coef k a1 ≠ C.P2.coef k a2 := fun k hk h => by
      have e : C.P2.coef k a2 = -1 * C.P2.coef k a1 := by
        unfold PetPar.coef
        exact s5c2_coef_Ec _ (Or.inl ⟨hk, a1A', a2A'⟩) t12
      rw [e] at h
      have h2 : (2 : k7) * C.P2.coef k a1 = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h' | h'
      · exact s5c_k7_two_ne' h'
      · exact s5c_coef2_ne C k a1 h'
    have nD : ∀ k, C.P2.σ k ∈ petD → C.P2.coef k a1 ≠ C.P2.coef k a2 := fun k hk =>
      s5c2_coef_DA_ne C.P2.ρ_cube hk a1A' a2A' t12
    exact C.s5c2_four_σ hii' hm1 hk3 hk4 hk5 hk6 (by decide)
      (R k3 (nz k3 (nA k3 (by rw [hk3]; decide))))
      (R k4 (nz k4 (nA k4 (by rw [hk4]; decide))))
      (R k5 (nz k5 (nD k5 (by rw [hk5]; decide))))
      (R k6 (nz k6 (nD k6 (by rw [hk6]; decide))))
  · -- distinct coordinates: `(A, G)` gives three columns with opposite signs, and `(A, D)` one
    -- more
    have hGc : ∀ k, C.P2.σ k ∈ petG → C.highF i k ≠ 0 := fun k hk => by
      have ht : C.term i k = C.term i k0 := C.term_congr (s5c_sameGrp_refl _) (Or.inl ⟨hk, g0⟩)
      have hc : C.P2.coef k a2 = C.P2.coef k a1 := by
        unfold PetPar.coef
        rw [s5c2_coef_symm _ _ (C.P2.τ a2), s5c2_coef_symm _ _ (C.P2.τ a1)]
        exact (s5c2_coef_pairG _ (Or.inl ⟨a1A', a2A'⟩) hk).trans (one_mul _)
      rw [F k, ht, hc]
      refine mul_ne_zero hc0 fun h => hxy ?_
      have h' : (highVec (C.term i k0) a1 - highVec (C.term i k0) a2) *
          (C.P2.coef k a1)⁻¹ = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (inv_ne_zero (s5c_coef2_ne C k a1)))
    have hD56 : C.highF i k5 ≠ 0 ∨ C.highF i k6 ≠ 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨z5, z6⟩ := hno
      have ht : C.term i k6 = C.term i k5 :=
        C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inr ⟨by rw [hk6]; decide, by rw [hk5]; decide⟩))
      rw [F k5] at z5
      rw [F k6, ht] at z6
      have z5' := (mul_eq_zero.1 z5).resolve_left hc0
      have z6' := (mul_eq_zero.1 z6).resolve_left hc0
      have hdet := s5c2_coef_det C.P2.ρ_cube (g := C.P2.σ k5) (g' := C.P2.σ k6)
        (by rw [hk5]; decide) (by rw [hk6]; decide) a1A' a2A' (by rw [hk5, hk6]; decide)
        (C.P2.τ.injective.ne h12)
      have hne := s5c2_pair_high_ne (C.term_ne i k5) (hH k5)
      generalize highVec (C.term i k5) a1 = x at z5' z6' hne
      generalize highVec (C.term i k5) a2 = y at z5' z6' hne
      change x * (petCoef C.P2.ρ (C.P2.σ k5) (C.P2.τ a1))⁻¹ -
        y * (petCoef C.P2.ρ (C.P2.σ k5) (C.P2.τ a2))⁻¹ = 0 at z5'
      change x * (petCoef C.P2.ρ (C.P2.σ k6) (C.P2.τ a1))⁻¹ -
        y * (petCoef C.P2.ρ (C.P2.σ k6) (C.P2.τ a2))⁻¹ = 0 at z6'
      have hx : x = 0 := by
        have : x * ((petCoef C.P2.ρ (C.P2.σ k5) (C.P2.τ a1))⁻¹ *
            (petCoef C.P2.ρ (C.P2.σ k6) (C.P2.τ a2))⁻¹ -
            (petCoef C.P2.ρ (C.P2.σ k5) (C.P2.τ a2))⁻¹ *
            (petCoef C.P2.ρ (C.P2.σ k6) (C.P2.τ a1))⁻¹) = 0 := by
          linear_combination (petCoef C.P2.ρ (C.P2.σ k6) (C.P2.τ a2))⁻¹ * z5' -
            (petCoef C.P2.ρ (C.P2.σ k5) (C.P2.τ a2))⁻¹ * z6'
        exact (mul_eq_zero.1 this).resolve_right hdet
      rw [hx, zero_mul, zero_sub, neg_eq_zero] at z5'
      have hy : y = 0 := (mul_eq_zero.1 z5').resolve_right
        (inv_ne_zero (s5c_petCoef_ne C.P2.ρ_cube _ _))
      rw [hx, hy] at hne
      exact hne.elim (fun h => h rfl) (fun h => h rfl)
    have g1 : C.P2.σ k1 ∈ petG := by rw [hk1]; decide
    have g2 : C.P2.σ k2 ∈ petG := by rw [hk2]; decide
    rcases hD56 with n5 | n6
    · exact C.s5c2_four_σ hii' hm1 hk0 hk1 hk2 hk5 (by decide) (R k0 (hGc k0 g0))
        (R k1 (hGc k1 g1)) (R k2 (hGc k2 g2)) (R k5 n5)
    · exact C.s5c2_four_σ hii' hm1 hk0 hk1 hk2 hk6 (by decide) (R k0 (hGc k0 g0))
        (R k1 (hGc k1 g1)) (R k2 (hGc k2 g2)) (R k6 n6)

/-- The second half of equation (1) (obtained from the first by transposition and inversion):
`min_D β - max(c, d) ≥ min β`. -/
theorem same_minD (hG : C.P1.cols petG = C.P2.cols petG)
    (hA : C.P1.cols petA = C.P2.cols petA) (hD : C.P1.cols petD = C.P2.cols petD) :
    ∀ j ∈ C.P1.cols petD, vmin C.zv + C.P1.par ≤ C.β j ∧ vmin C.zv + C.P2.par ≤ C.β j := by
  intro j hj
  have hA' : C.inv.P1.cols petA = C.inv.P2.cols petA := by
    simp only [inv_P1, inv_P2, PetPar.inv_cols_A]; exact hD
  have hD' : C.inv.P1.cols petD = C.inv.P2.cols petD := by
    simp only [inv_P1, inv_P2, PetPar.inv_cols_D]; exact hA
  have hj1 : j ∈ C.inv.P1.cols petA := by simpa only [inv_P1, PetPar.inv_cols_A] using hj
  have hj2 : j ∈ C.inv.swap.P1.cols petA := by
    simp only [swap_P1, inv_P2, PetPar.inv_cols_A]; rw [← hD]; exact hj
  have h1 := C.inv.same_maxA (C.inv_hG hG) hA' hD' j hj1
  have h2 := C.inv.swap.same_maxA (C.inv_hG hG).symm hA'.symm hD'.symm j hj2
  simp only [swap_β, swap_zv, swap_P1] at h2
  rw [C.inv_β, C.inv_vmax] at h1 h2
  have e1 : C.inv.P1.par = C.P1.par := rfl
  have e2 : C.inv.P2.par = C.P2.par := rfl
  constructor <;> linarith

/-- The case where all merged low-end weights vanish: `L = A` with the two leading coefficients of
opposite signs. -/
def LowZeroA : Prop :=
  lowSet C.zv = C.P1.cols petA ∧ ∀ j ∈ C.P1.cols petA, ∀ j' ∈ C.P1.cols petA, j ≠ j' →
    ‖ι (C.z j') / ι (C.z j) + 1‖ < 1

/-- The case where all merged high-end weights vanish: `T = D` with the two leading coefficients of
opposite signs. -/
def HighZeroD : Prop :=
  highSet C.zv = C.P1.cols petD ∧ ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, j ≠ j' →
    ‖ι (C.z j') / ι (C.z j) + 1‖ < 1

/-- §3 of part three: in the cell `(G, G)`, the two positions in `A` (or in `D`) give the same
direction. After merging by direction, if both ends have nonzero contributions, at most five
directions are used in total, which is excluded by §5. If all merged weights at one end vanish, then
either `L = A` with opposite leading coefficients, or `T = D` with opposite leading
coefficients. -/
theorem same_five_or_zero (hG : C.P1.cols petG = C.P2.cols petG)
    (hA : C.P1.cols petA = C.P2.cols petA) (hD : C.P1.cols petD = C.P2.cols petD)
    (hnc : vmin C.zv < vmax C.zv) (hLD : Disjoint (lowSet C.zv) (C.P1.cols petD))
    (hTA : Disjoint (highSet C.zv) (C.P1.cols petA)) :
    C.FiveHyp ∨ C.LowZeroA ∨ C.HighZeroD := by
  obtain ⟨hcls, hsame, hf, hs, hcard⟩ := s5c2_lab_struct C hG (Or.inl ⟨hA, hD⟩)
  have hdisj := s5c2_disj_LT hnc
  have mA : ∀ {j}, C.P1.τ j ∈ petA → j ∈ C.P1.cols petA := fun h => s5c_mem_cols.2 h
  have mD : ∀ {j}, C.P1.τ j ∈ petD → j ∈ C.P1.cols petD := fun h => s5c_mem_cols.2 h
  have hsep : ∀ j ∈ lowSet C.zv, ∀ j' ∈ highSet C.zv, C.lab j ≠ C.lab j' := by
    intro j hj j' hj' e
    rcases hcls j j' e with e' | e' | e'
    · rw [e'] at hj; exact Finset.disjoint_left.1 hdisj hj hj'
    · exact Finset.disjoint_left.1 hTA hj' (mA e'.2)
    · exact Finset.disjoint_left.1 hLD hj (mD e'.1)
  by_cases hL : C.supL.Nonempty
  · by_cases hH : C.supH.Nonempty
    · exact Or.inl (s5c2_five_of C hf hs hcard hnc hL hH hsep)
    · right; right
      have hw : ∀ ab, C.wHigh ab = 0 := fun ab => by
        by_contra h
        exact hH ⟨ab, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
      have hTD : highSet C.zv ⊆ C.P1.cols petD := by
        intro j hj
        rcases s5c2_fib C hcls hsame j with ⟨-, e⟩ | ⟨ha, -⟩ | ⟨hd, -⟩
        · exfalso
          have := hw (C.lab j)
          rw [s5c2_wHigh_single C e] at this
          exact s5c2_highVec_ne C.zv_ne hj this
        · exact absurd (mA ha) (Finset.disjoint_left.1 hTA hj)
        · exact mD hd
      refine s5c2_high_zero C (s5c_card_cols_D C.P1) (fun j hj => ?_) hTD (fun j _ => hw _)
      rcases s5c2_fib C hcls hsame j with ⟨hg, -⟩ | ⟨ha, -⟩ | ⟨-, e⟩
      · exact absurd (s5c_mem_cols.1 hj) (s5c2_G_notD hg)
      · exact absurd (s5c_mem_cols.1 hj) (s5c2_A_notD ha)
      · exact e
  · right; left
    have hw : ∀ ab, C.wLow ab = 0 := fun ab => by
      by_contra h
      exact hL ⟨ab, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    have hLA : lowSet C.zv ⊆ C.P1.cols petA := by
      intro j hj
      rcases s5c2_fib C hcls hsame j with ⟨-, e⟩ | ⟨ha, -⟩ | ⟨hd, -⟩
      · exfalso
        have := hw (C.lab j)
        rw [s5c2_wLow_single C e] at this
        exact s5c2_lowVec_ne C.zv_ne hj this
      · exact mA ha
      · exact absurd (mD hd) (Finset.disjoint_left.1 hLD hj)
    refine s5c2_low_zero C (s5c_card_cols_A C.P1) (fun j hj => ?_) hLA (fun j _ => hw _)
    rcases s5c2_fib C hcls hsame j with ⟨hg, -⟩ | ⟨-, e⟩ | ⟨hd, -⟩
    · exact absurd (s5c_mem_cols.1 hj) (s5c2_G_notA hg)
    · exact e
    · exact absurd (s5c_mem_cols.1 hj) (s5c2_D_notA hd)

/-- §3 of part three: if `w₀ > max(c, d)`, the lowest supports of `(D, G)` and `(G, D)` are both
`A`, giving three opposite signs in rows and in columns respectively. Considering the actual sum of
`(D, D)`, the four cells of the actual lowest layer sum to zero, contradicting §1 (`four_cell`).
Here `w₀ = min_D β`, relative to `min β`. -/
theorem same_lowZero_gt (hG : C.P1.cols petG = C.P2.cols petG)
    (hA : C.P1.cols petA = C.P2.cols petA) (hD : C.P1.cols petD = C.P2.cols petD)
    (hZ : C.LowZeroA)
    (hw : ∀ j ∈ C.P1.cols petD, vmin C.zv + max C.P1.par C.P2.par < C.β j) : False := by
  obtain ⟨hL, hopp⟩ := hZ
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have hmx1 : C.P1.par ≤ max C.P1.par C.P2.par := le_max_left _ _
  have hmx2 : C.P2.par ≤ max C.P1.par C.P2.par := le_max_right _ _
  have tA : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hA j
    simpa only [s5c_mem_cols] using this
  have tD : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hD j
    simpa only [s5c_mem_cols] using this
  have tG : ∀ j, C.P1.τ j ∈ petG ↔ C.P2.τ j ∈ petG := fun j => by
    have := Finset.ext_iff.1 hG j
    simpa only [s5c_mem_cols] using this
  have wτ : ∀ t, C.P1.τ (C.P1.τ.symm t) = t := fun t => Equiv.apply_symm_apply _ _
  set a1 := C.P1.τ.symm 3 with ha1'
  set a2 := C.P1.τ.symm 4 with ha2'
  have a1A : C.P1.τ a1 ∈ petA := by rw [ha1', wτ]; decide
  have a2A : C.P1.τ a2 ∈ petA := by rw [ha2', wτ]; decide
  have a1A' := (tA a1).1 a1A
  have a2A' := (tA a2).1 a2A
  have a12 : a1 ≠ a2 := fun e => by
    have := congrArg C.P1.τ e
    rw [ha1', ha2', wτ, wτ] at this
    exact absurd this (by decide)
  have hβA : ∀ j, C.P1.τ j ∈ petA → C.β j = vmin C.zv := fun j hj => by
    have : j ∈ lowSet C.zv := by rw [hL]; exact s5c_mem_cols.2 hj
    exact (C.β_eq j).trans (s5c2_mem_lowSet.1 this)
  have hβG : ∀ j, C.P1.τ j ∈ petG → vmin C.zv < C.β j := fun j hj => by
    refine lt_of_le_of_ne (C.vmin_le_β j) fun e => ?_
    have : j ∈ lowSet C.zv := s5c2_mem_lowSet.2 e.symm
    rw [hL] at this
    exact s5c2_G_notA hj (s5c_mem_cols.1 this)
  have hβD : ∀ j, C.P1.τ j ∈ petD → vmin C.zv + max C.P1.par C.P2.par < C.β j := fun j hj =>
    hw j (s5c_mem_cols.2 hj)
  have hr : red (C.zv a2 / C.zv a1) = -1 :=
    (s5c2_red_of_opp (hopp a1 (s5c_mem_cols.2 a1A) a2 (s5c_mem_cols.2 a2A) a12)).2
  have pa1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ a2) = patZ (C.P1.σ x) (C.P1.τ a1) := fun x =>
    s5c2_patZ_col (Or.inl ⟨a2A, a1A⟩)
  have pa2 : ∀ k, patZ (C.P2.σ k) (C.P2.τ a2) = patZ (C.P2.σ k) (C.P2.τ a1) := fun k =>
    s5c2_patZ_col (Or.inl ⟨a2A', a1A'⟩)
  have hA1 : ∀ j, C.P1.τ j ∈ petA → j = a1 ∨ j = a2 := fun j hj => by
    rcases s5c2_A_cases _ hj with e | e
    · left; rw [ha1', ← e, Equiv.symm_apply_apply]
    · right; rw [ha2', ← e, Equiv.symm_apply_apply]
  obtain ⟨i5, hi5⟩ : ∃ i, C.P1.σ i = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i6, hi6⟩ : ∃ i, C.P1.σ i = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have i5D : C.P1.σ i5 ∈ petD := by rw [hi5]; decide
  have i6D : C.P1.σ i6 ∈ petD := by rw [hi6]; decide
  have k5D : C.P2.σ k5 ∈ petD := by rw [hk5]; decide
  have k6D : C.P2.σ k6 ∈ petD := by rw [hk6]; decide
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  -- the blocks whose lowest layer is exactly `A`: `(D, G)` and `(G, D)`
  have lowA : ∀ i k, (C.P1.σ i ∈ petD ∧ C.P2.σ k ∈ petG) ∨ (C.P1.σ i ∈ petG ∧ C.P2.σ k ∈ petD) →
      lowSet (C.term i k) ⊆ {a1, a2} ∧ a1 ∈ lowSet (C.term i k) ∧ a2 ∈ lowSet (C.term i k) := by
    intro i k hik
    have vA : ∀ j, C.P1.τ j ∈ petA → val (C.term i k j) = vmin C.zv := fun j hj => by
      rw [C.val_term, hβA j hj]
      rcases hik with ⟨hi, hk⟩ | ⟨hi, hk⟩
      · rw [s5c2_pD0 hi (s5c2_A_notD hj), s5c2_pG0 hk]; ring
      · rw [s5c2_pG0 hi, s5c2_pD0 hk (s5c2_A_notD ((tA j).1 hj))]; ring
    obtain ⟨h1, h2⟩ := s5c2_bot (x := C.term i k) (S := {a1, a2}) (a := a1)
      (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with e | e
        · rw [e]
        · rw [e, vA a2 a2A, vA a1 a1A])
      (fun j hj => by
        rw [vA a1 a1A, C.val_term]
        rcases pet_groups (C.P1.τ j) with g | g | g
        · rcases hik with ⟨hi, hk⟩ | ⟨hi, hk⟩
          · rw [s5c2_pD0 hi (s5c2_G_notD g), s5c2_pG0 hk]; linarith [hβG j g]
          · rw [s5c2_pG0 hi, s5c2_pD0 hk (s5c2_G_notD ((tG j).1 g))]; linarith [hβG j g]
        · rcases hA1 j g with e | e <;> simp [e] at hj
        · rcases hik with ⟨hi, hk⟩ | ⟨hi, hk⟩
          · rw [s5c2_pDD hi g, s5c2_pG0 hk]; linarith [hβD j g]
          · rw [s5c2_pG0 hi, s5c2_pDD hk ((tD j).1 g)]; linarith [hβD j g])
    exact ⟨h1, h2, s5c2_mem_lowSet.2 ((vA a2 a2A).trans ((vA a1 a1A).symm.trans
      (s5c2_mem_lowSet.1 h2)))⟩
  have lv2 : ∀ i k, (C.P1.σ i ∈ petD ∧ C.P2.σ k ∈ petG) ∨ (C.P1.σ i ∈ petG ∧ C.P2.σ k ∈ petD) →
      lowVec (C.term i k) a2 = -lowVec (C.term i k) a1 := by
    intro i k hik
    obtain ⟨-, m1, m2⟩ := lowA i k hik
    rw [s5c2_lowVec_ratio (C.term_ne i k) m1 m2, s5c2_term_div C (pa1 i) (pa2 k), hr]
    ring
  have q53 : C.P1.coef i5 a1 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi5, ha1', wτ]; rfl
  have q54 : C.P1.coef i5 a2 = C.P1.ρ := by unfold PetPar.coef; rw [hi5, ha2', wτ]; rfl
  have q63 : C.P1.coef i6 a1 = C.P1.ρ := by unfold PetPar.coef; rw [hi6, ha1', wτ]; rfl
  have q64 : C.P1.coef i6 a2 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi6, ha2', wτ]; rfl
  -- `(D, G)`: the two `D` rows have opposite signs on the three `G` columns
  have hrow : ∀ k ∈ C.P2.rows petG, C.RowEq i5 i6 k (-1) := by
    intro k hk
    have hkG := s5c_mem_rows.1 hk
    have hik : (C.P1.σ i5 ∈ petD ∧ C.P2.σ k ∈ petG) ∨ (C.P1.σ i5 ∈ petG ∧ C.P2.σ k ∈ petD) :=
      Or.inl ⟨i5D, hkG⟩
    have ht : C.term i5 k = C.term i6 k :=
      C.term_congr (Or.inr (Or.inr ⟨i5D, i6D⟩)) (s5c_sameGrp_refl _)
    have c2 : C.P2.coef k a2 = C.P2.coef k a1 := by
      unfold PetPar.coef
      rw [s5c2_coef_symm _ _ (C.P2.τ a2), s5c2_coef_symm _ _ (C.P2.τ a1)]
      exact (s5c2_coef_pairG _ (Or.inl ⟨a1A', a2A'⟩) hkG).trans (one_mul _)
    have e5 : C.lowF i5 k = lowVec (C.term i5 k) a1 * C.P2.coef k a1 *
        (C.P1.ρ ^ 2 - C.P1.ρ) := by
      rw [s5c2_lowF_sub C (lowA i5 k hik).1, Finset.sum_pair a12, lv2 i5 k hik, q53, q54, c2]
      ring
    have e6 : C.lowF i6 k = -1 * C.lowF i5 k := by
      rw [s5c2_lowF_sub C (S := {a1, a2}) (by rw [← ht]; exact (lowA i5 k hik).1), ← ht,
        Finset.sum_pair a12, lv2 i5 k hik, q63, q64, c2, e5]
      ring
    have hne : C.lowF i5 k ≠ 0 := by
      rw [e5]
      exact mul_ne_zero (mul_ne_zero (s5c2_lowVec_ne (C.term_ne i5 k) (lowA i5 k hik).2.1)
        (s5c_coef2_ne C k a1)) (s5c2_rho_sub_ne C.P1.ρ_cube)
    have := C.rowEq_of_low ht hne hm1 e6
    rwa [inv_neg, inv_one] at this
  -- `(G, D)`: the three `G` rows have opposite signs column by column on the two `D` columns
  have hcol : ∀ x ∈ C.P1.rows petG, C.ColEq x k5 k6 (-1) := by
    intro x hx
    have hxG := s5c_mem_rows.1 hx
    have hik : (C.P1.σ x ∈ petD ∧ C.P2.σ k5 ∈ petG) ∨ (C.P1.σ x ∈ petG ∧ C.P2.σ k5 ∈ petD) :=
      Or.inr ⟨hxG, k5D⟩
    have ht : C.term x k5 = C.term x k6 :=
      C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inr ⟨k5D, k6D⟩))
    have c1 : C.P1.coef x a2 = C.P1.coef x a1 := by
      unfold PetPar.coef
      rw [s5c2_coef_symm _ _ (C.P1.τ a2), s5c2_coef_symm _ _ (C.P1.τ a1)]
      exact (s5c2_coef_pairG _ (Or.inl ⟨a1A, a2A⟩) hxG).trans (one_mul _)
    have hN1 : C.P2.coef k5 a1 + C.P2.coef k6 a1 = -1 := by
      unfold PetPar.coef; rw [hk5, hk6]
      exact (s5c2_coef_N C.P2.ρ_cube (Or.inr ⟨by decide, by decide, a1A'⟩) (by decide)).1
    have hN2 : C.P2.coef k5 a2 + C.P2.coef k6 a2 = -1 := by
      unfold PetPar.coef; rw [hk5, hk6]
      exact (s5c2_coef_N C.P2.ρ_cube (Or.inr ⟨by decide, by decide, a2A'⟩) (by decide)).1
    have e5 : C.lowF x k5 = lowVec (C.term x k5) a1 * C.P1.coef x a1 *
        (C.P2.coef k5 a1 - C.P2.coef k5 a2) := by
      rw [s5c2_lowF_sub C (lowA x k5 hik).1, Finset.sum_pair a12, lv2 x k5 hik, c1]
      ring
    have e6 : C.lowF x k6 = -1 * C.lowF x k5 := by
      rw [s5c2_lowF_sub C (S := {a1, a2}) (by rw [← ht]; exact (lowA x k5 hik).1), ← ht,
        Finset.sum_pair a12, lv2 x k5 hik, c1, e5]
      linear_combination lowVec (C.term x k5) a1 * C.P1.coef x a1 * (hN1 - hN2)
    have hne : C.lowF x k5 ≠ 0 := by
      rw [e5]
      refine mul_ne_zero (mul_ne_zero (s5c2_lowVec_ne (C.term_ne x k5) (lowA x k5 hik).2.1)
        (s5c_coef1_ne C x a1)) fun h => ?_
      unfold PetPar.coef at h
      rw [hk5] at h
      exact s5c2_coef_DA_ne C.P2.ρ_cube (by decide) a1A' a2A' (C.P2.τ.injective.ne a12)
        (sub_eq_zero.1 h)
    have := C.colEq_of_low ht hne hm1 e6
    rwa [inv_neg, inv_one] at this
  obtain ⟨⟨v1, -, -⟩, hsum, -⟩ := C.four_cell (s5c2_ne_of hi5 hi6 (by decide))
    (s5c2_ne_of hk5 hk6 (by decide)) (s5c_card_rows_G C.P2) (s5c_card_rows_G C.P1) hrow hcol
  -- the exact complex identity
  have hsum7 : ∀ f : ZMod 7 → ℂ, ∑ j, f j = f (C.P1.τ.symm 0) + f (C.P1.τ.symm 1) +
      f (C.P1.τ.symm 2) + f (C.P1.τ.symm 3) + f (C.P1.τ.symm 4) + f (C.P1.τ.symm 5) +
      f (C.P1.τ.symm 6) := fun f => by
    rw [← Equiv.sum_comp C.P1.τ.symm f, s5c_sum7]
  have g2 : ∀ t ∈ petG, petrescuMat C.P2.r C.P2.u 5 (C.P2.τ (C.P1.τ.symm t)) +
      petrescuMat C.P2.r C.P2.u 6 (C.P2.τ (C.P1.τ.symm t)) = 2 := fun t ht =>
    (s5c2_pm56 C.P2.hr).1 ((tG _).1 (by rw [wτ]; exact ht))
  have a2s : ∀ t ∈ petA, petrescuMat C.P2.r C.P2.u 5 (C.P2.τ (C.P1.τ.symm t)) +
      petrescuMat C.P2.r C.P2.u 6 (C.P2.τ (C.P1.τ.symm t)) = -1 := fun t ht =>
    (s5c2_pm56 C.P2.hr).2.1 ((tA _).1 (by rw [wτ]; exact ht))
  have d2s : ∀ t ∈ petD, petrescuMat C.P2.r C.P2.u 5 (C.P2.τ (C.P1.τ.symm t)) +
      petrescuMat C.P2.r C.P2.u 6 (C.P2.τ (C.P1.τ.symm t)) = 0 := fun t ht =>
    (s5c2_pm56 C.P2.hr).2.2 ((tD _).1 (by rw [wτ]; exact ht))
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p10, p11, p12, p13, p14, p15, p16, p20, p21, p22, p23, p24, p25, p26, p30, p31, p32, p33, p34, p35, p36, p40, p41, p42, p43, p44, p45, p46, p50, p51, p52, p53, p54, p55, p56, p60, p61, p62, p63, p64, p65, p66⟩ := s5c_pm C.P1.r C.P1.u
  have hr1 := C.P1.hr
  set z0 := C.z (C.P1.τ.symm 0)
  set z1 := C.z (C.P1.τ.symm 1)
  set z2 := C.z (C.P1.τ.symm 2)
  set z3 := C.z (C.P1.τ.symm 3)
  set z4 := C.z (C.P1.τ.symm 4)
  have eRow : C.F i5 k5 + C.F i5 k6 = 2 * (z0 + z1 + z2) - (z3 * C.P1.r ^ 2 + z4 * C.P1.r) := by
    have e : C.F i5 k5 + C.F i5 k6 = ∑ j, C.z j * C.P1.Q i5 j * (C.P2.Q k5 j + C.P2.Q k6 j) := by
      simp only [F, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hsum7]
    simp only [PetPar.Q, hi5, hk5, hk6, wτ]
    rw [g2 0 (by decide), g2 1 (by decide), g2 2 (by decide), a2s 3 (by decide),
      a2s 4 (by decide), d2s 5 (by decide), d2s 6 (by decide), p50, p51, p52, p53, p54]
    ring
  have eAll : C.F i5 k5 + C.F i5 k6 + C.F i6 k5 + C.F i6 k6 = 4 * (z0 + z1 + z2) + (z3 + z4) := by
    have e : C.F i5 k5 + C.F i5 k6 + C.F i6 k5 + C.F i6 k6 = ∑ j, C.z j *
        (C.P1.Q i5 j + C.P1.Q i6 j) * (C.P2.Q k5 j + C.P2.Q k6 j) := by
      simp only [F, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hsum7]
    simp only [PetPar.Q, hi5, hi6, hk5, hk6, wτ]
    rw [g2 0 (by decide), g2 1 (by decide), g2 2 (by decide), a2s 3 (by decide),
      a2s 4 (by decide), d2s 5 (by decide), d2s 6 (by decide), p50, p51, p52, p53, p54, p60, p61,
      p62, p63, p64]
    linear_combination -(z3 + z4) * hr1
  -- valuation estimates
  have hz : ∀ t, ι (C.z (C.P1.τ.symm t)) ≠ 0 := fun t => C.zv_ne _
  set N0 := ‖ι z3‖ with hN0
  have hG' : ∀ t ∈ petG, ‖ι (C.z (C.P1.τ.symm t))‖ < N0 := fun t ht => by
    refine s5c2_norm_lt_of_val (hz 3) (hz t) ?_
    change C.β a1 < C.β (C.P1.τ.symm t)
    rw [hβA a1 a1A]
    exact hβG _ (by rw [wτ]; exact ht)
  have h34 : ‖ι z3 + ι z4‖ < N0 := by
    have h := hopp a1 (s5c_mem_cols.2 a1A) a2 (s5c_mem_cols.2 a2A) a12
    have e : ι z3 + ι z4 = ι z3 * (ι (C.z a2) / ι (C.z a1) + 1) := by
      rw [show ι z3 = ι (C.z a1) from rfl, show ι z4 = ι (C.z a2) from rfl]
      have h0 : ι (C.z a1) ≠ 0 := C.zv_ne a1
      field_simp
      ring
    rw [e, norm_mul]
    calc ‖ι z3‖ * ‖ι (C.z a2) / ι (C.z a1) + 1‖ < ‖ι z3‖ * 1 :=
          mul_lt_mul_of_pos_left h (norm_pos_iff.2 (hz 3))
      _ = N0 := mul_one _
  have h4 : ∀ x : ℂ_[7], ‖(4 : ℂ_[7]) * x‖ ≤ ‖x‖ := fun x => by
    rw [norm_mul]
    have : ‖(4 : ℂ_[7])‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one ℂ_[7] 4
      exact_mod_cast this
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have h2 : ∀ x : ℂ_[7], ‖(2 : ℂ_[7]) * x‖ ≤ ‖x‖ := fun x => by
    rw [norm_mul]
    have : ‖(2 : ℂ_[7])‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one ℂ_[7] 2
      exact_mod_cast this
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hGsum : ‖ι z0 + ι z1 + ι z2‖ < N0 := by
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ (hG' 2 (by decide)))
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hG' 0 (by decide)) (hG' 1 (by decide)))
  have hAll : ‖ι (C.F i5 k5 + C.F i5 k6 + C.F i6 k5 + C.F i6 k6)‖ < N0 := by
    rw [eAll, map_add, map_mul, map_ofNat, map_add, map_add, map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (lt_of_le_of_lt (h4 _) hGsum) h34)
  have hrn : ‖ι C.P1.r‖ = 1 := norm_ι_cube_root C.P1.hr
  have hdn : ‖ι (C.P1.r ^ 2) - ι C.P1.r‖ = 1 := by
    have hle : ‖ι (C.P1.r ^ 2) - ι C.P1.r‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [map_pow, norm_pow, hrn,
        one_pow]) (by rw [norm_neg, hrn]))
    refine (s5c_red_ne_iff hle).1 ?_
    rw [red_sub (by rw [map_pow, norm_pow, hrn, one_pow]) hrn.le, map_pow, red_pow hrn.le]
    exact s5c2_rho_sub_ne C.P1.ρ_cube
  have hRow : ‖ι (C.F i5 k5 + C.F i5 k6)‖ = N0 := by
    rw [eRow, map_sub, map_mul, map_ofNat, map_add, map_add, map_add, map_mul, map_mul]
    have eB : ι z3 * ι (C.P1.r ^ 2) + ι z4 * ι C.P1.r =
        ι z3 * (ι (C.P1.r ^ 2) - ι C.P1.r) + (ι z3 + ι z4) * ι C.P1.r := by ring
    have nB1 : ‖ι z3 * (ι (C.P1.r ^ 2) - ι C.P1.r)‖ = N0 := by rw [norm_mul, hdn, mul_one]
    have nB2 : ‖(ι z3 + ι z4) * ι C.P1.r‖ < N0 := by rw [norm_mul, hrn, mul_one]; exact h34
    have nB : ‖ι z3 * ι (C.P1.r ^ 2) + ι z4 * ι C.P1.r‖ = N0 := by
      rw [eB, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [nB1]; exact nB2.ne'),
        nB1, max_eq_left nB2.le]
    have nG : ‖(2 : ℂ_[7]) * (ι z0 + ι z1 + ι z2)‖ < N0 := lt_of_le_of_lt (h2 _) hGsum
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, nB]; exact nG.ne), norm_neg, nB, max_eq_right nG.le]
  -- contradiction with the sum of four cells
  have hF0 := (map_ne_zero ι).2 (C.F_ne i5 k5)
  have hF1 := (map_ne_zero ι).2 (C.F_ne i5 k6)
  have nEq : ‖ι (C.F i5 k6)‖ = ‖ι (C.F i5 k5)‖ := s5c2_norm_eq_of_val hF1 hF0 v1
  have nSum : ‖ι (C.F i5 k5 + C.F i5 k6 + C.F i6 k5 + C.F i6 k6)‖ = ‖ι (C.F i5 k5)‖ := by
    rw [map_div₀, norm_div] at hsum
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.2 hF0)).1 hsum
  have hle : ‖ι (C.F i5 k5 + C.F i5 k6)‖ ≤ ‖ι (C.F i5 k5)‖ := by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl nEq.le)
  rw [hRow, ← nSum] at hle
  exact absurd hAll (not_lt.2 hle)

/-- §3 of part three: hence one may assume `w₀ = c ≥ d`. The low end of `(D, G)` gives opposite
signs in at least two columns. The lowest support of `(D, D)` consists only of the lowest layer
inside `D`; if the sum vanishes, the lowest support of `(D, A)` is only `D`, and its low end is
proportional to `E diag(1, -1) N₂`, which also gives opposite signs in two columns. Neither is
possible. -/
theorem same_lowZero_eq (hG : C.P1.cols petG = C.P2.cols petG)
    (hA : C.P1.cols petA = C.P2.cols petA) (hD : C.P1.cols petD = C.P2.cols petD)
    (hZ : C.LowZeroA) (hcd : C.P2.par ≤ C.P1.par)
    (hw : ∀ j ∈ C.P1.cols petD, vmin C.zv + C.P1.par ≤ C.β j)
    (hj : ∃ j ∈ C.P1.cols petD, C.β j = vmin C.zv + C.P1.par) : False := by
  obtain ⟨hL, hopp⟩ := hZ
  obtain ⟨d0, hd0D, hd0⟩ := hj
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have tA : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hA j
    simpa only [s5c_mem_cols] using this
  have tD : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hD j
    simpa only [s5c_mem_cols] using this
  have tG : ∀ j, C.P1.τ j ∈ petG ↔ C.P2.τ j ∈ petG := fun j => by
    have := Finset.ext_iff.1 hG j
    simpa only [s5c_mem_cols] using this
  obtain ⟨a1, ha1⟩ : ∃ a, C.P1.τ a = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨a2, ha2⟩ : ∃ a, C.P1.τ a = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨d1, hd1⟩ : ∃ a, C.P1.τ a = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨d2, hd2⟩ : ∃ a, C.P1.τ a = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have a1A : C.P1.τ a1 ∈ petA := by rw [ha1]; decide
  have a2A : C.P1.τ a2 ∈ petA := by rw [ha2]; decide
  have d1D : C.P1.τ d1 ∈ petD := by rw [hd1]; decide
  have d2D : C.P1.τ d2 ∈ petD := by rw [hd2]; decide
  have a1A' := (tA a1).1 a1A
  have a2A' := (tA a2).1 a2A
  have d1D' := (tD d1).1 d1D
  have d2D' := (tD d2).1 d2D
  have nAD : ∀ x y, C.P1.τ x ∈ petA → C.P1.τ y ∈ petD → x ≠ y := fun x y hx hy e =>
    s5c2_A_notD hx (e ▸ hy)
  have a12 : a1 ≠ a2 := fun e => by rw [e, ha2] at ha1; exact absurd ha1 (by decide)
  have d12 : d1 ≠ d2 := fun e => by rw [e, hd2] at hd1; exact absurd hd1 (by decide)
  have hA1 : ∀ j, C.P1.τ j ∈ petA → j = a1 ∨ j = a2 := fun j hj => by
    rcases s5c2_A_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans ha1.symm)
    · right; exact C.P1.τ.injective (e.trans ha2.symm)
  have hD1 : ∀ j, C.P1.τ j ∈ petD → j = d1 ∨ j = d2 := fun j hj => by
    rcases s5c2_D_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans hd1.symm)
    · right; exact C.P1.τ.injective (e.trans hd2.symm)
  have hβA : ∀ j, C.P1.τ j ∈ petA → C.β j = vmin C.zv := fun j hj => by
    have : j ∈ lowSet C.zv := by rw [hL]; exact s5c_mem_cols.2 hj
    exact (C.β_eq j).trans (s5c2_mem_lowSet.1 this)
  have hβG : ∀ j, C.P1.τ j ∈ petG → vmin C.zv < C.β j := fun j hj => by
    refine lt_of_le_of_ne (C.vmin_le_β j) fun e => ?_
    have : j ∈ lowSet C.zv := s5c2_mem_lowSet.2 e.symm
    rw [hL] at this
    exact s5c2_G_notA hj (s5c_mem_cols.1 this)
  have hβD : ∀ j, C.P1.τ j ∈ petD → vmin C.zv + C.P1.par ≤ C.β j := fun j hj =>
    hw j (s5c_mem_cols.2 hj)
  have hr : red (C.zv a2 / C.zv a1) = -1 :=
    (s5c2_red_of_opp (hopp a1 (s5c_mem_cols.2 a1A) a2 (s5c_mem_cols.2 a2A) a12)).2
  have pzA : ∀ k, patZ (C.P2.σ k) (C.P2.τ a1) = patZ (C.P2.σ k) (C.P2.τ a2) := fun k =>
    s5c2_patZ_col (Or.inl ⟨a1A', a2A'⟩)
  have pzD : ∀ k, patZ (C.P2.σ k) (C.P2.τ d1) = patZ (C.P2.σ k) (C.P2.τ d2) := fun k =>
    s5c2_patZ_col (Or.inr (Or.inl ⟨d1D', d2D'⟩))
  obtain ⟨i5, hi5⟩ : ∃ i, C.P1.σ i = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i6, hi6⟩ : ∃ i, C.P1.σ i = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k0, hk0⟩ : ∃ k, C.P2.σ k = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k1, hk1⟩ : ∃ k, C.P2.σ k = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k2, hk2⟩ : ∃ k, C.P2.σ k = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hiD : C.P1.σ i5 ∈ petD := by rw [hi5]; decide
  have hi6D : C.P1.σ i6 ∈ petD := by rw [hi6]; decide
  have hii : i5 ≠ i6 := s5c2_ne_of hi5 hi6 (by decide)
  have hp : (C.P1.σ i5 ∈ petA ∧ C.P1.σ i6 ∈ petA) ∨ (C.P1.σ i5 ∈ petD ∧ C.P1.σ i6 ∈ petD) :=
    Or.inr ⟨hiD, hi6D⟩
  have hσ : C.P1.σ i5 ≠ C.P1.σ i6 := by rw [hi5, hi6]; decide
  have hsg : SameGrp (C.P1.σ i5) (C.P1.σ i6) := Or.inr (Or.inr ⟨hiD, hi6D⟩)
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have q53 : C.P1.coef i5 a1 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi5, ha1]; rfl
  have q54 : C.P1.coef i5 a2 = C.P1.ρ := by unfold PetPar.coef; rw [hi5, ha2]; rfl
  have q63 : C.P1.coef i6 a1 = C.P1.ρ := by unfold PetPar.coef; rw [hi6, ha1]; rfl
  have q64 : C.P1.coef i6 a2 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi6, ha2]; rfl
  have q55 : C.P1.coef i5 d1 = 1 := by unfold PetPar.coef; rw [hi5, hd1]; rfl
  have q56 : C.P1.coef i5 d2 = -1 := by unfold PetPar.coef; rw [hi5, hd2]; rfl
  have q65 : C.P1.coef i6 d1 = -1 := by unfold PetPar.coef; rw [hi6, hd1]; rfl
  have q66 : C.P1.coef i6 d2 = 1 := by unfold PetPar.coef; rw [hi6, hd2]; rfl
  have rowD : ∀ k, (∀ j ∈ lowSet (C.term i5 k), C.P1.τ j ∈ petD) → C.lowF i5 k ≠ 0 →
      C.RowEq i5 i6 k (-1) := fun k h hne =>
    s5c2_row_neg_low C hp hσ (fun j hj => Or.inr ⟨hiD, h j hj⟩) hne
  -- the cell `(D, G)`: opposite signs in at least two columns
  have hDG : ∀ k, C.P2.σ k ∈ petG → lowSet (C.term i5 k) ⊆ {a1, a2, d1, d2} ∧
      a1 ∈ lowSet (C.term i5 k) ∧ a2 ∈ lowSet (C.term i5 k) := by
    intro k hk
    have va : ∀ j, C.P1.τ j ∈ petA → val (C.term i5 k j) = vmin C.zv := fun j hj => by
      rw [s5c2_vt' C (s5c2_pD0 hiD (s5c2_A_notD hj)) (s5c2_pG0 hk), hβA j hj]; ring
    obtain ⟨h1, h2⟩ := s5c2_bot (x := C.term i5 k) (S := {a1, a2, d1, d2}) (a := a1)
      (fun j hj => by
        rw [va a1 a1A]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with e | e | e | e <;> rw [e]
        · rw [va a1 a1A]
        · rw [va a2 a2A]
        · rw [s5c2_vt' C (s5c2_pDD hiD d1D) (s5c2_pG0 hk)]; linarith [hβD d1 d1D]
        · rw [s5c2_vt' C (s5c2_pDD hiD d2D) (s5c2_pG0 hk)]; linarith [hβD d2 d2D])
      (fun j hj => by
        rw [va a1 a1A]
        rcases pet_groups (C.P1.τ j) with g | g | g
        · rw [s5c2_vt' C (s5c2_pD0 hiD (s5c2_G_notD g)) (s5c2_pG0 hk)]; linarith [hβG j g]
        · rcases hA1 j g with e | e <;> simp [e] at hj
        · rcases hD1 j g with e | e <;> simp [e] at hj)
    exact ⟨h1, h2, s5c2_mem_lowSet.2 ((va a2 a2A).trans ((va a1 a1A).symm.trans
      (s5c2_mem_lowSet.1 h2)))⟩
  have hρ1 := C.P1.ρ_cube
  have FG : ∀ k, C.P2.σ k ∈ petG → C.lowF i5 k =
      lowVec (C.term i5 k) a1 * C.P2.coef k a1 * (C.P1.ρ ^ 2 - C.P1.ρ) +
        (lowVec (C.term i5 k) d1 - lowVec (C.term i5 k) d2) ∧
      C.lowF i6 k = -C.lowF i5 k := by
    intro k hk
    obtain ⟨hS, m1, m2⟩ := hDG k hk
    have hS6 : lowSet (C.term i6 k) ⊆ {a1, a2, d1, d2} := by
      rw [← C.term_congr hsg (s5c_sameGrp_refl _)]; exact hS
    have l2 : lowVec (C.term i5 k) a2 = -lowVec (C.term i5 k) a1 := by
      rw [s5c2_lowVec_ratio (C.term_ne i5 k) m1 m2,
        s5c2_term_div C (s5c2_patZ_col (Or.inl ⟨a2A, a1A⟩)) (pzA k).symm, hr]
      ring
    have c2a : C.P2.coef k a2 = C.P2.coef k a1 := by
      unfold PetPar.coef
      rw [s5c2_coef_symm _ _ (C.P2.τ a2), s5c2_coef_symm _ _ (C.P2.τ a1)]
      exact (s5c2_coef_pairG _ (Or.inl ⟨a1A', a2A'⟩) hk).trans (one_mul _)
    have c2d1 : C.P2.coef k d1 = 1 := s5c_coef_GD _ hk d1D'
    have c2d2 : C.P2.coef k d2 = 1 := s5c_coef_GD _ hk d2D'
    have n1 : a1 ∉ ({a2, d1, d2} : Finset (ZMod 7)) := by
      simp [a12, nAD a1 d1 a1A d1D, nAD a1 d2 a1A d2D]
    have n2 : a2 ∉ ({d1, d2} : Finset (ZMod 7)) := by
      simp [nAD a2 d1 a2A d1D, nAD a2 d2 a2A d2D]
    have e5 : C.lowF i5 k = lowVec (C.term i5 k) a1 * C.P2.coef k a1 * (C.P1.ρ ^ 2 - C.P1.ρ) +
        (lowVec (C.term i5 k) d1 - lowVec (C.term i5 k) d2) := by
      rw [s5c2_lowF_sub C hS, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair d12,
        l2, c2a, c2d1, c2d2, q53, q54, q55, q56]
      ring
    refine ⟨e5, ?_⟩
    rw [s5c2_lowF_sub C hS6, ← C.term_congr hsg (s5c_sameGrp_refl _), Finset.sum_insert n1,
      Finset.sum_insert n2, Finset.sum_pair d12, l2, c2a, c2d1, c2d2, q63, q64, q65, q66, e5]
    ring
  have twoG : ∀ k k', C.P2.σ k ∈ petG → C.P2.σ k' ∈ petG → C.P2.σ k ≠ C.P2.σ k' →
      C.lowF i5 k ≠ 0 ∨ C.lowF i5 k' ≠ 0 := by
    intro k k' hk hk' hkk'
    by_contra hno
    push Not at hno
    obtain ⟨z1, z2⟩ := hno
    have ht : C.term i5 k' = C.term i5 k :=
      C.term_congr (s5c_sameGrp_refl _) (Or.inl ⟨hk', hk⟩)
    rw [(FG k hk).1] at z1
    rw [(FG k' hk').1, ht] at z2
    have h0 := s5c2_lowVec_ne (C.term_ne i5 k) (hDG k hk).2.1
    have : lowVec (C.term i5 k) a1 * (C.P1.ρ ^ 2 - C.P1.ρ) *
        (C.P2.coef k a1 - C.P2.coef k' a1) = 0 := by linear_combination z1 - z2
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact h0 h'
      · exact s5c2_rho_sub_ne hρ1 h'
    · exact s5c2_coef_GA_ne C.P2.ρ_cube hk hk' hkk' a1A' (sub_eq_zero.1 h)
  have RG : ∀ k, C.P2.σ k ∈ petG → C.lowF i5 k ≠ 0 → C.RowEq i5 i6 k (-1) := fun k hk hne => by
    have := C.rowEq_of_low (C.term_congr hsg (s5c_sameGrp_refl _)) hne hm1
      (by rw [(FG k hk).2]; ring)
    rwa [inv_neg, inv_one] at this
  -- two `G` columns
  obtain ⟨g1, g2, v1, v2, vg1, vg2, hvg, r1, r2⟩ : ∃ g1 g2 : ZMod 7, ∃ v1 v2 : ZMod 7,
      C.P2.σ g1 = v1 ∧ C.P2.σ g2 = v2 ∧ (v1 ∈ petG ∧ v2 ∈ petG ∧ v1 ≠ v2) ∧
      C.RowEq i5 i6 g1 (-1) ∧ C.RowEq i5 i6 g2 (-1) := by
    have G0 : C.P2.σ k0 ∈ petG := by rw [hk0]; decide
    have G1 : C.P2.σ k1 ∈ petG := by rw [hk1]; decide
    have G2 : C.P2.σ k2 ∈ petG := by rw [hk2]; decide
    rcases twoG k0 k1 G0 G1 (by rw [hk0, hk1]; decide) with n0 | n1
    · rcases twoG k1 k2 G1 G2 (by rw [hk1, hk2]; decide) with n1 | n2
      · exact ⟨k0, k1, 0, 1, hk0, hk1, by decide, RG k0 G0 n0, RG k1 G1 n1⟩
      · exact ⟨k0, k2, 0, 2, hk0, hk2, by decide, RG k0 G0 n0, RG k2 G2 n2⟩
    · rcases twoG k0 k2 G0 G2 (by rw [hk0, hk2]; decide) with n0 | n2
      · exact ⟨k0, k1, 0, 1, hk0, hk1, by decide, RG k0 G0 n0, RG k1 G1 n1⟩
      · exact ⟨k1, k2, 1, 2, hk1, hk2, by decide, RG k1 G1 n1, RG k2 G2 n2⟩
  obtain ⟨vg1G, vg2G, vg12⟩ := hvg
  have hv34 : v1 ≠ v2 ∧ v1 ≠ 3 ∧ v1 ≠ 4 ∧ v2 ≠ 3 ∧ v2 ≠ 4 ∧ (3 : ZMod 7) ≠ 4 :=
    ⟨vg12, fun e => by rw [e] at vg1G; exact absurd vg1G (by decide),
      fun e => by rw [e] at vg1G; exact absurd vg1G (by decide),
      fun e => by rw [e] at vg2G; exact absurd vg2G (by decide),
      fun e => by rw [e] at vg2G; exact absurd vg2G (by decide), by decide⟩
  have hv56 : v1 ≠ v2 ∧ v1 ≠ 5 ∧ v1 ≠ 6 ∧ v2 ≠ 5 ∧ v2 ≠ 6 ∧ (5 : ZMod 7) ≠ 6 :=
    ⟨vg12, fun e => by rw [e] at vg1G; exact absurd vg1G (by decide),
      fun e => by rw [e] at vg1G; exact absurd vg1G (by decide),
      fun e => by rw [e] at vg2G; exact absurd vg2G (by decide),
      fun e => by rw [e] at vg2G; exact absurd vg2G (by decide), by decide⟩
  have hd0' : d0 = d1 ∨ d0 = d2 := hD1 d0 (s5c_mem_cols.1 hd0D)
  -- the cell `(D, D)`: the lowest layer is contained in `{d1, d2}`
  have hDD : ∀ k, C.P2.σ k ∈ petD → lowSet (C.term i5 k) ⊆ {d1, d2} := by
    intro k hk
    refine s5c2_lowSet_sub fun j hj => ⟨d0, ?_⟩
    have vd0 : val (C.term i5 k d0) = vmin C.zv - C.P2.par := by
      rw [s5c2_vt' C (s5c2_pDD hiD (s5c_mem_cols.1 hd0D))
        (s5c2_pDD hk ((tD d0).1 (s5c_mem_cols.1 hd0D))), hd0]
      ring
    rw [vd0]
    rcases pet_groups (C.P1.τ j) with g | g | g
    · rw [s5c2_vt' C (s5c2_pD0 hiD (s5c2_G_notD g)) (s5c2_pD0 hk (s5c2_G_notD ((tG j).1 g)))]
      linarith [hβG j g]
    · rw [s5c2_vt' C (s5c2_pD0 hiD (s5c2_A_notD g)) (s5c2_pD0 hk (s5c2_A_notD ((tA j).1 g))),
        hβA j g]
      linarith
    · rcases hD1 j g with e | e <;> simp [e] at hj
  have l5 : ∀ k, C.P2.σ k ∈ petD → C.lowF i5 k = C.P2.coef k d1 *
      (lowVec (C.term i5 k) d1 + lowVec (C.term i5 k) d2) := by
    intro k hk
    have c2 : C.P2.coef k d2 = -1 * C.P2.coef k d1 := by
      unfold PetPar.coef
      exact s5c2_coef_Ec _ (Or.inr ⟨hk, d1D', d2D'⟩) (C.P2.τ.injective.ne d12)
    rw [s5c2_lowF_sub C (hDD k hk), Finset.sum_pair d12, q55, q56, c2]
    ring
  have hk5D : C.P2.σ k5 ∈ petD := by rw [hk5]; decide
  have hk6D : C.P2.σ k6 ∈ petD := by rw [hk6]; decide
  have t56 : C.term i5 k6 = C.term i5 k5 :=
    C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inr ⟨hk6D, hk5D⟩))
  have DD_sub : ∀ k, C.P2.σ k ∈ petD → ∀ j ∈ lowSet (C.term i5 k), C.P1.τ j ∈ petD := by
    intro k hk j hj
    have := hDD k hk hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e <;> rw [e]
    · exact d1D
    · exact d2D
  by_cases hsum : lowVec (C.term i5 k5) d1 + lowVec (C.term i5 k5) d2 = 0
  · -- zero sum: the two points have the same depth and opposite leading coefficients; consider
    -- the cell `(D, A)`
    have both : d1 ∈ lowSet (C.term i5 k5) ∧ d2 ∈ lowSet (C.term i5 k5) := by
      rcases s5c2_pair_low_ne (C.term_ne i5 k5) (hDD k5 hk5D) with h | h
      · have h' : lowVec (C.term i5 k5) d2 ≠ 0 := fun e => h (by rw [e, add_zero] at hsum; exact hsum)
        exact ⟨s5c2_mem_lowSet_of_ne (C.term_ne i5 k5) h, s5c2_mem_lowSet_of_ne (C.term_ne i5 k5) h'⟩
      · have h' : lowVec (C.term i5 k5) d1 ≠ 0 := fun e => h (by rw [e, zero_add] at hsum; exact hsum)
        exact ⟨s5c2_mem_lowSet_of_ne (C.term_ne i5 k5) h', s5c2_mem_lowSet_of_ne (C.term_ne i5 k5) h⟩
    have pz1 : patZ (C.P1.σ i5) (C.P1.τ d2) = patZ (C.P1.σ i5) (C.P1.τ d1) :=
      s5c2_patZ_col (Or.inr (Or.inl ⟨d2D, d1D⟩))
    have hrd : red (C.zv d2 / C.zv d1) = -1 := by
      have e := s5c2_lowVec_ratio (C.term_ne i5 k5) both.1 both.2
      rw [s5c2_term_div C pz1 (pzD k5).symm] at e
      have h0 := s5c2_lowVec_ne (C.term_ne i5 k5) both.1
      rw [e] at hsum
      have : lowVec (C.term i5 k5) d1 * (1 + red (C.zv d2 / C.zv d1)) = 0 := by
        linear_combination hsum
      linear_combination ((mul_eq_zero.1 this).resolve_left h0)
    have hβd : C.β d1 = vmin C.zv + C.P1.par ∧ C.β d2 = vmin C.zv + C.P1.par := by
      have v1 := s5c2_mem_lowSet.1 both.1
      have v2 := s5c2_mem_lowSet.1 both.2
      rw [C.val_term] at v1 v2
      rw [s5c2_pDD hiD d1D, s5c2_pDD hk5D d1D'] at v1
      rw [s5c2_pDD hiD d2D, s5c2_pDD hk5D d2D'] at v2
      have e12 : C.β d1 = C.β d2 := by linarith
      rcases hd0' with e | e <;> rw [e] at hd0
      · exact ⟨hd0, e12 ▸ hd0⟩
      · exact ⟨e12.symm ▸ hd0, hd0⟩
    have RA : ∀ k, C.P2.σ k ∈ petA → C.RowEq i5 i6 k (-1) := by
      intro k hk
      have vd : ∀ j, C.P1.τ j ∈ petD → C.β j = vmin C.zv + C.P1.par →
          val (C.term i5 k j) = vmin C.zv := fun j hj hb => by
        rw [s5c2_vt' C (s5c2_pDD hiD hj) (s5c2_pA0 hk (s5c2_D_notA ((tD j).1 hj))), hb]; ring
      obtain ⟨hS, m1⟩ := s5c2_bot (x := C.term i5 k) (S := {d1, d2}) (a := d1)
        (fun j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with e | e <;> rw [e, vd d1 d1D hβd.1]
          rw [vd d2 d2D hβd.2])
        (fun j hj => by
          rw [vd d1 d1D hβd.1]
          rcases pet_groups (C.P1.τ j) with g | g | g
          · have g2 : C.P2.τ j ∉ petA := fun h => s5c2_G_notA g ((tA j).2 h)
            rw [s5c2_vt' C (s5c2_pD0 hiD (s5c2_G_notD g)) (s5c2_pA0 hk g2)]
            linarith [hβG j g]
          · rw [s5c2_vt' C (s5c2_pD0 hiD (s5c2_A_notD g)) (s5c2_pAA hk ((tA j).1 g)), hβA j g]
            linarith
          · rcases hD1 j g with e | e <;> simp [e] at hj)
      have m2 : d2 ∈ lowSet (C.term i5 k) :=
        s5c2_mem_lowSet.2 ((vd d2 d2D hβd.2).trans ((vd d1 d1D hβd.1).symm.trans
          (s5c2_mem_lowSet.1 m1)))
      refine rowD k (fun j hj => ?_) ?_
      · have := hS hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e <;> rw [e]
        · exact d1D
        · exact d2D
      · have l2 : lowVec (C.term i5 k) d2 = -lowVec (C.term i5 k) d1 := by
          rw [s5c2_lowVec_ratio (C.term_ne i5 k) m1 m2, s5c2_term_div C pz1 (pzD k).symm, hrd]
          ring
        have cs : C.P2.coef k d1 + C.P2.coef k d2 = -1 := by
          unfold PetPar.coef
          rw [s5c2_coef_symm _ _ (C.P2.τ d1), s5c2_coef_symm _ _ (C.P2.τ d2)]
          exact (s5c2_coef_N C.P2.ρ_cube (Or.inr ⟨d1D', d2D', hk⟩)
            (C.P2.τ.injective.ne d12)).1
        rw [s5c2_lowF_sub C hS, Finset.sum_pair d12, l2, q55, q56]
        have h0 := s5c2_lowVec_ne (C.term_ne i5 k) m1
        intro h
        apply h0
        linear_combination -h + lowVec (C.term i5 k) d1 * cs
    exact C.s5c2_four_σ hii hm1 vg1 vg2 hk3 hk4 hv34 r1 r2 (RA k3 (by rw [hk3]; decide))
      (RA k4 (by rw [hk4]; decide))
  · -- nonzero sum: the cell `(D, D)` gives two columns with opposite signs
    have n5 : C.lowF i5 k5 ≠ 0 := by
      rw [l5 k5 hk5D]; exact mul_ne_zero (s5c_coef2_ne C k5 d1) hsum
    have n6 : C.lowF i5 k6 ≠ 0 := by
      rw [l5 k6 hk6D, t56]; exact mul_ne_zero (s5c_coef2_ne C k6 d1) hsum
    exact C.s5c2_four_σ hii hm1 vg1 vg2 hk5 hk6 hv56 r1 r2 (rowD k5 (DD_sub k5 hk5D) n5)
      (rowD k6 (DD_sub k6 hk6D) n6)

/-- For pairs coinciding in the same order, swapping the tables preserves the case `L = A` with
opposite signs (the symmetry behind "one may assume `w₀ = c ≥ d`"). -/
theorem swap_lowZeroA (hA : C.P1.cols petA = C.P2.cols petA) (h : C.LowZeroA) :
    C.swap.LowZeroA := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [swap_zv, swap_P1]; rw [← hA]; exact h1
  · simp only [swap_P1, swap_z]; rw [← hA]; exact h2

/-- Inversion reduces to the former case: `T = D` with opposite signs becomes `L = A` with opposite
signs under entrywise inversion. -/
theorem inv_lowZeroA (hD : C.P1.cols petD = C.P2.cols petD) (h : C.HighZeroD) :
    C.inv.LowZeroA := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [C.inv_lowSet, h1]; simp only [inv_P1, PetPar.inv_cols_A]
  · simp only [inv_P1, PetPar.inv_cols_A]
    intro j hj j' hj' hjj'
    have hj2 : j ∈ C.P2.cols petD := hD ▸ hj
    have hj2' : j' ∈ C.P2.cols petD := hD ▸ hj'
    have nG : ∀ {x : ZMod 7}, x ∈ C.P1.cols petD → x ∈ C.P2.cols petD →
        C.inv.z x = (C.z x)⁻¹ := fun hx1 hx2 =>
      C.inv_z_eq (notG_of_D (Finset.mem_filter.1 hx1).2) (notG_of_D (Finset.mem_filter.1 hx2).2)
    rw [nG hj hj2, nG hj' hj2', map_inv₀, map_inv₀, inv_div_inv]
    exact h2 j' hj' j hj (Ne.symm hjj')

/-- The case where all merged low-end weights vanish is impossible (from `same_lowZero_gt`,
`same_lowZero_eq` and swapping the tables). -/
theorem same_lowZero_false (hG : C.P1.cols petG = C.P2.cols petG)
    (hA : C.P1.cols petA = C.P2.cols petA) (hD : C.P1.cols petD = C.P2.cols petD)
    (hZ : C.LowZeroA) : False := by
  have hmin := C.same_minD hG hA hD
  by_cases hall : ∀ j ∈ C.P1.cols petD, vmin C.zv + max C.P1.par C.P2.par < C.β j
  · exact C.same_lowZero_gt hG hA hD hZ hall
  · push Not at hall
    obtain ⟨j, hj, hjle⟩ := hall
    obtain ⟨h1, h2⟩ := hmin j hj
    rcases le_total C.P2.par C.P1.par with hcd | hcd
    · have heq : C.β j = vmin C.zv + C.P1.par := by rw [max_eq_left hcd] at hjle; linarith
      exact C.same_lowZero_eq hG hA hD hZ hcd (fun j' hj' => (hmin j' hj').1) ⟨j, hj, heq⟩
    · have heq : C.β j = vmin C.zv + C.P2.par := by rw [max_eq_right hcd] at hjle; linarith
      have hj' : j ∈ C.swap.P1.cols petD := by rw [swap_P1, ← hD]; exact hj
      exact C.swap.same_lowZero_eq hG.symm hA.symm hD.symm (C.swap_lowZeroA hA hZ) hcd
        (fun j' hj' => (hmin j' (by rw [hD]; exact hj')).2) ⟨j, hj', heq⟩

/-- **Coincidence in the same order is impossible** (§3 of part three). -/
theorem same_order_false (hG : C.P1.cols petG = C.P2.cols petG)
    (hA : C.P1.cols petA = C.P2.cols petA) (hD : C.P1.cols petD = C.P2.cols petD) : False := by
  have hmaxA := C.same_maxA hG hA hD
  have hminD := C.same_minD hG hA hD
  have hc : 0 < C.P1.par := C.P1.hval
  have ja : C.P1.τ.symm 3 ∈ C.P1.cols petA := by simp [PetPar.cols, petA]
  have hnc : vmin C.zv < vmax C.zv := by
    have := hmaxA _ ja
    have := C.vmin_le_β (C.P1.τ.symm 3)
    linarith
  have hLD : Disjoint (lowSet C.zv) (C.P1.cols petD) := by
    rw [Finset.disjoint_left]
    intro j hjL hjD
    have h1 : C.β j = vmin C.zv := (Finset.mem_filter.1 hjL).2
    have := (hminD j hjD).1
    linarith
  have hTA : Disjoint (highSet C.zv) (C.P1.cols petA) := by
    rw [Finset.disjoint_left]
    intro j hjT hjA
    have h1 : C.β j = vmax C.zv := (Finset.mem_filter.1 hjT).2
    have := hmaxA j hjA
    linarith
  rcases C.same_five_or_zero hG hA hD hnc hLD hTA with h5 | hZ | hZ
  · exact C.five_false h5
  · exact C.same_lowZero_false hG hA hD hZ
  · have hA' : C.inv.P1.cols petA = C.inv.P2.cols petA := by
      simp only [inv_P1, inv_P2, PetPar.inv_cols_A]; exact hD
    have hD' : C.inv.P1.cols petD = C.inv.P2.cols petD := by
      simp only [inv_P1, inv_P2, PetPar.inv_cols_D]; exact hA
    exact C.inv.same_lowZero_false (C.inv_hG hG) hA' hD' (C.inv_lowZeroA hD hZ)

/-! ### 5.3 Two pairs coinciding in reversed order (§4 of part three) -/

/-- If the highest support meets `X`, it contains all of `X`, and the leading coefficients on `X`
are equal. -/
def TClosed (X : Finset (ZMod 7)) : Prop :=
  ¬ Disjoint (highSet C.zv) X →
    X ⊆ highSet C.zv ∧ ∀ j ∈ X, ∀ j' ∈ X, ‖ι (C.z j') / ι (C.z j) - 1‖ < 1

/-- If the lowest support meets `X`, it contains all of `X`, and the leading coefficients on `X`
are equal. -/
def LClosed (X : Finset (ZMod 7)) : Prop :=
  ¬ Disjoint (lowSet C.zv) X →
    X ⊆ lowSet C.zv ∧ ∀ j ∈ X, ∀ j' ∈ X, ‖ι (C.z j') / ι (C.z j) - 1‖ < 1

/-- §4 of part three (`B = A₁ = D₂`, `C = D₁ = A₂`, `a_B = max_B β + c`): if `a_B > b`, the two
points of `B` have the same depth and the same leading coefficient. (The proof uses the three cells
`(A, G)`, `(A, A)`, `(G, A)` and the sum of four cells of §1.) -/
theorem rev_top_B (hG : C.P1.cols petG = C.P2.cols petG)
    (hB : C.P1.cols petA = C.P2.cols petD) (hC : C.P1.cols petD = C.P2.cols petA)
    (h : ∃ j ∈ C.P1.cols petA, vmax C.zv < C.β j + C.P1.par) :
    ∀ j ∈ C.P1.cols petA, ∀ j' ∈ C.P1.cols petA, ‖ι (C.z j') / ι (C.z j) - 1‖ < 1 := by
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have tB : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hB j
    simpa only [s5c_mem_cols] using this
  have tC : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hC j
    simpa only [s5c_mem_cols] using this
  have tG : ∀ j, C.P1.τ j ∈ petG ↔ C.P2.τ j ∈ petG := fun j => by
    have := Finset.ext_iff.1 hG j
    simpa only [s5c_mem_cols] using this
  obtain ⟨b1, hb1⟩ : ∃ a, C.P1.τ a = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨b2, hb2⟩ : ∃ a, C.P1.τ a = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨g1, hg1⟩ : ∃ a, C.P1.τ a = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨g2, hg2⟩ : ∃ a, C.P1.τ a = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have b1A : C.P1.τ b1 ∈ petA := by rw [hb1]; decide
  have b2A : C.P1.τ b2 ∈ petA := by rw [hb2]; decide
  have g1D : C.P1.τ g1 ∈ petD := by rw [hg1]; decide
  have g2D : C.P1.τ g2 ∈ petD := by rw [hg2]; decide
  have b1D' := (tB b1).1 b1A
  have b2D' := (tB b2).1 b2A
  have g1A' := (tC g1).1 g1D
  have g2A' := (tC g2).1 g2D
  have b12 : b1 ≠ b2 := fun e => by rw [e, hb2] at hb1; exact absurd hb1 (by decide)
  have g12 : g1 ≠ g2 := fun e => by rw [e, hg2] at hg1; exact absurd hg1 (by decide)
  have hB1 : ∀ j, C.P1.τ j ∈ petA → j = b1 ∨ j = b2 := fun j hj => by
    rcases s5c2_A_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans hb1.symm)
    · right; exact C.P1.τ.injective (e.trans hb2.symm)
  have hC1 : ∀ j, C.P1.τ j ∈ petD → j = g1 ∨ j = g2 := fun j hj => by
    rcases s5c2_D_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans hg1.symm)
    · right; exact C.P1.τ.injective (e.trans hg2.symm)
  -- reduce to equal leading coefficients of `b1, b2`
  suffices hlead : ‖ι (C.z b2) / ι (C.z b1) - 1‖ < 1 by
    intro j hj j' hj'
    rcases hB1 j (s5c_mem_cols.1 hj) with rfl | rfl <;>
      rcases hB1 j' (s5c_mem_cols.1 hj') with rfl | rfl
    · rw [div_self ((map_ne_zero ι).2 (C.z_ne _)), sub_self, norm_zero]; exact one_pos
    · exact hlead
    · exact s5c2_lead_symm (C.zv_ne _) (C.zv_ne _) hlead
    · rw [div_self ((map_ne_zero ι).2 (C.z_ne _)), sub_self, norm_zero]; exact one_pos
  by_contra hnl
  have pb1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ b1) = patZ (C.P1.σ x) (C.P1.τ b2) := fun x =>
    s5c2_patZ_col (Or.inl ⟨b1A, b2A⟩)
  have pb2 : ∀ k, patZ (C.P2.σ k) (C.P2.τ b1) = patZ (C.P2.σ k) (C.P2.τ b2) := fun k =>
    s5c2_patZ_col (Or.inr (Or.inl ⟨b1D', b2D'⟩))
  have pg1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ g1) = patZ (C.P1.σ x) (C.P1.τ g2) := fun x =>
    s5c2_patZ_col (Or.inr (Or.inl ⟨g1D, g2D⟩))
  have pg2 : ∀ k, patZ (C.P2.σ k) (C.P2.τ g1) = patZ (C.P2.σ k) (C.P2.τ g2) := fun k =>
    s5c2_patZ_col (Or.inl ⟨g1A', g2A'⟩)
  -- the maximal points in `B` and `C`
  obtain ⟨bm, bmA, hbm⟩ : ∃ bm, C.P1.τ bm ∈ petA ∧ ∀ b, C.P1.τ b ∈ petA → C.β b ≤ C.β bm := by
    rcases le_total (C.β b1) (C.β b2) with hh | hh
    · exact ⟨b2, b2A, fun b hb => by rcases hB1 b hb with rfl | rfl <;> linarith⟩
    · exact ⟨b1, b1A, fun b hb => by rcases hB1 b hb with rfl | rfl <;> linarith⟩
  obtain ⟨gm, gmD, hgm⟩ : ∃ gm, C.P1.τ gm ∈ petD ∧ ∀ g, C.P1.τ g ∈ petD → C.β g ≤ C.β gm := by
    rcases le_total (C.β g1) (C.β g2) with hh | hh
    · exact ⟨g2, g2D, fun g hg => by rcases hC1 g hg with rfl | rfl <;> linarith⟩
    · exact ⟨g1, g1D, fun g hg => by rcases hC1 g hg with rfl | rfl <;> linarith⟩
  have haB : vmax C.zv < C.β bm + C.P1.par := by
    obtain ⟨j0, hj0, hj0'⟩ := h
    linarith [hbm j0 (s5c_mem_cols.1 hj0)]
  obtain ⟨i3, hi3⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i4, hi4⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k0, hk0⟩ : ∃ k, C.P2.σ k = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k1, hk1⟩ : ∃ k, C.P2.σ k = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k2, hk2⟩ : ∃ k, C.P2.σ k = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have i3A : C.P1.σ i3 ∈ petA := by rw [hi3]; decide
  have i4A : C.P1.σ i4 ∈ petA := by rw [hi4]; decide
  have k3A : C.P2.σ k3 ∈ petA := by rw [hk3]; decide
  have k4A : C.P2.σ k4 ∈ petA := by rw [hk4]; decide
  have hii : i3 ≠ i4 := s5c2_ne_of hi3 hi4 (by decide)
  have hp : (C.P1.σ i3 ∈ petA ∧ C.P1.σ i4 ∈ petA) ∨ (C.P1.σ i3 ∈ petD ∧ C.P1.σ i4 ∈ petD) :=
    Or.inl ⟨i3A, i4A⟩
  have hσ : C.P1.σ i3 ≠ C.P1.σ i4 := by rw [hi3, hi4]; decide
  have hsg : SameGrp (C.P1.σ i3) (C.P1.σ i4) := Or.inr (Or.inl ⟨i3A, i4A⟩)
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have q33 : C.P1.coef i3 b1 = 1 := by unfold PetPar.coef; rw [hi3, hb1]; rfl
  have q34 : C.P1.coef i3 b2 = -1 := by unfold PetPar.coef; rw [hi3, hb2]; rfl
  have q43 : C.P1.coef i4 b1 = -1 := by unfold PetPar.coef; rw [hi4, hb1]; rfl
  have q44 : C.P1.coef i4 b2 = 1 := by unfold PetPar.coef; rw [hi4, hb2]; rfl
  have q35 : C.P1.coef i3 g1 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi3, hg1]; rfl
  have q36 : C.P1.coef i3 g2 = C.P1.ρ := by unfold PetPar.coef; rw [hi3, hg2]; rfl
  have q45 : C.P1.coef i4 g1 = C.P1.ρ := by unfold PetPar.coef; rw [hi4, hg1]; rfl
  have q46 : C.P1.coef i4 g2 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi4, hg2]; rfl
  have rowB : ∀ k, (∀ j ∈ highSet (C.term i3 k), C.P1.τ j ∈ petA) → C.highF i3 k ≠ 0 →
      C.RowEq i3 i4 k (-1) := fun k hH hne =>
    s5c2_row_neg_high C hp hσ (fun j hj => Or.inl ⟨i3A, hH j hj⟩) hne
  have memB : ∀ {x : ZMod 7 → ℂ_[7]}, highSet x ⊆ {b1, b2} → ∀ j ∈ highSet x, C.P1.τ j ∈ petA := by
    intro x hx j hj
    have := hx hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e <;> rw [e]
    · exact b1A
    · exact b2A
  have hbB : b1 ∉ ({g1, g2} : Finset (ZMod 7)) ∧ b2 ∉ ({g1, g2} : Finset (ZMod 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨fun e => s5c2_A_notD b1A (e ▸ g1D), fun e => s5c2_A_notD b1A (e ▸ g2D)⟩,
      ⟨fun e => s5c2_A_notD b2A (e ▸ g1D), fun e => s5c2_A_notD b2A (e ▸ g2D)⟩⟩
  -- step 1: the cell `(A, G)` gives three columns with opposite signs
  have hAG : ∀ k, C.P2.σ k ∈ petG → C.RowEq i3 i4 k (-1) := by
    intro k hk
    have hH : highSet (C.term i3 k) ⊆ {b1, b2} := s5c2_highSet_sub fun j hj => ⟨bm, by
      have hjA : C.P1.τ j ∉ petA := fun h' => by rcases hB1 j h' with e | e <;> simp [e] at hj
      rw [s5c2_vt' C (s5c2_pA0 i3A hjA) (s5c2_pG0 hk), s5c2_vt' C (s5c2_pAA i3A bmA) (s5c2_pG0 hk)]
      linarith [C.β_le_vmax j]⟩
    refine rowB k (memB hH) ?_
    rw [s5c2_highF_sub C hH, Finset.sum_pair b12, q33, q34,
      show C.P2.coef k b1 = 1 from s5c_coef_GD _ hk b1D',
      show C.P2.coef k b2 = 1 from s5c_coef_GD _ hk b2D']
    have hne := s5c2_hv_ne C (pb1 i3) (pb2 k) hnl (s5c2_pair_high_ne (C.term_ne i3 k) hH |>.elim
      (fun h' => Or.inl (s5c2_mem_highSet_of_ne (C.term_ne i3 k) h'))
      (fun h' => Or.inr (s5c2_mem_highSet_of_ne (C.term_ne i3 k) h')))
    intro hz
    apply hne
    simp only [inv_one, inv_neg, mul_one] at hz
    linear_combination hz
  have G0 : C.P2.σ k0 ∈ petG := by rw [hk0]; decide
  have G1 : C.P2.σ k1 ∈ petG := by rw [hk1]; decide
  have G2 : C.P2.σ k2 ∈ petG := by rw [hk2]; decide
  have r0 := hAG k0 G0
  have r1 := hAG k1 G1
  have r2 := hAG k2 G2
  -- step 2: `a_C ≥ a_B`
  have haC : ∀ b, C.P1.τ b ∈ petA → C.β b + C.P1.par ≤ C.β gm + C.P2.par := by
    by_contra hno
    push Not at hno
    obtain ⟨b0, hb0A, hb0⟩ := hno
    have hlt : C.β gm + C.P2.par < C.β bm + C.P1.par := by linarith [hbm b0 hb0A]
    have hH : ∀ k, C.P2.σ k ∈ petA → highSet (C.term i3 k) ⊆ {b1, b2} := fun k hk =>
      s5c2_highSet_sub fun j hj => ⟨bm, by
        have hjA : C.P1.τ j ∉ petA := fun h' => by rcases hB1 j h' with e | e <;> simp [e] at hj
        rw [s5c2_vt' C (s5c2_pAA i3A bmA) (s5c2_pA0 hk (s5c2_D_notA ((tB bm).1 bmA)))]
        by_cases hjD : C.P1.τ j ∈ petD
        · rw [s5c2_vt' C (s5c2_pA0 i3A hjA) (s5c2_pAA hk ((tC j).1 hjD))]
          linarith [hgm j hjD]
        · have h2 : C.P2.τ j ∉ petA := fun h' => hjD ((tC j).2 h')
          rw [s5c2_vt' C (s5c2_pA0 i3A hjA) (s5c2_pA0 hk h2)]
          linarith [C.β_le_vmax j]⟩
    have ht : C.term i3 k4 = C.term i3 k3 :=
      C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inl ⟨k4A, k3A⟩))
    have F : ∀ k, C.P2.σ k ∈ petA → C.highF i3 k = highVec (C.term i3 k3) b1 *
        (C.P2.coef k b1)⁻¹ - highVec (C.term i3 k3) b2 * (C.P2.coef k b2)⁻¹ := fun k hk => by
      have ht' : C.term i3 k = C.term i3 k3 :=
        C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inl ⟨hk, k3A⟩))
      rw [s5c2_highF_sub C (hH k hk), Finset.sum_pair b12, q33, q34, ht']
      simp only [inv_one, inv_neg]; ring
    have two : C.highF i3 k3 ≠ 0 ∨ C.highF i3 k4 ≠ 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨z3, z4⟩ := hno
      rw [F k3 k3A] at z3
      rw [F k4 k4A] at z4
      have hdet := s5c2_coef_det C.P2.ρ_cube (g := C.P2.τ b1) (g' := C.P2.τ b2) (t := 3) (t' := 4)
        b1D' b2D' (by decide) (by decide) (C.P2.τ.injective.ne b12) (by decide)
      have hne := s5c2_pair_high_ne (C.term_ne i3 k3) (hH k3 k3A)
      unfold PetPar.coef at z3 z4
      rw [hk3, s5c2_coef_symm _ 3, s5c2_coef_symm _ 3] at z3
      rw [hk4, s5c2_coef_symm _ 4, s5c2_coef_symm _ 4] at z4
      generalize highVec (C.term i3 k3) b1 = x at z3 z4 hne
      generalize highVec (C.term i3 k3) b2 = y at z3 z4 hne
      have hx : x = 0 := by
        have : x * ((petCoef C.P2.ρ (C.P2.τ b1) 3)⁻¹ * (petCoef C.P2.ρ (C.P2.τ b2) 4)⁻¹ -
            (petCoef C.P2.ρ (C.P2.τ b1) 4)⁻¹ * (petCoef C.P2.ρ (C.P2.τ b2) 3)⁻¹) = 0 := by
          linear_combination (petCoef C.P2.ρ (C.P2.τ b2) 4)⁻¹ * z3 -
            (petCoef C.P2.ρ (C.P2.τ b2) 3)⁻¹ * z4
        exact (mul_eq_zero.1 this).resolve_right hdet
      rw [hx, zero_mul, zero_sub, neg_eq_zero] at z3
      have hy : y = 0 := (mul_eq_zero.1 z3).resolve_right
        (inv_ne_zero (s5c_petCoef_ne C.P2.ρ_cube _ _))
      rw [hx, hy] at hne
      exact hne.elim (fun h' => h' rfl) (fun h' => h' rfl)
    rcases two with n3 | n4
    · exact C.s5c2_four_σ hii hm1 hk0 hk1 hk2 hk3 (by decide) r0 r1 r2
        (rowB k3 (memB (hH k3 k3A)) n3)
    · exact C.s5c2_four_σ hii hm1 hk0 hk1 hk2 hk4 (by decide) r0 r1 r2
        (rowB k4 (memB (hH k4 k4A)) n4)
  -- the highest layer of the cell `(A, A)` is contained in `B ∪ C` and contains `gm`
  have hAA : ∀ k, C.P2.σ k ∈ petA →
      highSet (C.term i3 k) ⊆ {b1, b2, g1, g2} ∧ gm ∈ highSet (C.term i3 k) := by
    intro k hk
    have vg : val (C.term i3 k gm) = C.β gm + C.P2.par := by
      rw [s5c2_vt' C (s5c2_pA0 i3A (s5c2_D_notA gmD)) (s5c2_pAA hk ((tC gm).1 gmD))]; ring
    obtain ⟨h1, h2⟩ := s5c2_top (x := C.term i3 k) (S := {b1, b2, g1, g2}) (a := gm)
      (fun j hj => by
        rw [vg]
        rcases pet_groups (C.P1.τ j) with g | g | g
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with e | e | e | e <;> rw [e] at g
          · exact absurd b1A (s5c2_G_notA g)
          · exact absurd b2A (s5c2_G_notA g)
          · exact absurd g1D (s5c2_G_notD g)
          · exact absurd g2D (s5c2_G_notD g)
        · rw [s5c2_vt' C (s5c2_pAA i3A g) (s5c2_pA0 hk (s5c2_D_notA ((tB j).1 g)))]
          linarith [haC j g]
        · rw [s5c2_vt' C (s5c2_pA0 i3A (s5c2_D_notA g)) (s5c2_pAA hk ((tC j).1 g))]
          linarith [hgm j g])
      (fun j hj => by
        rw [vg]
        rcases pet_groups (C.P1.τ j) with g | g | g
        · rw [s5c2_vt' C (s5c2_pA0 i3A (s5c2_G_notA g))
            (s5c2_pA0 hk (s5c2_G_notA ((tG j).1 g)))]
          linarith [C.β_le_vmax j, haC bm bmA]
        · rcases hB1 j g with e | e <;> simp [e] at hj
        · rcases hC1 j g with e | e <;> simp [e] at hj)
    exact ⟨h1, h2⟩
  have c3g : C.P2.coef k3 g2 = -1 * C.P2.coef k3 g1 := by
    unfold PetPar.coef
    exact s5c2_coef_Ec _ (Or.inl ⟨k3A, g1A', g2A'⟩) (C.P2.τ.injective.ne g12)
  have c4g : ∀ g, C.P1.τ g ∈ petD → C.P2.coef k4 g = -1 * C.P2.coef k3 g := fun g hg => by
    unfold PetPar.coef
    exact s5c2_coef_E _ (Or.inl ⟨k3A, k4A, (tC g).1 hg⟩) (by rw [hk3, hk4]; decide)
  have nB : ∀ b, C.P1.τ b ∈ petA → (C.P2.coef k3 b)⁻¹ + (C.P2.coef k4 b)⁻¹ = -1 := fun b hb => by
    unfold PetPar.coef
    rw [hk3, hk4]
    exact (s5c2_coef_N C.P2.ρ_cube (Or.inl ⟨by decide, by decide, (tB b).1 hb⟩) (by decide)).2
  have t34 : C.term i3 k4 = C.term i3 k3 :=
    C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inl ⟨k4A, k3A⟩))
  have t43 : C.term i4 k3 = C.term i3 k3 :=
    C.term_congr (Or.inr (Or.inl ⟨i4A, i3A⟩)) (s5c_sameGrp_refl _)
  have t44 : C.term i4 k4 = C.term i3 k3 :=
    C.term_congr (Or.inr (Or.inl ⟨i4A, i3A⟩)) (Or.inr (Or.inl ⟨k4A, k3A⟩))
  set X := C.term i3 k3 with hX
  have hSX : highSet X ⊆ {b1, b2, g1, g2} := (hAA k3 k3A).1
  have FA : ∀ x k, C.term x k = X → C.highF x k =
      highVec X b1 * (C.P1.coef x b1)⁻¹ * (C.P2.coef k b1)⁻¹ +
        (highVec X b2 * (C.P1.coef x b2)⁻¹ * (C.P2.coef k b2)⁻¹ +
          (highVec X g1 * (C.P1.coef x g1)⁻¹ * (C.P2.coef k g1)⁻¹ +
            highVec X g2 * (C.P1.coef x g2)⁻¹ * (C.P2.coef k g2)⁻¹)) := by
    intro x k hxk
    have hb1n : b1 ∉ ({b2, g1, g2} : Finset (ZMod 7)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨b12, fun e => s5c2_A_notD b1A (e ▸ g1D), fun e => s5c2_A_notD b1A (e ▸ g2D)⟩
    have hsub : highSet (C.term x k) ⊆ {b1, b2, g1, g2} := by rw [hxk]; exact hSX
    rw [s5c2_highF_sub C hsub, hxk, Finset.sum_insert hb1n, Finset.sum_insert hbB.2,
      Finset.sum_pair g12]
  by_cases hlC : ‖ι (C.z g2) / ι (C.z g1) - 1‖ < 1
  · -- equal leading coefficients on `C`: the two rows still have opposite signs on the `A`
    -- columns
    have hrg : red (C.zv g1 / C.zv g2) = 1 :=
      (s5c2_red_of_lead (s5c2_lead_symm (C.zv_ne _) (C.zv_ne _) hlC)).2
    have hβg : C.β g1 = C.β g2 := by
      have := val_eq_of_lead (C.zv_ne g1) (C.zv_ne g2) hlC
      exact this.symm
    have hg12 : g1 ∈ highSet X ∧ g2 ∈ highSet X := by
      have mg := (hAA k3 k3A).2
      have v12 : val (X g1) = val (X g2) := by
        rw [hX, C.val_term, C.val_term, pg1 i3, pg2 k3, hβg]
      rcases hC1 gm gmD with e | e <;> rw [e] at mg
      · exact ⟨mg, s5c2_mem_highSet.2 (v12 ▸ s5c2_mem_highSet.1 mg)⟩
      · exact ⟨s5c2_mem_highSet.2 (v12.symm ▸ s5c2_mem_highSet.1 mg), mg⟩
    have hvg : highVec X g2 = highVec X g1 := by
      rw [s5c2_highVec_ratio (C.term_ne i3 k3) hg12.1 hg12.2, s5c2_term_div C (pg1 i3) (pg2 k3),
        hrg, mul_one]
    have hg0 := s5c2_highVec_ne (C.term_ne i3 k3) hg12.1
    have Fi4 : ∀ k, C.P2.σ k ∈ petA → C.highF i4 k = -C.highF i3 k := by
      intro k hk
      have h3 : C.term i3 k = X := C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inl ⟨hk, k3A⟩))
      have h4 : C.term i4 k = X :=
        C.term_congr (Or.inr (Or.inl ⟨i4A, i3A⟩)) (Or.inr (Or.inl ⟨hk, k3A⟩))
      have cg : C.P2.coef k g2 = -1 * C.P2.coef k g1 := by
        unfold PetPar.coef
        exact s5c2_coef_Ec _ (Or.inl ⟨hk, g1A', g2A'⟩) (C.P2.τ.injective.ne g12)
      rw [FA i4 k h4, FA i3 k h3, hvg, cg, q33, q34, q43, q44, q35, q36, q45, q46]
      simp only [mul_inv, inv_neg, inv_one]
      ring
    have RA : ∀ k, C.P2.σ k ∈ petA → C.highF i3 k ≠ 0 → C.RowEq i3 i4 k (-1) := fun k hk hne => by
      have := C.rowEq_of_high (C.term_congr hsg (s5c_sameGrp_refl _)) hne hm1
        (by rw [Fi4 k hk]; ring)
      exact this
    have two : C.highF i3 k3 ≠ 0 ∨ C.highF i3 k4 ≠ 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨z3, z4⟩ := hno
      have hsum : C.highF i3 k3 + C.highF i3 k4 = highVec X b2 - highVec X b1 := by
        rw [FA i3 k3 rfl, FA i3 k4 t34, c4g g1 g1D, c4g g2 g2D, q33, q34]
        have n1 := nB b1 b1A
        have n2 := nB b2 b2A
        simp only [mul_inv, inv_neg, inv_one]
        linear_combination highVec X b1 * n1 - highVec X b2 * n2
      rw [z3, z4, add_zero] at hsum
      have hbe : highVec X b1 = highVec X b2 := by linear_combination hsum
      by_cases hbm : b1 ∈ highSet X ∨ b2 ∈ highSet X
      · exact s5c2_hv_ne C (pb1 i3) (pb2 k3) hnl hbm hbe
      · push Not at hbm
        rw [FA i3 k3 rfl, hvg, c3g, s5c2_highVec_zero (C.term_ne i3 k3) hbm.1,
          s5c2_highVec_zero (C.term_ne i3 k3) hbm.2, q35, q36] at z3
        have hρ := C.P1.ρ_cube
        obtain ⟨iv1, iv2⟩ := s5c2_cube_inv hρ
        simp only [mul_inv, inv_neg, inv_one, iv1, iv2] at z3
        have : highVec X g1 * (C.P2.coef k3 g1)⁻¹ * (C.P1.ρ ^ 2 - C.P1.ρ) = 0 := by
          linear_combination -z3
        rcases mul_eq_zero.1 this with hh | hh
        · rcases mul_eq_zero.1 hh with hh' | hh'
          · exact hg0 hh'
          · exact inv_ne_zero (s5c_coef2_ne C k3 g1) hh'
        · exact s5c2_rho_sub_ne hρ hh
    rcases two with n3 | n4
    · exact C.s5c2_four_σ hii hm1 hk0 hk1 hk2 hk3 (by decide) r0 r1 r2 (RA k3 k3A n3)
    · exact C.s5c2_four_σ hii hm1 hk0 hk1 hk2 hk4 (by decide) r0 r1 r2 (RA k4 k4A n4)
  · -- different leading coefficients on `C`: `(G, A)` gives three rows with opposite signs column
    -- by column, and the sum of four cells vanishes
    have hGA : ∀ x ∈ C.P1.rows petG, C.ColEq x k3 k4 (-1) := by
      intro x hx
      have hxG := s5c_mem_rows.1 hx
      have hH : highSet (C.term x k3) ⊆ {g1, g2} := s5c2_highSet_sub fun j hj => ⟨gm, by
        have hjD : C.P1.τ j ∉ petD := fun h' => by rcases hC1 j h' with e | e <;> simp [e] at hj
        have hj2 : C.P2.τ j ∉ petA := fun h' => hjD ((tC j).2 h')
        rw [s5c2_vt' C (s5c2_pG0 hxG) (s5c2_pA0 k3A hj2),
          s5c2_vt' C (s5c2_pG0 hxG) (s5c2_pAA k3A ((tC gm).1 gmD))]
        linarith [C.β_le_vmax j, haC bm bmA]⟩
      refine s5c2_col_neg_high C (Or.inl ⟨k3A, k4A⟩) (by rw [hk3, hk4]; decide)
        (fun j hj => ?_) ?_
      · have := hH hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e <;> rw [e]
        · exact Or.inl ⟨k3A, g1A'⟩
        · exact Or.inl ⟨k3A, g2A'⟩
      · rw [s5c2_highF_sub C hH, Finset.sum_pair g12, c3g,
          show C.P1.coef x g1 = 1 from s5c_coef_GD _ hxG g1D,
          show C.P1.coef x g2 = 1 from s5c_coef_GD _ hxG g2D]
        have hne := s5c2_hv_ne C (pg1 x) (pg2 k3) hlC
          (s5c2_pair_high_ne (C.term_ne x k3) hH |>.elim
            (fun h' => Or.inl (s5c2_mem_highSet_of_ne (C.term_ne x k3) h'))
            (fun h' => Or.inr (s5c2_mem_highSet_of_ne (C.term_ne x k3) h')))
        intro hz
        apply hne
        simp only [mul_inv, inv_neg, inv_one] at hz
        have : (highVec (C.term x k3) g1 - highVec (C.term x k3) g2) *
            (C.P2.coef k3 g1)⁻¹ = 0 := by linear_combination hz
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (inv_ne_zero (s5c_coef2_ne C k3 g1)))
    have hsum : C.highF i3 k3 + C.highF i3 k4 + C.highF i4 k3 + C.highF i4 k4 = 0 := by
      rw [FA i3 k3 rfl, FA i3 k4 t34, FA i4 k3 t43, FA i4 k4 t44, c4g g1 g1D, c4g g2 g2D,
        q33, q34, q43, q44]
      simp only [mul_inv, inv_neg, inv_one]
      ring
    have hcolsum : C.highF i3 k3 + C.highF i4 k3 =
        -((C.P2.coef k3 g1)⁻¹ * (highVec X g1 - highVec X g2)) := by
      rw [FA i3 k3 rfl, FA i4 k3 t43, c3g, q33, q34, q43, q44, q35, q36, q45, q46]
      have hN := (s5c2_coef_N C.P1.ρ_cube (g := 3) (g' := 4) (t := 5)
        (Or.inl ⟨by decide, by decide, by decide⟩) (by decide)).2
      have hN' := (s5c2_coef_N C.P1.ρ_cube (g := 3) (g' := 4) (t := 6)
        (Or.inl ⟨by decide, by decide, by decide⟩) (by decide)).2
      rw [show petCoef C.P1.ρ 3 5 = C.P1.ρ ^ 2 from rfl, show petCoef C.P1.ρ 4 5 = C.P1.ρ from rfl]
        at hN
      rw [show petCoef C.P1.ρ 3 6 = C.P1.ρ from rfl, show petCoef C.P1.ρ 4 6 = C.P1.ρ ^ 2 from rfl]
        at hN'
      simp only [mul_inv, inv_neg, inv_one]
      linear_combination highVec X g1 * (C.P2.coef k3 g1)⁻¹ * hN -
        highVec X g2 * (C.P2.coef k3 g1)⁻¹ * hN'
    have hgX : highVec X g1 ≠ highVec X g2 := by
      have mg := (hAA k3 k3A).2
      refine s5c2_hv_ne C (pg1 i3) (pg2 k3) hlC ?_
      rcases hC1 gm gmD with e | e <;> rw [e] at mg
      · exact Or.inl mg
      · exact Or.inr mg
    have hne : C.highF i3 k3 ≠ 0 ∨ C.highF i3 k4 ≠ 0 ∨ C.highF i4 k3 ≠ 0 ∨
        C.highF i4 k4 ≠ 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨z1, -, z3, -⟩ := hno
      rw [z1, z3, zero_add] at hcolsum
      have := neg_eq_zero.1 hcolsum.symm
      rcases mul_eq_zero.1 this with hh | hh
      · exact inv_ne_zero (s5c_coef2_ne C k3 g1) hh
      · exact hgX (sub_eq_zero.1 hh)
    exact C.four_cell_high hii (s5c2_ne_of hk3 hk4 (by decide)) hsg
      (Or.inr (Or.inl ⟨k3A, k4A⟩)) (s5c_card_rows_G C.P2) (s5c_card_rows_G C.P1)
      (fun k hk => hAG k (s5c_mem_rows.1 hk)) hGA hne hsum

/-- Hence if `T` meets a pair, it contains the whole pair, with equal leading coefficients (the
part concerning `B`). -/
theorem rev_T_closed_A (hG : C.P1.cols petG = C.P2.cols petG)
    (hB : C.P1.cols petA = C.P2.cols petD) (hC : C.P1.cols petD = C.P2.cols petA) :
    C.TClosed (C.P1.cols petA) := by
  intro hnd
  obtain ⟨j, hjT, hjA⟩ := Finset.not_disjoint_iff.1 hnd
  have hjmax : C.β j = vmax C.zv := (Finset.mem_filter.1 hjT).2
  have hc : 0 < C.P1.par := C.P1.hval
  have hlead := C.rev_top_B hG hB hC ⟨j, hjA, by linarith⟩
  refine ⟨fun j' hj' => ?_, hlead⟩
  have hv := val_eq_of_lead (C.zv_ne j) (C.zv_ne j') (hlead j hjA j' hj')
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv]; exact hjmax⟩

/-- The other end is analogous (the part concerning `C`, by swapping the tables). -/
theorem rev_T_closed_D (hG : C.P1.cols petG = C.P2.cols petG)
    (hB : C.P1.cols petA = C.P2.cols petD) (hC : C.P1.cols petD = C.P2.cols petA) :
    C.TClosed (C.P1.cols petD) := by
  have h := C.swap.rev_T_closed_A hG.symm hC.symm hB.symm
  rw [hC]
  exact h

/-- Entrywise inversion turns closedness of the highest support into closedness of the lowest
support (when the labels at both ends lie outside the triple). -/
theorem inv_TClosed {X : Finset (ZMod 7)} (hX : ∀ j ∈ X, C.P1.τ j ∉ petG ∧ C.P2.τ j ∉ petG)
    (h : C.inv.TClosed X) : C.LClosed X := by
  intro hnd
  rw [← C.inv_highSet] at hnd
  obtain ⟨hsub, hlead⟩ := h hnd
  refine ⟨by rw [← C.inv_highSet]; exact hsub, fun j hj j' hj' => ?_⟩
  have h1 := hlead j' hj' j hj
  rw [C.inv_z_eq (hX j hj).1 (hX j hj).2, C.inv_z_eq (hX j' hj').1 (hX j' hj').2, map_inv₀,
    map_inv₀, inv_div_inv] at h1
  exact h1

/-- After inversion the same holds for `L` (the part concerning `D₁`). -/
theorem rev_L_closed_D (hG : C.P1.cols petG = C.P2.cols petG)
    (hB : C.P1.cols petA = C.P2.cols petD) (hC : C.P1.cols petD = C.P2.cols petA) :
    C.LClosed (C.P1.cols petD) := by
  have hB' : C.inv.P1.cols petA = C.inv.P2.cols petD := by
    simp only [inv_P1, inv_P2, PetPar.inv_cols_A, PetPar.inv_cols_D]; exact hC
  have hC' : C.inv.P1.cols petD = C.inv.P2.cols petA := by
    simp only [inv_P1, inv_P2, PetPar.inv_cols_A, PetPar.inv_cols_D]; exact hB
  have h := C.inv.rev_T_closed_A (C.inv_hG hG) hB' hC'
  simp only [inv_P1, PetPar.inv_cols_A] at h
  refine C.inv_TClosed (fun j hj => ⟨notG_of_D (Finset.mem_filter.1 hj).2, ?_⟩) h
  rw [hC] at hj
  exact notG_of_A (Finset.mem_filter.1 hj).2

/-- After inversion the same holds for `L` (the part concerning `A₁`). -/
theorem rev_L_closed_A (hG : C.P1.cols petG = C.P2.cols petG)
    (hB : C.P1.cols petA = C.P2.cols petD) (hC : C.P1.cols petD = C.P2.cols petA) :
    C.LClosed (C.P1.cols petA) := by
  have hB' : C.inv.P1.cols petA = C.inv.P2.cols petD := by
    simp only [inv_P1, inv_P2, PetPar.inv_cols_A, PetPar.inv_cols_D]; exact hC
  have hC' : C.inv.P1.cols petD = C.inv.P2.cols petA := by
    simp only [inv_P1, inv_P2, PetPar.inv_cols_A, PetPar.inv_cols_D]; exact hB
  have h := C.inv.rev_T_closed_D (C.inv_hG hG) hB' hC'
  simp only [inv_P1, PetPar.inv_cols_D] at h
  refine C.inv_TClosed (fun j hj => ⟨notG_of_A (Finset.mem_filter.1 hj).2, ?_⟩) h
  rw [hB] at hj
  exact notG_of_D (Finset.mem_filter.1 hj).2

/-- §4 of part three: if `β` is not constant, `L, T` are disjoint, and after merging equal
directions in `(G, G)` there are at most five directions in total, all with nonzero coefficients (if
a pair occurs at one end, the whole pair occurs, and its merged weight is twice the leading
coefficient, which is nonzero). -/
theorem rev_five (hG : C.P1.cols petG = C.P2.cols petG)
    (hB : C.P1.cols petA = C.P2.cols petD) (hC : C.P1.cols petD = C.P2.cols petA)
    (hnc : vmin C.zv < vmax C.zv) (hTA : C.TClosed (C.P1.cols petA))
    (hTD : C.TClosed (C.P1.cols petD)) (hLA : C.LClosed (C.P1.cols petA))
    (hLD : C.LClosed (C.P1.cols petD)) : C.FiveHyp := by
  obtain ⟨hcls, hsame, hf, hs, hcard⟩ := s5c2_lab_struct C hG (Or.inr ⟨hB, hC⟩)
  have hdisj := s5c2_disj_LT hnc
  have mA : ∀ {j}, C.P1.τ j ∈ petA → j ∈ C.P1.cols petA := fun h => s5c_mem_cols.2 h
  have mD : ∀ {j}, C.P1.τ j ∈ petD → j ∈ C.P1.cols petD := fun h => s5c_mem_cols.2 h
  refine s5c2_five_of C hf hs hcard hnc ?_ ?_ ?_
  · obtain ⟨j, hj⟩ := exists_val_eq_vmin C.zv
    have hjL : j ∈ lowSet C.zv := s5c2_mem_lowSet.2 hj
    refine ⟨C.lab j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rcases s5c2_fib C hcls hsame j with ⟨-, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
    · rw [s5c2_wLow_single C e]; exact s5c2_lowVec_ne C.zv_ne hjL
    · obtain ⟨h1, h2⟩ := hLA (Finset.not_disjoint_iff.2 ⟨j, hjL, mA h⟩)
      exact s5c2_wLow_pair C e (s5c_card_cols_A C.P1) h1 h2
    · obtain ⟨h1, h2⟩ := hLD (Finset.not_disjoint_iff.2 ⟨j, hjL, mD h⟩)
      exact s5c2_wLow_pair C e (s5c_card_cols_D C.P1) h1 h2
  · obtain ⟨j, hj⟩ := exists_val_eq_vmax C.zv
    have hjT : j ∈ highSet C.zv := s5c2_mem_highSet.2 hj
    refine ⟨C.lab j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rcases s5c2_fib C hcls hsame j with ⟨-, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
    · rw [s5c2_wHigh_single C e]; exact s5c2_highVec_ne C.zv_ne hjT
    · obtain ⟨h1, h2⟩ := hTA (Finset.not_disjoint_iff.2 ⟨j, hjT, mA h⟩)
      exact s5c2_wHigh_pair C e (s5c_card_cols_A C.P1) h1 h2
    · obtain ⟨h1, h2⟩ := hTD (Finset.not_disjoint_iff.2 ⟨j, hjT, mD h⟩)
      exact s5c2_wHigh_pair C e (s5c_card_cols_D C.P1) h1 h2
  · intro j hj j' hj' e
    rcases hcls j j' e with e' | e' | e'
    · rw [e'] at hj; exact Finset.disjoint_left.1 hdisj hj hj'
    · have h1 := (hLA (Finset.not_disjoint_iff.2 ⟨j, hj, mA e'.1⟩)).1
      have h2 := (hTA (Finset.not_disjoint_iff.2 ⟨j', hj', mA e'.2⟩)).1
      exact Finset.disjoint_left.1 hdisj (h1 (mA e'.1)) (h2 (mA e'.1))
    · have h1 := (hLD (Finset.not_disjoint_iff.2 ⟨j, hj, mD e'.1⟩)).1
      have h2 := (hTD (Finset.not_disjoint_iff.2 ⟨j', hj', mD e'.2⟩)).1
      exact Finset.disjoint_left.1 hdisj (h1 (mD e'.1)) (h2 (mD e'.1))

/-- End of §4 of part three: if `c > d`, the highest supports of `(A, A)` and `(A, D)` are both `B`,
giving nonzero multiples of `E N₂⁻` and `E²` respectively, in total four columns with opposite
signs. -/
theorem rev_par_le (hG : C.P1.cols petG = C.P2.cols petG)
    (hB : C.P1.cols petA = C.P2.cols petD) (hC : C.P1.cols petD = C.P2.cols petA)
    (hβ : ∀ j j', C.β j = C.β j')
    (hlA : ∀ j ∈ C.P1.cols petA, ∀ j' ∈ C.P1.cols petA, ‖ι (C.z j') / ι (C.z j) - 1‖ < 1)
    (hlD : ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, ‖ι (C.z j') / ι (C.z j) - 1‖ < 1) :
    C.P1.par ≤ C.P2.par := by
  by_contra hlt
  push Not at hlt
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have tB : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hB j
    simpa only [s5c_mem_cols] using this
  obtain ⟨b1, hb1⟩ : ∃ a, C.P1.τ a = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨b2, hb2⟩ : ∃ a, C.P1.τ a = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have b1A : C.P1.τ b1 ∈ petA := by rw [hb1]; decide
  have b2A : C.P1.τ b2 ∈ petA := by rw [hb2]; decide
  have b1D := (tB b1).1 b1A
  have b2D := (tB b2).1 b2A
  have h12 : b1 ≠ b2 := fun e => by rw [e, hb2] at hb1; exact absurd hb1 (by decide)
  have hB1 : ∀ j, C.P1.τ j ∈ petA → j = b1 ∨ j = b2 := fun j hj => by
    rcases s5c2_A_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans hb1.symm)
    · right; exact C.P1.τ.injective (e.trans hb2.symm)
  obtain ⟨i, hi⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i', hi'⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hiA : C.P1.σ i ∈ petA := by rw [hi]; decide
  have hii' : i ≠ i' := s5c2_ne_of hi hi' (by decide)
  have hp : (C.P1.σ i ∈ petA ∧ C.P1.σ i' ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.σ i' ∈ petD) :=
    Or.inl ⟨hiA, by rw [hi']; decide⟩
  have hσ : C.P1.σ i ≠ C.P1.σ i' := by rw [hi, hi']; decide
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have pz0 : patZ (C.P1.σ i) (C.P1.τ b1) = patZ (C.P1.σ i) (C.P1.τ b2) :=
    s5c2_patZ_col (Or.inl ⟨b1A, b2A⟩)
  have pz1 : ∀ k, patZ (C.P2.σ k) (C.P2.τ b1) = patZ (C.P2.σ k) (C.P2.τ b2) := fun k =>
    s5c2_patZ_col (Or.inr (Or.inl ⟨b1D, b2D⟩))
  -- the `A` columns and the `D` columns: the highest layer is exactly `B = {b1, b2}`
  have hH : ∀ k, (C.P2.σ k ∈ petA ∨ C.P2.σ k ∈ petD) →
      highSet (C.term i k) ⊆ {b1, b2} ∧ b1 ∈ highSet (C.term i k) ∧ b2 ∈ highSet (C.term i k) := by
    intro k hk
    have hv12 : val (C.term i k b2) = val (C.term i k b1) := by
      rw [C.val_term, C.val_term, pz0, pz1 k, hβ b1 b2]
    have out : ∀ j ∉ ({b1, b2} : Finset (ZMod 7)), val (C.term i k j) < val (C.term i k b1) := by
      intro j hj
      have hjA : C.P1.τ j ∉ petA := fun h => by rcases hB1 j h with e | e <;> simp [e] at hj
      have hjD : C.P2.τ j ∉ petD := fun h => hjA ((tB j).2 h)
      rw [C.val_term, C.val_term, s5c2_pA0 hiA hjA, s5c2_pAA hiA b1A, hβ j b1]
      rcases hk with hk | hk
      · rw [s5c2_pA0 hk (s5c2_D_notA b1D)]
        have : (patZ (C.P2.σ k) (C.P2.τ j) : ℝ) ≤ 1 := by
          rw [s5c2_patZ_eq]; split_ifs <;> norm_num
        nlinarith
      · rw [s5c2_pDD hk b1D, s5c2_pD0 hk hjD]
        linarith
    obtain ⟨h1, h2⟩ := s5c2_top (x := C.term i k) (S := {b1, b2}) (a := b1)
      (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with e | e <;> rw [e]
        rw [hv12]) out
    exact ⟨h1, h2, s5c2_mem_highSet.2 (hv12 ▸ s5c2_mem_highSet.1 h2)⟩
  have hr : red (C.zv b1 / C.zv b2) = 1 :=
    (s5c2_red_of_lead (hlA b2 (s5c_mem_cols.2 b2A) b1 (s5c_mem_cols.2 b1A))).2
  have e1 : C.P1.coef i b2 = -1 * C.P1.coef i b1 := by
    unfold PetPar.coef
    exact s5c2_coef_Ec _ (Or.inl ⟨hiA, b1A, b2A⟩) (C.P1.τ.injective.ne h12)
  have hc0 := inv_ne_zero (s5c_coef1_ne C i b1)
  have F2 : ∀ k, (C.P2.σ k ∈ petA ∨ C.P2.σ k ∈ petD) → C.highF i k =
      (C.P1.coef i b1)⁻¹ * highVec (C.term i k) b1 *
        ((C.P2.coef k b1)⁻¹ - (C.P2.coef k b2)⁻¹) := by
    intro k hk
    obtain ⟨hS, m1, m2⟩ := hH k hk
    rw [s5c2_highF_sub C hS, Finset.sum_pair h12, e1,
      s5c2_highVec_ratio (C.term_ne i k) m1 m2, s5c2_term_div C pz0 (pz1 k), hr]
    simp only [mul_inv, inv_neg, inv_one]
    ring
  have R : ∀ k, (C.P2.σ k ∈ petA ∨ C.P2.σ k ∈ petD) → C.P2.coef k b1 ≠ C.P2.coef k b2 →
      C.RowEq i i' k (-1) := by
    intro k hk hne
    obtain ⟨hS, m1, -⟩ := hH k hk
    refine s5c2_row_neg_high C hp hσ (fun j hj => ?_) ?_
    · have := hS hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e <;> rw [e]
      · exact Or.inl ⟨hiA, b1A⟩
      · exact Or.inl ⟨hiA, b2A⟩
    · rw [F2 k hk]
      refine mul_ne_zero (mul_ne_zero hc0 (s5c2_highVec_ne (C.term_ne i k) m1)) fun h => hne ?_
      exact inv_inj.1 (sub_eq_zero.1 h)
  have t12 : C.P2.τ b1 ≠ C.P2.τ b2 := C.P2.τ.injective.ne h12
  have nA : ∀ k, C.P2.σ k ∈ petA → C.P2.coef k b1 ≠ C.P2.coef k b2 := fun k hk =>
    s5c_coef_AD_ne C.P2.ρ_cube hk b1D b2D t12
  have nD : ∀ k, C.P2.σ k ∈ petD → C.P2.coef k b1 ≠ C.P2.coef k b2 := fun k hk h => by
    have e : C.P2.coef k b2 = -1 * C.P2.coef k b1 := by
      unfold PetPar.coef
      exact s5c2_coef_Ec _ (Or.inr ⟨hk, b1D, b2D⟩) t12
    rw [e] at h
    have h2 : (2 : k7) * C.P2.coef k b1 = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h' | h'
    · exact s5c_k7_two_ne' h'
    · exact s5c_coef2_ne C k b1 h'
  have a3 : C.P2.σ k3 ∈ petA := by rw [hk3]; decide
  have a4 : C.P2.σ k4 ∈ petA := by rw [hk4]; decide
  have d5 : C.P2.σ k5 ∈ petD := by rw [hk5]; decide
  have d6 : C.P2.σ k6 ∈ petD := by rw [hk6]; decide
  exact C.s5c2_four_σ hii' hm1 hk3 hk4 hk5 hk6 (by decide)
    (R k3 (Or.inl a3) (nA k3 a3)) (R k4 (Or.inl a4) (nA k4 a4))
    (R k5 (Or.inr d5) (nD k5 d5)) (R k6 (Or.inr d6) (nD k6 d6))

/-- **Conclusion for coincidence in reversed order** (§4 of part three): `β` is constant (otherwise
§5 applies), the leading coefficients on each pair are equal, and `c = d`. -/
theorem reverse_data (hG : C.P1.cols petG = C.P2.cols petG)
    (hB : C.P1.cols petA = C.P2.cols petD) (hC : C.P1.cols petD = C.P2.cols petA) :
    C.RevData := by
  have hTA := C.rev_T_closed_A hG hB hC
  have hTD := C.rev_T_closed_D hG hB hC
  have hLA := C.rev_L_closed_A hG hB hC
  have hLD := C.rev_L_closed_D hG hB hC
  have hβ : ∀ j j', C.β j = C.β j' := by
    by_contra hne
    push Not at hne
    obtain ⟨j, j', hjj'⟩ := hne
    have hnc : vmin C.zv < vmax C.zv := by
      rcases lt_or_gt_of_ne hjj' with h | h
      · linarith [C.vmin_le_β j, C.β_le_vmax j']
      · linarith [C.vmin_le_β j', C.β_le_vmax j]
    exact C.five_false (C.rev_five hG hB hC hnc hTA hTD hLA hLD)
  obtain ⟨j₀, hj₀⟩ := exists_val_eq_vmax C.zv
  have hT : ∀ j, j ∈ highSet C.zv := fun j =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← hj₀]; exact hβ j j₀⟩
  have hndA : ¬ Disjoint (highSet C.zv) (C.P1.cols petA) := fun hd =>
    Finset.disjoint_left.1 hd (hT (C.P1.τ.symm 3)) (by simp [PetPar.cols, petA])
  have hndD : ¬ Disjoint (highSet C.zv) (C.P1.cols petD) := fun hd =>
    Finset.disjoint_left.1 hd (hT (C.P1.τ.symm 5)) (by simp [PetPar.cols, petD])
  have hlA := (hTA hndA).2
  have hlD := (hTD hndD).2
  have hp1 := C.rev_par_le hG hB hC hβ hlA hlD
  have hp2 := C.swap.rev_par_le hG.symm hC.symm hB.symm hβ
    (by rw [swap_P1, ← hC]; exact hlD) (by rw [swap_P1, ← hB]; exact hlA)
  exact ⟨hB, hC, le_antisymm hp1 hp2, hβ, hlA, hlD⟩

/-- **Uniform restrictions for a common triple** (the proposition of part three of the four-base
note). -/
theorem same_triple (hG : C.P1.cols petG = C.P2.cols petG) : C.RevData := by
  rcases C.pair_cases hG with ⟨aa, ad, da, dd, hI⟩ | ⟨hA, hD⟩ | ⟨hB, hC⟩
  · exact (C.interleaved_false hG hI).elim
  · exact (C.same_order_false hG hA hD).elim
  · exact C.reverse_data hG hB hC

end VConf

/-! ## 6. The reversed case at a mixed vertex (part four of the four-base note,
`notes/reverse-mixed.md`)

**Proposition**: if the two tables at the common endpoint have `ρ` equal to four and two
respectively (mixed orientation), then the two triples are distinct. -/

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` on the triple. -/
def cyc3 (g : ZMod 7) : ZMod 7 := if g = 0 then 1 else if g = 1 then 2 else if g = 2 then 0 else g

/-- The relative permutation on the common triple is a 3-cycle (an even permutation): in part four
of the four-base note "`k` is a nonzero multiple of `h⁻`", in part five "`p = λh`" (for `ρ = 4`,
`h = (4, 2, 1)` is multiplied by four under the 3-cycle). -/
def GEven (τ1 τ2 : Equiv.Perm (ZMod 7)) : Prop :=
  ∃ n : ℕ, n < 3 ∧ ∀ g ∈ petG, τ2 (τ1.symm g) = cyc3^[n] g

/-- §2 of part four of the four-base note: if inversion and transposition were used at the end of
§1, `Π` is replaced by its inverse, and the same reversed relation persists (`invPerm` is the
transposition `(0 1)` on `G`, which conjugates the 3-cycle to its inverse; finite check). -/
theorem gEven_dual {τ1 τ2 : Equiv.Perm (ZMod 7)} (h : GEven τ1 τ2) :
    GEven (τ2.trans invPerm) (τ1.trans invPerm) := by
  obtain ⟨n, hn, hg⟩ := h
  refine ⟨n, hn, fun g hgG => ?_⟩
  have key1 : ∀ n ∈ Finset.range 3, ∀ g ∈ petG, cyc3^[n] (cyc3^[(3 - n) % 3] g) = g := by
    decide
  have key2 : ∀ n ∈ Finset.range 3, ∀ g ∈ petG, cyc3^[(3 - n) % 3] g ∈ petG := by decide
  have key3 : ∀ n ∈ Finset.range 3, ∀ g ∈ petG,
      invPerm (cyc3^[(3 - n) % 3] (invPerm.symm g)) = cyc3^[n] g := by decide
  have hn' : n ∈ Finset.range 3 := Finset.mem_range.2 hn
  have hg'G : invPerm.symm g ∈ petG := by
    rw [← invPerm_mem_G, Equiv.apply_symm_apply]; exact hgG
  have hhG := key2 n hn' _ hg'G
  have e1 : τ2 (τ1.symm (cyc3^[(3 - n) % 3] (invPerm.symm g))) = invPerm.symm g := by
    rw [hg _ hhG]; exact key1 n hn' _ hg'G
  have e2' : τ2.symm (invPerm.symm g) = τ1.symm (cyc3^[(3 - n) % 3] (invPerm.symm g)) :=
    (Equiv.symm_apply_eq τ2).2 e1.symm
  have e2 : τ1 (τ2.symm (invPerm.symm g)) = cyc3^[(3 - n) % 3] (invPerm.symm g) := by
    rw [e2', Equiv.apply_symm_apply]
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply]
  rw [e2]
  exact key3 n hn' g hgG

/-- The 3-cycle permutation `0 ↦ 1 ↦ 2 ↦ 0` on the triple (auxiliary for `align_odd`). -/
private def s5c4_cE : Equiv.Perm (ZMod 7) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Row factors of the 3-cycle symmetry: `s` on the first five rows, one on the `D` rows. -/
private noncomputable def s5c4_cA (s : ℂ) (m : ZMod 7) : ℂ :=
  if m = 5 then 1 else if m = 6 then 1 else s

/-- Column factors of the 3-cycle symmetry: `s²` on the `D` columns, one elsewhere. -/
private noncomputable def s5c4_cC (s : ℂ) (l : ZMod 7) : ℂ :=
  if l = 5 then s ^ 2 else if l = 6 then s ^ 2 else 1

private theorem s5c4_g56 {s x V : ℂ} (hs3 : s ^ 3 = 1) (hV : V = -x) (hVi : V⁻¹ = -x⁻¹) (m l : ZMod 7) :
    petrescuMat s x m (Equiv.swap (5:ZMod 7) 6 l) = petrescuMat s V (Equiv.swap (3:ZMod 7) 4 m) l := by
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by revert m; decide
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by revert l; decide
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 0 = -1 from rfl, show petrescuMat s V 0 0 = -1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 1 = s from rfl, show petrescuMat s V 0 1 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 2 = 1 from rfl, show petrescuMat s V 0 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 3 = s from rfl, show petrescuMat s V 0 3 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 4 = s from rfl, show petrescuMat s V 0 4 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 6 = 1 from rfl, show petrescuMat s V 0 5 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 5 = 1 from rfl, show petrescuMat s V 0 6 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 0 = s from rfl, show petrescuMat s V 1 0 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 1 = -s from rfl, show petrescuMat s V 1 1 = -s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 2 = s ^ 2 from rfl, show petrescuMat s V 1 2 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 3 = s ^ 2 from rfl, show petrescuMat s V 1 3 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 4 = s ^ 2 from rfl, show petrescuMat s V 1 4 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 6 = 1 from rfl, show petrescuMat s V 1 5 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 5 = 1 from rfl, show petrescuMat s V 1 6 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 0 = 1 from rfl, show petrescuMat s V 2 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 1 = s ^ 2 from rfl, show petrescuMat s V 2 1 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 2 = -s ^ 2 from rfl, show petrescuMat s V 2 2 = -s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 3 = 1 from rfl, show petrescuMat s V 2 3 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 4 = 1 from rfl, show petrescuMat s V 2 4 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 6 = 1 from rfl, show petrescuMat s V 2 5 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 5 = 1 from rfl, show petrescuMat s V 2 6 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show petrescuMat s x 3 0 = s from rfl, show petrescuMat s V 4 0 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show petrescuMat s x 3 1 = s ^ 2 from rfl, show petrescuMat s V 4 1 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show petrescuMat s x 3 2 = 1 from rfl, show petrescuMat s V 4 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show petrescuMat s x 3 3 = x from rfl, show petrescuMat s V 4 3 = -V from rfl]
    all_goals (rw [hV]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show petrescuMat s x 3 4 = -x from rfl, show petrescuMat s V 4 4 = V from rfl]
    all_goals (rw [hV]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show petrescuMat s x 3 6 = s from rfl, show petrescuMat s V 4 5 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show petrescuMat s x 3 5 = s ^ 2 from rfl, show petrescuMat s V 4 6 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show petrescuMat s x 4 0 = s from rfl, show petrescuMat s V 3 0 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show petrescuMat s x 4 1 = s ^ 2 from rfl, show petrescuMat s V 3 1 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show petrescuMat s x 4 2 = 1 from rfl, show petrescuMat s V 3 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show petrescuMat s x 4 3 = -x from rfl, show petrescuMat s V 3 3 = V from rfl]
    all_goals (rw [hV]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show petrescuMat s x 4 4 = x from rfl, show petrescuMat s V 3 4 = -V from rfl]
    all_goals (rw [hV]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show petrescuMat s x 4 6 = s ^ 2 from rfl, show petrescuMat s V 3 5 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show petrescuMat s x 4 5 = s from rfl, show petrescuMat s V 3 6 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 0 = 1 from rfl, show petrescuMat s V 5 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 1 = 1 from rfl, show petrescuMat s V 5 1 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 2 = 1 from rfl, show petrescuMat s V 5 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 3 = s ^ 2 from rfl, show petrescuMat s V 5 3 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 4 = s from rfl, show petrescuMat s V 5 4 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 6 = -x⁻¹ from rfl, show petrescuMat s V 5 5 = V⁻¹ from rfl]
    all_goals (rw [hVi]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 5 = x⁻¹ from rfl, show petrescuMat s V 5 6 = -V⁻¹ from rfl]
    all_goals (rw [hVi]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 0 = 1 from rfl, show petrescuMat s V 6 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 1 = 1 from rfl, show petrescuMat s V 6 1 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 2 = 1 from rfl, show petrescuMat s V 6 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 3 = s from rfl, show petrescuMat s V 6 3 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 4 = s ^ 2 from rfl, show petrescuMat s V 6 4 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 6 = x⁻¹ from rfl, show petrescuMat s V 6 5 = -V⁻¹ from rfl]
    all_goals (rw [hVi]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 5 = -x⁻¹ from rfl, show petrescuMat s V 6 6 = V⁻¹ from rfl]
    all_goals (rw [hVi]; try linear_combination 0 * hs3)

private theorem s5c4_g34 {s x V : ℂ} (hs3 : s ^ 3 = 1) (hV : V = -x) (hVi : V⁻¹ = -x⁻¹) (m l : ZMod 7) :
    petrescuMat s x m (Equiv.swap (3:ZMod 7) 4 l) = petrescuMat s V (Equiv.swap (5:ZMod 7) 6 m) l := by
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by revert m; decide
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by revert l; decide
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 0 = -1 from rfl, show petrescuMat s V 0 0 = -1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 1 = s from rfl, show petrescuMat s V 0 1 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 2 = 1 from rfl, show petrescuMat s V 0 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 4 = s from rfl, show petrescuMat s V 0 3 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 3 = s from rfl, show petrescuMat s V 0 4 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 5 = 1 from rfl, show petrescuMat s V 0 5 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show Equiv.swap (5:ZMod 7) 6 (0:ZMod 7) = 0 from (by decide), show petrescuMat s x 0 6 = 1 from rfl, show petrescuMat s V 0 6 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 0 = s from rfl, show petrescuMat s V 1 0 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 1 = -s from rfl, show petrescuMat s V 1 1 = -s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 2 = s ^ 2 from rfl, show petrescuMat s V 1 2 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 4 = s ^ 2 from rfl, show petrescuMat s V 1 3 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 3 = s ^ 2 from rfl, show petrescuMat s V 1 4 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 5 = 1 from rfl, show petrescuMat s V 1 5 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show Equiv.swap (5:ZMod 7) 6 (1:ZMod 7) = 1 from (by decide), show petrescuMat s x 1 6 = 1 from rfl, show petrescuMat s V 1 6 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 0 = 1 from rfl, show petrescuMat s V 2 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 1 = s ^ 2 from rfl, show petrescuMat s V 2 1 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 2 = -s ^ 2 from rfl, show petrescuMat s V 2 2 = -s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 4 = 1 from rfl, show petrescuMat s V 2 3 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 3 = 1 from rfl, show petrescuMat s V 2 4 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 5 = 1 from rfl, show petrescuMat s V 2 5 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show Equiv.swap (5:ZMod 7) 6 (2:ZMod 7) = 2 from (by decide), show petrescuMat s x 2 6 = 1 from rfl, show petrescuMat s V 2 6 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 0 = s from rfl, show petrescuMat s V 3 0 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 1 = s ^ 2 from rfl, show petrescuMat s V 3 1 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 2 = 1 from rfl, show petrescuMat s V 3 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 4 = -x from rfl, show petrescuMat s V 3 3 = V from rfl]
    all_goals (rw [hV]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 3 = x from rfl, show petrescuMat s V 3 4 = -V from rfl]
    all_goals (rw [hV]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 5 = s ^ 2 from rfl, show petrescuMat s V 3 5 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show Equiv.swap (5:ZMod 7) 6 (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 6 = s from rfl, show petrescuMat s V 3 6 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 0 = s from rfl, show petrescuMat s V 4 0 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 1 = s ^ 2 from rfl, show petrescuMat s V 4 1 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 2 = 1 from rfl, show petrescuMat s V 4 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 4 = x from rfl, show petrescuMat s V 4 3 = -V from rfl]
    all_goals (rw [hV]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 3 = -x from rfl, show petrescuMat s V 4 4 = V from rfl]
    all_goals (rw [hV]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 5 = s from rfl, show petrescuMat s V 4 5 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show Equiv.swap (5:ZMod 7) 6 (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 6 = s ^ 2 from rfl, show petrescuMat s V 4 6 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show petrescuMat s x 5 0 = 1 from rfl, show petrescuMat s V 6 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show petrescuMat s x 5 1 = 1 from rfl, show petrescuMat s V 6 1 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show petrescuMat s x 5 2 = 1 from rfl, show petrescuMat s V 6 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show petrescuMat s x 5 4 = s from rfl, show petrescuMat s V 6 3 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show petrescuMat s x 5 3 = s ^ 2 from rfl, show petrescuMat s V 6 4 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show petrescuMat s x 5 5 = x⁻¹ from rfl, show petrescuMat s V 6 5 = -V⁻¹ from rfl]
    all_goals (rw [hVi]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show Equiv.swap (5:ZMod 7) 6 (5:ZMod 7) = 6 from (by decide), show petrescuMat s x 5 6 = -x⁻¹ from rfl, show petrescuMat s V 6 6 = V⁻¹ from rfl]
    all_goals (rw [hVi]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (0:ZMod 7) = 0 from (by decide), show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show petrescuMat s x 6 0 = 1 from rfl, show petrescuMat s V 5 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (1:ZMod 7) = 1 from (by decide), show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show petrescuMat s x 6 1 = 1 from rfl, show petrescuMat s V 5 1 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (2:ZMod 7) = 2 from (by decide), show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show petrescuMat s x 6 2 = 1 from rfl, show petrescuMat s V 5 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (3:ZMod 7) = 4 from (by decide), show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show petrescuMat s x 6 4 = s ^ 2 from rfl, show petrescuMat s V 5 3 = s ^ 2 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (4:ZMod 7) = 3 from (by decide), show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show petrescuMat s x 6 3 = s from rfl, show petrescuMat s V 5 4 = s from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (5:ZMod 7) = 5 from (by decide), show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show petrescuMat s x 6 5 = -x⁻¹ from rfl, show petrescuMat s V 5 5 = V⁻¹ from rfl]
    all_goals (rw [hVi]; try linear_combination 0 * hs3)
  · rw [show Equiv.swap (3:ZMod 7) 4 (6:ZMod 7) = 6 from (by decide), show Equiv.swap (5:ZMod 7) 6 (6:ZMod 7) = 5 from (by decide), show petrescuMat s x 6 6 = x⁻¹ from rfl, show petrescuMat s V 5 6 = -V⁻¹ from rfl]
    all_goals (rw [hVi]; try linear_combination 0 * hs3)

private theorem s5c4_gc {s x V : ℂ} (hs3 : s ^ 3 = 1) (hV : V = x * s ^ 2) (hVi : V⁻¹ = x⁻¹ * s) (m l : ZMod 7) :
    petrescuMat s x m (s5c4_cE l) = s5c4_cA s m * s5c4_cC s l * petrescuMat s V (s5c4_cE.symm m) l := by
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by revert m; decide
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by revert l; decide
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show s5c4_cE (0:ZMod 7) = 1 from (by decide), show s5c4_cE.symm (0:ZMod 7) = 2 from (by decide), show petrescuMat s x 0 1 = s from rfl, show petrescuMat s V 2 0 = 1 from rfl, show s5c4_cA s 0 = s from rfl, show s5c4_cC s 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (1:ZMod 7) = 2 from (by decide), show s5c4_cE.symm (0:ZMod 7) = 2 from (by decide), show petrescuMat s x 0 2 = 1 from rfl, show petrescuMat s V 2 1 = s ^ 2 from rfl, show s5c4_cA s 0 = s from rfl, show s5c4_cC s 1 = 1 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (2:ZMod 7) = 0 from (by decide), show s5c4_cE.symm (0:ZMod 7) = 2 from (by decide), show petrescuMat s x 0 0 = -1 from rfl, show petrescuMat s V 2 2 = -s ^ 2 from rfl, show s5c4_cA s 0 = s from rfl, show s5c4_cC s 2 = 1 from rfl]
    all_goals (linear_combination (1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (3:ZMod 7) = 3 from (by decide), show s5c4_cE.symm (0:ZMod 7) = 2 from (by decide), show petrescuMat s x 0 3 = s from rfl, show petrescuMat s V 2 3 = 1 from rfl, show s5c4_cA s 0 = s from rfl, show s5c4_cC s 3 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (4:ZMod 7) = 4 from (by decide), show s5c4_cE.symm (0:ZMod 7) = 2 from (by decide), show petrescuMat s x 0 4 = s from rfl, show petrescuMat s V 2 4 = 1 from rfl, show s5c4_cA s 0 = s from rfl, show s5c4_cC s 4 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (5:ZMod 7) = 5 from (by decide), show s5c4_cE.symm (0:ZMod 7) = 2 from (by decide), show petrescuMat s x 0 5 = 1 from rfl, show petrescuMat s V 2 5 = 1 from rfl, show s5c4_cA s 0 = s from rfl, show s5c4_cC s 5 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (6:ZMod 7) = 6 from (by decide), show s5c4_cE.symm (0:ZMod 7) = 2 from (by decide), show petrescuMat s x 0 6 = 1 from rfl, show petrescuMat s V 2 6 = 1 from rfl, show s5c4_cA s 0 = s from rfl, show s5c4_cC s 6 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (0:ZMod 7) = 1 from (by decide), show s5c4_cE.symm (1:ZMod 7) = 0 from (by decide), show petrescuMat s x 1 1 = -s from rfl, show petrescuMat s V 0 0 = -1 from rfl, show s5c4_cA s 1 = s from rfl, show s5c4_cC s 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (1:ZMod 7) = 2 from (by decide), show s5c4_cE.symm (1:ZMod 7) = 0 from (by decide), show petrescuMat s x 1 2 = s ^ 2 from rfl, show petrescuMat s V 0 1 = s from rfl, show s5c4_cA s 1 = s from rfl, show s5c4_cC s 1 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (2:ZMod 7) = 0 from (by decide), show s5c4_cE.symm (1:ZMod 7) = 0 from (by decide), show petrescuMat s x 1 0 = s from rfl, show petrescuMat s V 0 2 = 1 from rfl, show s5c4_cA s 1 = s from rfl, show s5c4_cC s 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (3:ZMod 7) = 3 from (by decide), show s5c4_cE.symm (1:ZMod 7) = 0 from (by decide), show petrescuMat s x 1 3 = s ^ 2 from rfl, show petrescuMat s V 0 3 = s from rfl, show s5c4_cA s 1 = s from rfl, show s5c4_cC s 3 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (4:ZMod 7) = 4 from (by decide), show s5c4_cE.symm (1:ZMod 7) = 0 from (by decide), show petrescuMat s x 1 4 = s ^ 2 from rfl, show petrescuMat s V 0 4 = s from rfl, show s5c4_cA s 1 = s from rfl, show s5c4_cC s 4 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (5:ZMod 7) = 5 from (by decide), show s5c4_cE.symm (1:ZMod 7) = 0 from (by decide), show petrescuMat s x 1 5 = 1 from rfl, show petrescuMat s V 0 5 = 1 from rfl, show s5c4_cA s 1 = s from rfl, show s5c4_cC s 5 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (6:ZMod 7) = 6 from (by decide), show s5c4_cE.symm (1:ZMod 7) = 0 from (by decide), show petrescuMat s x 1 6 = 1 from rfl, show petrescuMat s V 0 6 = 1 from rfl, show s5c4_cA s 1 = s from rfl, show s5c4_cC s 6 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (0:ZMod 7) = 1 from (by decide), show s5c4_cE.symm (2:ZMod 7) = 1 from (by decide), show petrescuMat s x 2 1 = s ^ 2 from rfl, show petrescuMat s V 1 0 = s from rfl, show s5c4_cA s 2 = s from rfl, show s5c4_cC s 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (1:ZMod 7) = 2 from (by decide), show s5c4_cE.symm (2:ZMod 7) = 1 from (by decide), show petrescuMat s x 2 2 = -s ^ 2 from rfl, show petrescuMat s V 1 1 = -s from rfl, show s5c4_cA s 2 = s from rfl, show s5c4_cC s 1 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (2:ZMod 7) = 0 from (by decide), show s5c4_cE.symm (2:ZMod 7) = 1 from (by decide), show petrescuMat s x 2 0 = 1 from rfl, show petrescuMat s V 1 2 = s ^ 2 from rfl, show s5c4_cA s 2 = s from rfl, show s5c4_cC s 2 = 1 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (3:ZMod 7) = 3 from (by decide), show s5c4_cE.symm (2:ZMod 7) = 1 from (by decide), show petrescuMat s x 2 3 = 1 from rfl, show petrescuMat s V 1 3 = s ^ 2 from rfl, show s5c4_cA s 2 = s from rfl, show s5c4_cC s 3 = 1 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (4:ZMod 7) = 4 from (by decide), show s5c4_cE.symm (2:ZMod 7) = 1 from (by decide), show petrescuMat s x 2 4 = 1 from rfl, show petrescuMat s V 1 4 = s ^ 2 from rfl, show s5c4_cA s 2 = s from rfl, show s5c4_cC s 4 = 1 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (5:ZMod 7) = 5 from (by decide), show s5c4_cE.symm (2:ZMod 7) = 1 from (by decide), show petrescuMat s x 2 5 = 1 from rfl, show petrescuMat s V 1 5 = 1 from rfl, show s5c4_cA s 2 = s from rfl, show s5c4_cC s 5 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (6:ZMod 7) = 6 from (by decide), show s5c4_cE.symm (2:ZMod 7) = 1 from (by decide), show petrescuMat s x 2 6 = 1 from rfl, show petrescuMat s V 1 6 = 1 from rfl, show s5c4_cA s 2 = s from rfl, show s5c4_cC s 6 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (0:ZMod 7) = 1 from (by decide), show s5c4_cE.symm (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 1 = s ^ 2 from rfl, show petrescuMat s V 3 0 = s from rfl, show s5c4_cA s 3 = s from rfl, show s5c4_cC s 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (1:ZMod 7) = 2 from (by decide), show s5c4_cE.symm (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 2 = 1 from rfl, show petrescuMat s V 3 1 = s ^ 2 from rfl, show s5c4_cA s 3 = s from rfl, show s5c4_cC s 1 = 1 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (2:ZMod 7) = 0 from (by decide), show s5c4_cE.symm (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 0 = s from rfl, show petrescuMat s V 3 2 = 1 from rfl, show s5c4_cA s 3 = s from rfl, show s5c4_cC s 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (3:ZMod 7) = 3 from (by decide), show s5c4_cE.symm (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 3 = x from rfl, show petrescuMat s V 3 3 = V from rfl, show s5c4_cA s 3 = s from rfl, show s5c4_cC s 3 = 1 from rfl]
    all_goals (rw [hV]; try linear_combination (-1) * x * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (4:ZMod 7) = 4 from (by decide), show s5c4_cE.symm (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 4 = -x from rfl, show petrescuMat s V 3 4 = -V from rfl, show s5c4_cA s 3 = s from rfl, show s5c4_cC s 4 = 1 from rfl]
    all_goals (rw [hV]; try linear_combination (1) * x * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (5:ZMod 7) = 5 from (by decide), show s5c4_cE.symm (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 5 = s ^ 2 from rfl, show petrescuMat s V 3 5 = s ^ 2 from rfl, show s5c4_cA s 3 = s from rfl, show s5c4_cC s 5 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 2 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (6:ZMod 7) = 6 from (by decide), show s5c4_cE.symm (3:ZMod 7) = 3 from (by decide), show petrescuMat s x 3 6 = s from rfl, show petrescuMat s V 3 6 = s from rfl, show s5c4_cA s 3 = s from rfl, show s5c4_cC s 6 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 1 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (0:ZMod 7) = 1 from (by decide), show s5c4_cE.symm (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 1 = s ^ 2 from rfl, show petrescuMat s V 4 0 = s from rfl, show s5c4_cA s 4 = s from rfl, show s5c4_cC s 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (1:ZMod 7) = 2 from (by decide), show s5c4_cE.symm (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 2 = 1 from rfl, show petrescuMat s V 4 1 = s ^ 2 from rfl, show s5c4_cA s 4 = s from rfl, show s5c4_cC s 1 = 1 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (2:ZMod 7) = 0 from (by decide), show s5c4_cE.symm (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 0 = s from rfl, show petrescuMat s V 4 2 = 1 from rfl, show s5c4_cA s 4 = s from rfl, show s5c4_cC s 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (3:ZMod 7) = 3 from (by decide), show s5c4_cE.symm (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 3 = -x from rfl, show petrescuMat s V 4 3 = -V from rfl, show s5c4_cA s 4 = s from rfl, show s5c4_cC s 3 = 1 from rfl]
    all_goals (rw [hV]; try linear_combination (1) * x * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (4:ZMod 7) = 4 from (by decide), show s5c4_cE.symm (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 4 = x from rfl, show petrescuMat s V 4 4 = V from rfl, show s5c4_cA s 4 = s from rfl, show s5c4_cC s 4 = 1 from rfl]
    all_goals (rw [hV]; try linear_combination (-1) * x * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (5:ZMod 7) = 5 from (by decide), show s5c4_cE.symm (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 5 = s from rfl, show petrescuMat s V 4 5 = s from rfl, show s5c4_cA s 4 = s from rfl, show s5c4_cC s 5 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 1 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (6:ZMod 7) = 6 from (by decide), show s5c4_cE.symm (4:ZMod 7) = 4 from (by decide), show petrescuMat s x 4 6 = s ^ 2 from rfl, show petrescuMat s V 4 6 = s ^ 2 from rfl, show s5c4_cA s 4 = s from rfl, show s5c4_cC s 6 = s ^ 2 from rfl]
    all_goals (linear_combination (-1) * 1 * s ^ 2 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (0:ZMod 7) = 1 from (by decide), show s5c4_cE.symm (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 1 = 1 from rfl, show petrescuMat s V 5 0 = 1 from rfl, show s5c4_cA s 5 = 1 from rfl, show s5c4_cC s 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (1:ZMod 7) = 2 from (by decide), show s5c4_cE.symm (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 2 = 1 from rfl, show petrescuMat s V 5 1 = 1 from rfl, show s5c4_cA s 5 = 1 from rfl, show s5c4_cC s 1 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (2:ZMod 7) = 0 from (by decide), show s5c4_cE.symm (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 0 = 1 from rfl, show petrescuMat s V 5 2 = 1 from rfl, show s5c4_cA s 5 = 1 from rfl, show s5c4_cC s 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (3:ZMod 7) = 3 from (by decide), show s5c4_cE.symm (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 3 = s ^ 2 from rfl, show petrescuMat s V 5 3 = s ^ 2 from rfl, show s5c4_cA s 5 = 1 from rfl, show s5c4_cC s 3 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (4:ZMod 7) = 4 from (by decide), show s5c4_cE.symm (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 4 = s from rfl, show petrescuMat s V 5 4 = s from rfl, show s5c4_cA s 5 = 1 from rfl, show s5c4_cC s 4 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (5:ZMod 7) = 5 from (by decide), show s5c4_cE.symm (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 5 = x⁻¹ from rfl, show petrescuMat s V 5 5 = V⁻¹ from rfl, show s5c4_cA s 5 = 1 from rfl, show s5c4_cC s 5 = s ^ 2 from rfl]
    all_goals (rw [hVi]; try linear_combination (-1) * x⁻¹ * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (6:ZMod 7) = 6 from (by decide), show s5c4_cE.symm (5:ZMod 7) = 5 from (by decide), show petrescuMat s x 5 6 = -x⁻¹ from rfl, show petrescuMat s V 5 6 = -V⁻¹ from rfl, show s5c4_cA s 5 = 1 from rfl, show s5c4_cC s 6 = s ^ 2 from rfl]
    all_goals (rw [hVi]; try linear_combination (1) * x⁻¹ * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (0:ZMod 7) = 1 from (by decide), show s5c4_cE.symm (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 1 = 1 from rfl, show petrescuMat s V 6 0 = 1 from rfl, show s5c4_cA s 6 = 1 from rfl, show s5c4_cC s 0 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (1:ZMod 7) = 2 from (by decide), show s5c4_cE.symm (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 2 = 1 from rfl, show petrescuMat s V 6 1 = 1 from rfl, show s5c4_cA s 6 = 1 from rfl, show s5c4_cC s 1 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (2:ZMod 7) = 0 from (by decide), show s5c4_cE.symm (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 0 = 1 from rfl, show petrescuMat s V 6 2 = 1 from rfl, show s5c4_cA s 6 = 1 from rfl, show s5c4_cC s 2 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (3:ZMod 7) = 3 from (by decide), show s5c4_cE.symm (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 3 = s from rfl, show petrescuMat s V 6 3 = s from rfl, show s5c4_cA s 6 = 1 from rfl, show s5c4_cC s 3 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (4:ZMod 7) = 4 from (by decide), show s5c4_cE.symm (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 4 = s ^ 2 from rfl, show petrescuMat s V 6 4 = s ^ 2 from rfl, show s5c4_cA s 6 = 1 from rfl, show s5c4_cC s 4 = 1 from rfl]
    all_goals (linear_combination 0 * hs3)
  · rw [show s5c4_cE (5:ZMod 7) = 5 from (by decide), show s5c4_cE.symm (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 5 = -x⁻¹ from rfl, show petrescuMat s V 6 5 = -V⁻¹ from rfl, show s5c4_cA s 6 = 1 from rfl, show s5c4_cC s 5 = s ^ 2 from rfl]
    all_goals (rw [hVi]; try linear_combination (1) * x⁻¹ * s ^ 0 * (s ^ 0) * hs3)
  · rw [show s5c4_cE (6:ZMod 7) = 6 from (by decide), show s5c4_cE.symm (6:ZMod 7) = 6 from (by decide), show petrescuMat s x 6 6 = x⁻¹ from rfl, show petrescuMat s V 6 6 = V⁻¹ from rfl, show s5c4_cA s 6 = 1 from rfl, show s5c4_cC s 6 = s ^ 2 from rfl]
    all_goals (rw [hVi]; try linear_combination (-1) * x⁻¹ * s ^ 0 * (s ^ 0) * hs3)

/-- The column permutation `ρ` is a symmetry of the Petrescu matrix (with parameter `s`): for every
unimodular parameter `x`, the columns of `H_s(x)` permuted by `ρ` equal `H_s(V)`, for another
unimodular parameter `V`, up to a row permutation and unimodular row and column factors. -/
private def s5c4_P (s : ℂ) (ρ : ZMod 7 → ZMod 7) : Prop :=
  ∀ x : ℂ, ‖x‖ = 1 → ∃ V : ℂ, ‖V‖ = 1 ∧ ∃ (β : Equiv.Perm (ZMod 7)) (A C : ZMod 7 → ℂ),
    (∀ m, ‖A m‖ = 1) ∧ (∀ l, ‖C l‖ = 1) ∧
    ∀ m l, petrescuMat s x m (ρ l) = A m * C l * petrescuMat s V (β m) l

private theorem s5c4_P_congr {s : ℂ} {ρ ρ' : ZMod 7 → ZMod 7} (h : ∀ l, ρ' l = ρ l)
    (hP : s5c4_P s ρ') : s5c4_P s ρ := by
  have : ρ' = ρ := funext h
  exact this ▸ hP

private theorem s5c4_P_id (s : ℂ) : s5c4_P s id := fun x hx =>
  ⟨x, hx, 1, fun _ => 1, fun _ => 1, fun _ => norm_one, fun _ => norm_one,
    fun m l => by simp⟩

private theorem s5c4_P_comp {s : ℂ} {ρ1 ρ2 : ZMod 7 → ZMod 7} (h1 : s5c4_P s ρ1)
    (h2 : s5c4_P s ρ2) : s5c4_P s (ρ1 ∘ ρ2) := by
  intro x hx
  obtain ⟨V1, hV1, β1, A1, C1, hA1, hC1, e1⟩ := h1 x hx
  obtain ⟨V2, hV2, β2, A2, C2, hA2, hC2, e2⟩ := h2 V1 hV1
  refine ⟨V2, hV2, β1.trans β2, fun m => A1 m * A2 (β1 m), fun l => C1 (ρ2 l) * C2 l,
    fun m => by simp [norm_mul, hA1, hA2], fun l => by simp [norm_mul, hC1, hC2], fun m l => ?_⟩
  simp only [Function.comp, Equiv.trans_apply]
  rw [e1 m (ρ2 l), e2 (β1 m) l]
  ring

private theorem s5c4_P_56 {s : ℂ} (hs3 : s ^ 3 = 1) : s5c4_P s (Equiv.swap (5:ZMod 7) 6) := by
  intro x hx
  refine ⟨-x, by rw [norm_neg, hx], Equiv.swap (3:ZMod 7) 4, fun _ => 1, fun _ => 1,
    fun _ => norm_one, fun _ => norm_one, fun m l => ?_⟩
  rw [one_mul, one_mul]
  exact s5c4_g56 hs3 rfl (inv_neg) m l

private theorem s5c4_P_34 {s : ℂ} (hs3 : s ^ 3 = 1) : s5c4_P s (Equiv.swap (3:ZMod 7) 4) := by
  intro x hx
  refine ⟨-x, by rw [norm_neg, hx], Equiv.swap (5:ZMod 7) 6, fun _ => 1, fun _ => 1,
    fun _ => norm_one, fun _ => norm_one, fun m l => ?_⟩
  rw [one_mul, one_mul]
  exact s5c4_g34 hs3 rfl (inv_neg) m l

private theorem s5c4_P_c {s : ℂ} (hs : s ^ 2 + s + 1 = 0) : s5c4_P s s5c4_cE := by
  have hs3 : s ^ 3 = 1 := by linear_combination (s - 1) * hs
  have hns : ‖s‖ = 1 := norm_cube_root hs
  have hs0 : s ≠ 0 := by
    intro h; rw [h, norm_zero] at hns; exact zero_ne_one hns
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  refine ⟨x * s ^ 2, by rw [norm_mul, norm_pow, hx, hns]; norm_num, s5c4_cE.symm,
    s5c4_cA s, s5c4_cC s, fun m => ?_, fun l => ?_, fun m l => ?_⟩
  · unfold s5c4_cA; split_ifs <;> simp [hns]
  · unfold s5c4_cC; split_ifs <;> simp [hns]
  · refine s5c4_gc hs3 rfl ?_ m l
    rw [mul_inv]
    congr 1
    apply inv_eq_of_mul_eq_one_left
    linear_combination hs3

/-- Every column permutation that preserves the three blocks and is even on the triple is a symmetry
of the Petrescu matrix (twelve cases, each composed from the generators). -/
private theorem s5c4_P_of_vals {s : ℂ} (hs : s ^ 2 + s + 1 = 0) (ρ : ZMod 7 → ZMod 7)
    (hG : (ρ 0 = 0 ∧ ρ 1 = 1 ∧ ρ 2 = 2) ∨ (ρ 0 = 1 ∧ ρ 1 = 2 ∧ ρ 2 = 0) ∨
      (ρ 0 = 2 ∧ ρ 1 = 0 ∧ ρ 2 = 1))
    (hA : (ρ 3 = 3 ∧ ρ 4 = 4) ∨ (ρ 3 = 4 ∧ ρ 4 = 3))
    (hD : (ρ 5 = 5 ∧ ρ 6 = 6) ∨ (ρ 5 = 6 ∧ ρ 6 = 5)) : s5c4_P s ρ := by
  have hs3 : s ^ 3 = 1 := by linear_combination (s - 1) * hs
  have PG : ∃ γ : ZMod 7 → ZMod 7, s5c4_P s γ ∧ γ 0 = ρ 0 ∧ γ 1 = ρ 1 ∧ γ 2 = ρ 2 ∧
      γ 3 = 3 ∧ γ 4 = 4 ∧ γ 5 = 5 ∧ γ 6 = 6 := by
    rcases hG with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨id, s5c4_P_id s, by rw [h0]; rfl, by rw [h1]; rfl, by rw [h2]; rfl,
        rfl, rfl, rfl, rfl⟩
    · exact ⟨s5c4_cE, s5c4_P_c hs, by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide,
        by decide, by decide, by decide, by decide⟩
    · exact ⟨s5c4_cE ∘ s5c4_cE, s5c4_P_comp (s5c4_P_c hs) (s5c4_P_c hs), by rw [h0]; decide,
        by rw [h1]; decide, by rw [h2]; decide, by decide, by decide, by decide, by decide⟩
  have PA : ∃ γ : ZMod 7 → ZMod 7, s5c4_P s γ ∧ γ 0 = 0 ∧ γ 1 = 1 ∧ γ 2 = 2 ∧
      γ 3 = ρ 3 ∧ γ 4 = ρ 4 ∧ γ 5 = 5 ∧ γ 6 = 6 := by
    rcases hA with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨id, s5c4_P_id s, rfl, rfl, rfl, by rw [h3]; rfl, by rw [h4]; rfl, rfl, rfl⟩
    · exact ⟨Equiv.swap (3:ZMod 7) 4, s5c4_P_34 hs3, by decide, by decide, by decide,
        by rw [h3]; decide, by rw [h4]; decide, by decide, by decide⟩
  have PD : ∃ γ : ZMod 7 → ZMod 7, s5c4_P s γ ∧ γ 0 = 0 ∧ γ 1 = 1 ∧ γ 2 = 2 ∧
      γ 3 = 3 ∧ γ 4 = 4 ∧ γ 5 = ρ 5 ∧ γ 6 = ρ 6 := by
    rcases hD with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact ⟨id, s5c4_P_id s, rfl, rfl, rfl, rfl, rfl, by rw [h5]; rfl, by rw [h6]; rfl⟩
    · exact ⟨Equiv.swap (5:ZMod 7) 6, s5c4_P_56 hs3, by decide, by decide, by decide,
        by decide, by decide, by rw [h5]; decide, by rw [h6]; decide⟩
  obtain ⟨g, hg, g0, g1, g2, g3, g4, g5, g6⟩ := PG
  obtain ⟨a, ha, a0, a1, a2, a3, a4, a5, a6⟩ := PA
  obtain ⟨d, hd, d0, d1, d2, d3, d4, d5, d6⟩ := PD
  refine s5c4_P_congr (ρ' := g ∘ a ∘ d) ?_ (s5c4_P_comp hg (s5c4_P_comp ha hd))
  intro l
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by revert l; decide
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Function.comp]
  · rw [d0, a0, g0]
  · rw [d1, a1, g1]
  · rw [d2, a2, g2]
  · rcases hA with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [d3, a3, h3, g3]
    · rw [d3, a3, h3, g4]
  · rcases hA with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [d4, a4, h4, g4]
    · rw [d4, a4, h4, g3]
  · rcases hD with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [d5, h5, a5, g5]
    · rw [d5, h5, show a 6 = 6 from a6, g6]
  · rcases hD with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [d6, h6, a6, g6]
    · rw [d6, h6, show a 5 = 5 from a5, g5]

/-- Values on the triple: if they are distinct and not a 3-cycle, composing with `(0 1)` gives a
3-cycle (finite check). -/
private theorem s5c4_G_vals (a b c : ZMod 7) (ha : a ∈ petG) (hb : b ∈ petG) (hc : c ∈ petG)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hodd : ¬ ∃ n < 3, cyc3^[n] 0 = a ∧ cyc3^[n] 1 = b ∧ cyc3^[n] 2 = c) :
    (b = 0 ∧ a = 1 ∧ c = 2) ∨ (b = 1 ∧ a = 2 ∧ c = 0) ∨ (b = 2 ∧ a = 0 ∧ c = 1) := by
  revert a b c; decide

private theorem s5c4_pairA (a b : ZMod 7) (ha : a ∈ petA) (hb : b ∈ petA) (hab : a ≠ b) :
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
  revert a b; decide

private theorem s5c4_pairD (a b : ZMod 7) (ha : a ∈ petD) (hb : b ∈ petD) (hab : a ≠ b) :
    (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) := by
  revert a b; decide

private theorem s5c4_part (y : ZMod 7) :
    (y ∈ petG ∨ y ∈ petA ∨ y ∈ petD) ∧ ¬ (y ∈ petG ∧ y ∈ petA) ∧ ¬ (y ∈ petG ∧ y ∈ petD) ∧
      ¬ (y ∈ petA ∧ y ∈ petD) := by
  revert y; decide

private theorem s5c4_memG (y : ZMod 7) : y ∈ petG ↔ (y = 0 ∨ y = 1 ∨ y = 2) := by
  revert y; decide

private theorem s5c4_conj {w : ℂ} (hw : ‖w‖ = 1) : starRingEnd ℂ w = w⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
  norm_num


/-- **Alignment lemma** (end of part two of the four-base note, on bringing the table into this
order; §3 of part four): suppose the two tables have opposite cube roots (the second has `r²`), the
same common triple, pairs coinciding in reversed order, and an odd relative permutation. Swap the
pairs on both axes of the second table and reverse the triple (`petrescuMat_inv_formula`); then use
the 3-cycle (`h ↦ rh`, `M ↦ rM`, multiplying `G, A` on both axes by `λ` and `D` by `λ⁻¹`, with
`λ² = r`) and transpositions within the pairs (exchanging the two points of `A` at the common end
and the two points of `D` at the other end, `u ↦ -u`) to match the common positions pointwise. The
product sum then becomes `L = Q(u') diag(Z) conj(Q(v'))` of the three-point character lemma, up to
unimodular row and column factors and a permutation of the outer ends. A purely complex
statement. -/
theorem align_odd {r u v : ℂ} (hr : r ^ 2 + r + 1 = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {τ1 τ2 : Equiv.Perm (ZMod 7)} (hG : ∀ j, τ1 j ∈ petG ↔ τ2 j ∈ petG)
    (hAD : ∀ j, τ1 j ∈ petA ↔ τ2 j ∈ petD) (hodd : ¬ GEven τ1 τ2)
    {z : ZMod 7 → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    ∃ (u' v' : ℂ) (Z : ZMod 7 → ℂ) (α β : Equiv.Perm (ZMod 7)) (φ ψ : ZMod 7 → ℂ),
      ‖u'‖ = 1 ∧ ‖v'‖ = 1 ∧ (∀ l, ‖Z l‖ = 1) ∧ (∀ g, ‖φ g‖ = 1) ∧ (∀ g, ‖ψ g‖ = 1) ∧
      ∀ g g', ∑ j, z j * petrescuMat r u g (τ1 j) * petrescuMat (r ^ 2) v g' (τ2 j) =
        φ g * ψ g' * charL r u' v' Z (α g) (β g') := by
  have hs : (r ^ 2) ^ 2 + r ^ 2 + 1 = 0 := by linear_combination (r ^ 2 - r + 1) * hr
  have fG : ∀ y, τ2 (τ1.symm y) ∈ petG ↔ y ∈ petG := fun y => by
    have := hG (τ1.symm y); rw [Equiv.apply_symm_apply] at this; exact this.symm
  have fD : ∀ y, τ2 (τ1.symm y) ∈ petD ↔ y ∈ petA := fun y => by
    have := hAD (τ1.symm y); rw [Equiv.apply_symm_apply] at this; exact this.symm
  have fA : ∀ y, τ2 (τ1.symm y) ∈ petA ↔ y ∈ petD := fun y => by
    obtain ⟨h1, h2, h3, h4⟩ := s5c4_part y
    obtain ⟨k1, k2, k3, k4⟩ := s5c4_part (τ2 (τ1.symm y))
    constructor
    · intro hy
      rcases h1 with h | h | h
      · exact absurd ⟨(fG y).2 h, hy⟩ k2
      · exact absurd ⟨hy, (fD y).2 h⟩ k4
      · exact h
    · intro hy
      rcases k1 with h | h | h
      · exact absurd ⟨(fG y).1 h, hy⟩ h3
      · exact h
      · exact absurd ⟨(fD y).1 h, hy⟩ h4
  have finj : ∀ y y', τ2 (τ1.symm y) = τ2 (τ1.symm y') → y = y' := fun y y' h => by
    simpa using h
  have hGv := s5c4_G_vals (τ2 (τ1.symm 0)) (τ2 (τ1.symm 1)) (τ2 (τ1.symm 2))
    ((fG 0).2 (by decide)) ((fG 1).2 (by decide)) ((fG 2).2 (by decide))
    (fun h => absurd (finj _ _ h) (by decide)) (fun h => absurd (finj _ _ h) (by decide))
    (fun h => absurd (finj _ _ h) (by decide))
    (by
      rintro ⟨n, hn, e0, e1, e2⟩
      apply hodd
      refine ⟨n, hn, fun g hg => ?_⟩
      rcases (s5c4_memG g).1 hg with rfl | rfl | rfl
      · exact e0.symm
      · exact e1.symm
      · exact e2.symm)
  have hAv := s5c4_pairA (τ2 (τ1.symm 5)) (τ2 (τ1.symm 6)) ((fA 5).2 (by decide))
    ((fA 6).2 (by decide)) (fun h => absurd (finj _ _ h) (by decide))
  have hDv := s5c4_pairD (τ2 (τ1.symm 3)) (τ2 (τ1.symm 4)) ((fD 3).2 (by decide))
    ((fD 4).2 (by decide)) (fun h => absurd (finj _ _ h) (by decide))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ZMod 7 → ZMod 7, ρ = fun l => τ2 (τ1.symm (invPerm l)) := ⟨_, rfl⟩
  have hP : s5c4_P (r ^ 2) ρ := by
    apply s5c4_P_of_vals hs ρ
    · simp only [hρ, show invPerm 0 = 1 from rfl, show invPerm 1 = 0 from rfl,
        show invPerm 2 = 2 from rfl]
      exact hGv
    · simp only [hρ, show invPerm 3 = 5 from rfl, show invPerm 4 = 6 from rfl]
      exact hAv
    · simp only [hρ, show invPerm 5 = 3 from rfl, show invPerm 6 = 4 from rfl]
      exact hDv
  obtain ⟨V, hV, β0, A, C, hA, hC, hsym⟩ := hP v hv
  have hV0 : V ≠ 0 := by
    intro h; rw [h, norm_zero] at hV; exact zero_ne_one hV
  have hπ : ∀ y, invPerm (invPerm y) = y := by decide
  have hτ2 : ∀ j, τ2 j = ρ (invPerm (τ1 j)) := fun j => by
    rw [hρ]; simp only [hπ, Equiv.symm_apply_apply]
  refine ⟨u, V, fun l => z (τ1.symm l) * C (invPerm l) * (invFac r l)⁻¹, Equiv.refl _,
    β0.trans invPerm, fun _ => 1, fun g' => A g' * (invFac r (invPerm (β0 g')))⁻¹,
    hu, hV, fun l => ?_, fun _ => norm_one, fun g' => ?_, fun g g' => ?_⟩
  · simp [norm_inv, hz, hC, norm_invFac hr]
  · simp [norm_mul, norm_inv, hA, norm_invFac hr]
  · unfold charL
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv τ1 _ _ (fun j => ?_)
    simp only [Equiv.refl_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    have hinv := petrescuMat_inv_formula hr hV0 (τ1 j) (invPerm (β0 g'))
    rw [hπ] at hinv
    rw [hτ2 j, hsym g' (invPerm (τ1 j)),
      s5c4_conj (norm_petrescuMat hr hV (τ1 j) (invPerm (β0 g'))), hinv,
      petrescuMat_symm (r ^ 2) V (β0 g') (invPerm (τ1 j))]
    have hs1 := invFac_ne_zero hr (τ1 j)
    have hs2 := invFac_ne_zero hr (invPerm (β0 g'))
    field_simp


namespace VConf

variable (C : VConf)

/-- The nonzero rows of the low-end leading terms `R` in the cell `(G, G)` (`m` of §1 of part four
and §3 of part six of the four-base note). -/
noncomputable def Rrows : Finset (ZMod 7) :=
  (C.P1.rows petG).filter fun i => ∃ k ∈ C.P2.rows petG, C.lowF i k ≠ 0

/-- The nonzero columns of the high-end leading terms `S` in the cell `(G, G)` (`n`). -/
noncomputable def Scols : Finset (ZMod 7) :=
  (C.P2.rows petG).filter fun k => ∃ i ∈ C.P1.rows petG, C.highF i k ≠ 0

/-- The nonzero rows of `R` for the dual are the nonzero columns of the original `S` (§1 of part
four: `R` and `Sᵀ` are exchanged). -/
theorem dual_Rrows : C.dual.Rrows = C.Scols := by
  ext k
  simp only [Rrows, Scols, Finset.mem_filter, dual_P1, dual_P2, PetPar.inv_rows_G]
  constructor
  · rintro ⟨hk, i, hi, h⟩
    exact ⟨hk, i, hi, (C.dual_lowF_ne i k).1 h⟩
  · rintro ⟨hk, i, hi, h⟩
    exact ⟨hk, i, hi, (C.dual_lowF_ne i k).2 h⟩

/-- The nonzero columns of `S` for the dual are the nonzero rows of the original `R`. -/
theorem dual_Scols : C.dual.Scols = C.Rrows := by
  ext i
  simp only [Rrows, Scols, Finset.mem_filter, dual_P1, dual_P2, PetPar.inv_rows_G]
  constructor
  · rintro ⟨hi, k, hk, h⟩
    exact ⟨hi, k, hk, (C.dual_highF_ne i k).1 h⟩
  · rintro ⟨hi, k, hk, h⟩
    exact ⟨hi, k, hk, (C.dual_highF_ne i k).2 h⟩

/-- §1 of part four, §3 of part six: every nonzero row of `R` has at least two nonzero entries. If
the second table has `ρ = 2`, each row of `R` is a combination of the forward directions (type `q`)
of the second table, and a nonzero vector in the two-dimensional space spanned by the directions of
type `q` has at least two nonzero coordinates (second point of §4 of part one). -/
theorem mixed_R_row_two (h2 : C.P2.ρ = 2) : ∀ i ∈ C.Rrows, 2 ≤ (C.lowRow i).card := by
  intro i hi
  obtain ⟨hiG, k, hk, hne⟩ := Finset.mem_filter.1 hi
  exact s5c_row_two C.P2 (f := fun k => C.lowF i k) (s5c_row_rel_low C h2 (s5c_mem_rows.1 hiG))
    hk hne

/-- Likewise, each column of `S` is a combination of the inverse directions of the first table; if
the first table has `ρ = 4`, the inverse directions are of type `q`. -/
theorem mixed_S_col_two (h1 : C.P1.ρ = 4) : ∀ k ∈ C.Scols, 2 ≤ (C.highCol k).card := by
  intro k hk
  obtain ⟨hkG, i, hi, hne⟩ := Finset.mem_filter.1 hk
  exact s5c_row_two C.P1 (f := fun i => C.highF i k) (s5c_col_rel_high C h1 (s5c_mem_rows.1 hkG))
    hi hne

/-- The count of §1 of part four and §3 of part six: `2m + 2n ≤ 3m + 3n - mn`. If both are at least
two, then `m = n = 2` with equality; the two active rows belong alternately to `R` and `S` on the
two active columns, and both belong to `R` in the third column. The valuation difference of the two
rows then takes three distinct values, contradicting the third edge (`lowF_highF`,
`rowdiff_two`). -/
theorem rs_count (hR : ∀ i ∈ C.Rrows, 2 ≤ (C.lowRow i).card)
    (hS : ∀ k ∈ C.Scols, 2 ≤ (C.highCol k).card) : C.Rrows.card ≤ 1 ∨ C.Scols.card ≤ 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨hR2, hS2⟩ := hno
  obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.1 hR2
  obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.1 hS2
  have hi1G : i1 ∈ C.P1.rows petG := (Finset.mem_filter.1 hi1).1
  have hi2G : i2 ∈ C.P1.rows petG := (Finset.mem_filter.1 hi2).1
  have hk1G : k1 ∈ C.P2.rows petG := (Finset.mem_filter.1 hk1).1
  have hk2G : k2 ∈ C.P2.rows petG := (Finset.mem_filter.1 hk2).1
  have rowF : ∀ i ∈ C.Rrows, ∀ k ∈ C.P2.rows petG, ∀ k' ∈ C.P2.rows petG, k ≠ k' →
      C.lowF i k ≠ 0 ∨ C.lowF i k' ≠ 0 := by
    intro i hi k hk k' hk' hkk'
    by_contra hno
    push Not at hno
    have h1 := s5c_card_le_one_of (T := C.lowRow i) (s5c_card_rows_G C.P2)
      (Finset.filter_subset _ _) hk hk' hkk'
      (fun hm => (Finset.mem_filter.1 hm).2 hno.1) (fun hm => (Finset.mem_filter.1 hm).2 hno.2)
    have h2 := hR i hi
    omega
  have colF : ∀ k ∈ C.Scols, ∀ i ∈ C.P1.rows petG, ∀ i' ∈ C.P1.rows petG, i ≠ i' →
      C.highF i k ≠ 0 ∨ C.highF i' k ≠ 0 := by
    intro k hk i hi i' hi' hii'
    by_contra hno
    push Not at hno
    have h1 := s5c_card_le_one_of (T := C.highCol k) (s5c_card_rows_G C.P1)
      (Finset.filter_subset _ _) hi hi' hii'
      (fun hm => (Finset.mem_filter.1 hm).2 hno.1) (fun hm => (Finset.mem_filter.1 hm).2 hno.2)
    have h2 := hS k hk
    omega
  have disj : ∀ i k, C.lowF i k ≠ 0 → C.highF i k = 0 := fun i k h => C.lowF_highF h
  obtain ⟨k3, hk3, hk31, hk32⟩ := s5c_third (s5c_card_rows_G C.P2) hk1G hk2G hk12
  have vL : ∀ i k, i ∈ C.P1.rows petG → k ∈ C.P2.rows petG → C.lowF i k ≠ 0 →
      val (ι (C.F i k)) = vmin C.zv := fun i k hi hk h =>
    s5c_val_low_GG C (s5c_mem_rows.1 hi) (s5c_mem_rows.1 hk) h
  have vH : ∀ i k, i ∈ C.P1.rows petG → k ∈ C.P2.rows petG → C.highF i k ≠ 0 →
      val (ι (C.F i k)) = 6 + vmax C.zv := fun i k hi hk h =>
    s5c_val_high_GG C (s5c_mem_rows.1 hi) (s5c_mem_rows.1 hk) h
  rcases colF k1 hk1 i1 hi1G i2 hi2G hi12 with H11 | H21
  · have L12 : C.lowF i1 k2 ≠ 0 := by
      rcases rowF i1 hi1 k1 hk1G k2 hk2G hk12 with h | h
      · exact absurd (disj _ _ h) H11
      · exact h
    have H22 : C.highF i2 k2 ≠ 0 := by
      rcases colF k2 hk2 i1 hi1G i2 hi2G hi12 with h | h
      · exact absurd (disj _ _ L12) h
      · exact h
    have L21 : C.lowF i2 k1 ≠ 0 := by
      rcases rowF i2 hi2 k1 hk1G k2 hk2G hk12 with h | h
      · exact h
      · exact absurd (disj _ _ h) H22
    have L13 : C.lowF i1 k3 ≠ 0 := by
      rcases rowF i1 hi1 k1 hk1G k3 hk3 (Ne.symm hk31) with h | h
      · exact absurd (disj _ _ h) H11
      · exact h
    have L23 : C.lowF i2 k3 ≠ 0 := by
      rcases rowF i2 hi2 k2 hk2G k3 hk3 (Ne.symm hk32) with h | h
      · exact absurd (disj _ _ h) H22
      · exact h
    refine s5c_rowdiff_contra C (i := i1) (i' := i2) (k₁ := k2) (k₂ := k1) (k₃ := k3) ?_ ?_ ?_
    · rw [vL _ _ hi1G hk2G L12, vH _ _ hi2G hk2G H22]; ring
    · rw [vH _ _ hi1G hk1G H11, vL _ _ hi2G hk1G L21]
    · rw [vL _ _ hi1G hk3 L13, vL _ _ hi2G hk3 L23]; ring
  · have L22 : C.lowF i2 k2 ≠ 0 := by
      rcases rowF i2 hi2 k1 hk1G k2 hk2G hk12 with h | h
      · exact absurd (disj _ _ h) H21
      · exact h
    have H12 : C.highF i1 k2 ≠ 0 := by
      rcases colF k2 hk2 i1 hi1G i2 hi2G hi12 with h | h
      · exact h
      · exact absurd (disj _ _ L22) h
    have L11 : C.lowF i1 k1 ≠ 0 := by
      rcases rowF i1 hi1 k1 hk1G k2 hk2G hk12 with h | h
      · exact h
      · exact absurd (disj _ _ h) H12
    have L13 : C.lowF i1 k3 ≠ 0 := by
      rcases rowF i1 hi1 k2 hk2G k3 hk3 (Ne.symm hk32) with h | h
      · exact absurd (disj _ _ h) H12
      · exact h
    have L23 : C.lowF i2 k3 ≠ 0 := by
      rcases rowF i2 hi2 k1 hk1G k3 hk3 (Ne.symm hk31) with h | h
      · exact absurd (disj _ _ h) H21
      · exact h
    refine s5c_rowdiff_contra C (i := i1) (i' := i2) (k₁ := k1) (k₂ := k2) (k₃ := k3) ?_ ?_ ?_
    · rw [vL _ _ hi1G hk1G L11, vH _ _ hi2G hk1G H21]; ring
    · rw [vH _ _ hi1G hk2G H12, vL _ _ hi2G hk2G L22]
    · rw [vL _ _ hi1G hk3 L13, vL _ _ hi2G hk3 L23]; ring

/-- In the mixed orientation, `m ≤ 1` or `n ≤ 1` (§1 of part four, §3 of part six). -/
theorem mixed_count (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 2) : C.Rrows.card ≤ 1 ∨ C.Scols.card ≤ 1 :=
  C.rs_count (C.mixed_R_row_two h2) (C.mixed_S_col_two h1)

/-! ### 6.1 Private auxiliary lemmas: the cell `(G, G)` at a mixed vertex -/

private theorem s5c3_pcG :
    petCoef 4 0 0 = -1 ∧ petCoef 4 0 1 = 4 ∧ petCoef 4 0 2 = 1 ∧ petCoef 4 0 3 = 4 ∧
    petCoef 4 1 0 = 4 ∧ petCoef 4 1 1 = -4 ∧ petCoef 4 1 2 = 2 ∧ petCoef 4 1 3 = 2 ∧
    petCoef 4 2 0 = 1 ∧ petCoef 4 2 1 = 2 ∧ petCoef 4 2 2 = -2 ∧ petCoef 4 2 3 = 1 ∧
    petCoef 4 3 0 = 4 ∧ petCoef 4 3 1 = 2 ∧ petCoef 4 3 2 = 1 := by
  obtain ⟨c00, c01, c02, c03, -, -, -, c10, c11, c12, c13, -, -, -, c20, c21, c22, c23, -, -, -,
    c30, c31, c32, -⟩ := s5c2_pc 4
  exact ⟨c00, c01, c02, c03, c10, c11, by rw [c12, k7_four_sq], by rw [c13, k7_four_sq], c20,
    by rw [c21, k7_four_sq], by rw [c22, k7_four_sq], c23, c30, by rw [c31, k7_four_sq], c32⟩

/-- Expansion of the low-end leading terms of the cell `(G, G)` for reversed data (equal
triples). -/
private theorem s5c3_GGexpL (C : VConf) (hR : C.RevData) (hG : C.P1.cols petG = C.P2.cols petG)
    {j0 j1 j2 b3 b4 c5 c6 : ZMod 7} (t1j0 : C.P1.τ j0 = 0) (t1j1 : C.P1.τ j1 = 1)
    (t1j2 : C.P1.τ j2 = 2) (t1b3 : C.P1.τ b3 = 3) (t1b4 : C.P1.τ b4 = 4) (t1c5 : C.P1.τ c5 = 5)
    (t1c6 : C.P1.τ c6 = 6) {x y : ZMod 7} (hx : C.P1.σ x ∈ petG) (hy : C.P2.σ y ∈ petG) :
    C.lowF x y = lowVec C.zv j0 * C.P1.coef x j0 * C.P2.coef y j0 +
      lowVec C.zv j1 * C.P1.coef x j1 * C.P2.coef y j1 + lowVec C.zv j2 * C.P1.coef x j2 * C.P2.coef y j2 +
      2 * lowVec C.zv b3 * petCoef C.P1.ρ (C.P1.σ x) 3 + 2 * lowVec C.zv c5 * petCoef C.P2.ρ (C.P2.σ y) 3 := by
  obtain ⟨hB, hCD, -, hβ, hlA, hlD⟩ := hR
  have tB : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hB j
    simpa only [s5c_mem_cols] using this
  have tC : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hCD j
    simpa only [s5c_mem_cols] using this
  have hcz : ∀ j j', val (C.zv j) = val (C.zv j') := fun j j' => hβ j j'
  have hLz : ∀ j, j ∈ lowSet C.zv := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin C.zv
    exact s5c2_mem_lowSet.2 ((hcz j j1).trans hj1)
  have b3A : C.P1.τ b3 ∈ petA := by rw [t1b3]; decide
  have b4A : C.P1.τ b4 ∈ petA := by rw [t1b4]; decide
  have c5D : C.P1.τ c5 ∈ petD := by rw [t1c5]; decide
  have c6D : C.P1.τ c6 ∈ petD := by rw [t1c6]; decide
  have zB : lowVec C.zv b4 = lowVec C.zv b3 := by
    rw [s5c2_lowVec_ratio C.zv_ne (hLz b3) (hLz b4),
      show C.zv b4 / C.zv b3 = ι (C.z b4) / ι (C.z b3) from rfl,
      (s5c2_red_of_lead (hlA b3 (s5c_mem_cols.2 b3A) b4 (s5c_mem_cols.2 b4A))).2, mul_one]
  have zC : lowVec C.zv c6 = lowVec C.zv c5 := by
    rw [s5c2_lowVec_ratio C.zv_ne (hLz c5) (hLz c6),
      show C.zv c6 / C.zv c5 = ι (C.z c6) / ι (C.z c5) from rfl,
      (s5c2_red_of_lead (hlD c5 (s5c_mem_cols.2 c5D) c6 (s5c_mem_cols.2 c6D))).2, mul_one]
  have cA1 : ∀ j, C.P1.τ j ∈ petA → C.P1.coef x j = petCoef C.P1.ρ (C.P1.σ x) 3 := fun j hj => by
    unfold PetPar.coef; rw [s5c_canon_coef _ hx, s5c2_canonA hj]
  have cD1 : ∀ j, C.P1.τ j ∈ petD → C.P1.coef x j = 1 := fun j hj => s5c_coef_GD _ hx hj
  have cA2 : ∀ j, C.P2.τ j ∈ petA → C.P2.coef y j = petCoef C.P2.ρ (C.P2.σ y) 3 := fun j hj => by
    unfold PetPar.coef; rw [s5c_canon_coef _ hy, s5c2_canonA hj]
  have cD2 : ∀ j, C.P2.τ j ∈ petD → C.P2.coef y j = 1 := fun j hj => s5c_coef_GD _ hy hj
  have P : ∀ t j, C.P1.τ j = t → C.P1.τ.symm t = j := fun t j e => by
    rw [← e, Equiv.symm_apply_apply]
  unfold lowF
  rw [s5c_term_GG C hx hy, ← Equiv.sum_comp C.P1.τ.symm, s5c_sum7, P 0 j0 t1j0, P 1 j1 t1j1,
    P 2 j2 t1j2, P 3 b3 t1b3, P 4 b4 t1b4, P 5 c5 t1c5, P 6 c6 t1c6, cA1 b3 b3A, cA1 b4 b4A,
    cD1 c5 c5D, cD1 c6 c6D, cD2 b3 ((tB b3).1 b3A), cD2 b4 ((tB b4).1 b4A),
    cA2 c5 ((tC c5).1 c5D), cA2 c6 ((tC c6).1 c6D)]
  rw [zB, zC]
  ring

private theorem s5c3_pc2G :
    petCoef 2 0 0 = -1 ∧ petCoef 2 0 1 = 2 ∧ petCoef 2 0 2 = 1 ∧ petCoef 2 0 3 = 2 ∧
    petCoef 2 1 0 = 2 ∧ petCoef 2 1 1 = -2 ∧ petCoef 2 1 2 = 4 ∧ petCoef 2 1 3 = 4 ∧
    petCoef 2 2 0 = 1 ∧ petCoef 2 2 1 = 4 ∧ petCoef 2 2 2 = -4 ∧ petCoef 2 2 3 = 1 := by
  obtain ⟨c00, c01, c02, c03, -, -, -, c10, c11, c12, c13, -, -, -, c20, c21, c22, c23, -⟩ :=
    s5c2_pc 2
  exact ⟨c00, c01, c02, c03, c10, c11, by rw [c12, k7_two_sq], by rw [c13, k7_two_sq], c20,
    by rw [c21, k7_two_sq], by rw [c22, k7_two_sq], c23⟩

/-- Expansion of the high-end leading terms of the cell `(G, G)` for reversed data (the entrywise
inverse version of `s5c3_GGexp`). -/
private theorem s5c3_GGexpH (C : VConf) (hR : C.RevData) {κ : k7}
    (hκ : ∀ j, highVec C.zv j = κ * (lowVec C.zv j)⁻¹)
    {j0 j1 j2 b3 b4 c5 c6 : ZMod 7} (t1j0 : C.P1.τ j0 = 0) (t1j1 : C.P1.τ j1 = 1)
    (t1j2 : C.P1.τ j2 = 2) (t1b3 : C.P1.τ b3 = 3) (t1b4 : C.P1.τ b4 = 4) (t1c5 : C.P1.τ c5 = 5)
    (t1c6 : C.P1.τ c6 = 6) {x y : ZMod 7} (hx : C.P1.σ x ∈ petG) (hy : C.P2.σ y ∈ petG) :
    C.highF x y = κ * ((lowVec C.zv j0)⁻¹ * (C.P1.coef x j0)⁻¹ * (C.P2.coef y j0)⁻¹ +
      (lowVec C.zv j1)⁻¹ * (C.P1.coef x j1)⁻¹ * (C.P2.coef y j1)⁻¹ +
      (lowVec C.zv j2)⁻¹ * (C.P1.coef x j2)⁻¹ * (C.P2.coef y j2)⁻¹ +
      2 * (lowVec C.zv b3)⁻¹ * (petCoef C.P1.ρ (C.P1.σ x) 3)⁻¹ +
      2 * (lowVec C.zv c5)⁻¹ * (petCoef C.P2.ρ (C.P2.σ y) 3)⁻¹) := by
  obtain ⟨hB, hCD, -, hβ, hlA, hlD⟩ := hR
  have tB : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hB j
    simpa only [s5c_mem_cols] using this
  have tC : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hCD j
    simpa only [s5c_mem_cols] using this
  have hcz : ∀ j j', val (C.zv j) = val (C.zv j') := fun j j' => hβ j j'
  have hLz : ∀ j, j ∈ lowSet C.zv := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin C.zv
    exact s5c2_mem_lowSet.2 ((hcz j j1).trans hj1)
  have b3A : C.P1.τ b3 ∈ petA := by rw [t1b3]; decide
  have b4A : C.P1.τ b4 ∈ petA := by rw [t1b4]; decide
  have c5D : C.P1.τ c5 ∈ petD := by rw [t1c5]; decide
  have c6D : C.P1.τ c6 ∈ petD := by rw [t1c6]; decide
  have zB : lowVec C.zv b4 = lowVec C.zv b3 := by
    rw [s5c2_lowVec_ratio C.zv_ne (hLz b3) (hLz b4),
      show C.zv b4 / C.zv b3 = ι (C.z b4) / ι (C.z b3) from rfl,
      (s5c2_red_of_lead (hlA b3 (s5c_mem_cols.2 b3A) b4 (s5c_mem_cols.2 b4A))).2, mul_one]
  have zC : lowVec C.zv c6 = lowVec C.zv c5 := by
    rw [s5c2_lowVec_ratio C.zv_ne (hLz c5) (hLz c6),
      show C.zv c6 / C.zv c5 = ι (C.z c6) / ι (C.z c5) from rfl,
      (s5c2_red_of_lead (hlD c5 (s5c_mem_cols.2 c5D) c6 (s5c_mem_cols.2 c6D))).2, mul_one]
  have cA1 : ∀ j, C.P1.τ j ∈ petA → C.P1.coef x j = petCoef C.P1.ρ (C.P1.σ x) 3 := fun j hj => by
    unfold PetPar.coef; rw [s5c_canon_coef _ hx, s5c2_canonA hj]
  have cD1 : ∀ j, C.P1.τ j ∈ petD → C.P1.coef x j = 1 := fun j hj => s5c_coef_GD _ hx hj
  have cA2 : ∀ j, C.P2.τ j ∈ petA → C.P2.coef y j = petCoef C.P2.ρ (C.P2.σ y) 3 := fun j hj => by
    unfold PetPar.coef; rw [s5c_canon_coef _ hy, s5c2_canonA hj]
  have cD2 : ∀ j, C.P2.τ j ∈ petD → C.P2.coef y j = 1 := fun j hj => s5c_coef_GD _ hy hj
  have P : ∀ t j, C.P1.τ j = t → C.P1.τ.symm t = j := fun t j e => by
    rw [← e, Equiv.symm_apply_apply]
  unfold highF
  rw [s5c_term_GG C hx hy, ← Equiv.sum_comp C.P1.τ.symm, s5c_sum7, P 0 j0 t1j0, P 1 j1 t1j1,
    P 2 j2 t1j2, P 3 b3 t1b3, P 4 b4 t1b4, P 5 c5 t1c5, P 6 c6 t1c6, cA1 b3 b3A, cA1 b4 b4A,
    cD1 c5 c5D, cD1 c6 c6D, cD2 b3 ((tB b3).1 b3A), cD2 b4 ((tB b4).1 b4A),
    cA2 c5 ((tC c5).1 c5D), cA2 c6 ((tC c6).1 c6D), hκ, hκ, hκ, hκ, hκ, hκ, hκ, zB, zC, inv_one]
  ring

/-- §2 of part four (reversed permutation, `k ∝ h⁻`): a 3-cycle makes `k = h⁻`, the first two rows
of `R` zero, and `Π = I`. Writing `Z = x1 + yh + zh⁻` in the residue field,
`3R = (M(Z ∘ h⁻) - bh)1ᵀ + (MZ - d1)(h⁻)ᵀ`; the vanishing of the first two rows gives
`Z = x(2, 2, -1)` and `b = d = -2x`, so the last row of `R` has three nonzero entries; then the
vanishing of the last row of `S` forces `(1 + h⁻) ∘ Z⁻ ∈ ⟨1, h⁻⟩`, and the last entry `-2/x ≠ 1/x`
gives a contradiction. -/
theorem mixed_even_false (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 2)
    (hG : C.P1.cols petG = C.P2.cols petG) (hR : C.RevData) (hE : GEven C.P1.τ C.P2.τ)
    (hm : C.Rrows.card ≤ 1) : False := by
  have hR' := hR
  obtain ⟨hB, hCD, hpar, hβ, hlA, hlD⟩ := hR
  have h7 : (7 : k7) = 0 := by
    have := (k7_cast_eq_zero 7).2 dvd_rfl
    push_cast at this
    exact this
  have iv2 : (2 : k7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  have iv3 : (3 : k7)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by linear_combination 2 * h7)
  have iv4 : (4 : k7)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  have iv5 : (5 : k7)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by linear_combination 2 * h7)
  have iv6 : (6 : k7)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by linear_combination 5 * h7)
  have n3 : (3 : k7) ≠ 0 := s5c_k7_three_ne
  have n5 : (5 : k7) ≠ 0 := by
    intro h
    have := (k7_cast_eq_zero 5).1 (by exact_mod_cast h)
    norm_num at this
  have n6 : (6 : k7) ≠ 0 := by
    intro h
    have := (k7_cast_eq_zero 6).1 (by exact_mod_cast h)
    norm_num at this
  obtain ⟨p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, -, -, -⟩ := s5c3_pcG
  obtain ⟨q00, q01, q02, q03, q10, q11, q12, q13, q20, q21, q22, q23⟩ := s5c3_pc2G
  have hcz : ∀ j j', val (C.zv j) = val (C.zv j') := fun j j' => hβ j j'
  have hLz : ∀ j, j ∈ lowSet C.zv := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin C.zv
    exact s5c2_mem_lowSet.2 ((hcz j j1).trans hj1)
  obtain ⟨κ, hκ, hκz⟩ := s5c2_hv_lv C.zv_ne hcz
  obtain ⟨j0, t1j0⟩ : ∃ j, C.P1.τ j = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨j1, t1j1⟩ : ∃ j, C.P1.τ j = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨j2, t1j2⟩ : ∃ j, C.P1.τ j = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨b3, t1b3⟩ : ∃ j, C.P1.τ j = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨b4, t1b4⟩ : ∃ j, C.P1.τ j = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c5, t1c5⟩ : ∃ j, C.P1.τ j = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c6, t1c6⟩ : ∃ j, C.P1.τ j = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have Pj0 : C.P1.τ.symm 0 = j0 := by rw [← t1j0, Equiv.symm_apply_apply]
  have Pj1 : C.P1.τ.symm 1 = j1 := by rw [← t1j1, Equiv.symm_apply_apply]
  have Pj2 : C.P1.τ.symm 2 = j2 := by rw [← t1j2, Equiv.symm_apply_apply]
  have hzC : lowVec C.zv c5 ≠ 0 := s5c2_lowVec_ne C.zv_ne (hLz c5)
  obtain ⟨x0, hx0⟩ : ∃ i, C.P1.σ i = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨x1, hx1⟩ : ∃ i, C.P1.σ i = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨x2, hx2⟩ : ∃ i, C.P1.σ i = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨w0, hw0⟩ : ∃ k, C.P2.σ k = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨w1, hw1⟩ : ∃ k, C.P2.σ k = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨w2, hw2⟩ : ∃ k, C.P2.σ k = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have X0 : C.P1.σ x0 ∈ petG := by rw [hx0]; decide
  have X1 : C.P1.σ x1 ∈ petG := by rw [hx1]; decide
  have X2 : C.P1.σ x2 ∈ petG := by rw [hx2]; decide
  have W0 : C.P2.σ w0 ∈ petG := by rw [hw0]; decide
  have W1 : C.P2.σ w1 ∈ petG := by rw [hw1]; decide
  have W2 : C.P2.σ w2 ∈ petG := by rw [hw2]; decide
  have g0 : (0 : ZMod 7) ∈ petG := by decide
  have g1 : (1 : ZMod 7) ∈ petG := by decide
  have g2 : (2 : ZMod 7) ∈ petG := by decide
  have hGGexp := fun x y (hx : C.P1.σ x ∈ petG) (hy : C.P2.σ y ∈ petG) =>
    s5c3_GGexpL C hR' hG t1j0 t1j1 t1j2 t1b3 t1b4 t1c5 t1c6 hx hy
  have hGGexpH := fun x y (hx : C.P1.σ x ∈ petG) (hy : C.P2.σ y ∈ petG) =>
    s5c3_GGexpH C hR' hκz t1j0 t1j1 t1j2 t1b3 t1b4 t1c5 t1c6 hx hy
  -- `R` has at most one nonzero row: at least two zero rows
  have hzr : ∀ x, C.P1.σ x ∈ petG → x ∉ C.Rrows → ∀ w, C.P2.σ w ∈ petG → C.lowF x w = 0 := by
    intro x hx hxR w hw
    by_contra h
    exact hxR (Finset.mem_filter.2 ⟨s5c_mem_rows.2 hx, w, s5c_mem_rows.2 hw, h⟩)
  have htwo : (x0 ∉ C.Rrows ∧ x1 ∉ C.Rrows) ∨ (x0 ∉ C.Rrows ∧ x2 ∉ C.Rrows) ∨
      (x1 ∉ C.Rrows ∧ x2 ∉ C.Rrows) := by
    by_contra hno
    push Not at hno
    obtain ⟨h01, h02, h12⟩ := hno
    have n01 : x0 ≠ x1 := s5c2_ne_of hx0 hx1 (by decide)
    have n02 : x0 ≠ x2 := s5c2_ne_of hx0 hx2 (by decide)
    have n12 : x1 ≠ x2 := s5c2_ne_of hx1 hx2 (by decide)
    have : 2 ≤ C.Rrows.card := by
      by_cases a0 : x0 ∈ C.Rrows
      · by_cases a1 : x1 ∈ C.Rrows
        · exact s5c_two_le_card a0 a1 n01
        · exact s5c_two_le_card a0 (h12 a1) n02
      · exact s5c_two_le_card (h01 a0) (h02 a0) n12
    omega
  obtain ⟨n, hn3, hn⟩ := hE
  interval_cases n <;> rcases htwo with ⟨za, zb⟩ | ⟨za, zb⟩ | ⟨za, zb⟩
  · have hπ0 : C.P2.τ j0 = 0 := by rw [← Pj0, hn 0 g0]; rfl
    have hπ1 : C.P2.τ j1 = 1 := by rw [← Pj1, hn 1 g1]; rfl
    have hπ2 : C.P2.τ j2 = 2 := by rw [← Pj2, hn 2 g2]; rfl
    have eZ00 := hGGexp x0 w0 X0 W0
    rw [hzr x0 X0 za w0 W0] at eZ00
    have eZ01 := hGGexp x0 w1 X0 W1
    rw [hzr x0 X0 za w1 W1] at eZ01
    have eZ02 := hGGexp x0 w2 X0 W2
    rw [hzr x0 X0 za w2 W2] at eZ02
    have eZ10 := hGGexp x1 w0 X1 W0
    rw [hzr x1 X1 zb w0 W0] at eZ10
    have eZ11 := hGGexp x1 w1 X1 W1
    rw [hzr x1 X1 zb w1 W1] at eZ11
    have eZ12 := hGGexp x1 w2 X1 W2
    rw [hzr x1 X1 zb w2 W2] at eZ12
    have eA := hGGexp x2 w0 X2 W0
    have eS := hGGexpH x2 w0 X2 W0
    simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
      p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, q00, q01, q02, q03, q10, q11, q12,
      q13, q20, q21, q22, q23, iv2, iv4, inv_neg, inv_one] at eZ00 eZ01 eZ02 eZ10 eZ11 eZ12 eA eS
    have hz0 : lowVec C.zv j0 = 6 * lowVec C.zv c5 := by
        linear_combination (-3) * eZ00 + (-2) * eZ01 + (1) * eZ10 + (2) * eZ11 + ((2) * lowVec C.zv j0 + (-2) * lowVec C.zv c5 + (1) * lowVec C.zv j2 + (-4) * lowVec C.zv b3) * h7
    have hz1 : lowVec C.zv j1 = 6 * lowVec C.zv c5 := by
        linear_combination (-3) * eZ00 + (-3) * eZ01 + (3) * eZ10 + (2) * eZ11 + ((-1) * lowVec C.zv j1 + (-2) * lowVec C.zv c5 + (1) * lowVec C.zv j0 + (1) * lowVec C.zv j2 + (-4) * lowVec C.zv b3) * h7
    have hz2 : lowVec C.zv j2 = 4 * lowVec C.zv c5 := by
        linear_combination (-2) * eZ01 + (3) * eZ10 + (1) * eZ11 + ((1) * lowVec C.zv j2) * h7
    have hzB : lowVec C.zv b3 = 1 * lowVec C.zv c5 := by
        linear_combination (-2) * eZ00 + (2) * eZ11 + ((-1) * lowVec C.zv b3 + (1) * lowVec C.zv c5 + (2) * lowVec C.zv j0 + (2) * lowVec C.zv j2) * h7
    have hzi0 : (lowVec C.zv j0)⁻¹ = 6 * (lowVec C.zv c5)⁻¹ := by rw [hz0, mul_inv, iv6]
    have hzi1 : (lowVec C.zv j1)⁻¹ = 6 * (lowVec C.zv c5)⁻¹ := by rw [hz1, mul_inv, iv6]
    have hzi2 : (lowVec C.zv j2)⁻¹ = 2 * (lowVec C.zv c5)⁻¹ := by rw [hz2, mul_inv, iv4]
    have hziB : (lowVec C.zv b3)⁻¹ = 1 * (lowVec C.zv c5)⁻¹ := by rw [hzB, mul_inv, inv_one]
    have hRA : C.lowF x2 w0 = 2 * lowVec C.zv c5 := by
        linear_combination eA + (-1) * hz0 + (4) * hz1 + (-2) * hz2 + (2) * hzB + (2) * lowVec C.zv c5 * h7
    have hSA : C.highF x2 w0 = κ * (1 * (lowVec C.zv c5)⁻¹) := by
        linear_combination eS + (κ * -1) * hzi0 + (κ * 16) * hzi1 + (κ * -4) * hzi2 + (κ * 2) * hziB + (13 * κ) * (lowVec C.zv c5)⁻¹ * h7
    have hlow := C.lowF_highF (show C.lowF x2 w0 ≠ 0 by rw [hRA]; exact mul_ne_zero s5c_k7_two_ne hzC)
    rw [hSA] at hlow
    exact mul_ne_zero hκ (mul_ne_zero one_ne_zero (inv_ne_zero hzC)) hlow
  · have hπ0 : C.P2.τ j0 = 0 := by rw [← Pj0, hn 0 g0]; rfl
    have hπ1 : C.P2.τ j1 = 1 := by rw [← Pj1, hn 1 g1]; rfl
    have hπ2 : C.P2.τ j2 = 2 := by rw [← Pj2, hn 2 g2]; rfl
    have eZ00 := hGGexp x0 w0 X0 W0
    rw [hzr x0 X0 za w0 W0] at eZ00
    have eZ01 := hGGexp x0 w1 X0 W1
    rw [hzr x0 X0 za w1 W1] at eZ01
    have eZ02 := hGGexp x0 w2 X0 W2
    rw [hzr x0 X0 za w2 W2] at eZ02
    have eZ20 := hGGexp x2 w0 X2 W0
    rw [hzr x2 X2 zb w0 W0] at eZ20
    have eZ21 := hGGexp x2 w1 X2 W1
    rw [hzr x2 X2 zb w1 W1] at eZ21
    have eZ22 := hGGexp x2 w2 X2 W2
    rw [hzr x2 X2 zb w2 W2] at eZ22
    have eA := hGGexp x1 w0 X1 W0
    have eS := hGGexpH x1 w0 X1 W0
    simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
      p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, q00, q01, q02, q03, q10, q11, q12,
      q13, q20, q21, q22, q23, iv2, iv4, inv_neg, inv_one] at eZ00 eZ01 eZ02 eZ20 eZ21 eZ22 eA eS
    have hz0 : lowVec C.zv j0 = 3 * lowVec C.zv c5 := by
        linear_combination (3) * eZ00 + (2) * eZ01 + (3) * eZ20 + (-2) * eZ21 + ((3) * lowVec C.zv c5 + (4) * lowVec C.zv j1 + (3) * lowVec C.zv j2 + (6) * lowVec C.zv b3 + (-1) * lowVec C.zv j0) * h7
    have hz1 : lowVec C.zv j1 = 2 * lowVec C.zv c5 := by
        linear_combination (2) * eZ00 + (2) * eZ01 + (-2) * eZ20 + ((-1) * lowVec C.zv j1 + (2) * lowVec C.zv c5 + (2) * lowVec C.zv j2 + (4) * lowVec C.zv b3) * h7
    have hz2 : lowVec C.zv j2 = 3 * lowVec C.zv c5 := by
        linear_combination (3) * eZ01 + (-3) * eZ20 + (-2) * eZ21 + ((5) * lowVec C.zv j2 + (-1) * lowVec C.zv c5 + (-1) * lowVec C.zv j0 + (-4) * lowVec C.zv j1 + (2) * lowVec C.zv b3) * h7
    have hzB : lowVec C.zv b3 = 2 * lowVec C.zv c5 := by
        linear_combination (1) * eZ00 + (2) * eZ20 + (-3) * eZ21 + ((1) * lowVec C.zv b3 + (-2) * lowVec C.zv c5 + (-1) * lowVec C.zv j0 + (4) * lowVec C.zv j1 + (3) * lowVec C.zv j2) * h7
    have hzi0 : (lowVec C.zv j0)⁻¹ = 5 * (lowVec C.zv c5)⁻¹ := by rw [hz0, mul_inv, iv3]
    have hzi1 : (lowVec C.zv j1)⁻¹ = 4 * (lowVec C.zv c5)⁻¹ := by rw [hz1, mul_inv, iv2]
    have hzi2 : (lowVec C.zv j2)⁻¹ = 5 * (lowVec C.zv c5)⁻¹ := by rw [hz2, mul_inv, iv3]
    have hziB : (lowVec C.zv b3)⁻¹ = 4 * (lowVec C.zv c5)⁻¹ := by rw [hzB, mul_inv, iv2]
    have hRA : C.lowF x1 w0 = 4 * lowVec C.zv c5 := by
        linear_combination eA + (-4) * hz0 + (-8) * hz1 + (2) * hz2 + (4) * hzB + (-2) * lowVec C.zv c5 * h7
    have hSA : C.highF x1 w0 = κ * (4 * (lowVec C.zv c5)⁻¹) := by
        linear_combination eS + (κ * -2) * hzi0 + (κ * -8) * hzi1 + (κ * 4) * hzi2 + (κ * 8) * hziB + (2 * κ) * (lowVec C.zv c5)⁻¹ * h7
    have hlow := C.lowF_highF (show C.lowF x1 w0 ≠ 0 by rw [hRA]; exact mul_ne_zero s5c_k7_four_ne hzC)
    rw [hSA] at hlow
    exact mul_ne_zero hκ (mul_ne_zero s5c_k7_four_ne (inv_ne_zero hzC)) hlow
  · have hπ0 : C.P2.τ j0 = 0 := by rw [← Pj0, hn 0 g0]; rfl
    have hπ1 : C.P2.τ j1 = 1 := by rw [← Pj1, hn 1 g1]; rfl
    have hπ2 : C.P2.τ j2 = 2 := by rw [← Pj2, hn 2 g2]; rfl
    have eZ10 := hGGexp x1 w0 X1 W0
    rw [hzr x1 X1 za w0 W0] at eZ10
    have eZ11 := hGGexp x1 w1 X1 W1
    rw [hzr x1 X1 za w1 W1] at eZ11
    have eZ12 := hGGexp x1 w2 X1 W2
    rw [hzr x1 X1 za w2 W2] at eZ12
    have eZ20 := hGGexp x2 w0 X2 W0
    rw [hzr x2 X2 zb w0 W0] at eZ20
    have eZ21 := hGGexp x2 w1 X2 W1
    rw [hzr x2 X2 zb w1 W1] at eZ21
    have eZ22 := hGGexp x2 w2 X2 W2
    rw [hzr x2 X2 zb w2 W2] at eZ22
    have eA := hGGexp x0 w0 X0 W0
    have eS := hGGexpH x0 w0 X0 W0
    simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
      p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, q00, q01, q02, q03, q10, q11, q12,
      q13, q20, q21, q22, q23, iv2, iv4, inv_neg, inv_one] at eZ10 eZ11 eZ12 eZ20 eZ21 eZ22 eA eS
    have hz0 : lowVec C.zv j0 = 1 * lowVec C.zv c5 := by
        linear_combination (-3) * eZ10 + (1) * eZ11 + (-2) * eZ20 + (-1) * eZ21 + ((3) * lowVec C.zv j0 + (-3) * lowVec C.zv c5 + (4) * lowVec C.zv j1 + (2) * lowVec C.zv j2 + (-2) * lowVec C.zv b3) * h7
    have hz1 : lowVec C.zv j1 = 5 * lowVec C.zv c5 := by
        linear_combination (-3) * eZ10 + (-2) * eZ11 + (3) * eZ20 + ((3) * lowVec C.zv j1 + (-3) * lowVec C.zv c5 + (-1) * lowVec C.zv j0 + (-4) * lowVec C.zv j2 + (-2) * lowVec C.zv b3) * h7
    have hz2 : lowVec C.zv j2 = 5 * lowVec C.zv c5 := by
        linear_combination (-1) * eZ10 + (2) * eZ11 + (3) * eZ20 + (2) * eZ21 + ((-1) * lowVec C.zv j2 + (5) * lowVec C.zv c5 + (3) * lowVec C.zv j0 + (4) * lowVec C.zv j1 + (2) * lowVec C.zv b3) * h7
    have hzB : lowVec C.zv b3 = 4 * lowVec C.zv c5 := by
        linear_combination (3) * eZ11 + (-1) * eZ20 + (-2) * eZ21 + ((1) * lowVec C.zv b3 + (3) * lowVec C.zv j0 + (4) * lowVec C.zv j1 + (6) * lowVec C.zv j2) * h7
    have hzi0 : (lowVec C.zv j0)⁻¹ = 1 * (lowVec C.zv c5)⁻¹ := by rw [hz0, mul_inv, inv_one]
    have hzi1 : (lowVec C.zv j1)⁻¹ = 3 * (lowVec C.zv c5)⁻¹ := by rw [hz1, mul_inv, iv5]
    have hzi2 : (lowVec C.zv j2)⁻¹ = 3 * (lowVec C.zv c5)⁻¹ := by rw [hz2, mul_inv, iv5]
    have hziB : (lowVec C.zv b3)⁻¹ = 2 * (lowVec C.zv c5)⁻¹ := by rw [hzB, mul_inv, iv4]
    have hRA : C.lowF x0 w0 = 5 * lowVec C.zv c5 := by
        linear_combination eA + (1) * hz0 + (8) * hz1 + (1) * hz2 + (8) * hzB + (11) * lowVec C.zv c5 * h7
    have hSA : C.highF x0 w0 = κ * (2 * (lowVec C.zv c5)⁻¹) := by
        linear_combination eS + (κ * 1) * hzi0 + (κ * 8) * hzi1 + (κ * 1) * hzi2 + (κ * 4) * hziB + (6 * κ) * (lowVec C.zv c5)⁻¹ * h7
    have hlow := C.lowF_highF (show C.lowF x0 w0 ≠ 0 by rw [hRA]; exact mul_ne_zero n5 hzC)
    rw [hSA] at hlow
    exact mul_ne_zero hκ (mul_ne_zero s5c_k7_two_ne (inv_ne_zero hzC)) hlow
  · have hπ0 : C.P2.τ j0 = 1 := by rw [← Pj0, hn 0 g0]; rfl
    have hπ1 : C.P2.τ j1 = 2 := by rw [← Pj1, hn 1 g1]; rfl
    have hπ2 : C.P2.τ j2 = 0 := by rw [← Pj2, hn 2 g2]; rfl
    have eZ00 := hGGexp x0 w0 X0 W0
    rw [hzr x0 X0 za w0 W0] at eZ00
    have eZ01 := hGGexp x0 w1 X0 W1
    rw [hzr x0 X0 za w1 W1] at eZ01
    have eZ02 := hGGexp x0 w2 X0 W2
    rw [hzr x0 X0 za w2 W2] at eZ02
    have eZ10 := hGGexp x1 w0 X1 W0
    rw [hzr x1 X1 zb w0 W0] at eZ10
    have eZ11 := hGGexp x1 w1 X1 W1
    rw [hzr x1 X1 zb w1 W1] at eZ11
    have eZ12 := hGGexp x1 w2 X1 W2
    rw [hzr x1 X1 zb w2 W2] at eZ12
    have eA := hGGexp x2 w0 X2 W0
    have eS := hGGexpH x2 w0 X2 W0
    simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
      p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, q00, q01, q02, q03, q10, q11, q12,
      q13, q20, q21, q22, q23, iv2, iv4, inv_neg, inv_one] at eZ00 eZ01 eZ02 eZ10 eZ11 eZ12 eA eS
    have hz0 : lowVec C.zv j0 = 6 * lowVec C.zv c5 := by
        linear_combination (2) * eZ00 + (-1) * eZ01 + (-2) * eZ10 + ((-3) * lowVec C.zv j0 + (-2) * lowVec C.zv c5) * h7
    have hz1 : lowVec C.zv j1 = 6 * lowVec C.zv c5 := by
        linear_combination (3) * eZ00 + (1) * eZ01 + (-2) * eZ10 + (1) * eZ11 + ((3) * lowVec C.zv j1 + (2) * lowVec C.zv c5 + (-4) * lowVec C.zv j0 + (1) * lowVec C.zv j2 + (4) * lowVec C.zv b3) * h7
    have hz2 : lowVec C.zv j2 = 4 * lowVec C.zv c5 := by
        linear_combination (2) * eZ00 + (-3) * eZ01 + (-1) * eZ10 + (3) * eZ11 + ((1) * lowVec C.zv j2 + (-6) * lowVec C.zv j0 + (-12) * lowVec C.zv j1) * h7
    have hzB : lowVec C.zv b3 = 2 * lowVec C.zv c5 := by
        linear_combination (-2) * eZ01 + (3) * eZ10 + (-1) * eZ11 + ((-1) * lowVec C.zv b3 + (-2) * lowVec C.zv c5 + (4) * lowVec C.zv j0 + (-4) * lowVec C.zv j1 + (-2) * lowVec C.zv j2) * h7
    have hzi0 : (lowVec C.zv j0)⁻¹ = 6 * (lowVec C.zv c5)⁻¹ := by rw [hz0, mul_inv, iv6]
    have hzi1 : (lowVec C.zv j1)⁻¹ = 6 * (lowVec C.zv c5)⁻¹ := by rw [hz1, mul_inv, iv6]
    have hzi2 : (lowVec C.zv j2)⁻¹ = 2 * (lowVec C.zv c5)⁻¹ := by rw [hz2, mul_inv, iv4]
    have hziB : (lowVec C.zv b3)⁻¹ = 4 * (lowVec C.zv c5)⁻¹ := by rw [hzB, mul_inv, iv2]
    have hRA : C.lowF x2 w0 = 5 * lowVec C.zv c5 := by
        linear_combination eA + (2) * hz0 + (2) * hz1 + (2) * hz2 + (2) * hzB + (5) * lowVec C.zv c5 * h7
    have hSA : C.highF x2 w0 = κ * (2 * (lowVec C.zv c5)⁻¹) := by
        linear_combination eS + (κ * 4) * hzi0 + (κ * 4) * hzi1 + (κ * 4) * hzi2 + (κ * 2) * hziB + (10 * κ) * (lowVec C.zv c5)⁻¹ * h7
    have hlow := C.lowF_highF (show C.lowF x2 w0 ≠ 0 by rw [hRA]; exact mul_ne_zero n5 hzC)
    rw [hSA] at hlow
    exact mul_ne_zero hκ (mul_ne_zero s5c_k7_two_ne (inv_ne_zero hzC)) hlow
  · have hπ0 : C.P2.τ j0 = 1 := by rw [← Pj0, hn 0 g0]; rfl
    have hπ1 : C.P2.τ j1 = 2 := by rw [← Pj1, hn 1 g1]; rfl
    have hπ2 : C.P2.τ j2 = 0 := by rw [← Pj2, hn 2 g2]; rfl
    have eZ00 := hGGexp x0 w0 X0 W0
    rw [hzr x0 X0 za w0 W0] at eZ00
    have eZ01 := hGGexp x0 w1 X0 W1
    rw [hzr x0 X0 za w1 W1] at eZ01
    have eZ02 := hGGexp x0 w2 X0 W2
    rw [hzr x0 X0 za w2 W2] at eZ02
    have eZ20 := hGGexp x2 w0 X2 W0
    rw [hzr x2 X2 zb w0 W0] at eZ20
    have eZ21 := hGGexp x2 w1 X2 W1
    rw [hzr x2 X2 zb w1 W1] at eZ21
    have eZ22 := hGGexp x2 w2 X2 W2
    rw [hzr x2 X2 zb w2 W2] at eZ22
    have eA := hGGexp x1 w0 X1 W0
    have eS := hGGexpH x1 w0 X1 W0
    simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
      p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, q00, q01, q02, q03, q10, q11, q12,
      q13, q20, q21, q22, q23, iv2, iv4, inv_neg, inv_one] at eZ00 eZ01 eZ02 eZ20 eZ21 eZ22 eA eS
    have hz0 : lowVec C.zv j0 = 3 * lowVec C.zv c5 := by
        linear_combination (-2) * eZ00 + (1) * eZ01 + (2) * eZ20 + (2) * eZ21 + ((1) * lowVec C.zv j0 + (3) * lowVec C.zv c5 + (4) * lowVec C.zv j1) * h7
    have hz1 : lowVec C.zv j1 = 2 * lowVec C.zv c5 := by
        linear_combination (-2) * eZ00 + (-3) * eZ01 + (-1) * eZ21 + ((-9) * lowVec C.zv j1 + (-6) * lowVec C.zv c5 + (-6) * lowVec C.zv b3) * h7
    have hz2 : lowVec C.zv j2 = 3 * lowVec C.zv c5 := by
        linear_combination (-3) * eZ00 + (1) * eZ01 + (2) * eZ20 + (-1) * eZ21 + ((2) * lowVec C.zv j2 + (-1) * lowVec C.zv c5 + (2) * lowVec C.zv j0 + (-2) * lowVec C.zv b3) * h7
    have hzB : lowVec C.zv b3 = 4 * lowVec C.zv c5 := by
        linear_combination (1) * eZ01 + (-1) * eZ20 + ((1) * lowVec C.zv b3 + (2) * lowVec C.zv j1) * h7
    have hzi0 : (lowVec C.zv j0)⁻¹ = 5 * (lowVec C.zv c5)⁻¹ := by rw [hz0, mul_inv, iv3]
    have hzi1 : (lowVec C.zv j1)⁻¹ = 4 * (lowVec C.zv c5)⁻¹ := by rw [hz1, mul_inv, iv2]
    have hzi2 : (lowVec C.zv j2)⁻¹ = 5 * (lowVec C.zv c5)⁻¹ := by rw [hz2, mul_inv, iv3]
    have hziB : (lowVec C.zv b3)⁻¹ = 2 * (lowVec C.zv c5)⁻¹ := by rw [hzB, mul_inv, iv4]
    have hRA : C.lowF x1 w0 = 2 * lowVec C.zv c5 := by
        linear_combination eA + (8) * hz0 + (-4) * hz1 + (-2) * hz2 + (4) * hzB + (4) * lowVec C.zv c5 * h7
    have hSA : C.highF x1 w0 = κ * (1 * (lowVec C.zv c5)⁻¹) := by
        linear_combination eS + (κ * 8) * hzi0 + (κ * -2) * hzi1 + (κ * -4) * hzi2 + (κ * 8) * hziB + (5 * κ) * (lowVec C.zv c5)⁻¹ * h7
    have hlow := C.lowF_highF (show C.lowF x1 w0 ≠ 0 by rw [hRA]; exact mul_ne_zero s5c_k7_two_ne hzC)
    rw [hSA] at hlow
    exact mul_ne_zero hκ (mul_ne_zero one_ne_zero (inv_ne_zero hzC)) hlow
  · have hπ0 : C.P2.τ j0 = 1 := by rw [← Pj0, hn 0 g0]; rfl
    have hπ1 : C.P2.τ j1 = 2 := by rw [← Pj1, hn 1 g1]; rfl
    have hπ2 : C.P2.τ j2 = 0 := by rw [← Pj2, hn 2 g2]; rfl
    have eZ10 := hGGexp x1 w0 X1 W0
    rw [hzr x1 X1 za w0 W0] at eZ10
    have eZ11 := hGGexp x1 w1 X1 W1
    rw [hzr x1 X1 za w1 W1] at eZ11
    have eZ12 := hGGexp x1 w2 X1 W2
    rw [hzr x1 X1 za w2 W2] at eZ12
    have eZ20 := hGGexp x2 w0 X2 W0
    rw [hzr x2 X2 zb w0 W0] at eZ20
    have eZ21 := hGGexp x2 w1 X2 W1
    rw [hzr x2 X2 zb w1 W1] at eZ21
    have eZ22 := hGGexp x2 w2 X2 W2
    rw [hzr x2 X2 zb w2 W2] at eZ22
    have eA := hGGexp x0 w0 X0 W0
    have eS := hGGexpH x0 w0 X0 W0
    simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
      p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, q00, q01, q02, q03, q10, q11, q12,
      q13, q20, q21, q22, q23, iv2, iv4, inv_neg, inv_one] at eZ10 eZ11 eZ12 eZ20 eZ21 eZ22 eA eS
    have hz0 : lowVec C.zv j0 = 1 * lowVec C.zv c5 := by
        linear_combination (-1) * eZ10 + (1) * eZ20 + (1) * eZ21 + ((-1) * lowVec C.zv j0 + (1) * lowVec C.zv c5 + (2) * lowVec C.zv j1) * h7
    have hz1 : lowVec C.zv j1 = 5 * lowVec C.zv c5 := by
        linear_combination (2) * eZ10 + (-1) * eZ11 + (-2) * eZ21 + ((-1) * lowVec C.zv j1 + (-3) * lowVec C.zv c5 + (4) * lowVec C.zv j0) * h7
    have hz2 : lowVec C.zv j2 = 5 * lowVec C.zv c5 := by
        linear_combination (-2) * eZ10 + (-1) * eZ11 + (-2) * eZ20 + (1) * eZ21 + ((-1) * lowVec C.zv j2 + (-3) * lowVec C.zv c5 + (-2) * lowVec C.zv j0 + (4) * lowVec C.zv j1 + (-2) * lowVec C.zv b3) * h7
    have hzB : lowVec C.zv b3 = 1 * lowVec C.zv c5 := by
        linear_combination (1) * eZ10 + (2) * eZ11 + (-3) * eZ20 + ((1) * lowVec C.zv b3 + (1) * lowVec C.zv c5 + (-2) * lowVec C.zv j0 + (-6) * lowVec C.zv j1) * h7
    have hzi0 : (lowVec C.zv j0)⁻¹ = 1 * (lowVec C.zv c5)⁻¹ := by rw [hz0, mul_inv, inv_one]
    have hzi1 : (lowVec C.zv j1)⁻¹ = 3 * (lowVec C.zv c5)⁻¹ := by rw [hz1, mul_inv, iv5]
    have hzi2 : (lowVec C.zv j2)⁻¹ = 3 * (lowVec C.zv c5)⁻¹ := by rw [hz2, mul_inv, iv5]
    have hziB : (lowVec C.zv b3)⁻¹ = 1 * (lowVec C.zv c5)⁻¹ := by rw [hzB, mul_inv, inv_one]
    have hRA : C.lowF x0 w0 = 4 * lowVec C.zv c5 := by
        linear_combination eA + (-2) * hz0 + (4) * hz1 + (-1) * hz2 + (8) * hzB + (3) * lowVec C.zv c5 * h7
    have hSA : C.highF x0 w0 = κ * (4 * (lowVec C.zv c5)⁻¹) := by
        linear_combination eS + (κ * -4) * hzi0 + (κ * 2) * hzi1 + (κ * -1) * hzi2 + (κ * 4) * hziB + (1 * κ) * (lowVec C.zv c5)⁻¹ * h7
    have hlow := C.lowF_highF (show C.lowF x0 w0 ≠ 0 by rw [hRA]; exact mul_ne_zero s5c_k7_four_ne hzC)
    rw [hSA] at hlow
    exact mul_ne_zero hκ (mul_ne_zero s5c_k7_four_ne (inv_ne_zero hzC)) hlow
  · have hπ0 : C.P2.τ j0 = 2 := by rw [← Pj0, hn 0 g0]; rfl
    have hπ1 : C.P2.τ j1 = 0 := by rw [← Pj1, hn 1 g1]; rfl
    have hπ2 : C.P2.τ j2 = 1 := by rw [← Pj2, hn 2 g2]; rfl
    have eZ00 := hGGexp x0 w0 X0 W0
    rw [hzr x0 X0 za w0 W0] at eZ00
    have eZ01 := hGGexp x0 w1 X0 W1
    rw [hzr x0 X0 za w1 W1] at eZ01
    have eZ02 := hGGexp x0 w2 X0 W2
    rw [hzr x0 X0 za w2 W2] at eZ02
    have eZ10 := hGGexp x1 w0 X1 W0
    rw [hzr x1 X1 zb w0 W0] at eZ10
    have eZ11 := hGGexp x1 w1 X1 W1
    rw [hzr x1 X1 zb w1 W1] at eZ11
    have eZ12 := hGGexp x1 w2 X1 W2
    rw [hzr x1 X1 zb w2 W2] at eZ12
    have eA := hGGexp x2 w0 X2 W0
    have eS := hGGexpH x2 w0 X2 W0
    simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
      p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, q00, q01, q02, q03, q10, q11, q12,
      q13, q20, q21, q22, q23, iv2, iv4, inv_neg, inv_one] at eZ00 eZ01 eZ02 eZ10 eZ11 eZ12 eA eS
    have hz0 : lowVec C.zv j0 = 6 * lowVec C.zv c5 := by
        linear_combination (1) * eZ00 + (3) * eZ01 + (-1) * eZ11 + ((2) * lowVec C.zv c5 + (4) * lowVec C.zv j1 + (4) * lowVec C.zv b3 + (-4) * lowVec C.zv j0) * h7
    have hz1 : lowVec C.zv j1 = 6 * lowVec C.zv c5 := by
        linear_combination (-1) * eZ00 + (3) * eZ01 + (-1) * eZ10 + (-3) * eZ11 + ((7) * lowVec C.zv j1 + (-2) * lowVec C.zv c5 + (-9) * lowVec C.zv j0) * h7
    have hz2 : lowVec C.zv j2 = 4 * lowVec C.zv c5 := by
        linear_combination (3) * eZ00 + (-3) * eZ10 + (-3) * eZ11 + ((1) * lowVec C.zv j2 + (-4) * lowVec C.zv c5 + (-9) * lowVec C.zv j0) * h7
    have hzB : lowVec C.zv b3 = 4 * lowVec C.zv c5 := by
        linear_combination (-3) * eZ00 + (1) * eZ01 + (2) * eZ10 + ((-1) * lowVec C.zv b3 + (1) * lowVec C.zv j0 + (4) * lowVec C.zv j1) * h7
    have hzi0 : (lowVec C.zv j0)⁻¹ = 6 * (lowVec C.zv c5)⁻¹ := by rw [hz0, mul_inv, iv6]
    have hzi1 : (lowVec C.zv j1)⁻¹ = 6 * (lowVec C.zv c5)⁻¹ := by rw [hz1, mul_inv, iv6]
    have hzi2 : (lowVec C.zv j2)⁻¹ = 2 * (lowVec C.zv c5)⁻¹ := by rw [hz2, mul_inv, iv4]
    have hziB : (lowVec C.zv b3)⁻¹ = 2 * (lowVec C.zv c5)⁻¹ := by rw [hzB, mul_inv, iv4]
    have hRA : C.lowF x2 w0 = 4 * lowVec C.zv c5 := by
        linear_combination eA + (1) * hz0 + (-2) * hz1 + (-4) * hz2 + (2) * hzB + (-2) * lowVec C.zv c5 * h7
    have hSA : C.highF x2 w0 = κ * (4 * (lowVec C.zv c5)⁻¹) := by
        linear_combination eS + (κ * 1) * hzi0 + (κ * -4) * hzi1 + (κ * -16) * hzi2 + (κ * 2) * hziB + (-6 * κ) * (lowVec C.zv c5)⁻¹ * h7
    have hlow := C.lowF_highF (show C.lowF x2 w0 ≠ 0 by rw [hRA]; exact mul_ne_zero s5c_k7_four_ne hzC)
    rw [hSA] at hlow
    exact mul_ne_zero hκ (mul_ne_zero s5c_k7_four_ne (inv_ne_zero hzC)) hlow
  · have hπ0 : C.P2.τ j0 = 2 := by rw [← Pj0, hn 0 g0]; rfl
    have hπ1 : C.P2.τ j1 = 0 := by rw [← Pj1, hn 1 g1]; rfl
    have hπ2 : C.P2.τ j2 = 1 := by rw [← Pj2, hn 2 g2]; rfl
    have eZ00 := hGGexp x0 w0 X0 W0
    rw [hzr x0 X0 za w0 W0] at eZ00
    have eZ01 := hGGexp x0 w1 X0 W1
    rw [hzr x0 X0 za w1 W1] at eZ01
    have eZ02 := hGGexp x0 w2 X0 W2
    rw [hzr x0 X0 za w2 W2] at eZ02
    have eZ20 := hGGexp x2 w0 X2 W0
    rw [hzr x2 X2 zb w0 W0] at eZ20
    have eZ21 := hGGexp x2 w1 X2 W1
    rw [hzr x2 X2 zb w1 W1] at eZ21
    have eZ22 := hGGexp x2 w2 X2 W2
    rw [hzr x2 X2 zb w2 W2] at eZ22
    have eA := hGGexp x1 w0 X1 W0
    have eS := hGGexpH x1 w0 X1 W0
    simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
      p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, q00, q01, q02, q03, q10, q11, q12,
      q13, q20, q21, q22, q23, iv2, iv4, inv_neg, inv_one] at eZ00 eZ01 eZ02 eZ20 eZ21 eZ22 eA eS
    have hz0 : lowVec C.zv j0 = 3 * lowVec C.zv c5 := by
        linear_combination (-1) * eZ00 + (-3) * eZ01 + (-2) * eZ20 + (-3) * eZ21 + ((-9) * lowVec C.zv c5 + (-4) * lowVec C.zv j1 + (-6) * lowVec C.zv b3) * h7
    have hz1 : lowVec C.zv j1 = 2 * lowVec C.zv c5 := by
        linear_combination (3) * eZ00 + (-2) * eZ01 + (1) * eZ20 + (2) * eZ21 + ((-3) * lowVec C.zv j1 + (2) * lowVec C.zv c5 + (2) * lowVec C.zv j0 + (2) * lowVec C.zv j2 + (2) * lowVec C.zv b3) * h7
    have hz2 : lowVec C.zv j2 = 3 * lowVec C.zv c5 := by
        linear_combination (-1) * eZ00 + (1) * eZ20 + (3) * eZ21 + ((1) * lowVec C.zv j2 + (3) * lowVec C.zv c5 + (2) * lowVec C.zv j0 + (2) * lowVec C.zv j1) * h7
    have hzB : lowVec C.zv b3 = 1 * lowVec C.zv c5 := by
        linear_combination (-2) * eZ00 + (3) * eZ01 + (-1) * eZ21 + ((1) * lowVec C.zv b3 + (1) * lowVec C.zv c5 + (-2) * lowVec C.zv j0 + (4) * lowVec C.zv j1 + (-2) * lowVec C.zv j2) * h7
    have hzi0 : (lowVec C.zv j0)⁻¹ = 5 * (lowVec C.zv c5)⁻¹ := by rw [hz0, mul_inv, iv3]
    have hzi1 : (lowVec C.zv j1)⁻¹ = 4 * (lowVec C.zv c5)⁻¹ := by rw [hz1, mul_inv, iv2]
    have hzi2 : (lowVec C.zv j2)⁻¹ = 5 * (lowVec C.zv c5)⁻¹ := by rw [hz2, mul_inv, iv3]
    have hziB : (lowVec C.zv b3)⁻¹ = 1 * (lowVec C.zv c5)⁻¹ := by rw [hzB, mul_inv, inv_one]
    have hRA : C.lowF x1 w0 = 5 * lowVec C.zv c5 := by
        linear_combination eA + (4) * hz0 + (4) * hz1 + (4) * hz2 + (4) * hzB + (5) * lowVec C.zv c5 * h7
    have hSA : C.highF x1 w0 = κ * (2 * (lowVec C.zv c5)⁻¹) := by
        linear_combination eS + (κ * 2) * hzi0 + (κ * 2) * hzi1 + (κ * 16) * hzi2 + (κ * 8) * hziB + (16 * κ) * (lowVec C.zv c5)⁻¹ * h7
    have hlow := C.lowF_highF (show C.lowF x1 w0 ≠ 0 by rw [hRA]; exact mul_ne_zero n5 hzC)
    rw [hSA] at hlow
    exact mul_ne_zero hκ (mul_ne_zero s5c_k7_two_ne (inv_ne_zero hzC)) hlow
  · have hπ0 : C.P2.τ j0 = 2 := by rw [← Pj0, hn 0 g0]; rfl
    have hπ1 : C.P2.τ j1 = 0 := by rw [← Pj1, hn 1 g1]; rfl
    have hπ2 : C.P2.τ j2 = 1 := by rw [← Pj2, hn 2 g2]; rfl
    have eZ10 := hGGexp x1 w0 X1 W0
    rw [hzr x1 X1 za w0 W0] at eZ10
    have eZ11 := hGGexp x1 w1 X1 W1
    rw [hzr x1 X1 za w1 W1] at eZ11
    have eZ12 := hGGexp x1 w2 X1 W2
    rw [hzr x1 X1 za w2 W2] at eZ12
    have eZ20 := hGGexp x2 w0 X2 W0
    rw [hzr x2 X2 zb w0 W0] at eZ20
    have eZ21 := hGGexp x2 w1 X2 W1
    rw [hzr x2 X2 zb w1 W1] at eZ21
    have eZ22 := hGGexp x2 w2 X2 W2
    rw [hzr x2 X2 zb w2 W2] at eZ22
    have eA := hGGexp x0 w0 X0 W0
    have eS := hGGexpH x0 w0 X0 W0
    simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
      p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, q00, q01, q02, q03, q10, q11, q12,
      q13, q20, q21, q22, q23, iv2, iv4, inv_neg, inv_one] at eZ10 eZ11 eZ12 eZ20 eZ21 eZ22 eA eS
    have hz0 : lowVec C.zv j0 = 1 * lowVec C.zv c5 := by
        linear_combination (3) * eZ11 + (-1) * eZ20 + (2) * eZ21 + ((8) * lowVec C.zv j0 + (5) * lowVec C.zv c5 + (-2) * lowVec C.zv j1 + (2) * lowVec C.zv b3) * h7
    have hz1 : lowVec C.zv j1 = 5 * lowVec C.zv c5 := by
        linear_combination (1) * eZ10 + (3) * eZ11 + (2) * eZ20 + (-3) * eZ21 + ((-5) * lowVec C.zv j1 + (1) * lowVec C.zv c5 + (6) * lowVec C.zv j0 + (-4) * lowVec C.zv j2 + (2) * lowVec C.zv b3) * h7
    have hz2 : lowVec C.zv j2 = 5 * lowVec C.zv c5 := by
        linear_combination (1) * eZ10 + (1) * eZ11 + (-1) * eZ20 + (-3) * eZ21 + ((-1) * lowVec C.zv j2 + (-3) * lowVec C.zv c5 + (1) * lowVec C.zv j0 + (-2) * lowVec C.zv j1) * h7
    have hzB : lowVec C.zv b3 = 2 * lowVec C.zv c5 := by
        linear_combination (3) * eZ10 + (-3) * eZ21 + ((1) * lowVec C.zv b3 + (-2) * lowVec C.zv c5) * h7
    have hzi0 : (lowVec C.zv j0)⁻¹ = 1 * (lowVec C.zv c5)⁻¹ := by rw [hz0, mul_inv, inv_one]
    have hzi1 : (lowVec C.zv j1)⁻¹ = 3 * (lowVec C.zv c5)⁻¹ := by rw [hz1, mul_inv, iv5]
    have hzi2 : (lowVec C.zv j2)⁻¹ = 3 * (lowVec C.zv c5)⁻¹ := by rw [hz2, mul_inv, iv5]
    have hziB : (lowVec C.zv b3)⁻¹ = 4 * (lowVec C.zv c5)⁻¹ := by rw [hzB, mul_inv, iv2]
    have hRA : C.lowF x0 w0 = 2 * lowVec C.zv c5 := by
        linear_combination eA + (-1) * hz0 + (-4) * hz1 + (2) * hz2 + (8) * hzB + (1) * lowVec C.zv c5 * h7
    have hSA : C.highF x0 w0 = κ * (1 * (lowVec C.zv c5)⁻¹) := by
        linear_combination eS + (κ * -1) * hzi0 + (κ * -2) * hzi1 + (κ * 4) * hzi2 + (κ * 4) * hziB + (4 * κ) * (lowVec C.zv c5)⁻¹ * h7
    have hlow := C.lowF_highF (show C.lowF x0 w0 ≠ 0 by rw [hRA]; exact mul_ne_zero s5c_k7_two_ne hzC)
    rw [hSA] at hlow
    exact mul_ne_zero hκ (mul_ne_zero one_ne_zero (inv_ne_zero hzC)) hlow

/-- §3 of part four (permutation in the same direction, `k ∝ h`): the alignment lemma reduces it to
the three-point character lemma (all inputs complex). -/
theorem mixed_odd_false (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 2)
    (hG : C.P1.cols petG = C.P2.cols petG) (hR : C.RevData) (hE : ¬ GEven C.P1.τ C.P2.τ) :
    False := by
  have hr2 : C.P2.r = C.P1.r ^ 2 := r_sq_of_ρ C.P1 C.P2 h1 h2
  have hGj : ∀ j, C.P1.τ j ∈ petG ↔ C.P2.τ j ∈ petG := fun j => by
    have := Finset.ext_iff.1 hG j
    simpa only [PetPar.cols, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hADj : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hR.hA j
    simpa only [PetPar.cols, Finset.mem_filter, Finset.mem_univ, true_and] using this
  obtain ⟨u', v', Z, α, β, φ, ψ, hu', hv', hZ, hφ, hψ, heq⟩ :=
    align_odd C.P1.hr C.P1.hu C.P2.hu hGj hADj hE C.hz
  refine char_lemma C.P1.hr hu' hv' hZ fun g g' _ => ?_
  have hF := C.norm_F_sq (C.P1.σ.symm (α.symm g)) (C.P2.σ.symm (β.symm g'))
  have h := heq (α.symm g) (β.symm g')
  simp only [Equiv.apply_symm_apply] at h
  have hFe : C.F (C.P1.σ.symm (α.symm g)) (C.P2.σ.symm (β.symm g')) =
      φ (α.symm g) * ψ (β.symm g') * charL C.P1.r u' v' Z g g' := by
    simp only [F, PetPar.Q, Equiv.apply_symm_apply, hr2]
    exact h
  rw [hFe, norm_mul, norm_mul, hφ, hψ, one_mul, one_mul] at hF
  exact hF

/-- **At a mixed vertex the triples are distinct** (part four of the four-base note). Assembly: part
three gives coincidence in reversed order; for an even permutation, the count shows that `R` has at
most one nonzero row (otherwise pass to the dual data), and §2 applies; for an odd permutation, §3
applies. -/
theorem mixed_groups_ne (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 2) :
    C.P1.cols petG ≠ C.P2.cols petG := by
  intro hG
  have hR := C.same_triple hG
  by_cases hE : GEven C.P1.τ C.P2.τ
  · rcases C.mixed_count h1 h2 with hm | hn
    · exact C.mixed_even_false h1 h2 hG hR hE hm
    · have h1' : C.dual.P1.ρ = 4 := by rw [dual_P1, PetPar.inv_ρ, h2, k7_two_sq]
      have h2' : C.dual.P2.ρ = 2 := by rw [dual_P2, PetPar.inv_ρ, h1, k7_four_sq]
      have hG' : C.dual.P1.cols petG = C.dual.P2.cols petG := by
        simp only [dual_P1, dual_P2, PetPar.inv_cols_G]; exact hG.symm
      exact C.dual.mixed_even_false h1' h2' hG' (C.dual.same_triple hG') (gEven_dual hE)
        (by rw [C.dual_Rrows]; exact hn)
  · exact C.mixed_odd_false h1 h2 hG hR hE

end VConf

/-! ## 7. The reversed case at a middle vertex (part five of the four-base note,
`notes/reverse-middle.md`)

Both incident tables have `ρ = 4`, and at each of the two outer bases the triple differs from the
triple of the third edge at that basis.
**Proposition**: the triples at the common basis are distinct. By part three, equal triples are
only possible with coincidence in reversed order, `c = d`, constant `β`, and constant leading
coefficients on each of the two pairs; we derive a contradiction in this case. Notation: `zl` is the
leading coefficient of the common phase (nowhere zero since `β` is constant); `hG1 j`, `hG2 j` are
the values of `h = (4, 2, 1)` at the label of `j` in the two tables (`h_j`, `p_j` of part five);
the leading coefficient on `B = A₁ = D₂` is `b`, and that on `C = D₁ = A₂` is `g`. -/

namespace VConf

variable (C : VConf)

/-- The leading coefficient of the common phase. -/
noncomputable def zl : ZMod 7 → k7 := lowVec C.zv

/-- The value of `h` at the label of `j` in the first table (the `A` rows of `petCoef` are
`(ρ, ρ², 1)` on the `G` columns). -/
noncomputable def hG1 (j : ZMod 7) : k7 := petCoef C.P1.ρ 3 (C.P1.τ j)

/-- The value of `h` at the label of `j` in the second table. -/
noncomputable def hG2 (j : ZMod 7) : k7 := petCoef C.P2.ρ 3 (C.P2.τ j)

/-! ### 7.1 Private auxiliary lemmas: the two leading terms of the cell `(A, D)` -/

private theorem s5c3_pc4 :
    petCoef 4 3 3 = 1 ∧ petCoef 4 3 4 = -1 ∧ petCoef 4 3 5 = 2 ∧ petCoef 4 3 6 = 4 ∧
    petCoef 4 4 3 = -1 ∧ petCoef 4 4 4 = 1 ∧ petCoef 4 4 5 = 4 ∧ petCoef 4 4 6 = 2 ∧
    petCoef 4 5 3 = 2 ∧ petCoef 4 5 4 = 4 ∧ petCoef 4 5 5 = 1 ∧ petCoef 4 5 6 = -1 ∧
    petCoef 4 6 3 = 4 ∧ petCoef 4 6 4 = 2 ∧ petCoef 4 6 5 = -1 ∧ petCoef 4 6 6 = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c33, c34, c35,
    c36, -, -, -, c43, c44, c45, c46, -, -, -, c53, c54, c55, c56, -, -, -, c63, c64, c65,
    c66⟩ := s5c2_pc 4
  exact ⟨c33, c34, by rw [c35, k7_four_sq], c36, c43, c44, c45, by rw [c46, k7_four_sq],
    by rw [c53, k7_four_sq], c54, c55, c56, c63, by rw [c64, k7_four_sq], c65, c66⟩

/-- The algebraic part of §1 of part five: the `E` coefficients of `[F]_{AD}` and `[F']_{AD}`
vanish simultaneously or are simultaneously nonzero (`q' = ε_B ε_C q / (abg)`), and the `-c` layer
of `[F']_{AA}` is `(2q'/V) E`. -/
private theorem s5c3_ad_alg {L35 L36 H35 H36 A33 A43 wB wC vB vC κ μ σ τ : k7}
    (h7 : (7 : k7) = 0) (hwB : wB ≠ 0) (hwC : wC ≠ 0) (hκ : κ ≠ 0) (hμ : μ ≠ 0)
    (hκB : vB * wB = κ) (hκC : vC * wC = κ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    (eL : L35 - L36 = 4 * σ * wB - 3 * τ * wC) (eH : H35 - H36 = 4 * σ * vB - 3 * τ * vC)
    (eA : A33 = 2 * μ * (σ * vB + τ * vC)) (eA' : A43 = -A33) :
    (L35 = L36 ↔ H35 = H36) ∧ (H35 ≠ H36 → A33 ≠ 0 ∧ A43 ≠ 0) := by
  have hvB : vB ≠ 0 := fun h => hκ (by rw [← hκB, h, zero_mul])
  have hvC : vC ≠ 0 := fun h => hκ (by rw [← hκC, h, zero_mul])
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have hq : 4 * σ * wB - 3 * τ * wC = 0 := by rw [← eL, h, sub_self]
    have : (H35 - H36) * (wB * wC) = 0 := by
      linear_combination (wB * wC) * eH + (4 * σ * wC) * hκB - (3 * τ * wB) * hκC +
        (κ * σ * τ) * hq - (4 * τ * κ * wB) * hσ + (3 * σ * κ * wC) * hτ +
        κ * (σ * wC - τ * wB) * h7
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hwB hwC))
  · have hq : 4 * σ * vB - 3 * τ * vC = 0 := by rw [← eH, h, sub_self]
    have : (L35 - L36) * (vB * vC) = 0 := by
      linear_combination (vB * vC) * eL + (4 * σ * vC) * hκB - (3 * τ * vB) * hκC +
        (κ * σ * τ) * hq - (4 * τ * κ * vB) * hσ + (3 * σ * κ * vC) * hτ +
        κ * (σ * vC - τ * vB) * h7
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hvB hvC))
  · have hA : A33 ≠ 0 := by
      intro hz
      apply h
      have hs : σ * vB + τ * vC = 0 := by
        have : 2 * μ * (σ * vB + τ * vC) = 0 := by rw [← eA, hz]
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero s5c_k7_two_ne hμ)
      linear_combination eH + 4 * hs - τ * vC * h7
    exact ⟨hA, by rw [eA']; exact neg_ne_zero.2 hA⟩

/-- Equation (3) of §1 of part five: `q = q' = 0`, i.e. the `E` coefficient of the zero layer of the
cell `(A, D)` vanishes, and the leading terms in both the forward and inverse directions on the cell
`(A, D)` are constant matrices (`[F]_{AD} = (∑ z_j h_j - 3g)J + 2qE`; if `q ≠ 0`, the `-c` layer
`(2q'/V)E` of the inverse direction on `(A, A)` is nowhere zero, while the leading terms of both
directions on `(A, D)` each have at least two nonzero entries and disjoint supports, so the
valuation difference of two rows takes the three values `0, v(7), -v(7)`, a contradiction). -/
theorem mid_AD_const (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 4) (hG : C.P1.cols petG = C.P2.cols petG)
    (hR : C.RevData) :
    ∀ i ∈ C.P1.rows petA, ∀ i' ∈ C.P1.rows petA, ∀ k ∈ C.P2.rows petD, ∀ k' ∈ C.P2.rows petD,
      C.lowF i k = C.lowF i' k' ∧ C.highF i k = C.highF i' k' := by
  obtain ⟨hB, hCD, hpar, hβ, hlA, hlD⟩ := hR
  have hc : 0 < C.P1.par := C.P1.hval
  have tB : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hB j
    simpa only [s5c_mem_cols] using this
  have tC : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hCD j
    simpa only [s5c_mem_cols] using this
  have tG : ∀ j, C.P1.τ j ∈ petG ↔ C.P2.τ j ∈ petG := fun j => by
    have := Finset.ext_iff.1 hG j
    simpa only [s5c_mem_cols] using this
  have h7 : (7 : k7) = 0 := by
    have := (k7_cast_eq_zero 7).2 dvd_rfl
    push_cast at this
    exact this
  have iv2 : (2 : k7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  have iv4 : (4 : k7)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  obtain ⟨p33, p34, p35, p36, p43, p44, p45, p46, p53, p54, p55, p56, p63, p64, p65, p66⟩ :=
    s5c3_pc4
  obtain ⟨i3, hi3⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i4, hi4⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨a3, ha3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have i3A : C.P1.σ i3 ∈ petA := by rw [hi3]; decide
  have i4A : C.P1.σ i4 ∈ petA := by rw [hi4]; decide
  have k5D : C.P2.σ k5 ∈ petD := by rw [hk5]; decide
  have k6D : C.P2.σ k6 ∈ petD := by rw [hk6]; decide
  have a3A : C.P2.σ a3 ∈ petA := by rw [ha3]; decide
  obtain ⟨b3, t1b3⟩ : ∃ j, C.P1.τ j = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨b4, t1b4⟩ : ∃ j, C.P1.τ j = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c5, t1c5⟩ : ∃ j, C.P1.τ j = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c6, t1c6⟩ : ∃ j, C.P1.τ j = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have Pb3 : C.P1.τ.symm 3 = b3 := by rw [← t1b3, Equiv.symm_apply_apply]
  have Pb4 : C.P1.τ.symm 4 = b4 := by rw [← t1b4, Equiv.symm_apply_apply]
  have Pc5 : C.P1.τ.symm 5 = c5 := by rw [← t1c5, Equiv.symm_apply_apply]
  have Pc6 : C.P1.τ.symm 6 = c6 := by rw [← t1c6, Equiv.symm_apply_apply]
  have hb34 : b3 ≠ b4 := fun e => by rw [e, t1b4] at t1b3; exact absurd t1b3 (by decide)
  have hc56 : c5 ≠ c6 := fun e => by rw [e, t1c6] at t1c5; exact absurd t1c5 (by decide)
  have b3A : C.P1.τ b3 ∈ petA := by rw [t1b3]; decide
  have b4A : C.P1.τ b4 ∈ petA := by rw [t1b4]; decide
  have c5D : C.P1.τ c5 ∈ petD := by rw [t1c5]; decide
  have c6D : C.P1.τ c6 ∈ petD := by rw [t1c6]; decide
  have b3D2 := (tB b3).1 b3A
  have b4D2 := (tB b4).1 b4A
  have c5A2 := (tC c5).1 c5D
  have c6A2 := (tC c6).1 c6D
  have tAD : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.term i k = C.term i3 k5 :=
    fun i k hi hk => C.term_congr (Or.inr (Or.inl ⟨hi, i3A⟩)) (Or.inr (Or.inr ⟨hk, k5D⟩))
  have tAA : ∀ i a, C.P1.σ i ∈ petA → C.P2.σ a ∈ petA → C.term i a = C.term i3 a3 :=
    fun i a hi ha => C.term_congr (Or.inr (Or.inl ⟨hi, i3A⟩)) (Or.inr (Or.inl ⟨ha, a3A⟩))
  -- the cell `(A, D)`: all seven terms lie in the same layer
  have vX : ∀ j, val (C.term i3 k5 j) = C.β j := by
    intro j
    rcases pet_groups (C.P1.τ j) with g | a | d
    · rw [s5c2_vt' C (s5c2_pA0 i3A (s5c2_G_notA g)) (s5c2_pD0 k5D (s5c2_G_notD ((tG j).1 g)))]
      ring
    · rw [s5c2_vt' C (s5c2_pAA i3A a) (s5c2_pDD k5D ((tB j).1 a)), hpar]; ring
    · rw [s5c2_vt' C (s5c2_pA0 i3A (s5c2_D_notA d)) (s5c2_pD0 k5D (s5c2_A_notD ((tC j).1 d)))]
      ring
  have vXc : ∀ j j', val (C.term i3 k5 j) = val (C.term i3 k5 j') := fun j j' => by
    rw [vX, vX, hβ j j']
  have hXne := C.term_ne i3 k5
  have hLX : ∀ j, j ∈ lowSet (C.term i3 k5) := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin (C.term i3 k5)
    exact s5c2_mem_lowSet.2 ((vXc j j1).trans hj1)
  have hHX : ∀ j, j ∈ highSet (C.term i3 k5) := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmax (C.term i3 k5)
    exact s5c2_mem_highSet.2 ((vXc j j1).trans hj1)
  obtain ⟨κ, hκ, hκX⟩ := s5c2_hv_lv hXne vXc
  -- the cell `(A, A)`: the highest layer consists of the two pairs
  have vY : ∀ j, val (C.term i3 a3 j) = C.β j + (if C.P1.τ j ∈ petG then 0 else C.P1.par) := by
    intro j
    rcases pet_groups (C.P1.τ j) with g | a | d
    · rw [if_pos g, s5c2_vt' C (s5c2_pA0 i3A (s5c2_G_notA g))
        (s5c2_pA0 a3A (s5c2_G_notA ((tG j).1 g)))]
      ring
    · rw [if_neg (notG_of_A a), s5c2_vt' C (s5c2_pAA i3A a)
        (s5c2_pA0 a3A (s5c2_D_notA ((tB j).1 a)))]
      ring
    · rw [if_neg (notG_of_D d), s5c2_vt' C (s5c2_pA0 i3A (s5c2_D_notA d))
        (s5c2_pAA a3A ((tC j).1 d)), hpar]
      ring
  have hYne := C.term_ne i3 a3
  have hSmem : ∀ j, C.P1.τ j ∉ petG → j ∈ ({b3, b4, c5, c6} : Finset (ZMod 7)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases pet_groups (C.P1.τ j) with g | a | d
    · exact absurd g hj
    · rcases s5c2_A_cases _ a with e | e
      · left; exact C.P1.τ.injective (e.trans t1b3.symm)
      · right; left; exact C.P1.τ.injective (e.trans t1b4.symm)
    · rcases s5c2_D_cases _ d with e | e
      · right; right; left; exact C.P1.τ.injective (e.trans t1c5.symm)
      · right; right; right; exact C.P1.τ.injective (e.trans t1c6.symm)
  have hSnG : ∀ j ∈ ({b3, b4, c5, c6} : Finset (ZMod 7)), C.P1.τ j ∉ petG := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact notG_of_A b3A
    · exact notG_of_A b4A
    · exact notG_of_D c5D
    · exact notG_of_D c6D
  obtain ⟨hHY, mb3⟩ := s5c2_top (x := C.term i3 a3) (S := {b3, b4, c5, c6}) (a := b3)
    (fun j hj => by rw [vY, vY, if_neg (hSnG j hj), if_neg (notG_of_A b3A), hβ j b3])
    (fun j hj => by
      have hjG : C.P1.τ j ∈ petG := by_contra fun h => hj (hSmem j h)
      rw [vY, vY, if_pos hjG, if_neg (notG_of_A b3A), hβ j b3]
      linarith)
  have hSY : ∀ j ∈ ({b3, b4, c5, c6} : Finset (ZMod 7)), j ∈ highSet (C.term i3 a3) :=
    fun j hj => s5c2_mem_highSet.2 (by
      have e1 := vY j
      have e2 := vY b3
      rw [if_neg (hSnG j hj)] at e1
      rw [if_neg (notG_of_A b3A)] at e2
      rw [e1, hβ j b3, ← e2]
      exact s5c2_mem_highSet.1 mb3)
  have hpz : ∀ t : ZMod 7, t ∉ petG → patZ 3 t = patZ 5 t + 1 := by decide
  have hYX : ∀ j, C.P1.τ j ∉ petG → C.term i3 a3 j = C.term i3 k5 j * ι C.P2.u := by
    intro j hj
    have hj2 : C.P2.τ j ∉ petG := fun h => hj ((tG j).2 h)
    simp only [term, ha3, hk5, hpz _ hj2, zpow_add_one₀ (s5c_ιu_ne C.P2)]
    ring
  -- the leading coefficients on the two pairs
  have rB : red (C.term i3 k5 b4 / C.term i3 k5 b3) = 1 := by
    rw [s5c2_term_div C (s5c2_patZ_col (Or.inl ⟨b4A, b3A⟩))
      (s5c2_patZ_col (Or.inr (Or.inl ⟨b4D2, b3D2⟩)))]
    exact (s5c2_red_of_lead (hlA b3 (s5c_mem_cols.2 b3A) b4 (s5c_mem_cols.2 b4A))).2
  have rB' : red (C.term i3 k5 b3 / C.term i3 k5 b4) = 1 := by
    rw [s5c2_term_div C (s5c2_patZ_col (Or.inl ⟨b3A, b4A⟩))
      (s5c2_patZ_col (Or.inr (Or.inl ⟨b3D2, b4D2⟩)))]
    exact (s5c2_red_of_lead (hlA b4 (s5c_mem_cols.2 b4A) b3 (s5c_mem_cols.2 b3A))).2
  have rC : red (C.term i3 k5 c6 / C.term i3 k5 c5) = 1 := by
    rw [s5c2_term_div C (s5c2_patZ_col (Or.inr (Or.inl ⟨c6D, c5D⟩)))
      (s5c2_patZ_col (Or.inl ⟨c6A2, c5A2⟩))]
    exact (s5c2_red_of_lead (hlD c5 (s5c_mem_cols.2 c5D) c6 (s5c_mem_cols.2 c6D))).2
  have rC' : red (C.term i3 k5 c5 / C.term i3 k5 c6) = 1 := by
    rw [s5c2_term_div C (s5c2_patZ_col (Or.inr (Or.inl ⟨c5D, c6D⟩)))
      (s5c2_patZ_col (Or.inl ⟨c5A2, c6A2⟩))]
    exact (s5c2_red_of_lead (hlD c6 (s5c_mem_cols.2 c6D) c5 (s5c_mem_cols.2 c5D))).2
  obtain ⟨wB, hwB⟩ : ∃ w, lowVec (C.term i3 k5) b3 = w := ⟨_, rfl⟩
  obtain ⟨wC, hwC⟩ : ∃ w, lowVec (C.term i3 k5) c5 = w := ⟨_, rfl⟩
  obtain ⟨vB, hvB⟩ : ∃ w, highVec (C.term i3 k5) b3 = w := ⟨_, rfl⟩
  obtain ⟨vC, hvC⟩ : ∃ w, highVec (C.term i3 k5) c5 = w := ⟨_, rfl⟩
  have wB4 : lowVec (C.term i3 k5) b4 = wB := by
    rw [s5c2_lowVec_ratio hXne (hLX b3) (hLX b4), rB, mul_one, hwB]
  have wC6 : lowVec (C.term i3 k5) c6 = wC := by
    rw [s5c2_lowVec_ratio hXne (hLX c5) (hLX c6), rC, mul_one, hwC]
  have vB4 : highVec (C.term i3 k5) b4 = vB := by
    rw [s5c2_highVec_ratio hXne (hHX b3) (hHX b4), rB', mul_one, hvB]
  have vC6 : highVec (C.term i3 k5) c6 = vC := by
    rw [s5c2_highVec_ratio hXne (hHX c5) (hHX c6), rC', mul_one, hvC]
  have hwB0 : wB ≠ 0 := hwB ▸ s5c2_lowVec_ne hXne (hLX b3)
  have hwC0 : wC ≠ 0 := hwC ▸ s5c2_lowVec_ne hXne (hLX c5)
  have hvB0 : vB ≠ 0 := hvB ▸ s5c2_highVec_ne hXne (hHX b3)
  have hκB : vB * wB = κ := by
    rw [← hvB, ← hwB, hκX b3, mul_assoc, inv_mul_cancel₀ (s5c2_lowVec_ne hXne (hLX b3)),
      mul_one]
  have hκC : vC * wC = κ := by
    rw [← hvC, ← hwC, hκX c5, mul_assoc, inv_mul_cancel₀ (s5c2_lowVec_ne hXne (hLX c5)),
      mul_one]
  obtain ⟨μ, hμd⟩ : ∃ m, m = highVec (C.term i3 a3) b3 / vB := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [hμd]; exact div_ne_zero (s5c2_highVec_ne hYne mb3) hvB0
  have hμY : ∀ j ∈ ({b3, b4, c5, c6} : Finset (ZMod 7)),
      highVec (C.term i3 a3) j = μ * highVec (C.term i3 k5) j := by
    intro j hj
    rw [s5c2_highVec_ratio hYne mb3 (hSY j hj), s5c2_highVec_ratio hXne (hHX b3) (hHX j),
      hYX b3 (notG_of_A b3A), hYX j (hSnG j hj),
      mul_div_mul_right _ _ ((map_ne_zero ι).2 C.P2.u_ne_zero), hμd, hvB]
    field_simp
  -- expansion of the three cells
  have hGc : ∀ i k t, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → t ∈ petG →
      C.P1.coef i (C.P1.τ.symm t) = C.P1.coef i3 (C.P1.τ.symm t) ∧
        C.P2.coef k (C.P1.τ.symm t) = 1 := by
    intro i k t hi hk ht
    have ht' : C.P1.τ (C.P1.τ.symm t) ∈ petG := by rwa [Equiv.apply_symm_apply]
    constructor
    · unfold PetPar.coef; rw [s5c2_coef_pairG _ (Or.inl ⟨i3A, hi⟩) ht', one_mul]
    · unfold PetPar.coef; rw [s5c2_coef_symm]; exact s5c_coef_GD _ ((tG _).1 ht') hk
  have g0 : (0 : ZMod 7) ∈ petG := by decide
  have g1 : (1 : ZMod 7) ∈ petG := by decide
  have g2 : (2 : ZMod 7) ∈ petG := by decide
  obtain ⟨GL0, hGL0⟩ : ∃ G : k7, G =
      lowVec (C.term i3 k5) (C.P1.τ.symm 0) * C.P1.coef i3 (C.P1.τ.symm 0) +
      lowVec (C.term i3 k5) (C.P1.τ.symm 1) * C.P1.coef i3 (C.P1.τ.symm 1) +
      lowVec (C.term i3 k5) (C.P1.τ.symm 2) * C.P1.coef i3 (C.P1.τ.symm 2) := ⟨_, rfl⟩
  obtain ⟨GH0, hGH0⟩ : ∃ G : k7, G =
      highVec (C.term i3 k5) (C.P1.τ.symm 0) * (C.P1.coef i3 (C.P1.τ.symm 0))⁻¹ +
      highVec (C.term i3 k5) (C.P1.τ.symm 1) * (C.P1.coef i3 (C.P1.τ.symm 1))⁻¹ +
      highVec (C.term i3 k5) (C.P1.τ.symm 2) * (C.P1.coef i3 (C.P1.τ.symm 2))⁻¹ := ⟨_, rfl⟩
  have hLexp : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.lowF i k = GL0 +
      wB * (C.P1.coef i b3 * C.P2.coef k b3 + C.P1.coef i b4 * C.P2.coef k b4) +
      wC * (C.P1.coef i c5 * C.P2.coef k c5 + C.P1.coef i c6 * C.P2.coef k c6) := by
    intro i k hi hk
    unfold lowF
    rw [tAD i k hi hk, ← Equiv.sum_comp C.P1.τ.symm, s5c_sum7, (hGc i k 0 hi hk g0).1,
      (hGc i k 0 hi hk g0).2, (hGc i k 1 hi hk g1).1, (hGc i k 1 hi hk g1).2,
      (hGc i k 2 hi hk g2).1, (hGc i k 2 hi hk g2).2, Pb3, Pb4, Pc5, Pc6, hwB, wB4, hwC, wC6,
      hGL0]
    ring
  have hHexp : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.highF i k = GH0 +
      vB * ((C.P1.coef i b3)⁻¹ * (C.P2.coef k b3)⁻¹ + (C.P1.coef i b4)⁻¹ * (C.P2.coef k b4)⁻¹) +
      vC * ((C.P1.coef i c5)⁻¹ * (C.P2.coef k c5)⁻¹ +
        (C.P1.coef i c6)⁻¹ * (C.P2.coef k c6)⁻¹) := by
    intro i k hi hk
    unfold highF
    rw [tAD i k hi hk, ← Equiv.sum_comp C.P1.τ.symm, s5c_sum7, (hGc i k 0 hi hk g0).1,
      (hGc i k 0 hi hk g0).2, (hGc i k 1 hi hk g1).1, (hGc i k 1 hi hk g1).2,
      (hGc i k 2 hi hk g2).1, (hGc i k 2 hi hk g2).2, Pb3, Pb4, Pc5, Pc6, hvB, vB4, hvC, vC6,
      hGH0, inv_one]
    ring
  have hAexp : ∀ i a, C.P1.σ i ∈ petA → C.P2.σ a ∈ petA → C.highF i a = μ *
      (vB * ((C.P1.coef i b3)⁻¹ * (C.P2.coef a b3)⁻¹ + (C.P1.coef i b4)⁻¹ * (C.P2.coef a b4)⁻¹) +
      vC * ((C.P1.coef i c5)⁻¹ * (C.P2.coef a c5)⁻¹ +
        (C.P1.coef i c6)⁻¹ * (C.P2.coef a c6)⁻¹)) := by
    intro i a hi ha
    have nb3 : b3 ∉ ({b4, c5, c6} : Finset (ZMod 7)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (e | e | e) <;> rw [e] at t1b3
      · rw [t1b4] at t1b3; exact absurd t1b3 (by decide)
      · rw [t1c5] at t1b3; exact absurd t1b3 (by decide)
      · rw [t1c6] at t1b3; exact absurd t1b3 (by decide)
    have nb4 : b4 ∉ ({c5, c6} : Finset (ZMod 7)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (e | e) <;> rw [e] at t1b4
      · rw [t1c5] at t1b4; exact absurd t1b4 (by decide)
      · rw [t1c6] at t1b4; exact absurd t1b4 (by decide)
    rw [s5c2_highF_sub C (S := {b3, b4, c5, c6}) (by rw [tAA i a hi ha]; exact hHY), tAA i a hi ha,
      Finset.sum_insert nb3, Finset.sum_insert nb4, Finset.sum_pair hc56,
      hμY b3 (by simp), hμY b4 (by simp), hμY c5 (by simp), hμY c6 (by simp), hvB, vB4, hvC, vC6]
    ring
  -- the four relative arrangements: structural identities, simultaneity of the `E` coefficients,
  -- and the `-c` layer of the cell `(A, A)`
  have key : (C.lowF i4 k6 = C.lowF i3 k5 ∧ C.lowF i4 k5 = C.lowF i3 k6 ∧
      C.highF i4 k6 = C.highF i3 k5 ∧ C.highF i4 k5 = C.highF i3 k6) ∧
      ((C.lowF i3 k5 = C.lowF i3 k6 ↔ C.highF i3 k5 = C.highF i3 k6) ∧
        (C.highF i3 k5 ≠ C.highF i3 k6 → C.highF i3 a3 ≠ 0 ∧ C.highF i4 a3 ≠ 0)) := by
    rcases s5c2_D_cases _ b3D2 with hτb3 | hτb3 <;> rcases s5c2_A_cases _ c5A2 with hτc5 | hτc5
    · -- case τ₂ b₃ = 5, τ₂ c₅ = 3
      have hτb4 : C.P2.τ b4 = 6 := by
        rcases s5c2_D_cases _ b4D2 with e | e
        · exact absurd (C.P2.τ.injective (e.trans hτb3.symm)) (Ne.symm hb34)
        · exact e
      have hτc6 : C.P2.τ c6 = 4 := by
        rcases s5c2_A_cases _ c6A2 with e | e
        · exact absurd (C.P2.τ.injective (e.trans hτc5.symm)) (Ne.symm hc56)
        · exact e
      have eL35 := hLexp i3 k5 i3A k5D
      have eL36 := hLexp i3 k6 i3A k6D
      have eL45 := hLexp i4 k5 i4A k5D
      have eL46 := hLexp i4 k6 i4A k6D
      have eH35 := hHexp i3 k5 i3A k5D
      have eH36 := hHexp i3 k6 i3A k6D
      have eH45 := hHexp i4 k5 i4A k5D
      have eH46 := hHexp i4 k6 i4A k6D
      have eA33 := hAexp i3 a3 i3A a3A
      have eA43 := hAexp i4 a3 i4A a3A
      simp only [PetPar.coef, hi3, hi4, hk5, hk6, ha3, t1b3, t1b4, t1c5, t1c6, hτb3, hτb4, hτc5,
        hτc6, h1, h2, p33, p34, p35, p36, p43, p44, p45, p46, p53, p54, p55, p56, p63, p64, p65,
        p66, iv2, iv4, inv_neg_one, inv_one] at eL35 eL36 eL45 eL46 eH35 eH36 eH45 eH46 eA33 eA43
      refine ⟨⟨by linear_combination eL46 - eL35 + (0 * wB + 0 * wC) * h7,
        by linear_combination eL45 - eL36 + (0 * wB + 0 * wC) * h7,
        by linear_combination eH46 - eH35 + (0 * vB + 0 * vC) * h7,
        by linear_combination eH45 - eH36 + (0 * vB + 0 * vC) * h7⟩,
        s5c3_ad_alg h7 hwB0 hwC0 hκ hμ hκB hκC (σ := 1) (τ := 1) (by norm_num) (by norm_num)
          (by linear_combination eL35 - eL36 + (0 * wB + 1 * wC) * h7)
          (by linear_combination eH35 - eH36 + (0 * vB + 1 * vC) * h7)
          (by linear_combination eA33 + (0 * μ * vB + 0 * μ * vC) * h7)
          (by linear_combination eA43 + eA33 + (0 * μ * vB + 0 * μ * vC) * h7)⟩
    · -- case τ₂ b₃ = 5, τ₂ c₅ = 4
      have hτb4 : C.P2.τ b4 = 6 := by
        rcases s5c2_D_cases _ b4D2 with e | e
        · exact absurd (C.P2.τ.injective (e.trans hτb3.symm)) (Ne.symm hb34)
        · exact e
      have hτc6 : C.P2.τ c6 = 3 := by
        rcases s5c2_A_cases _ c6A2 with e | e
        · exact e
        · exact absurd (C.P2.τ.injective (e.trans hτc5.symm)) (Ne.symm hc56)
      have eL35 := hLexp i3 k5 i3A k5D
      have eL36 := hLexp i3 k6 i3A k6D
      have eL45 := hLexp i4 k5 i4A k5D
      have eL46 := hLexp i4 k6 i4A k6D
      have eH35 := hHexp i3 k5 i3A k5D
      have eH36 := hHexp i3 k6 i3A k6D
      have eH45 := hHexp i4 k5 i4A k5D
      have eH46 := hHexp i4 k6 i4A k6D
      have eA33 := hAexp i3 a3 i3A a3A
      have eA43 := hAexp i4 a3 i4A a3A
      simp only [PetPar.coef, hi3, hi4, hk5, hk6, ha3, t1b3, t1b4, t1c5, t1c6, hτb3, hτb4, hτc5,
        hτc6, h1, h2, p33, p34, p35, p36, p43, p44, p45, p46, p53, p54, p55, p56, p63, p64, p65,
        p66, iv2, iv4, inv_neg_one, inv_one] at eL35 eL36 eL45 eL46 eH35 eH36 eH45 eH46 eA33 eA43
      refine ⟨⟨by linear_combination eL46 - eL35 + (0 * wB + 0 * wC) * h7,
        by linear_combination eL45 - eL36 + (0 * wB + 0 * wC) * h7,
        by linear_combination eH46 - eH35 + (0 * vB + 0 * vC) * h7,
        by linear_combination eH45 - eH36 + (0 * vB + 0 * vC) * h7⟩,
        s5c3_ad_alg h7 hwB0 hwC0 hκ hμ hκB hκC (σ := 1) (τ := -1) (by norm_num) (by norm_num)
          (by linear_combination eL35 - eL36 + (0 * wB + -1 * wC) * h7)
          (by linear_combination eH35 - eH36 + (0 * vB + -1 * vC) * h7)
          (by linear_combination eA33 + (0 * μ * vB + 0 * μ * vC) * h7)
          (by linear_combination eA43 + eA33 + (0 * μ * vB + 0 * μ * vC) * h7)⟩
    · -- case τ₂ b₃ = 6, τ₂ c₅ = 3
      have hτb4 : C.P2.τ b4 = 5 := by
        rcases s5c2_D_cases _ b4D2 with e | e
        · exact e
        · exact absurd (C.P2.τ.injective (e.trans hτb3.symm)) (Ne.symm hb34)
      have hτc6 : C.P2.τ c6 = 4 := by
        rcases s5c2_A_cases _ c6A2 with e | e
        · exact absurd (C.P2.τ.injective (e.trans hτc5.symm)) (Ne.symm hc56)
        · exact e
      have eL35 := hLexp i3 k5 i3A k5D
      have eL36 := hLexp i3 k6 i3A k6D
      have eL45 := hLexp i4 k5 i4A k5D
      have eL46 := hLexp i4 k6 i4A k6D
      have eH35 := hHexp i3 k5 i3A k5D
      have eH36 := hHexp i3 k6 i3A k6D
      have eH45 := hHexp i4 k5 i4A k5D
      have eH46 := hHexp i4 k6 i4A k6D
      have eA33 := hAexp i3 a3 i3A a3A
      have eA43 := hAexp i4 a3 i4A a3A
      simp only [PetPar.coef, hi3, hi4, hk5, hk6, ha3, t1b3, t1b4, t1c5, t1c6, hτb3, hτb4, hτc5,
        hτc6, h1, h2, p33, p34, p35, p36, p43, p44, p45, p46, p53, p54, p55, p56, p63, p64, p65,
        p66, iv2, iv4, inv_neg_one, inv_one] at eL35 eL36 eL45 eL46 eH35 eH36 eH45 eH46 eA33 eA43
      refine ⟨⟨by linear_combination eL46 - eL35 + (0 * wB + 0 * wC) * h7,
        by linear_combination eL45 - eL36 + (0 * wB + 0 * wC) * h7,
        by linear_combination eH46 - eH35 + (0 * vB + 0 * vC) * h7,
        by linear_combination eH45 - eH36 + (0 * vB + 0 * vC) * h7⟩,
        s5c3_ad_alg h7 hwB0 hwC0 hκ hμ hκB hκC (σ := -1) (τ := 1) (by norm_num) (by norm_num)
          (by linear_combination eL35 - eL36 + (0 * wB + 1 * wC) * h7)
          (by linear_combination eH35 - eH36 + (0 * vB + 1 * vC) * h7)
          (by linear_combination eA33 + (0 * μ * vB + 0 * μ * vC) * h7)
          (by linear_combination eA43 + eA33 + (0 * μ * vB + 0 * μ * vC) * h7)⟩
    · -- case τ₂ b₃ = 6, τ₂ c₅ = 4
      have hτb4 : C.P2.τ b4 = 5 := by
        rcases s5c2_D_cases _ b4D2 with e | e
        · exact e
        · exact absurd (C.P2.τ.injective (e.trans hτb3.symm)) (Ne.symm hb34)
      have hτc6 : C.P2.τ c6 = 3 := by
        rcases s5c2_A_cases _ c6A2 with e | e
        · exact e
        · exact absurd (C.P2.τ.injective (e.trans hτc5.symm)) (Ne.symm hc56)
      have eL35 := hLexp i3 k5 i3A k5D
      have eL36 := hLexp i3 k6 i3A k6D
      have eL45 := hLexp i4 k5 i4A k5D
      have eL46 := hLexp i4 k6 i4A k6D
      have eH35 := hHexp i3 k5 i3A k5D
      have eH36 := hHexp i3 k6 i3A k6D
      have eH45 := hHexp i4 k5 i4A k5D
      have eH46 := hHexp i4 k6 i4A k6D
      have eA33 := hAexp i3 a3 i3A a3A
      have eA43 := hAexp i4 a3 i4A a3A
      simp only [PetPar.coef, hi3, hi4, hk5, hk6, ha3, t1b3, t1b4, t1c5, t1c6, hτb3, hτb4, hτc5,
        hτc6, h1, h2, p33, p34, p35, p36, p43, p44, p45, p46, p53, p54, p55, p56, p63, p64, p65,
        p66, iv2, iv4, inv_neg_one, inv_one] at eL35 eL36 eL45 eL46 eH35 eH36 eH45 eH46 eA33 eA43
      refine ⟨⟨by linear_combination eL46 - eL35 + (0 * wB + 0 * wC) * h7,
        by linear_combination eL45 - eL36 + (0 * wB + 0 * wC) * h7,
        by linear_combination eH46 - eH35 + (0 * vB + 0 * vC) * h7,
        by linear_combination eH45 - eH36 + (0 * vB + 0 * vC) * h7⟩,
        s5c3_ad_alg h7 hwB0 hwC0 hκ hμ hκB hκC (σ := -1) (τ := -1) (by norm_num) (by norm_num)
          (by linear_combination eL35 - eL36 + (0 * wB + -1 * wC) * h7)
          (by linear_combination eH35 - eH36 + (0 * vB + -1 * vC) * h7)
          (by linear_combination eA33 + (0 * μ * vB + 0 * μ * vC) * h7)
          (by linear_combination eA43 + eA33 + (0 * μ * vB + 0 * μ * vC) * h7)⟩
  obtain ⟨⟨f1, f2, f3, f4⟩, N1, N2⟩ := key
  have hvv : vmin (C.term i3 k5) = vmax (C.term i3 k5) := by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin (C.term i3 k5)
    obtain ⟨j2, hj2⟩ := exists_val_eq_vmax (C.term i3 k5)
    rw [← hj1, ← hj2, vXc]
  have lowv : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.lowF i k ≠ 0 →
      val (ι (C.F i k)) = vmin (C.term i3 k5) := fun i k hi hk h => by
    rw [(C.lowF_ne_iff i k).1 h, tAD i k hi hk]
  have highv : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.highF i k ≠ 0 →
      val (ι (C.F i k)) = 6 + vmax (C.term i3 k5) := fun i k hi hk h => by
    rw [(C.highF_ne_iff i k).1 h, tAD i k hi hk]
  have hconst : C.lowF i3 k5 = C.lowF i3 k6 ∧ C.highF i3 k5 = C.highF i3 k6 := by
    by_contra hno
    have hHne : C.highF i3 k5 ≠ C.highF i3 k6 := fun h => hno ⟨N1.2 h, h⟩
    obtain ⟨hA3, hA4⟩ := N2 hHne
    have va3 := (C.highF_ne_iff i3 a3).1 hA3
    have va4 := (C.highF_ne_iff i4 a3).1 hA4
    rw [tAA i4 a3 i4A a3A] at va4
    by_cases h35 : C.lowF i3 k5 = 0
    · have h36 : C.lowF i3 k6 ≠ 0 := fun h => hHne (N1.1 (by rw [h35, h]))
      have hH36 : C.highF i3 k6 = 0 := C.lowF_highF h36
      have hH35 : C.highF i3 k5 ≠ 0 := fun h => hHne (by rw [h, hH36])
      have v35 := highv i3 k5 i3A k5D hH35
      have v45 := lowv i4 k5 i4A k5D (by rw [f2]; exact h36)
      have v36 := lowv i3 k6 i3A k6D h36
      have v46 := highv i4 k6 i4A k6D (by rw [f3]; exact hH35)
      rcases C.rowdiff_two i3 i4 k5 k6 a3 with h | h | h
      · rw [v35, v45, v36, v46, hvv] at h; linarith
      · rw [v35, v45, va3, va4, hvv] at h; linarith
      · rw [v36, v46, va3, va4, hvv] at h; linarith
    · have hH35 : C.highF i3 k5 = 0 := C.lowF_highF h35
      have hH36 : C.highF i3 k6 ≠ 0 := fun h => hHne (by rw [hH35, h])
      have h36 : C.lowF i3 k6 = 0 := by
        by_contra h; exact hH36 (C.lowF_highF h)
      have v35 := lowv i3 k5 i3A k5D h35
      have v45 := highv i4 k5 i4A k5D (by rw [f4]; exact hH36)
      have v36 := highv i3 k6 i3A k6D hH36
      have v46 := lowv i4 k6 i4A k6D (by rw [f1]; exact h35)
      rcases C.rowdiff_two i3 i4 k5 k6 a3 with h | h | h
      · rw [v35, v45, v36, v46, hvv] at h; linarith
      · rw [v35, v45, va3, va4, hvv] at h; linarith
      · rw [v36, v46, va3, va4, hvv] at h; linarith
  have hall : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD →
      C.lowF i k = C.lowF i3 k5 ∧ C.highF i k = C.highF i3 k5 := by
    intro i k hi hk
    rcases s5c2_A_cases _ hi with ei | ei <;> rcases s5c2_D_cases _ hk with ek | ek
    · rw [C.P1.σ.injective (ei.trans hi3.symm), C.P2.σ.injective (ek.trans hk5.symm)]
      exact ⟨rfl, rfl⟩
    · rw [C.P1.σ.injective (ei.trans hi3.symm), C.P2.σ.injective (ek.trans hk6.symm)]
      exact ⟨hconst.1.symm, hconst.2.symm⟩
    · rw [C.P1.σ.injective (ei.trans hi4.symm), C.P2.σ.injective (ek.trans hk5.symm)]
      exact ⟨f2.trans hconst.1.symm, f4.trans hconst.2.symm⟩
    · rw [C.P1.σ.injective (ei.trans hi4.symm), C.P2.σ.injective (ek.trans hk6.symm)]
      exact ⟨f1, f3⟩
  intro i hi i' hi' k hk k' hk'
  obtain ⟨e1, e2⟩ := hall i k (s5c_mem_rows.1 hi) (s5c_mem_rows.1 hk)
  obtain ⟨e3, e4⟩ := hall i' k' (s5c_mem_rows.1 hi') (s5c_mem_rows.1 hk')
  exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩

/-- The first two parts of equation (5) of §2 of part five: `T₁ = ∑ z_j⁻¹ = 0` and
`T_h = ∑ z_j⁻¹ h_j⁻¹ = 3/g` (by (4), `W_i = T₁ h_i⁻¹/3 + T_h/3 - 1/g`; `T_h ≠ 3/g` would give column
ratio one for the two `D` columns on four rows, and `T₁ ≠ 0` would make the three `G` rows of the
first outer basis the triple of the third table, contradicting `hrow`). -/
theorem mid_T (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 4) (hG : C.P1.cols petG = C.P2.cols petG)
    (hR : C.RevData) (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hAD : ∀ i ∈ C.P1.rows petA, ∀ i' ∈ C.P1.rows petA, ∀ k ∈ C.P2.rows petD,
      ∀ k' ∈ C.P2.rows petD, C.lowF i k = C.lowF i' k' ∧ C.highF i k = C.highF i' k') :
    ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ = 0 ∧
      ∀ j₀ ∈ C.P1.cols petD, ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG1 j)⁻¹ = 3 / C.zl j₀ := by
  obtain ⟨hB, hCD, hpar, hβ, hlA, hlD⟩ := hR
  have hc2 : 0 < C.P2.par := C.P2.hval
  have hcz : ∀ j j', val (C.zv j) = val (C.zv j') := fun j j' => hβ j j'
  have hLz : ∀ j, j ∈ lowSet C.zv := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin C.zv
    exact s5c2_mem_lowSet.2 ((hcz j j1).trans hj1)
  have tB : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hB j
    simpa only [s5c_mem_cols] using this
  have tC : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hCD j
    simpa only [s5c_mem_cols] using this
  have tG : ∀ j, C.P1.τ j ∈ petG ↔ C.P2.τ j ∈ petG := fun j => by
    have := Finset.ext_iff.1 hG j
    simpa only [s5c_mem_cols] using this
  obtain ⟨g0, hg0⟩ : (C.P1.cols petD).Nonempty :=
    Finset.card_pos.1 (by rw [s5c_card_cols_D]; norm_num)
  have zlD : ∀ j ∈ C.P1.cols petD, C.zl j = C.zl g0 := fun j hj => by
    unfold zl
    rw [s5c2_lowVec_ratio C.zv_ne (hLz g0) (hLz j),
      show C.zv j / C.zv g0 = ι (C.z j) / ι (C.z g0) from rfl,
      (s5c2_red_of_lead (hlD g0 hg0 j hj)).2, mul_one]
  have hzl0 : C.zl g0 ≠ 0 := s5c2_lowVec_ne C.zv_ne (hLz g0)
  set T1 := ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ with hT1d
  set Th := ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG1 j)⁻¹ with hThd
  have h3 : (3 : k7) ≠ 0 := s5c_k7_three_ne
  have h2' : (2 : k7) ≠ 0 := s5c_k7_two_ne'
  have h7 : (7 : k7) = 0 := by
    have := (k7_cast_eq_zero 7).2 dvd_rfl
    push_cast at this
    exact this
  have one0 : (1 : k7) ≠ 0 := one_ne_zero
  -- relation between the high-end leading terms and `zl` (on the highest layer, where the terms
  -- equal `zv`)
  have hvrel : ∀ (T : ZMod 7 → ℂ_[7]) (S : Finset (ZMod 7)), (∀ k, T k ≠ 0) →
      S ⊆ highSet T → (∀ j ∈ S, T j = C.zv j) → g0 ∈ S →
      ∀ j ∈ S, highVec T j = (highVec T g0 * C.zl g0) * (C.zl j)⁻¹ := by
    intro T S hT hS hTS hg0S j hj
    have e1 := s5c2_highVec_ratio hT (hS hg0S) (hS hj)
    rw [hTS g0 hg0S, hTS j hj] at e1
    have e2 : C.zl j = C.zl g0 * red (C.zv j / C.zv g0) := s5c2_lowVec_ratio C.zv_ne (hLz g0) (hLz j)
    have hn : ‖C.zv j / C.zv g0‖ = 1 := (s5c_norm_one_iff_val (C.zv_ne j) (C.zv_ne g0)).2 (hcz j g0)
    have hinv : red (C.zv g0 / C.zv j) = (red (C.zv j / C.zv g0))⁻¹ := by
      rw [show C.zv g0 / C.zv j = (C.zv j / C.zv g0)⁻¹ by rw [inv_div], red_inv hn]
    have hr0 : red (C.zv j / C.zv g0) ≠ 0 := red_ne_zero_of_norm_eq_one hn
    rw [e1, e2, hinv, mul_inv]
    field_simp
  obtain ⟨x0, hx0⟩ : ∃ i, C.P1.σ i = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨x1, hx1⟩ : ∃ i, C.P1.σ i = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨x2, hx2⟩ : ∃ i, C.P1.σ i = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i3, hi3⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i4, hi4⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have X0 : C.P1.σ x0 ∈ petG := by rw [hx0]; decide
  have X1 : C.P1.σ x1 ∈ petG := by rw [hx1]; decide
  have X2 : C.P1.σ x2 ∈ petG := by rw [hx2]; decide
  have i3A : C.P1.σ i3 ∈ petA := by rw [hi3]; decide
  have i4A : C.P1.σ i4 ∈ petA := by rw [hi4]; decide
  have k5D : C.P2.σ k5 ∈ petD := by rw [hk5]; decide
  have k6D : C.P2.σ k6 ∈ petD := by rw [hk6]; decide
  have hk56 : k5 ≠ k6 := s5c2_ne_of hk5 hk6 (by decide)
  have hdisj : Disjoint (C.P1.cols petG) (C.P1.cols petD) :=
    Finset.disjoint_left.2 fun a h1 h2 => s5c_cols_GD C.P1 h1 h2
  -- the cell `(G, D)`: the high-end leading terms on the two `D` columns coincide, both equal to
  -- `W x`
  set TGD := C.term x0 k5 with hTGD
  have tGD : ∀ x k, C.P1.σ x ∈ petG → C.P2.σ k ∈ petD → C.term x k = TGD := fun x k hx hk =>
    C.term_congr (Or.inl ⟨hx, X0⟩) (Or.inr (Or.inr ⟨hk, k5D⟩))
  have vGD : ∀ j, val (TGD j) = C.β j - (if C.P2.τ j ∈ petD then C.P2.par else 0) := fun j => by
    rw [hTGD, C.val_term, s5c2_pG0 X0]
    by_cases h : C.P2.τ j ∈ petD
    · rw [s5c2_pDD k5D h, if_pos h]; ring
    · rw [s5c2_pD0 k5D h, if_neg h]; ring
  have SGD : C.P1.cols petG ∪ C.P1.cols petD ⊆ highSet TGD := by
    intro j hj
    have hjD : C.P2.τ j ∉ petD := by
      rcases Finset.mem_union.1 hj with h | h
      · exact s5c2_G_notD ((tG j).1 (s5c_mem_cols.1 h))
      · exact s5c2_A_notD ((tC j).1 (s5c_mem_cols.1 h))
    refine s5c2_mem_highSet_of fun j' => ?_
    rw [vGD, vGD, if_neg hjD, hβ j' j]
    split_ifs <;> linarith
  have HGD : highSet TGD ⊆ C.P1.cols petG ∪ C.P1.cols petD := by
    refine s5c2_highSet_sub fun j hj => ⟨g0, ?_⟩
    have hjA : C.P1.τ j ∈ petA := by
      rcases pet_groups (C.P1.τ j) with h | h | h
      · exact absurd (Finset.mem_union_left _ (s5c_mem_cols.2 h)) hj
      · exact h
      · exact absurd (Finset.mem_union_right _ (s5c_mem_cols.2 h)) hj
    rw [vGD, vGD, if_pos ((tB j).1 hjA), if_neg (s5c2_A_notD ((tC g0).1 (s5c_mem_cols.1 hg0))),
      hβ j g0]
    linarith
  have TGDz : ∀ j ∈ C.P1.cols petG ∪ C.P1.cols petD, TGD j = C.zv j := by
    intro j hj
    have hjD : C.P2.τ j ∉ petD := by
      rcases Finset.mem_union.1 hj with h | h
      · exact s5c2_G_notD ((tG j).1 (s5c_mem_cols.1 h))
      · exact s5c2_A_notD ((tC j).1 (s5c_mem_cols.1 h))
    have hp1 : patZ (C.P1.σ x0) (C.P1.τ j) = 0 := by exact_mod_cast s5c2_pG0 X0
    have hp2 : patZ (C.P2.σ k5) (C.P2.τ j) = 0 := by exact_mod_cast s5c2_pD0 k5D hjD
    simp only [hTGD, term, zv, hp1, hp2, zpow_zero, mul_one]
  set κ1 := highVec TGD g0 * C.zl g0 with hκ1
  have hκ1 : κ1 ≠ 0 := mul_ne_zero (s5c2_highVec_ne (C.term_ne x0 k5)
    (SGD (Finset.mem_union_right _ hg0))) hzl0
  have hvGD := hvrel TGD _ (C.term_ne x0 k5) SGD TGDz (Finset.mem_union_right _ hg0)
  have W : ∀ x k, C.P1.σ x ∈ petG → C.P2.σ k ∈ petD → C.highF x k =
      κ1 * (((petCoef C.P1.ρ 3 (C.P1.σ x))⁻¹ * T1 + Th) / 3 - (C.zl g0)⁻¹) := by
    intro x k hx hk
    rw [s5c2_highF_sub C (S := C.P1.cols petG ∪ C.P1.cols petD) (by rw [tGD x k hx hk]; exact HGD),
      tGD x k hx hk, Finset.sum_union hdisj]
    have eG : ∑ j ∈ C.P1.cols petG, highVec TGD j * (C.P1.coef x j)⁻¹ * (C.P2.coef k j)⁻¹ =
        κ1 / 3 * ((petCoef C.P1.ρ 3 (C.P1.σ x))⁻¹ * T1 + Th) := by
      rw [hT1d, hThd, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjG := s5c_mem_cols.1 hj
      have m1 := s5c2_Minv h1 hx hjG
      have i1 : (C.P1.coef x j)⁻¹ = ((petCoef C.P1.ρ 3 (C.P1.σ x))⁻¹ + (C.hG1 j)⁻¹) / 3 := by
        unfold PetPar.coef hG1; rw [← m1]; field_simp
      have c2 : C.P2.coef k j = 1 := by
        unfold PetPar.coef; rw [s5c2_coef_symm]; exact s5c_coef_GD _ ((tG j).1 hjG) hk
      rw [hvGD j (Finset.mem_union_left _ hj), i1, c2, inv_one]
      field_simp
      ring
    have eD : ∑ j ∈ C.P1.cols petD, highVec TGD j * (C.P1.coef x j)⁻¹ * (C.P2.coef k j)⁻¹ =
        -(κ1 * (C.zl g0)⁻¹) := by
      obtain ⟨a, a', haa', hX⟩ := Finset.card_eq_two.1 (s5c_card_cols_D C.P1)
      have ha : a ∈ C.P1.cols petD := by rw [hX]; simp
      have ha' : a' ∈ C.P1.cols petD := by rw [hX]; simp
      rw [hX, Finset.sum_pair haa', hvGD a (Finset.mem_union_right _ ha),
        hvGD a' (Finset.mem_union_right _ ha'), zlD a ha, zlD a' ha',
        show C.P1.coef x a = 1 from s5c_coef_GD _ hx (s5c_mem_cols.1 ha),
        show C.P1.coef x a' = 1 from s5c_coef_GD _ hx (s5c_mem_cols.1 ha')]
      have hN : (C.P2.coef k a)⁻¹ + (C.P2.coef k a')⁻¹ = -1 := by
        unfold PetPar.coef
        rw [s5c2_coef_symm _ _ (C.P2.τ a), s5c2_coef_symm _ _ (C.P2.τ a')]
        exact (s5c2_coef_N C.P2.ρ_cube (Or.inl ⟨(tC a).1 (s5c_mem_cols.1 ha),
          (tC a').1 (s5c_mem_cols.1 ha'), hk⟩) (C.P2.τ.injective.ne haa')).2
      simp only [inv_one, mul_one]
      linear_combination κ1 * (C.zl g0)⁻¹ * hN
    rw [eG, eD]
    ring
  -- the cell `(A, D)`: the high-end leading term is the constant `κ2 (T_h - 3/g)`
  set TAD := C.term i3 k5 with hTAD
  have tAD : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.term i k = TAD := fun i k hi hk =>
    C.term_congr (Or.inr (Or.inl ⟨hi, i3A⟩)) (Or.inr (Or.inr ⟨hk, k5D⟩))
  have vAD : ∀ j, val (TAD j) = C.β j := fun j => by
    rw [hTAD, C.val_term]
    by_cases hA : C.P1.τ j ∈ petA
    · rw [s5c2_pAA i3A hA, s5c2_pDD k5D ((tB j).1 hA), hpar]; ring
    · have hD : C.P2.τ j ∉ petD := fun h => hA ((tB j).2 h)
      rw [s5c2_pA0 i3A hA, s5c2_pD0 k5D hD]; ring
  have SAD : ∀ j, j ∈ highSet TAD := fun j =>
    s5c2_mem_highSet_of fun j' => by rw [vAD, vAD, hβ j' j]
  have TADz : ∀ j ∈ C.P1.cols petG ∪ C.P1.cols petD, TAD j = C.zv j := by
    intro j hj
    have hjA : C.P1.τ j ∉ petA := by
      rcases Finset.mem_union.1 hj with h | h
      · exact s5c2_G_notA (s5c_mem_cols.1 h)
      · exact s5c2_D_notA (s5c_mem_cols.1 h)
    have hjD : C.P2.τ j ∉ petD := fun h => hjA ((tB j).2 h)
    have hp1 : patZ (C.P1.σ i3) (C.P1.τ j) = 0 := by exact_mod_cast s5c2_pA0 i3A hjA
    have hp2 : patZ (C.P2.σ k5) (C.P2.τ j) = 0 := by exact_mod_cast s5c2_pD0 k5D hjD
    simp only [hTAD, term, zv, hp1, hp2, zpow_zero, mul_one]
  set κ2 := highVec TAD g0 * C.zl g0 with hκ2
  have hκ2 : κ2 ≠ 0 := mul_ne_zero (s5c2_highVec_ne (C.term_ne i3 k5) (SAD g0)) hzl0
  have hvAD := hvrel TAD _ (C.term_ne i3 k5) (fun j _ => SAD j) TADz (Finset.mem_union_right _ hg0)
  have V : C.highF i3 k5 = κ2 * (Th - 3 * (C.zl g0)⁻¹) := by
    have hall : C.highF i3 k5 + C.highF i3 k6 + C.highF i4 k5 + C.highF i4 k6 =
        ∑ j, highVec TAD j * ((C.P1.coef i3 j)⁻¹ + (C.P1.coef i4 j)⁻¹) *
          ((C.P2.coef k5 j)⁻¹ + (C.P2.coef k6 j)⁻¹) := by
      unfold highF
      rw [tAD i3 k5 i3A k5D, tAD i3 k6 i3A k6D, tAD i4 k5 i4A k5D, tAD i4 k6 i4A k6D,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e4 : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.highF i k = C.highF i3 k5 :=
      fun i k hi hk => ((hAD i (s5c_mem_rows.2 hi) i3 (s5c_mem_rows.2 i3A) k (s5c_mem_rows.2 hk)
        k5 (s5c_mem_rows.2 k5D)).2)
    rw [e4 i3 k6 i3A k6D, e4 i4 k5 i4A k5D, e4 i4 k6 i4A k6D] at hall
    rw [← Finset.sum_sdiff (Finset.subset_univ (C.P1.cols petA ∪ C.P1.cols petD)),
      ← C.P1.cols_G_eq_compl, Finset.sum_union (Finset.disjoint_left.2 fun a h1 h2 =>
        s5c_cols_AD C.P1 h1 h2)] at hall
    have zA : ∑ j ∈ C.P1.cols petA, highVec TAD j * ((C.P1.coef i3 j)⁻¹ + (C.P1.coef i4 j)⁻¹) *
        ((C.P2.coef k5 j)⁻¹ + (C.P2.coef k6 j)⁻¹) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have e : C.P1.coef i4 j = -1 * C.P1.coef i3 j := by
        unfold PetPar.coef
        exact s5c2_coef_E _ (Or.inl ⟨i3A, i4A, s5c_mem_cols.1 hj⟩) (by rw [hi3, hi4]; decide)
      rw [e, mul_inv, inv_neg, inv_one]
      ring
    have zG : ∑ j ∈ C.P1.cols petG, highVec TAD j * ((C.P1.coef i3 j)⁻¹ + (C.P1.coef i4 j)⁻¹) *
        ((C.P2.coef k5 j)⁻¹ + (C.P2.coef k6 j)⁻¹) = 4 * κ2 * Th := by
      rw [hThd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjG := s5c_mem_cols.1 hj
      have c3 : C.P1.coef i3 j = C.hG1 j := by unfold PetPar.coef hG1; rw [hi3]
      have c4 : C.P1.coef i4 j = C.hG1 j := by
        unfold PetPar.coef hG1; rw [hi4]
        exact (s5c2_coef_pairG _ (Or.inl ⟨(by decide : (3 : ZMod 7) ∈ petA),
          (by decide : (4 : ZMod 7) ∈ petA)⟩) hjG).trans (one_mul _)
      have c5 : C.P2.coef k5 j = 1 := by
        unfold PetPar.coef; rw [s5c2_coef_symm]; exact s5c_coef_GD _ ((tG j).1 hjG) k5D
      have c6 : C.P2.coef k6 j = 1 := by
        unfold PetPar.coef; rw [s5c2_coef_symm]; exact s5c_coef_GD _ ((tG j).1 hjG) k6D
      rw [hvAD j (Finset.mem_union_left _ hj), c3, c4, c5, c6, inv_one]
      ring
    have zD : ∑ j ∈ C.P1.cols petD, highVec TAD j * ((C.P1.coef i3 j)⁻¹ + (C.P1.coef i4 j)⁻¹) *
        ((C.P2.coef k5 j)⁻¹ + (C.P2.coef k6 j)⁻¹) = 2 * κ2 * (C.zl g0)⁻¹ := by
      obtain ⟨a, a', haa', hX⟩ := Finset.card_eq_two.1 (s5c_card_cols_D C.P1)
      have ha : a ∈ C.P1.cols petD := by rw [hX]; simp
      have ha' : a' ∈ C.P1.cols petD := by rw [hX]; simp
      have n1 : ∀ b ∈ C.P1.cols petD, (C.P1.coef i3 b)⁻¹ + (C.P1.coef i4 b)⁻¹ = -1 := fun b hb => by
        unfold PetPar.coef; rw [hi3, hi4]
        exact (s5c2_coef_N C.P1.ρ_cube (Or.inl ⟨by decide, by decide, s5c_mem_cols.1 hb⟩)
          (by decide)).2
      have n2 : ∀ b ∈ C.P1.cols petD, (C.P2.coef k5 b)⁻¹ + (C.P2.coef k6 b)⁻¹ = -1 := fun b hb => by
        unfold PetPar.coef; rw [hk5, hk6]
        exact (s5c2_coef_N C.P2.ρ_cube (Or.inr ⟨by decide, by decide, (tC b).1 (s5c_mem_cols.1 hb)⟩)
          (by decide)).2
      rw [hX, Finset.sum_pair haa', hvAD a (Finset.mem_union_right _ ha),
        hvAD a' (Finset.mem_union_right _ ha'), zlD a ha, zlD a' ha', n1 a ha, n1 a' ha',
        n2 a ha, n2 a' ha']
      ring
    rw [zA, zG, zD] at hall
    have h4 : (4 : k7) ≠ 0 := s5c_k7_four_ne
    have : (4 : k7) * (C.highF i3 k5 - κ2 * (Th - 3 * (C.zl g0)⁻¹)) = 0 := by
      linear_combination hall + (2 * κ2 * (C.zl g0)⁻¹) * h7
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h4)
  have colA : C.highF i3 k5 ≠ 0 → ∀ i, C.P1.σ i ∈ petA → C.ColEq i k5 k6 1 := by
    intro hne i hi
    have e5 : C.highF i k5 = C.highF i3 k5 :=
      (hAD i (s5c_mem_rows.2 hi) i3 (s5c_mem_rows.2 i3A) k5 (s5c_mem_rows.2 k5D) k5
        (s5c_mem_rows.2 k5D)).2
    have e6 : C.highF i k6 = C.highF i3 k5 :=
      (hAD i (s5c_mem_rows.2 hi) i3 (s5c_mem_rows.2 i3A) k6 (s5c_mem_rows.2 k6D) k5
        (s5c_mem_rows.2 k5D)).2
    exact C.colEq_of_high (C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inr ⟨k5D, k6D⟩)))
      (by rw [e5]; exact hne) one0 (by rw [e5, e6, one_mul])
  have colG : ∀ x, C.P1.σ x ∈ petG → C.highF x k5 ≠ 0 → C.ColEq x k5 k6 1 := by
    intro x hx hne
    exact C.colEq_of_high (C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inr ⟨k5D, k6D⟩))) hne one0
      (by rw [W x k6 hx k6D, W x k5 hx k5D, one_mul])
  have Hne : ∀ x x', C.P1.σ x ∈ petG → C.P1.σ x' ∈ petG → C.P1.σ x ≠ C.P1.σ x' →
      (petCoef C.P1.ρ 3 (C.P1.σ x))⁻¹ ≠ (petCoef C.P1.ρ 3 (C.P1.σ x'))⁻¹ := by
    intro x x' hx hx' hxx h
    apply s5c2_coef_GA_ne C.P1.ρ_cube hx hx' hxx (by decide : (3 : ZMod 7) ∈ petA)
    rw [s5c2_coef_symm _ (C.P1.σ x), s5c2_coef_symm _ (C.P1.σ x')]
    exact inv_inj.1 h
  -- step 1: `T_h = 3/g`
  have hTh : Th = 3 * (C.zl g0)⁻¹ := by
    by_contra hne
    have hV : C.highF i3 k5 ≠ 0 := by
      rw [V]; exact mul_ne_zero hκ2 (sub_ne_zero.2 hne)
    have cA3 := colA hV i3 i3A
    have cA4 := colA hV i4 i4A
    have hc : Th / 3 - (C.zl g0)⁻¹ ≠ 0 := by
      intro h; apply hne
      rw [(div_eq_iff h3).1 (sub_eq_zero.1 h), mul_comm]
    have twoR : ∀ x x', C.P1.σ x ∈ petG → C.P1.σ x' ∈ petG → C.P1.σ x ≠ C.P1.σ x' →
        C.highF x k5 ≠ 0 ∨ C.highF x' k5 ≠ 0 := by
      intro x x' hx hx' hxx
      by_contra hno
      push Not at hno
      obtain ⟨z1, z2⟩ := hno
      rw [W x k5 hx k5D] at z1
      rw [W x' k5 hx' k5D] at z2
      have a1 := (mul_eq_zero.1 z1).resolve_left hκ1
      have a2 := (mul_eq_zero.1 z2).resolve_left hκ1
      have e : ((petCoef C.P1.ρ 3 (C.P1.σ x))⁻¹ * T1 + Th) / 3 =
          ((petCoef C.P1.ρ 3 (C.P1.σ x'))⁻¹ * T1 + Th) / 3 := by linear_combination a1 - a2
      have e' := (div_left_inj' h3).1 e
      have : T1 * ((petCoef C.P1.ρ 3 (C.P1.σ x))⁻¹ - (petCoef C.P1.ρ 3 (C.P1.σ x'))⁻¹) = 0 := by
        linear_combination e'
      rcases mul_eq_zero.1 this with h | h
      · rw [h, mul_zero, zero_add] at a1
        exact hc (by linear_combination a1)
      · exact Hne x x' hx hx' hxx (sub_eq_zero.1 h)
    rcases twoR x0 x1 X0 X1 (by rw [hx0, hx1]; decide) with n0 | n1
    · rcases twoR x1 x2 X1 X2 (by rw [hx1, hx2]; decide) with n1 | n2
      · exact C.s5c2_four_col_σ hk56 one0 hi3 hi4 hx0 hx1 (by decide) cA3 cA4
          (colG x0 X0 n0) (colG x1 X1 n1)
      · exact C.s5c2_four_col_σ hk56 one0 hi3 hi4 hx0 hx2 (by decide) cA3 cA4
          (colG x0 X0 n0) (colG x2 X2 n2)
    · rcases twoR x0 x2 X0 X2 (by rw [hx0, hx2]; decide) with n0 | n2
      · exact C.s5c2_four_col_σ hk56 one0 hi3 hi4 hx0 hx1 (by decide) cA3 cA4
          (colG x0 X0 n0) (colG x1 X1 n1)
      · exact C.s5c2_four_col_σ hk56 one0 hi3 hi4 hx1 hx2 (by decide) cA3 cA4
          (colG x1 X1 n1) (colG x2 X2 n2)
  refine ⟨?_, fun j₀ hj₀ => ?_⟩
  · -- step 2: `T₁ = 0`
    by_contra hne
    have hW : ∀ x, C.P1.σ x ∈ petG → C.highF x k5 ≠ 0 := by
      intro x hx
      rw [W x k5 hx k5D, hTh]
      refine mul_ne_zero hκ1 ?_
      have e : ((petCoef C.P1.ρ 3 (C.P1.σ x))⁻¹ * T1 + 3 * (C.zl g0)⁻¹) / 3 - (C.zl g0)⁻¹ =
          (petCoef C.P1.ρ 3 (C.P1.σ x))⁻¹ * T1 / 3 := by
        rw [add_div, mul_div_cancel_left₀ _ h3, add_sub_cancel_right]
      rw [e]
      exact div_ne_zero (mul_ne_zero (inv_ne_zero (s5c_petCoef_ne C.P1.ρ_cube _ _)) hne) h3
    exact hrow (C.colEq_card_three hk56 one0 (fun x hx => colG x (s5c_mem_rows.1 hx)
      (hW x (s5c_mem_rows.1 hx))) (s5c_card_rows_G C.P1)).2
  · rw [zlD j₀ hj₀, hTh, div_eq_mul_inv]

/-- Equation (6) of §2 of part five: the zero layer of `F'` on the cell `(G, G)` is `T_{hp}/9`
(using `1/3 + 2 = 0`); a nonzero constant matrix would give a rank-one block on three rows and three
columns, so `T_{hp} = 0`. -/
theorem mid_Thp (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 4) (hG : C.P1.cols petG = C.P2.cols petG)
    (hR : C.RevData) (hT1 : ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ = 0)
    (hTh : ∀ j₀ ∈ C.P1.cols petD,
      ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG1 j)⁻¹ = 3 / C.zl j₀)
    (hTp : ∀ j₀ ∈ C.P2.cols petD,
      ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG2 j)⁻¹ = 3 / C.zl j₀) :
    ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG1 j)⁻¹ * (C.hG2 j)⁻¹ = 0 := by
  obtain ⟨hB, hCD, -, hβ, hlA, hlD⟩ := hR
  have hcz : ∀ j j', val (C.zv j) = val (C.zv j') := fun j j' => hβ j j'
  obtain ⟨κ, hκ, hhv⟩ := s5c2_hv_lv C.zv_ne hcz
  have hLz : ∀ j, j ∈ lowSet C.zv := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin C.zv
    exact s5c2_mem_lowSet.2 ((hcz j j1).trans hj1)
  have tB : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hB j
    simpa only [s5c_mem_cols] using this
  have tC : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hCD j
    simpa only [s5c_mem_cols] using this
  have tG : ∀ j, C.P1.τ j ∈ petG ↔ C.P2.τ j ∈ petG := fun j => by
    have := Finset.ext_iff.1 hG j
    simpa only [s5c_mem_cols] using this
  -- the leading coefficients on the two pairs
  have pairSum : ∀ X : Finset (ZMod 7), X.card = 2 →
      (∀ a ∈ X, ∀ a' ∈ X, ‖ι (C.z a') / ι (C.z a) - 1‖ < 1) → ∀ a0 ∈ X,
      ∑ j ∈ X, (C.zl j)⁻¹ = 2 * (C.zl a0)⁻¹ := by
    intro X hX hl a0 ha0
    obtain ⟨a, a', haa', rfl⟩ := Finset.card_eq_two.1 hX
    have ha : a ∈ ({a, a'} : Finset (ZMod 7)) := Finset.mem_insert_self _ _
    have ha' : a' ∈ ({a, a'} : Finset (ZMod 7)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have e : C.zl a' = C.zl a := by
      unfold zl
      rw [s5c2_lowVec_ratio C.zv_ne (hLz a) (hLz a'),
        show C.zv a' / C.zv a = ι (C.z a') / ι (C.z a) from rfl,
        (s5c2_red_of_lead (hl a ha a' ha')).2, mul_one]
    rw [Finset.sum_pair haa', e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha0
    rcases ha0 with rfl | rfl
    · ring
    · rw [e]; ring
  obtain ⟨b0, hb0⟩ : (C.P1.cols petA).Nonempty :=
    Finset.card_pos.1 (by rw [s5c_card_cols_A]; norm_num)
  obtain ⟨g0, hg0⟩ : (C.P1.cols petD).Nonempty :=
    Finset.card_pos.1 (by rw [s5c_card_cols_D]; norm_num)
  have sA := pairSum _ (s5c_card_cols_A C.P1) hlA b0 hb0
  have sD := pairSum _ (s5c_card_cols_D C.P1) hlD g0 hg0
  have Th := hTh g0 hg0
  have Tp := hTp b0 (by rw [← hB]; exact hb0)
  set T1 := ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ with hT1d
  set Thp := ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG1 j)⁻¹ * (C.hG2 j)⁻¹ with hThpd
  have h3 : (3 : k7) ≠ 0 := s5c_k7_three_ne
  have h7 : (7 : k7) = 0 := by
    have := (k7_cast_eq_zero 7).2 dvd_rfl
    push_cast at this
    exact this
  have h9 : (9 : k7) ≠ 0 := by
    have : (9 : k7) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have hq : (3 : k7) / 9 + 2 = 0 := by
    field_simp
    linear_combination 3 * h7
  -- the high-end leading term of the cell `(G, G)` is the constant `κ T_{hp} / 9`
  have hF : ∀ x k, C.P1.σ x ∈ petG → C.P2.σ k ∈ petG → C.highF x k = κ * Thp / 9 := by
    intro x k hx hk
    set Hx := (petCoef C.P1.ρ 3 (C.P1.σ x))⁻¹ with hHx
    set Hk := (petCoef C.P2.ρ 3 (C.P2.σ k))⁻¹ with hHk
    have hsplit : C.highF x k = ∑ j ∈ C.P1.cols petG, highVec C.zv j * (C.P1.coef x j)⁻¹ *
          (C.P2.coef k j)⁻¹ +
        (∑ j ∈ C.P1.cols petA, highVec C.zv j * (C.P1.coef x j)⁻¹ * (C.P2.coef k j)⁻¹ +
          ∑ j ∈ C.P1.cols petD, highVec C.zv j * (C.P1.coef x j)⁻¹ * (C.P2.coef k j)⁻¹) := by
      unfold highF
      rw [s5c_term_GG C hx hk, ← Finset.sum_union (Finset.disjoint_left.2 fun a h1 h2 =>
        s5c_cols_AD C.P1 h1 h2), C.P1.cols_G_eq_compl, Finset.sum_sdiff (Finset.subset_univ _)]
    have eA : ∑ j ∈ C.P1.cols petA, highVec C.zv j * (C.P1.coef x j)⁻¹ * (C.P2.coef k j)⁻¹ =
        κ * Hx * (2 * (C.zl b0)⁻¹) := by
      rw [← sA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjA := s5c_mem_cols.1 hj
      have c1 : C.P1.coef x j = petCoef C.P1.ρ 3 (C.P1.σ x) := by
        unfold PetPar.coef
        rw [s5c2_coef_symm, s5c2_coef_pairG _ (Or.inl ⟨(by decide : (3 : ZMod 7) ∈ petA), hjA⟩) hx,
          one_mul]
      have c2 : C.P2.coef k j = 1 := s5c_coef_GD _ hk ((tB j).1 hjA)
      rw [hhv, c1, c2, inv_one]
      unfold zl
      ring
    have eD : ∑ j ∈ C.P1.cols petD, highVec C.zv j * (C.P1.coef x j)⁻¹ * (C.P2.coef k j)⁻¹ =
        κ * Hk * (2 * (C.zl g0)⁻¹) := by
      rw [← sD, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjD := s5c_mem_cols.1 hj
      have c1 : C.P1.coef x j = 1 := s5c_coef_GD _ hx hjD
      have c2 : C.P2.coef k j = petCoef C.P2.ρ 3 (C.P2.σ k) := by
        unfold PetPar.coef
        rw [s5c2_coef_symm, s5c2_coef_pairG _ (Or.inl ⟨(by decide : (3 : ZMod 7) ∈ petA),
          (tC j).1 hjD⟩) hk, one_mul]
      rw [hhv, c1, c2, inv_one]
      unfold zl
      ring
    have eG : ∑ j ∈ C.P1.cols petG, highVec C.zv j * (C.P1.coef x j)⁻¹ * (C.P2.coef k j)⁻¹ =
        κ / 9 * (Hx * Hk * T1 + Hx * ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG2 j)⁻¹ +
          Hk * ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG1 j)⁻¹ + Thp) := by
      rw [hT1d, hThpd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjG := s5c_mem_cols.1 hj
      have m1 := s5c2_Minv h1 hx hjG
      have m2 := s5c2_Minv h2 hk ((tG j).1 hjG)
      have i1 : (C.P1.coef x j)⁻¹ = (Hx + (C.hG1 j)⁻¹) / 3 := by
        unfold PetPar.coef hG1; rw [hHx, ← m1]; field_simp
      have i2 : (C.P2.coef k j)⁻¹ = (Hk + (C.hG2 j)⁻¹) / 3 := by
        unfold PetPar.coef hG2; rw [hHk, ← m2]; field_simp
      rw [hhv, i1, i2]
      unfold zl
      field_simp
      ring
    rw [hsplit, eA, eD, eG, hT1, Th, Tp]
    linear_combination (κ * (Hx * (C.zl b0)⁻¹ + Hk * (C.zl g0)⁻¹)) * hq
  by_contra hne
  have hc0 : κ * Thp / 9 ≠ 0 := div_ne_zero (mul_ne_zero hκ hne) h9
  obtain ⟨x0, hx0⟩ : ∃ i, C.P1.σ i = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨x1, hx1⟩ : ∃ i, C.P1.σ i = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨x2, hx2⟩ : ∃ i, C.P1.σ i = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have X0 : C.P1.σ x0 ∈ petG := by rw [hx0]; decide
  have X1 : C.P1.σ x1 ∈ petG := by rw [hx1]; decide
  have X2 : C.P1.σ x2 ∈ petG := by rw [hx2]; decide
  have R : ∀ x, C.P1.σ x ∈ petG → ∀ k ∈ C.P2.rows petG, C.RowEq x0 x k 1 := by
    intro x hx k hk
    have hkG := s5c_mem_rows.1 hk
    have := C.rowEq_of_high (C.term_congr (Or.inl ⟨X0, hx⟩) (s5c_sameGrp_refl _))
      (by rw [hF x0 k X0 hkG]; exact hc0) one_ne_zero
      (by rw [hF x k hx hkG, hF x0 k X0 hkG, one_mul])
    exact this
  exact C.rowEq_three_false (s5c2_ne_of hx0 hx1 (by decide)) (s5c2_ne_of hx0 hx2 (by decide))
    (s5c2_ne_of hx1 hx2 (by decide)) (s5c_card_rows_G C.P2) one_ne_zero one_ne_zero
    (R x1 X1) (R x2 X2)

/-! ### 7.2 Private auxiliary lemmas -/

/-- The common setting at a middle vertex: for two tables with `ρ = 4`, equal triples and reversed
data, the expansion of the low-end leading terms of the cell `(G, G)`. -/
private theorem s5c3_GGexp (C : VConf) (hR : C.RevData) (hG : C.P1.cols petG = C.P2.cols petG)
    {j0 j1 j2 b3 b4 c5 c6 : ZMod 7} (t1j0 : C.P1.τ j0 = 0) (t1j1 : C.P1.τ j1 = 1)
    (t1j2 : C.P1.τ j2 = 2) (t1b3 : C.P1.τ b3 = 3) (t1b4 : C.P1.τ b4 = 4) (t1c5 : C.P1.τ c5 = 5)
    (t1c6 : C.P1.τ c6 = 6) {x y : ZMod 7} (hx : C.P1.σ x ∈ petG) (hy : C.P2.σ y ∈ petG) :
    C.lowF x y = C.zl j0 * C.P1.coef x j0 * C.P2.coef y j0 +
      C.zl j1 * C.P1.coef x j1 * C.P2.coef y j1 + C.zl j2 * C.P1.coef x j2 * C.P2.coef y j2 +
      2 * C.zl b3 * petCoef C.P1.ρ (C.P1.σ x) 3 + 2 * C.zl c5 * petCoef C.P2.ρ (C.P2.σ y) 3 := by
  unfold zl
  exact s5c3_GGexpL C hR hG t1j0 t1j1 t1j2 t1b3 t1b4 t1c5 t1c6 hx hy

/-- §3 of part five, `p = λh`: `z_j⁻¹ = h_j/g` and `b = λg`; the zero layer of the forward
`(G, G)` cell is `g γ²/(3λ) h_i⁻¹ h_k⁻¹`, a nowhere-zero `3 × 3` matrix of rank one, a
contradiction. -/
theorem mid_even_false (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 4)
    (hG : C.P1.cols petG = C.P2.cols petG) (hR : C.RevData) (hE : GEven C.P1.τ C.P2.τ)
    (hT1 : ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ = 0)
    (hTh : ∀ j₀ ∈ C.P1.cols petD,
      ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG1 j)⁻¹ = 3 / C.zl j₀)
    (hTp : ∀ j₀ ∈ C.P2.cols petD,
      ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG2 j)⁻¹ = 3 / C.zl j₀)
    (hThp : ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG1 j)⁻¹ * (C.hG2 j)⁻¹ = 0) : False := by
  have hR' := hR
  obtain ⟨hB, hCD, hpar, hβ, hlA, hlD⟩ := hR
  have tB : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hB j
    simpa only [s5c_mem_cols] using this
  have h7 : (7 : k7) = 0 := by
    have := (k7_cast_eq_zero 7).2 dvd_rfl
    push_cast at this
    exact this
  have iv2 : (2 : k7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  have iv4 : (4 : k7)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  have n3 : (3 : k7) ≠ 0 := s5c_k7_three_ne
  have n5 : (5 : k7) ≠ 0 := by
    intro h
    have := (k7_cast_eq_zero 5).1 (by exact_mod_cast h)
    norm_num at this
  have n6 : (6 : k7) ≠ 0 := by
    intro h
    have := (k7_cast_eq_zero 6).1 (by exact_mod_cast h)
    norm_num at this
  obtain ⟨p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, p30, p31, p32⟩ := s5c3_pcG
  have hcz : ∀ j j', val (C.zv j) = val (C.zv j') := fun j j' => hβ j j'
  have hLz : ∀ j, j ∈ lowSet C.zv := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin C.zv
    exact s5c2_mem_lowSet.2 ((hcz j j1).trans hj1)
  obtain ⟨j0, t1j0⟩ : ∃ j, C.P1.τ j = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨j1, t1j1⟩ : ∃ j, C.P1.τ j = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨j2, t1j2⟩ : ∃ j, C.P1.τ j = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨b3, t1b3⟩ : ∃ j, C.P1.τ j = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨b4, t1b4⟩ : ∃ j, C.P1.τ j = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c5, t1c5⟩ : ∃ j, C.P1.τ j = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c6, t1c6⟩ : ∃ j, C.P1.τ j = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have Pj0 : C.P1.τ.symm 0 = j0 := by rw [← t1j0, Equiv.symm_apply_apply]
  have Pj1 : C.P1.τ.symm 1 = j1 := by rw [← t1j1, Equiv.symm_apply_apply]
  have Pj2 : C.P1.τ.symm 2 = j2 := by rw [← t1j2, Equiv.symm_apply_apply]
  have hzC : C.zl c5 ≠ 0 := s5c2_lowVec_ne C.zv_ne (hLz c5)
  have hc5 : c5 ∈ C.P1.cols petD := s5c_mem_cols.2 (by rw [t1c5]; decide)
  have hb3D2 : b3 ∈ C.P2.cols petD := by rw [← hB]; exact s5c_mem_cols.2 (by rw [t1b3]; decide)
  have hGs : ∀ f : ZMod 7 → k7, ∑ j ∈ C.P1.cols petG, f j = f j0 + f j1 + f j2 := by
    intro f
    have hGe : C.P1.cols petG = {j0, j1, j2} := by
      ext j
      simp only [s5c_mem_cols, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hj
        rcases s5c_G_cases _ hj with e | e | e
        · left; exact C.P1.τ.injective (e.trans t1j0.symm)
        · right; left; exact C.P1.τ.injective (e.trans t1j1.symm)
        · right; right; exact C.P1.τ.injective (e.trans t1j2.symm)
      · rintro (rfl | rfl | rfl)
        · rw [t1j0]; decide
        · rw [t1j1]; decide
        · rw [t1j2]; decide
    have n01 : j0 ≠ j1 := fun e => by rw [e, t1j1] at t1j0; exact absurd t1j0 (by decide)
    have n02 : j0 ≠ j2 := fun e => by rw [e, t1j2] at t1j0; exact absurd t1j0 (by decide)
    have n12 : j1 ≠ j2 := fun e => by rw [e, t1j2] at t1j1; exact absurd t1j1 (by decide)
    rw [hGe, Finset.sum_insert (by simp [n01, n02]), Finset.sum_pair n12]
    ring
  have eT1 := hT1
  have eTh := hTh c5 hc5
  rw [hGs] at eT1 eTh
  simp only [hG1, t1j0, t1j1, t1j2, h1, p30, p31, p32, iv2, iv4, inv_one] at eTh
  obtain ⟨x0, hx0⟩ : ∃ i, C.P1.σ i = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨x1, hx1⟩ : ∃ i, C.P1.σ i = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨x2, hx2⟩ : ∃ i, C.P1.σ i = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨w0, hw0⟩ : ∃ k, C.P2.σ k = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨w1, hw1⟩ : ∃ k, C.P2.σ k = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨w2, hw2⟩ : ∃ k, C.P2.σ k = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have X0 : C.P1.σ x0 ∈ petG := by rw [hx0]; decide
  have X1 : C.P1.σ x1 ∈ petG := by rw [hx1]; decide
  have X2 : C.P1.σ x2 ∈ petG := by rw [hx2]; decide
  have W0 : C.P2.σ w0 ∈ petG := by rw [hw0]; decide
  have W1 : C.P2.σ w1 ∈ petG := by rw [hw1]; decide
  have W2 : C.P2.σ w2 ∈ petG := by rw [hw2]; decide
  have g0 : (0 : ZMod 7) ∈ petG := by decide
  have g1 : (1 : ZMod 7) ∈ petG := by decide
  have g2 : (2 : ZMod 7) ∈ petG := by decide
  have hGGexp := fun x y (hx : C.P1.σ x ∈ petG) (hy : C.P2.σ y ∈ petG) =>
    s5c3_GGexp C hR' hG t1j0 t1j1 t1j2 t1b3 t1b4 t1c5 t1c6 hx hy
  obtain ⟨n, hn3, hn⟩ := hE
  have hrk : ∀ w, C.P2.σ w ∈ petG → C.lowF x0 w ≠ 0 ∧ C.lowF x1 w = 2 * C.lowF x0 w ∧
      C.lowF x2 w = 4 * C.lowF x0 w := by
    interval_cases n
    · have hπ0 : C.P2.τ j0 = 0 := by rw [← Pj0, hn 0 g0]; rfl
      have hπ1 : C.P2.τ j1 = 1 := by rw [← Pj1, hn 1 g1]; rfl
      have hπ2 : C.P2.τ j2 = 2 := by rw [← Pj2, hn 2 g2]; rfl
      have eThp := hThp
      have eTp := hTp b3 hb3D2
      rw [hGs] at eThp eTp
      simp only [hG1, hG2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2, p30, p31, p32, iv2, iv4,
        inv_one] at eThp eTp
      have hY0 : (C.zl j0)⁻¹ = 4 * (C.zl c5)⁻¹ := by
        linear_combination (-2) * eT1 + (-1) * eTh + (3) * eThp + ((-1) * (C.zl j0)⁻¹ + (-6) * (C.zl j1)⁻¹ + (-1) * (C.zl c5)⁻¹) * h7
      have hY1 : (C.zl j1)⁻¹ = 2 * (C.zl c5)⁻¹ := by
        linear_combination (-2) * eT1 + (3) * eTh + (-1) * eThp + ((1) * (C.zl j1)⁻¹ + (1) * (C.zl c5)⁻¹) * h7
      have hY2 : (C.zl j2)⁻¹ = 1 * (C.zl c5)⁻¹ := by
        linear_combination (-2) * eT1 + (-2) * eTh + (-2) * eThp + ((2) * (C.zl j0)⁻¹ + (6) * (C.zl j1)⁻¹ + (1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹) * h7
      have hV : (C.zl b3)⁻¹ = 1 * (C.zl c5)⁻¹ := by
        linear_combination (2) * eTp + (3) * hY0 + (-1) * hY1 + (-2) * hY2 + ((-1) * (C.zl j0)⁻¹ + (-1) * (C.zl j1)⁻¹ + (1) * (C.zl c5)⁻¹ + (1) * (C.zl b3)⁻¹) * h7
      have hz0 : C.zl j0 = 2 * C.zl c5 := inv_inj.1 (by rw [mul_inv, iv2]; exact hY0)
      have hz1 : C.zl j1 = 4 * C.zl c5 := inv_inj.1 (by rw [mul_inv, iv4]; exact hY1)
      have hz2 : C.zl j2 = 1 * C.zl c5 := inv_inj.1 (by rw [mul_inv, inv_one]; exact hY2)
      have hzB : C.zl b3 = 1 * C.zl c5 := inv_inj.1 (by rw [mul_inv, inv_one]; exact hV)
      have eL00 := hGGexp x0 w0 X0 W0
      have eL10 := hGGexp x1 w0 X1 W0
      have eL20 := hGGexp x2 w0 X2 W0
      have eL01 := hGGexp x0 w1 X0 W1
      have eL11 := hGGexp x1 w1 X1 W1
      have eL21 := hGGexp x2 w1 X2 W1
      have eL02 := hGGexp x0 w2 X0 W2
      have eL12 := hGGexp x1 w2 X1 W2
      have eL22 := hGGexp x2 w2 X2 W2
      simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
        p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22,
        p23] at eL00 eL10 eL20 eL01 eL11 eL21 eL02 eL12 eL22
      have F00 : C.lowF x0 w0 = 6 * C.zl c5 := by
        linear_combination eL00 + (1) * hz0 + (16) * hz1 + (1) * hz2 + (8) * hzB + (11) * C.zl c5 * h7
      have F01 : C.lowF x1 w0 = 2 * C.lowF x0 w0 := by
        linear_combination eL10 - 2 * eL00 + (-6) * hz0 + (-48) * hz1 + (0) * hz2 + (-12) * hzB + (-32) * C.zl c5 * h7
      have F02 : C.lowF x2 w0 = 4 * C.lowF x0 w0 := by
        linear_combination eL20 - 4 * eL00 + (-5) * hz0 + (-56) * hz1 + (-6) * hz2 + (-30) * hzB + (-42) * C.zl c5 * h7
      have F10 : C.lowF x0 w1 = 5 * C.zl c5 := by
        linear_combination eL01 + (-4) * hz0 + (-16) * hz1 + (2) * hz2 + (8) * hzB + (-9) * C.zl c5 * h7
      have F11 : C.lowF x1 w1 = 2 * C.lowF x0 w1 := by
        linear_combination eL11 - 2 * eL01 + (24) * hz0 + (48) * hz1 + (0) * hz2 + (-12) * hzB + (32) * C.zl c5 * h7
      have F12 : C.lowF x2 w1 = 4 * C.lowF x0 w1 := by
        linear_combination eL21 - 4 * eL01 + (20) * hz0 + (56) * hz1 + (-12) * hz2 + (-30) * hzB + (30) * C.zl c5 * h7
      have F20 : C.lowF x0 w2 = 3 * C.zl c5 := by
        linear_combination eL02 + (-1) * hz0 + (8) * hz1 + (-2) * hz2 + (8) * hzB + (5) * C.zl c5 * h7
      have F21 : C.lowF x1 w2 = 2 * C.lowF x0 w2 := by
        linear_combination eL12 - 2 * eL02 + (6) * hz0 + (-24) * hz1 + (0) * hz2 + (-12) * hzB + (-14) * C.zl c5 * h7
      have F22 : C.lowF x2 w2 = 4 * C.lowF x0 w2 := by
        linear_combination eL22 - 4 * eL02 + (5) * hz0 + (-28) * hz1 + (12) * hz2 + (-30) * hzB + (-18) * C.zl c5 * h7
      intro w hw
      rcases s5c_G_cases _ hw with e | e | e
      · rw [C.P2.σ.injective (e.trans hw0.symm)]
        exact ⟨by rw [F00]; exact mul_ne_zero n6 hzC, F01, F02⟩
      · rw [C.P2.σ.injective (e.trans hw1.symm)]
        exact ⟨by rw [F10]; exact mul_ne_zero n5 hzC, F11, F12⟩
      · rw [C.P2.σ.injective (e.trans hw2.symm)]
        exact ⟨by rw [F20]; exact mul_ne_zero n3 hzC, F21, F22⟩
    · have hπ0 : C.P2.τ j0 = 1 := by rw [← Pj0, hn 0 g0]; rfl
      have hπ1 : C.P2.τ j1 = 2 := by rw [← Pj1, hn 1 g1]; rfl
      have hπ2 : C.P2.τ j2 = 0 := by rw [← Pj2, hn 2 g2]; rfl
      have eThp := hThp
      have eTp := hTp b3 hb3D2
      rw [hGs] at eThp eTp
      simp only [hG1, hG2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2, p30, p31, p32, iv2, iv4,
        inv_one] at eThp eTp
      have hY0 : (C.zl j0)⁻¹ = 4 * (C.zl c5)⁻¹ := by
        linear_combination (-2) * eT1 + (-1) * eTh + (-2) * eThp + ((3) * (C.zl j0)⁻¹ + (2) * (C.zl j1)⁻¹ + (1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹) * h7
      have hY1 : (C.zl j1)⁻¹ = 2 * (C.zl c5)⁻¹ := by
        linear_combination (-2) * eT1 + (3) * eTh + (3) * eThp + ((-4) * (C.zl j0)⁻¹ + (-3) * (C.zl j1)⁻¹ + (-1) * (C.zl j2)⁻¹ + (1) * (C.zl c5)⁻¹) * h7
      have hY2 : (C.zl j2)⁻¹ = 1 * (C.zl c5)⁻¹ := by
        linear_combination (-2) * eT1 + (-2) * eTh + (-1) * eThp + ((2) * (C.zl j0)⁻¹ + (2) * (C.zl j1)⁻¹ + (1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹) * h7
      have hV : (C.zl b3)⁻¹ = 2 * (C.zl c5)⁻¹ := by
        linear_combination (2) * eTp + (-1) * hY0 + (-2) * hY1 + (3) * hY2 + ((-1) * (C.zl j0)⁻¹ + (-1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹ + (1) * (C.zl b3)⁻¹) * h7
      have hz0 : C.zl j0 = 2 * C.zl c5 := inv_inj.1 (by rw [mul_inv, iv2]; exact hY0)
      have hz1 : C.zl j1 = 4 * C.zl c5 := inv_inj.1 (by rw [mul_inv, iv4]; exact hY1)
      have hz2 : C.zl j2 = 1 * C.zl c5 := inv_inj.1 (by rw [mul_inv, inv_one]; exact hY2)
      have hzB : C.zl b3 = 4 * C.zl c5 := inv_inj.1 (by rw [mul_inv, iv4]; exact hV)
      have eL00 := hGGexp x0 w0 X0 W0
      have eL10 := hGGexp x1 w0 X1 W0
      have eL20 := hGGexp x2 w0 X2 W0
      have eL01 := hGGexp x0 w1 X0 W1
      have eL11 := hGGexp x1 w1 X1 W1
      have eL21 := hGGexp x2 w1 X2 W1
      have eL02 := hGGexp x0 w2 X0 W2
      have eL12 := hGGexp x1 w2 X1 W2
      have eL22 := hGGexp x2 w2 X2 W2
      simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
        p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22,
        p23] at eL00 eL10 eL20 eL01 eL11 eL21 eL02 eL12 eL22
      have F00 : C.lowF x0 w0 = 5 * C.zl c5 := by
        linear_combination eL00 + (-4) * hz0 + (4) * hz1 + (-1) * hz2 + (8) * hzB + (6) * C.zl c5 * h7
      have F01 : C.lowF x1 w0 = 2 * C.lowF x0 w0 := by
        linear_combination eL10 - 2 * eL00 + (24) * hz0 + (-12) * hz1 + (0) * hz2 + (-12) * hzB + (-8) * C.zl c5 * h7
      have F02 : C.lowF x2 w0 = 4 * C.lowF x0 w0 := by
        linear_combination eL20 - 4 * eL00 + (20) * hz0 + (-14) * hz1 + (6) * hz2 + (-30) * hzB + (-22) * C.zl c5 * h7
      have F10 : C.lowF x0 w1 = 3 * C.zl c5 := by
        linear_combination eL01 + (4) * hz0 + (8) * hz1 + (4) * hz2 + (8) * hzB + (11) * C.zl c5 * h7
      have F11 : C.lowF x1 w1 = 2 * C.lowF x0 w1 := by
        linear_combination eL11 - 2 * eL01 + (-24) * hz0 + (-24) * hz1 + (0) * hz2 + (-12) * hzB + (-28) * C.zl c5 * h7
      have F12 : C.lowF x2 w1 = 4 * C.lowF x0 w1 := by
        linear_combination eL21 - 4 * eL01 + (-20) * hz0 + (-28) * hz1 + (-24) * hz2 + (-30) * hzB + (-44) * C.zl c5 * h7
      have F20 : C.lowF x0 w2 = 6 * C.zl c5 := by
        linear_combination eL02 + (-2) * hz0 + (-8) * hz1 + (1) * hz2 + (8) * hzB + (-1) * C.zl c5 * h7
      have F21 : C.lowF x1 w2 = 2 * C.lowF x0 w2 := by
        linear_combination eL12 - 2 * eL02 + (12) * hz0 + (24) * hz1 + (0) * hz2 + (-12) * hzB + (10) * C.zl c5 * h7
      have F22 : C.lowF x2 w2 = 4 * C.lowF x0 w2 := by
        linear_combination eL22 - 4 * eL02 + (10) * hz0 + (28) * hz1 + (-6) * hz2 + (-30) * hzB + (0) * C.zl c5 * h7
      intro w hw
      rcases s5c_G_cases _ hw with e | e | e
      · rw [C.P2.σ.injective (e.trans hw0.symm)]
        exact ⟨by rw [F00]; exact mul_ne_zero n5 hzC, F01, F02⟩
      · rw [C.P2.σ.injective (e.trans hw1.symm)]
        exact ⟨by rw [F10]; exact mul_ne_zero n3 hzC, F11, F12⟩
      · rw [C.P2.σ.injective (e.trans hw2.symm)]
        exact ⟨by rw [F20]; exact mul_ne_zero n6 hzC, F21, F22⟩
    · have hπ0 : C.P2.τ j0 = 2 := by rw [← Pj0, hn 0 g0]; rfl
      have hπ1 : C.P2.τ j1 = 0 := by rw [← Pj1, hn 1 g1]; rfl
      have hπ2 : C.P2.τ j2 = 1 := by rw [← Pj2, hn 2 g2]; rfl
      have eThp := hThp
      have eTp := hTp b3 hb3D2
      rw [hGs] at eThp eTp
      simp only [hG1, hG2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2, p30, p31, p32, iv2, iv4,
        inv_one] at eThp eTp
      have hY0 : (C.zl j0)⁻¹ = 4 * (C.zl c5)⁻¹ := by
        linear_combination (-2) * eT1 + (-1) * eTh + (-1) * eThp + ((1) * (C.zl j0)⁻¹ + (2) * (C.zl j1)⁻¹ + (1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹) * h7
      have hY1 : (C.zl j1)⁻¹ = 2 * (C.zl c5)⁻¹ := by
        linear_combination (-2) * eT1 + (3) * eTh + (-2) * eThp + ((1) * (C.zl j1)⁻¹ + (1) * (C.zl j2)⁻¹ + (1) * (C.zl c5)⁻¹) * h7
      have hY2 : (C.zl j2)⁻¹ = 1 * (C.zl c5)⁻¹ := by
        linear_combination (-2) * eT1 + (-2) * eTh + (3) * eThp + ((-2) * (C.zl j1)⁻¹ + (-1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹) * h7
      have hV : (C.zl b3)⁻¹ = 4 * (C.zl c5)⁻¹ := by
        linear_combination (2) * eTp + (-2) * hY0 + (3) * hY1 + (-1) * hY2 + ((-1) * (C.zl j1)⁻¹ + (-1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹ + (1) * (C.zl b3)⁻¹) * h7
      have hz0 : C.zl j0 = 2 * C.zl c5 := inv_inj.1 (by rw [mul_inv, iv2]; exact hY0)
      have hz1 : C.zl j1 = 4 * C.zl c5 := inv_inj.1 (by rw [mul_inv, iv4]; exact hY1)
      have hz2 : C.zl j2 = 1 * C.zl c5 := inv_inj.1 (by rw [mul_inv, inv_one]; exact hY2)
      have hzB : C.zl b3 = 2 * C.zl c5 := inv_inj.1 (by rw [mul_inv, iv2]; exact hV)
      have eL00 := hGGexp x0 w0 X0 W0
      have eL10 := hGGexp x1 w0 X1 W0
      have eL20 := hGGexp x2 w0 X2 W0
      have eL01 := hGGexp x0 w1 X0 W1
      have eL11 := hGGexp x1 w1 X1 W1
      have eL21 := hGGexp x2 w1 X2 W1
      have eL02 := hGGexp x0 w2 X0 W2
      have eL12 := hGGexp x1 w2 X1 W2
      have eL22 := hGGexp x2 w2 X2 W2
      simp only [PetPar.coef, hx0, hx1, hx2, hw0, hw1, hw2, t1j0, t1j1, t1j2, hπ0, hπ1, hπ2, h1, h2,
        p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22,
        p23] at eL00 eL10 eL20 eL01 eL11 eL21 eL02 eL12 eL22
      have F00 : C.lowF x0 w0 = 3 * C.zl c5 := by
        linear_combination eL00 + (-1) * hz0 + (-4) * hz1 + (4) * hz2 + (8) * hzB + (1) * C.zl c5 * h7
      have F01 : C.lowF x1 w0 = 2 * C.lowF x0 w0 := by
        linear_combination eL10 - 2 * eL00 + (6) * hz0 + (12) * hz1 + (0) * hz2 + (-12) * hzB + (4) * C.zl c5 * h7
      have F02 : C.lowF x2 w0 = 4 * C.lowF x0 w0 := by
        linear_combination eL20 - 4 * eL00 + (5) * hz0 + (14) * hz1 + (-24) * hz2 + (-30) * hzB + (-6) * C.zl c5 * h7
      have F10 : C.lowF x0 w1 = 6 * C.zl c5 := by
        linear_combination eL01 + (-2) * hz0 + (16) * hz1 + (-4) * hz2 + (8) * hzB + (10) * C.zl c5 * h7
      have F11 : C.lowF x1 w1 = 2 * C.lowF x0 w1 := by
        linear_combination eL11 - 2 * eL01 + (12) * hz0 + (-48) * hz1 + (0) * hz2 + (-12) * hzB + (-28) * C.zl c5 * h7
      have F12 : C.lowF x2 w1 = 4 * C.lowF x0 w1 := by
        linear_combination eL21 - 4 * eL01 + (10) * hz0 + (-56) * hz1 + (24) * hz2 + (-30) * hzB + (-36) * C.zl c5 * h7
      have F20 : C.lowF x0 w2 = 5 * C.zl c5 := by
        linear_combination eL02 + (2) * hz0 + (4) * hz1 + (2) * hz2 + (8) * hzB + (5) * C.zl c5 * h7
      have F21 : C.lowF x1 w2 = 2 * C.lowF x0 w2 := by
        linear_combination eL12 - 2 * eL02 + (-12) * hz0 + (-12) * hz1 + (0) * hz2 + (-12) * hzB + (-14) * C.zl c5 * h7
      have F22 : C.lowF x2 w2 = 4 * C.lowF x0 w2 := by
        linear_combination eL22 - 4 * eL02 + (-10) * hz0 + (-14) * hz1 + (-12) * hz2 + (-30) * hzB + (-22) * C.zl c5 * h7
      intro w hw
      rcases s5c_G_cases _ hw with e | e | e
      · rw [C.P2.σ.injective (e.trans hw0.symm)]
        exact ⟨by rw [F00]; exact mul_ne_zero n3 hzC, F01, F02⟩
      · rw [C.P2.σ.injective (e.trans hw1.symm)]
        exact ⟨by rw [F10]; exact mul_ne_zero n6 hzC, F11, F12⟩
      · rw [C.P2.σ.injective (e.trans hw2.symm)]
        exact ⟨by rw [F20]; exact mul_ne_zero n5 hzC, F21, F22⟩
  have R1 : ∀ w ∈ C.P2.rows petG, C.RowEq x0 x1 w 2⁻¹ := fun w hw => by
    obtain ⟨h0, h1', -⟩ := hrk w (s5c_mem_rows.1 hw)
    exact C.rowEq_of_low (C.term_congr (Or.inl ⟨X0, X1⟩) (s5c_sameGrp_refl _)) h0
      s5c_k7_two_ne h1'
  have R2 : ∀ w ∈ C.P2.rows petG, C.RowEq x0 x2 w 4⁻¹ := fun w hw => by
    obtain ⟨h0, -, h2'⟩ := hrk w (s5c_mem_rows.1 hw)
    exact C.rowEq_of_low (C.term_congr (Or.inl ⟨X0, X2⟩) (s5c_sameGrp_refl _)) h0
      s5c_k7_four_ne h2'
  exact C.rowEq_three_false (s5c2_ne_of hx0 hx1 (by decide)) (s5c2_ne_of hx0 hx2 (by decide))
    (s5c2_ne_of hx1 hx2 (by decide)) (s5c_card_rows_G C.P2) (inv_ne_zero s5c_k7_two_ne)
    (inv_ne_zero s5c_k7_four_ne) R1 R2

/-- §3 of part five, `p = λh⁻¹`: `z_j⁻¹ = αh_j + δh_j⁻¹` (`α = 1/g`, `δ = λ/b`); both
`[F]_{AA} = -3λαδ/D · J` and `[F]_{AD} = -3δ³/(αD) · J` are nonzero constant matrices, so the two
`A` rows have row ratio one on four columns, a contradiction. -/
theorem mid_odd_false (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 4)
    (hG : C.P1.cols petG = C.P2.cols petG) (hR : C.RevData) (hE : ¬ GEven C.P1.τ C.P2.τ)
    (hT1 : ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ = 0)
    (hTh : ∀ j₀ ∈ C.P1.cols petD,
      ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG1 j)⁻¹ = 3 / C.zl j₀)
    (hTp : ∀ j₀ ∈ C.P2.cols petD,
      ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG2 j)⁻¹ = 3 / C.zl j₀) : False := by
  have hAD := C.mid_AD_const h1 h2 hG hR
  obtain ⟨hB, hCD, hpar, hβ, hlA, hlD⟩ := hR
  have tB : ∀ j, C.P1.τ j ∈ petA ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hB j
    simpa only [s5c_mem_cols] using this
  have tC : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petA := fun j => by
    have := Finset.ext_iff.1 hCD j
    simpa only [s5c_mem_cols] using this
  have tG : ∀ j, C.P1.τ j ∈ petG ↔ C.P2.τ j ∈ petG := fun j => by
    have := Finset.ext_iff.1 hG j
    simpa only [s5c_mem_cols] using this
  have h7 : (7 : k7) = 0 := by
    have := (k7_cast_eq_zero 7).2 dvd_rfl
    push_cast at this
    exact this
  have iv2 : (2 : k7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  have iv4 : (4 : k7)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, p30, p31, p32⟩ := s5c3_pcG
  have hcz : ∀ j j', val (C.zv j) = val (C.zv j') := fun j j' => hβ j j'
  have hLz : ∀ j, j ∈ lowSet C.zv := fun j => by
    obtain ⟨j1, hj1⟩ := exists_val_eq_vmin C.zv
    exact s5c2_mem_lowSet.2 ((hcz j j1).trans hj1)
  have hzl : ∀ j, C.zl j ≠ 0 := fun j => s5c2_lowVec_ne C.zv_ne (hLz j)
  obtain ⟨j0, t1j0⟩ : ∃ j, C.P1.τ j = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨j1, t1j1⟩ : ∃ j, C.P1.τ j = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨j2, t1j2⟩ : ∃ j, C.P1.τ j = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨b3, t1b3⟩ : ∃ j, C.P1.τ j = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨b4, t1b4⟩ : ∃ j, C.P1.τ j = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c5, t1c5⟩ : ∃ j, C.P1.τ j = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c6, t1c6⟩ : ∃ j, C.P1.τ j = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have Pj0 : C.P1.τ.symm 0 = j0 := by rw [← t1j0, Equiv.symm_apply_apply]
  have Pj1 : C.P1.τ.symm 1 = j1 := by rw [← t1j1, Equiv.symm_apply_apply]
  have Pj2 : C.P1.τ.symm 2 = j2 := by rw [← t1j2, Equiv.symm_apply_apply]
  have Pb3 : C.P1.τ.symm 3 = b3 := by rw [← t1b3, Equiv.symm_apply_apply]
  have Pb4 : C.P1.τ.symm 4 = b4 := by rw [← t1b4, Equiv.symm_apply_apply]
  have Pc5 : C.P1.τ.symm 5 = c5 := by rw [← t1c5, Equiv.symm_apply_apply]
  have Pc6 : C.P1.τ.symm 6 = c6 := by rw [← t1c6, Equiv.symm_apply_apply]
  have hj0G : C.P1.τ j0 ∈ petG := by rw [t1j0]; decide
  have hj1G : C.P1.τ j1 ∈ petG := by rw [t1j1]; decide
  have hj2G : C.P1.τ j2 ∈ petG := by rw [t1j2]; decide
  have b3A : C.P1.τ b3 ∈ petA := by rw [t1b3]; decide
  have b4A : C.P1.τ b4 ∈ petA := by rw [t1b4]; decide
  have c5D : C.P1.τ c5 ∈ petD := by rw [t1c5]; decide
  have c6D : C.P1.τ c6 ∈ petD := by rw [t1c6]; decide
  have hzC := hzl c5
  have hzB := hzl b3
  have hc5 : c5 ∈ C.P1.cols petD := s5c_mem_cols.2 c5D
  have hb3D2 : b3 ∈ C.P2.cols petD := by rw [← hB]; exact s5c_mem_cols.2 b3A
  have n01 : j0 ≠ j1 := fun e => by rw [e, t1j1] at t1j0; exact absurd t1j0 (by decide)
  have n02 : j0 ≠ j2 := fun e => by rw [e, t1j2] at t1j0; exact absurd t1j0 (by decide)
  have n12 : j1 ≠ j2 := fun e => by rw [e, t1j2] at t1j1; exact absurd t1j1 (by decide)
  have hGs : ∀ f : ZMod 7 → k7, ∑ j ∈ C.P1.cols petG, f j = f j0 + f j1 + f j2 := by
    intro f
    have hGe : C.P1.cols petG = {j0, j1, j2} := by
      ext j
      simp only [s5c_mem_cols, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hj
        rcases s5c_G_cases _ hj with e | e | e
        · left; exact C.P1.τ.injective (e.trans t1j0.symm)
        · right; left; exact C.P1.τ.injective (e.trans t1j1.symm)
        · right; right; exact C.P1.τ.injective (e.trans t1j2.symm)
      · rintro (rfl | rfl | rfl)
        · exact hj0G
        · exact hj1G
        · exact hj2G
    rw [hGe, Finset.sum_insert (by simp [n01, n02]), Finset.sum_pair n12]
    ring
  have eT1 := hT1
  have eTh := hTh c5 hc5
  rw [hGs] at eT1 eTh
  simp only [hG1, t1j0, t1j1, t1j2, h1, p30, p31, p32, iv2, iv4, inv_one] at eTh
  have hI0 : C.zl j0 * (C.zl j0)⁻¹ = 1 := mul_inv_cancel₀ (hzl j0)
  have hI1 : C.zl j1 * (C.zl j1)⁻¹ = 1 := mul_inv_cancel₀ (hzl j1)
  have hI2 : C.zl j2 * (C.zl j2)⁻¹ = 1 := mul_inv_cancel₀ (hzl j2)
  have hIC : C.zl c5 * (C.zl c5)⁻¹ = 1 := mul_inv_cancel₀ hzC
  have zlC : C.zl c6 = C.zl c5 := by
    unfold zl
    rw [s5c2_lowVec_ratio C.zv_ne (hLz c5) (hLz c6),
      show C.zv c6 / C.zv c5 = ι (C.z c6) / ι (C.z c5) from rfl,
      (s5c2_red_of_lead (hlD c5 hc5 c6 (s5c_mem_cols.2 c6D))).2, mul_one]
  -- rows and columns
  obtain ⟨i3, hi3⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i4, hi4⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨a3, ha3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨a4, ha4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have i3A : C.P1.σ i3 ∈ petA := by rw [hi3]; decide
  have i4A : C.P1.σ i4 ∈ petA := by rw [hi4]; decide
  have a3A : C.P2.σ a3 ∈ petA := by rw [ha3]; decide
  have a4A : C.P2.σ a4 ∈ petA := by rw [ha4]; decide
  have k5D : C.P2.σ k5 ∈ petD := by rw [hk5]; decide
  have k6D : C.P2.σ k6 ∈ petD := by rw [hk6]; decide
  have tAD : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.term i k = C.term i3 k5 :=
    fun i k hi hk => C.term_congr (Or.inr (Or.inl ⟨hi, i3A⟩)) (Or.inr (Or.inr ⟨hk, k5D⟩))
  have tAA : ∀ i a, C.P1.σ i ∈ petA → C.P2.σ a ∈ petA → C.term i a = C.term i3 a3 :=
    fun i a hi ha => C.term_congr (Or.inr (Or.inl ⟨hi, i3A⟩)) (Or.inr (Or.inl ⟨ha, a3A⟩))
  -- the cell `(A, A)`: the low end involves only the triple
  have vY : ∀ j, val (C.term i3 a3 j) = C.β j + (if C.P1.τ j ∈ petG then 0 else C.P1.par) := by
    intro j
    rcases pet_groups (C.P1.τ j) with g | a | d
    · rw [if_pos g, s5c2_vt' C (s5c2_pA0 i3A (s5c2_G_notA g))
        (s5c2_pA0 a3A (s5c2_G_notA ((tG j).1 g)))]
      ring
    · rw [if_neg (notG_of_A a), s5c2_vt' C (s5c2_pAA i3A a)
        (s5c2_pA0 a3A (s5c2_D_notA ((tB j).1 a)))]
      ring
    · rw [if_neg (notG_of_D d), s5c2_vt' C (s5c2_pA0 i3A (s5c2_D_notA d))
        (s5c2_pAA a3A ((tC j).1 d)), hpar]
      ring
  have hc : 0 < C.P1.par := C.P1.hval
  have hYne := C.term_ne i3 a3
  have hGmem : ∀ j, C.P1.τ j ∈ petG → j ∈ ({j0, j1, j2} : Finset (ZMod 7)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases s5c_G_cases _ hj with e | e | e
    · left; exact C.P1.τ.injective (e.trans t1j0.symm)
    · right; left; exact C.P1.τ.injective (e.trans t1j1.symm)
    · right; right; exact C.P1.τ.injective (e.trans t1j2.symm)
  have hSG : ∀ j ∈ ({j0, j1, j2} : Finset (ZMod 7)), C.P1.τ j ∈ petG := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact hj0G
    · exact hj1G
    · exact hj2G
  obtain ⟨hLY, mj0⟩ := s5c2_bot (x := C.term i3 a3) (S := {j0, j1, j2}) (a := j0)
    (fun j hj => by rw [vY, vY, if_pos (hSG j hj), if_pos hj0G, hβ j j0])
    (fun j hj => by
      have hjG : C.P1.τ j ∉ petG := fun h => hj (hGmem j h)
      rw [vY, vY, if_neg hjG, if_pos hj0G, hβ j j0]
      linarith)
  have mjY : ∀ j, C.P1.τ j ∈ petG → j ∈ lowSet (C.term i3 a3) := fun j hj =>
    s5c2_mem_lowSet.2 (by
      have e1 := vY j
      have e2 := vY j0
      rw [if_pos hj] at e1
      rw [if_pos hj0G] at e2
      rw [e1, hβ j j0, ← e2]
      exact s5c2_mem_lowSet.1 mj0)
  have hYz : ∀ j, C.P1.τ j ∈ petG → C.term i3 a3 j = C.zv j := by
    intro j hj
    have p1 : patZ (C.P1.σ i3) (C.P1.τ j) = 0 := by exact_mod_cast s5c2_p0G hj
    have p2 : patZ (C.P2.σ a3) (C.P2.τ j) = 0 := by exact_mod_cast s5c2_p0G ((tG j).1 hj)
    simp only [term, zv, p1, p2, zpow_zero, mul_one]
  obtain ⟨l1, hl1⟩ : ∃ l, l = lowVec (C.term i3 a3) j0 / C.zl j0 := ⟨_, rfl⟩
  have hl1ne : l1 ≠ 0 := by rw [hl1]; exact div_ne_zero (s5c2_lowVec_ne hYne mj0) (hzl j0)
  have hYl : ∀ j, C.P1.τ j ∈ petG → lowVec (C.term i3 a3) j = l1 * C.zl j := by
    intro j hj
    have hz0 := hzl j0
    rw [s5c2_lowVec_ratio hYne mj0 (mjY j hj), hYz j hj, hYz j0 hj0G, hl1]
    unfold zl at hz0 ⊢
    rw [s5c2_lowVec_ratio C.zv_ne (hLz j0) (hLz j)]
    field_simp
  have hcA1 : ∀ i j, C.P1.σ i ∈ petA → C.P1.τ j ∈ petG →
      C.P1.coef i j = petCoef C.P1.ρ 3 (C.P1.τ j) := fun i j hi hj => by
    unfold PetPar.coef; rw [s5c2_coef_pairG _ (g := 3) (Or.inl ⟨by decide, hi⟩) hj, one_mul]
  have hcA2 : ∀ a j, C.P2.σ a ∈ petA → C.P2.τ j ∈ petG →
      C.P2.coef a j = petCoef C.P2.ρ 3 (C.P2.τ j) := fun a j ha hj => by
    unfold PetPar.coef; rw [s5c2_coef_pairG _ (g := 3) (Or.inl ⟨by decide, ha⟩) hj, one_mul]
  have hAAexp : ∀ i a, C.P1.σ i ∈ petA → C.P2.σ a ∈ petA → C.lowF i a = l1 *
      (C.zl j0 * petCoef C.P1.ρ 3 (C.P1.τ j0) * petCoef C.P2.ρ 3 (C.P2.τ j0) +
        C.zl j1 * petCoef C.P1.ρ 3 (C.P1.τ j1) * petCoef C.P2.ρ 3 (C.P2.τ j1) +
        C.zl j2 * petCoef C.P1.ρ 3 (C.P1.τ j2) * petCoef C.P2.ρ 3 (C.P2.τ j2)) := by
    intro i a hi ha
    rw [s5c2_lowF_sub C (S := {j0, j1, j2}) (by rw [tAA i a hi ha]; exact hLY), tAA i a hi ha,
      Finset.sum_insert (by simp [n01, n02]), Finset.sum_pair n12, hYl j0 hj0G, hYl j1 hj1G,
      hYl j2 hj2G, hcA1 i j0 hi hj0G, hcA1 i j1 hi hj1G, hcA1 i j2 hi hj2G,
      hcA2 a j0 ha ((tG j0).1 hj0G), hcA2 a j1 ha ((tG j1).1 hj1G), hcA2 a j2 ha ((tG j2).1 hj2G)]
    ring
  -- the cell `(A, D)`: all seven terms lie in the same layer, and the leading coefficients on
  -- `G ∪ D₁` are proportional to `zl`
  have vX : ∀ j, val (C.term i3 k5 j) = C.β j := by
    intro j
    rcases pet_groups (C.P1.τ j) with g | a | d
    · rw [s5c2_vt' C (s5c2_pA0 i3A (s5c2_G_notA g)) (s5c2_pD0 k5D (s5c2_G_notD ((tG j).1 g)))]
      ring
    · rw [s5c2_vt' C (s5c2_pAA i3A a) (s5c2_pDD k5D ((tB j).1 a)), hpar]; ring
    · rw [s5c2_vt' C (s5c2_pA0 i3A (s5c2_D_notA d)) (s5c2_pD0 k5D (s5c2_A_notD ((tC j).1 d)))]
      ring
  have hXne := C.term_ne i3 k5
  have hLX : ∀ j, j ∈ lowSet (C.term i3 k5) := fun j => by
    obtain ⟨j', hj'⟩ := exists_val_eq_vmin (C.term i3 k5)
    exact s5c2_mem_lowSet.2 ((by rw [vX, vX, hβ j j'] : val (C.term i3 k5 j) =
      val (C.term i3 k5 j')).trans hj')
  have hXz : ∀ j, C.P1.τ j ∈ petG ∨ C.P1.τ j ∈ petD → C.term i3 k5 j = C.zv j := by
    intro j hj
    have p1 : patZ (C.P1.σ i3) (C.P1.τ j) = 0 := by
      have : C.P1.τ j ∉ petA := fun h => by
        rcases hj with g | d
        · exact s5c2_G_notA g h
        · exact s5c2_D_notA d h
      exact_mod_cast s5c2_pA0 i3A this
    have p2 : patZ (C.P2.σ k5) (C.P2.τ j) = 0 := by
      have : C.P2.τ j ∉ petD := fun h => by
        rcases hj with g | d
        · exact s5c2_G_notD ((tG j).1 g) h
        · exact s5c2_A_notD ((tC j).1 d) h
      exact_mod_cast s5c2_pD0 k5D this
    simp only [term, zv, p1, p2, zpow_zero, mul_one]
  obtain ⟨l0, hl0⟩ : ∃ l, l = lowVec (C.term i3 k5) j0 / C.zl j0 := ⟨_, rfl⟩
  have hl0ne : l0 ≠ 0 := by rw [hl0]; exact div_ne_zero (s5c2_lowVec_ne hXne (hLX j0)) (hzl j0)
  have hXl : ∀ j, C.P1.τ j ∈ petG ∨ C.P1.τ j ∈ petD → lowVec (C.term i3 k5) j = l0 * C.zl j := by
    intro j hj
    have hz0 := hzl j0
    rw [s5c2_lowVec_ratio hXne (hLX j0) (hLX j), hXz j hj, hXz j0 (Or.inl hj0G), hl0]
    unfold zl at hz0 ⊢
    rw [s5c2_lowVec_ratio C.zv_ne (hLz j0) (hLz j)]
    field_simp
  have hexp : ∀ k, C.P2.σ k ∈ petD → C.lowF i3 k =
      l0 * C.zl j0 * C.P1.coef i3 j0 * C.P2.coef k j0 +
      l0 * C.zl j1 * C.P1.coef i3 j1 * C.P2.coef k j1 +
      l0 * C.zl j2 * C.P1.coef i3 j2 * C.P2.coef k j2 +
      lowVec (C.term i3 k5) b3 * C.P1.coef i3 b3 * C.P2.coef k b3 +
      lowVec (C.term i3 k5) b4 * C.P1.coef i3 b4 * C.P2.coef k b4 +
      l0 * C.zl c5 * C.P1.coef i3 c5 * C.P2.coef k c5 +
      l0 * C.zl c5 * C.P1.coef i3 c6 * C.P2.coef k c6 := by
    intro k hk
    unfold lowF
    rw [tAD i3 k i3A hk, ← Equiv.sum_comp C.P1.τ.symm, s5c_sum7, Pj0, Pj1, Pj2, Pb3, Pb4, Pc5,
      Pc6, hXl j0 (Or.inl hj0G), hXl j1 (Or.inl hj1G), hXl j2 (Or.inl hj2G),
      hXl c5 (Or.inr c5D), hXl c6 (Or.inr c6D), zlC]
  have cG2 : ∀ k j, C.P2.σ k ∈ petD → C.P1.τ j ∈ petG → C.P2.coef k j = 1 := fun k j hk hj => by
    unfold PetPar.coef; rw [s5c2_coef_symm]; exact s5c_coef_GD _ ((tG j).1 hj) hk
  have cG1 : ∀ t j, C.P1.τ j = t → C.P1.coef i3 j = petCoef C.P1.ρ 3 t := fun t j e => by
    unfold PetPar.coef; rw [hi3, e]
  have h56 : C.P2.σ k5 ≠ C.P2.σ k6 := by rw [hk5, hk6]; decide
  have eB : ∀ b, C.P1.τ b ∈ petA → C.P2.coef k6 b = -1 * C.P2.coef k5 b := fun b hb => by
    unfold PetPar.coef; exact s5c2_coef_E _ (Or.inr ⟨k5D, k6D, (tB b).1 hb⟩) h56
  have eC : ∀ c, C.P1.τ c ∈ petD → C.P2.coef k5 c + C.P2.coef k6 c = -1 := fun c hc' => by
    unfold PetPar.coef; exact (s5c2_coef_N C.P2.ρ_cube (Or.inr ⟨k5D, k6D, (tC c).1 hc'⟩) h56).1
  have eC1 : C.P1.coef i3 c5 + C.P1.coef i3 c6 = -1 := by
    unfold PetPar.coef
    rw [hi3, t1c5, t1c6, s5c2_coef_symm _ 3 5, s5c2_coef_symm _ 3 6]
    exact (s5c2_coef_N C.P1.ρ_cube (Or.inr ⟨by decide, by decide, by decide⟩) (by decide)).1
  have hADsum : C.lowF i3 k5 + C.lowF i3 k6 = l0 * (2 * (C.zl j0 * petCoef C.P1.ρ 3 0 +
      C.zl j1 * petCoef C.P1.ρ 3 1 + C.zl j2 * petCoef C.P1.ρ 3 2) + C.zl c5) := by
    rw [hexp k5 k5D, hexp k6 k6D, cG2 k5 j0 k5D hj0G, cG2 k5 j1 k5D hj1G, cG2 k5 j2 k5D hj2G,
      cG2 k6 j0 k6D hj0G, cG2 k6 j1 k6D hj1G, cG2 k6 j2 k6D hj2G, cG1 0 j0 t1j0, cG1 1 j1 t1j1,
      cG1 2 j2 t1j2]
    linear_combination (lowVec (C.term i3 k5) b3 * C.P1.coef i3 b3) * eB b3 b3A +
      (lowVec (C.term i3 k5) b4 * C.P1.coef i3 b4) * eB b4 b4A +
      (l0 * C.zl c5 * C.P1.coef i3 c5) * eC c5 c5D + (l0 * C.zl c5 * C.P1.coef i3 c6) * eC c6 c6D -
      (l0 * C.zl c5) * eC1
  -- the relative permutation on the triple
  have q0 : C.P2.τ j0 ∈ petG := (tG j0).1 hj0G
  have q1 : C.P2.τ j1 ∈ petG := (tG j1).1 hj1G
  have q2 : C.P2.τ j2 ∈ petG := (tG j2).1 hj2G
  have hclass : ∀ a ∈ petG, ∀ b ∈ petG, ∀ c ∈ petG, a ≠ b → a ≠ c → b ≠ c →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
      (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 1) := by
    intro a ha b hb c hc
    rcases s5c_G_cases a ha with rfl | rfl | rfl <;> rcases s5c_G_cases b hb with rfl | rfl | rfl <;>
      rcases s5c_G_cases c hc with rfl | rfl | rfl <;> decide
  have hevn : ∀ n : ℕ, n < 3 → (∀ g ∈ petG, C.P2.τ (C.P1.τ.symm g) = cyc3^[n] g) → False :=
    fun n hn h => hE ⟨n, hn, h⟩
  have key : (C.zl j0 * petCoef C.P1.ρ 3 (C.P1.τ j0) * petCoef C.P2.ρ 3 (C.P2.τ j0) +
        C.zl j1 * petCoef C.P1.ρ 3 (C.P1.τ j1) * petCoef C.P2.ρ 3 (C.P2.τ j1) +
        C.zl j2 * petCoef C.P1.ρ 3 (C.P1.τ j2) * petCoef C.P2.ρ 3 (C.P2.τ j2) ≠ 0) ∧
      (2 * (C.zl j0 * petCoef C.P1.ρ 3 0 + C.zl j1 * petCoef C.P1.ρ 3 1 +
        C.zl j2 * petCoef C.P1.ρ 3 2) + C.zl c5 ≠ 0) := by
    rcases hclass _ q0 _ q1 _ q2 (C.P2.τ.injective.ne n01) (C.P2.τ.injective.ne n02)
      (C.P2.τ.injective.ne n12) with hc | hc | hc | hc | hc | hc
    · obtain ⟨e0, e1, e2⟩ := hc
      exact (hevn 0 (by norm_num) fun g hg => by
        rcases s5c_G_cases g hg with rfl | rfl | rfl
        · rw [Pj0, e0]; rfl
        · rw [Pj1, e1]; rfl
        · rw [Pj2, e2]; rfl).elim
    · obtain ⟨e0, e1, e2⟩ := hc
      exact (hevn 1 (by norm_num) fun g hg => by
        rcases s5c_G_cases g hg with rfl | rfl | rfl
        · rw [Pj0, e0]; rfl
        · rw [Pj1, e1]; rfl
        · rw [Pj2, e2]; rfl).elim
    · obtain ⟨e0, e1, e2⟩ := hc
      exact (hevn 2 (by norm_num) fun g hg => by
        rcases s5c_G_cases g hg with rfl | rfl | rfl
        · rw [Pj0, e0]; rfl
        · rw [Pj1, e1]; rfl
        · rw [Pj2, e2]; rfl).elim
    · obtain ⟨e0, e1, e2⟩ := hc
      have eTp := hTp b3 hb3D2
      rw [hGs] at eTp
      simp only [hG2, e0, e1, e2, h2, p30, p31, p32, iv2, iv4, inv_one] at eTp
      have hY0 : (C.zl j0)⁻¹ = 4 * (C.zl c5)⁻¹ + 2 * (C.zl b3)⁻¹ := by
          linear_combination (-2) * eT1 + (-1) * eTh + (3) * eTp + ((-1) * (C.zl j0)⁻¹ + (-1) * (C.zl c5)⁻¹ + (1) * (C.zl b3)⁻¹) * h7
      have hY1 : (C.zl j1)⁻¹ = 2 * (C.zl c5)⁻¹ + 4 * (C.zl b3)⁻¹ := by
          linear_combination (-2) * eT1 + (3) * eTh + (-1) * eTp + ((-1) * (C.zl j1)⁻¹ + (1) * (C.zl c5)⁻¹ + (-1) * (C.zl b3)⁻¹) * h7
      have hY2 : (C.zl j2)⁻¹ = 1 * (C.zl c5)⁻¹ + 1 * (C.zl b3)⁻¹ := by
          linear_combination (-2) * eT1 + (-2) * eTh + (-2) * eTp + ((1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹ + (-1) * (C.zl b3)⁻¹ + (2) * (C.zl j0)⁻¹ + (2) * (C.zl j1)⁻¹) * h7
      refine ⟨fun hS => ?_, fun hS => ?_⟩
      · simp only [t1j0, t1j1, t1j2, e0, e1, e2, h1, h2, p30, p31, p32] at hS
        have : (C.zl c5)⁻¹ * (C.zl b3)⁻¹ = 0 := by
          linear_combination ((2) * (C.zl j0)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hS + ((-16) * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hI0 + ((-16) * (C.zl j0)⁻¹ * (C.zl j2)⁻¹) * hI1 + ((-2) * (C.zl j0)⁻¹ * (C.zl j1)⁻¹) * hI2 + ((-16) * (C.zl j2)⁻¹ + (-2) * (C.zl j1)⁻¹) * hY0 + ((-16) * (C.zl j2)⁻¹ + (-8) * (C.zl c5)⁻¹ + (-4) * (C.zl b3)⁻¹) * hY1 + ((-96) * (C.zl c5)⁻¹ + (-96) * (C.zl b3)⁻¹) * hY2 + ((-33) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ + (-16) * (C.zl c5)⁻¹ ^ 2 + (-16) * (C.zl b3)⁻¹ ^ 2) * h7
        exact mul_ne_zero (inv_ne_zero hzC) (inv_ne_zero hzB) this
      · simp only [h1, p30, p31, p32] at hS
        have : (C.zl b3)⁻¹ ^ 3 = 0 := by
          linear_combination ((1) * (C.zl c5)⁻¹ * (C.zl j0)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hS + ((-8) * (C.zl c5)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hI0 + ((-4) * (C.zl c5)⁻¹ * (C.zl j0)⁻¹ * (C.zl j2)⁻¹) * hI1 + ((-2) * (C.zl c5)⁻¹ * (C.zl j0)⁻¹ * (C.zl j1)⁻¹) * hI2 + ((-1) * (C.zl j0)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hIC + ((-4) * (C.zl c5)⁻¹ * (C.zl j2)⁻¹ + (-2) * (C.zl c5)⁻¹ * (C.zl j1)⁻¹ + (-1) * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hY0 + ((-12) * (C.zl c5)⁻¹ * (C.zl j2)⁻¹ + (-8) * (C.zl c5)⁻¹ ^ 2 + (-4) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ + (-2) * (C.zl b3)⁻¹ * (C.zl j2)⁻¹) * hY1 + ((-40) * (C.zl c5)⁻¹ ^ 2 + (-60) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ + (-8) * (C.zl b3)⁻¹ ^ 2) * hY2 + ((-1) * (C.zl b3)⁻¹ ^ 3 + (-8) * (C.zl c5)⁻¹ ^ 3 + (-20) * (C.zl c5)⁻¹ ^ 2 * (C.zl b3)⁻¹ + (-12) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ ^ 2) * h7
        exact pow_ne_zero 3 (inv_ne_zero hzB) this
    · obtain ⟨e0, e1, e2⟩ := hc
      have eTp := hTp b3 hb3D2
      rw [hGs] at eTp
      simp only [hG2, e0, e1, e2, h2, p30, p31, p32, iv2, iv4, inv_one] at eTp
      have hY0 : (C.zl j0)⁻¹ = 4 * (C.zl c5)⁻¹ + 1 * (C.zl b3)⁻¹ := by
          linear_combination (-2) * eT1 + (-1) * eTh + (-2) * eTp + ((1) * (C.zl j0)⁻¹ + (-1) * (C.zl c5)⁻¹ + (-1) * (C.zl b3)⁻¹ + (2) * (C.zl j1)⁻¹ + (1) * (C.zl j2)⁻¹) * h7
      have hY1 : (C.zl j1)⁻¹ = 2 * (C.zl c5)⁻¹ + 2 * (C.zl b3)⁻¹ := by
          linear_combination (-2) * eT1 + (3) * eTh + (3) * eTp + ((-3) * (C.zl j1)⁻¹ + (1) * (C.zl c5)⁻¹ + (1) * (C.zl b3)⁻¹ + (-1) * (C.zl j0)⁻¹ + (-1) * (C.zl j2)⁻¹) * h7
      have hY2 : (C.zl j2)⁻¹ = 1 * (C.zl c5)⁻¹ + 4 * (C.zl b3)⁻¹ := by
          linear_combination (-2) * eT1 + (-2) * eTh + (-1) * eTp + ((1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹ + (-1) * (C.zl b3)⁻¹ + (1) * (C.zl j0)⁻¹ + (2) * (C.zl j1)⁻¹) * h7
      refine ⟨fun hS => ?_, fun hS => ?_⟩
      · simp only [t1j0, t1j1, t1j2, e0, e1, e2, h1, h2, p30, p31, p32] at hS
        have : (C.zl c5)⁻¹ * (C.zl b3)⁻¹ = 0 := by
          linear_combination ((1) * (C.zl j0)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hS + ((-4) * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hI0 + ((-4) * (C.zl j0)⁻¹ * (C.zl j2)⁻¹) * hI1 + ((-4) * (C.zl j0)⁻¹ * (C.zl j1)⁻¹) * hI2 + ((-4) * (C.zl j2)⁻¹ + (-4) * (C.zl j1)⁻¹) * hY0 + ((-4) * (C.zl j2)⁻¹ + (-16) * (C.zl c5)⁻¹ + (-4) * (C.zl b3)⁻¹) * hY1 + ((-24) * (C.zl c5)⁻¹ + (-12) * (C.zl b3)⁻¹) * hY2 + ((-21) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ + (-8) * (C.zl c5)⁻¹ ^ 2 + (-8) * (C.zl b3)⁻¹ ^ 2) * h7
        exact mul_ne_zero (inv_ne_zero hzC) (inv_ne_zero hzB) this
      · simp only [h1, p30, p31, p32] at hS
        have : (C.zl b3)⁻¹ ^ 3 = 0 := by
          linear_combination ((1) * (C.zl c5)⁻¹ * (C.zl j0)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hS + ((-8) * (C.zl c5)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hI0 + ((-4) * (C.zl c5)⁻¹ * (C.zl j0)⁻¹ * (C.zl j2)⁻¹) * hI1 + ((-2) * (C.zl c5)⁻¹ * (C.zl j0)⁻¹ * (C.zl j1)⁻¹) * hI2 + ((-1) * (C.zl j0)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hIC + ((-4) * (C.zl c5)⁻¹ * (C.zl j2)⁻¹ + (-2) * (C.zl c5)⁻¹ * (C.zl j1)⁻¹ + (-1) * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hY0 + ((-12) * (C.zl c5)⁻¹ * (C.zl j2)⁻¹ + (-8) * (C.zl c5)⁻¹ ^ 2 + (-2) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ + (-1) * (C.zl b3)⁻¹ * (C.zl j2)⁻¹) * hY1 + ((-40) * (C.zl c5)⁻¹ ^ 2 + (-30) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ + (-2) * (C.zl b3)⁻¹ ^ 2) * hY2 + ((-1) * (C.zl b3)⁻¹ ^ 3 + (-8) * (C.zl c5)⁻¹ ^ 3 + (-30) * (C.zl c5)⁻¹ ^ 2 * (C.zl b3)⁻¹ + (-18) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ ^ 2) * h7
        exact pow_ne_zero 3 (inv_ne_zero hzB) this
    · obtain ⟨e0, e1, e2⟩ := hc
      have eTp := hTp b3 hb3D2
      rw [hGs] at eTp
      simp only [hG2, e0, e1, e2, h2, p30, p31, p32, iv2, iv4, inv_one] at eTp
      have hY0 : (C.zl j0)⁻¹ = 4 * (C.zl c5)⁻¹ + 4 * (C.zl b3)⁻¹ := by
          linear_combination (-2) * eT1 + (-1) * eTh + (-1) * eTp + ((1) * (C.zl j0)⁻¹ + (-1) * (C.zl c5)⁻¹ + (-1) * (C.zl b3)⁻¹ + (1) * (C.zl j1)⁻¹ + (1) * (C.zl j2)⁻¹) * h7
      have hY1 : (C.zl j1)⁻¹ = 2 * (C.zl c5)⁻¹ + 1 * (C.zl b3)⁻¹ := by
          linear_combination (-2) * eT1 + (3) * eTh + (-2) * eTp + ((-1) * (C.zl j1)⁻¹ + (1) * (C.zl c5)⁻¹ + (-1) * (C.zl b3)⁻¹ + (1) * (C.zl j2)⁻¹) * h7
      have hY2 : (C.zl j2)⁻¹ = 1 * (C.zl c5)⁻¹ + 2 * (C.zl b3)⁻¹ := by
          linear_combination (-2) * eT1 + (-2) * eTh + (3) * eTp + ((-1) * (C.zl j2)⁻¹ + (-1) * (C.zl c5)⁻¹ + (1) * (C.zl b3)⁻¹ + (1) * (C.zl j1)⁻¹) * h7
      refine ⟨fun hS => ?_, fun hS => ?_⟩
      · simp only [t1j0, t1j1, t1j2, e0, e1, e2, h1, h2, p30, p31, p32] at hS
        have : (C.zl c5)⁻¹ * (C.zl b3)⁻¹ = 0 := by
          linear_combination ((4) * (C.zl j0)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hS + ((-64) * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hI0 + ((-8) * (C.zl j0)⁻¹ * (C.zl j2)⁻¹) * hI1 + ((-8) * (C.zl j0)⁻¹ * (C.zl j1)⁻¹) * hI2 + ((-8) * (C.zl j2)⁻¹ + (-8) * (C.zl j1)⁻¹) * hY0 + ((-64) * (C.zl j2)⁻¹ + (-32) * (C.zl c5)⁻¹ + (-32) * (C.zl b3)⁻¹) * hY1 + ((-160) * (C.zl c5)⁻¹ + (-96) * (C.zl b3)⁻¹) * hY2 + ((-73) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ + (-32) * (C.zl c5)⁻¹ ^ 2 + (-32) * (C.zl b3)⁻¹ ^ 2) * h7
        exact mul_ne_zero (inv_ne_zero hzC) (inv_ne_zero hzB) this
      · simp only [h1, p30, p31, p32] at hS
        have : (C.zl b3)⁻¹ ^ 3 = 0 := by
          linear_combination ((1) * (C.zl c5)⁻¹ * (C.zl j0)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hS + ((-8) * (C.zl c5)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hI0 + ((-4) * (C.zl c5)⁻¹ * (C.zl j0)⁻¹ * (C.zl j2)⁻¹) * hI1 + ((-2) * (C.zl c5)⁻¹ * (C.zl j0)⁻¹ * (C.zl j1)⁻¹) * hI2 + ((-1) * (C.zl j0)⁻¹ * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hIC + ((-4) * (C.zl c5)⁻¹ * (C.zl j2)⁻¹ + (-2) * (C.zl c5)⁻¹ * (C.zl j1)⁻¹ + (-1) * (C.zl j1)⁻¹ * (C.zl j2)⁻¹) * hY0 + ((-12) * (C.zl c5)⁻¹ * (C.zl j2)⁻¹ + (-8) * (C.zl c5)⁻¹ ^ 2 + (-8) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ + (-4) * (C.zl b3)⁻¹ * (C.zl j2)⁻¹) * hY1 + ((-40) * (C.zl c5)⁻¹ ^ 2 + (-36) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ + (-4) * (C.zl b3)⁻¹ ^ 2) * hY2 + ((-1) * (C.zl b3)⁻¹ ^ 3 + (-8) * (C.zl c5)⁻¹ ^ 3 + (-20) * (C.zl c5)⁻¹ ^ 2 * (C.zl b3)⁻¹ + (-12) * (C.zl c5)⁻¹ * (C.zl b3)⁻¹ ^ 2) * h7
        exact pow_ne_zero 3 (inv_ne_zero hzB) this
  obtain ⟨hSA, hSD⟩ := key
  have hAAne : ∀ a, C.P2.σ a ∈ petA → C.lowF i3 a ≠ 0 ∧ C.lowF i4 a = 1 * C.lowF i3 a :=
    fun a ha => ⟨by rw [hAAexp i3 a i3A ha]; exact mul_ne_zero hl1ne hSA,
      by rw [hAAexp i4 a i4A ha, hAAexp i3 a i3A ha, one_mul]⟩
  have hx56 : C.lowF i3 k6 = C.lowF i3 k5 :=
    (hAD i3 (s5c_mem_rows.2 i3A) i3 (s5c_mem_rows.2 i3A) k6 (s5c_mem_rows.2 k6D) k5
      (s5c_mem_rows.2 k5D)).1
  have hx5 : C.lowF i3 k5 ≠ 0 := by
    intro h0
    rw [hx56, h0, add_zero] at hADsum
    exact mul_ne_zero hl0ne hSD hADsum.symm
  have hADne : ∀ k, C.P2.σ k ∈ petD → C.lowF i3 k ≠ 0 ∧ C.lowF i4 k = 1 * C.lowF i3 k :=
    fun k hk => by
      have e1 := (hAD i3 (s5c_mem_rows.2 i3A) i3 (s5c_mem_rows.2 i3A) k (s5c_mem_rows.2 hk) k5
        (s5c_mem_rows.2 k5D)).1
      have e2 := (hAD i4 (s5c_mem_rows.2 i4A) i3 (s5c_mem_rows.2 i3A) k (s5c_mem_rows.2 hk) k
        (s5c_mem_rows.2 hk)).1
      exact ⟨by rw [e1]; exact hx5, by rw [e2, one_mul]⟩
  have hrow : ∀ k ∈ ({a3, a4, k5, k6} : Finset (ZMod 7)), C.RowEq i3 i4 k (1 : k7)⁻¹ := by
    intro k hk
    have hk' : C.P2.σ k ∈ petA ∨ C.P2.σ k ∈ petD := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact Or.inl a3A
      · exact Or.inl a4A
      · exact Or.inr k5D
      · exact Or.inr k6D
    rcases hk' with hk' | hk'
    · obtain ⟨h0, h1'⟩ := hAAne k hk'
      exact C.rowEq_of_low (C.term_congr (Or.inr (Or.inl ⟨i3A, i4A⟩)) (s5c_sameGrp_refl _)) h0
        one_ne_zero h1'
    · obtain ⟨h0, h1'⟩ := hADne k hk'
      exact C.rowEq_of_low (C.term_congr (Or.inr (Or.inl ⟨i3A, i4A⟩)) (s5c_sameGrp_refl _)) h0
        one_ne_zero h1'
  have hcard := C.rowEq_card_le (s5c2_ne_of hi3 hi4 (by decide)) (inv_ne_zero one_ne_zero) hrow
  rw [s5c2_card4 (s5c2_ne_of ha3 ha4 (by decide)) (s5c2_ne_of ha3 hk5 (by decide))
    (s5c2_ne_of ha3 hk6 (by decide)) (s5c2_ne_of ha4 hk5 (by decide))
    (s5c2_ne_of ha4 hk6 (by decide)) (s5c2_ne_of hk5 hk6 (by decide))] at hcard
  omega

/-- **At a middle vertex the triples are distinct** (part five of the four-base note). Assembly:
part three gives reversed data; equations (3) and (5) are applied once to these data and once to the
swapped data (swapping turns `T_h` into `T_p`), followed by equation (6) and the two permutations of
§3. -/
theorem middle_groups_ne (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 4)
    (hrow : C.P1.rows petG ≠ C.P3.rows petG) (hcol : C.P2.rows petG ≠ C.P3.cols petG) :
    C.P1.cols petG ≠ C.P2.cols petG := by
  intro hG
  have hR := C.same_triple hG
  have hRs := C.swap.same_triple hG.symm
  have hAD := C.mid_AD_const h1 h2 hG hR
  have hADs := C.swap.mid_AD_const h2 h1 hG.symm hRs
  obtain ⟨hT1, hTh⟩ := C.mid_T h1 h2 hG hR hrow hAD
  obtain ⟨-, hTp⟩ := C.swap.mid_T h2 h1 hG.symm hRs hcol hADs
  have hTp' : ∀ j₀ ∈ C.P2.cols petD,
      ∑ j ∈ C.P1.cols petG, (C.zl j)⁻¹ * (C.hG2 j)⁻¹ = 3 / C.zl j₀ := by
    rw [hG]
    exact hTp
  have hThp := C.mid_Thp h1 h2 hG hR hT1 hTh hTp'
  by_cases hE : GEven C.P1.τ C.P2.τ
  · exact C.mid_even_false h1 h2 hG hR hE hT1 hTh hTp' hThp
  · exact C.mid_odd_false h1 h2 hG hR hE hT1 hTh hTp'

end VConf

/-! ## 8. The leading matrix when the three triples are pairwise distinct (part six of the
four-base note)

**Proposition**: suppose all three transitions are of non-unit Petrescu type and at each vertex the
triples cut out by the other two edges are distinct. Take the common vertex with mixed orientation
(the `3 × 3` blocks of the two incident tables have ranks three and two, `ρ₁ = 4`, `ρ₂ = 2`). Then
the valuation of the common phases is not constant, and either the lowest support is exactly
`A₁ = A₂` or the highest support is exactly `D₁ = D₂`. -/

namespace VConf

variable (C : VConf)

/-- If the highest support meets `X`, it contains all of `X`. -/
def TCl (X : Finset (ZMod 7)) : Prop := ¬ Disjoint (highSet C.zv) X → X ⊆ highSet C.zv

/-- If the lowest support meets `X`, it contains all of `X`. -/
def LCl (X : Finset (ZMod 7)) : Prop := ¬ Disjoint (lowSet C.zv) X → X ⊆ lowSet C.zv

/-- Entrywise inversion turns closedness of the highest support into closedness of the lowest
support. -/
theorem inv_TCl {X : Finset (ZMod 7)} (h : C.inv.TCl X) : C.LCl X := by
  intro hnd
  rw [← C.inv_highSet] at hnd ⊢
  exact h hnd

/-- §1 of part six: if one of `P, Q` is `G`, the lowest and highest supports of the seven valuations
above each have at least two points. Otherwise the corresponding leading-term sum is a nowhere-zero
rank-one matrix on the whole block, and these three indices are exactly the triple of the third
table, contrary to the hypothesis. (Lowest end.) -/
theorem six_supp_two_low (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) {i k : ZMod 7}
    (h : C.P1.σ i ∈ petG ∨ C.P2.σ k ∈ petG) : 2 ≤ (lowSet (C.term i k)).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j₁, hj₁⟩ := exists_val_eq_vmin (C.term i k)
  have hpos : 0 < (lowSet (C.term i k)).card :=
    Finset.card_pos.2 ⟨j₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₁⟩⟩
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.1 (by omega : (lowSet (C.term i k)).card = 1)
  have hw := s5c_lowVec_single_ne C hj0
  rcases h with hi | hk
  · obtain ⟨k', hk'ne, hkk'⟩ := s5c_partner_row C.P2 k
    have hc0 : C.P2.coef k' j0 / C.P2.coef k j0 ≠ 0 :=
      div_ne_zero (s5c_coef2_ne C k' j0) (s5c_coef2_ne C k j0)
    have hI : ∀ i' ∈ C.P1.rows petG,
        C.ColEq i' k k' (C.P2.coef k' j0 / C.P2.coef k j0)⁻¹ := by
      intro i' hi'
      have hsi : SameGrp (C.P1.σ i) (C.P1.σ i') := Or.inl ⟨hi, s5c_mem_rows.1 hi'⟩
      have ht1 : C.term i' k = C.term i k := (C.term_congr hsi (s5c_sameGrp_refl _)).symm
      have ht2 : C.term i' k' = C.term i k := (C.term_congr hsi hkk').symm
      have e1 := s5c_lowF_single C hj0 ht1
      have e2 := s5c_lowF_single C hj0 ht2
      refine C.colEq_of_low (ht1.trans ht2.symm) ?_ hc0 ?_
      · rw [e1]
        exact mul_ne_zero (mul_ne_zero hw (s5c_coef1_ne C i' j0)) (s5c_coef2_ne C k j0)
      · rw [e1, e2]
        have := s5c_coef2_ne C k j0
        field_simp
    exact hrow (C.colEq_card_three hk'ne.symm (inv_ne_zero hc0) hI (s5c_card_rows_G C.P1)).2
  · obtain ⟨i', hi'ne, hii'⟩ := s5c_partner_row C.P1 i
    have hc0 : C.P1.coef i' j0 / C.P1.coef i j0 ≠ 0 :=
      div_ne_zero (s5c_coef1_ne C i' j0) (s5c_coef1_ne C i j0)
    have hT : ∀ k'' ∈ C.P2.rows petG,
        C.RowEq i i' k'' (C.P1.coef i' j0 / C.P1.coef i j0)⁻¹ := by
      intro k'' hk''
      have hsk : SameGrp (C.P2.σ k) (C.P2.σ k'') := Or.inl ⟨hk, s5c_mem_rows.1 hk''⟩
      have ht1 : C.term i k'' = C.term i k := (C.term_congr (s5c_sameGrp_refl _) hsk).symm
      have ht2 : C.term i' k'' = C.term i k := (C.term_congr hii' hsk).symm
      have e1 := s5c_lowF_single C hj0 ht1
      have e2 := s5c_lowF_single C hj0 ht2
      refine C.rowEq_of_low (ht1.trans ht2.symm) ?_ hc0 ?_
      · rw [e1]
        exact mul_ne_zero (mul_ne_zero hw (s5c_coef1_ne C i j0)) (s5c_coef2_ne C k'' j0)
      · rw [e1, e2]
        have := s5c_coef1_ne C i j0
        field_simp
    exact hcol (C.rowEq_card_three hi'ne.symm (inv_ne_zero hc0) hT (s5c_card_rows_G C.P2)).2

/-- Likewise (highest end). -/
theorem six_supp_two_high (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) {i k : ZMod 7}
    (h : C.P1.σ i ∈ petG ∨ C.P2.σ k ∈ petG) : 2 ≤ (highSet (C.term i k)).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j₁, hj₁⟩ := exists_val_eq_vmax (C.term i k)
  have hpos : 0 < (highSet (C.term i k)).card :=
    Finset.card_pos.2 ⟨j₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₁⟩⟩
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.1 (by omega : (highSet (C.term i k)).card = 1)
  have hw := s5c_highVec_single_ne C hj0
  rcases h with hi | hk
  · obtain ⟨k', hk'ne, hkk'⟩ := s5c_partner_row C.P2 k
    have hc0 : (C.P2.coef k' j0)⁻¹ / (C.P2.coef k j0)⁻¹ ≠ 0 :=
      div_ne_zero (inv_ne_zero (s5c_coef2_ne C k' j0)) (inv_ne_zero (s5c_coef2_ne C k j0))
    have hI : ∀ i' ∈ C.P1.rows petG,
        C.ColEq i' k k' ((C.P2.coef k' j0)⁻¹ / (C.P2.coef k j0)⁻¹) := by
      intro i' hi'
      have hsi : SameGrp (C.P1.σ i) (C.P1.σ i') := Or.inl ⟨hi, s5c_mem_rows.1 hi'⟩
      have ht1 : C.term i' k = C.term i k := (C.term_congr hsi (s5c_sameGrp_refl _)).symm
      have ht2 : C.term i' k' = C.term i k := (C.term_congr hsi hkk').symm
      have e1 := s5c_highF_single C hj0 ht1
      have e2 := s5c_highF_single C hj0 ht2
      refine C.colEq_of_high (ht1.trans ht2.symm) ?_ hc0 ?_
      · rw [e1]
        exact mul_ne_zero (mul_ne_zero hw (inv_ne_zero (s5c_coef1_ne C i' j0)))
          (inv_ne_zero (s5c_coef2_ne C k j0))
      · rw [e1, e2]
        have := s5c_coef2_ne C k j0
        have := s5c_coef2_ne C k' j0
        field_simp
    exact hrow (C.colEq_card_three hk'ne.symm hc0 hI (s5c_card_rows_G C.P1)).2
  · obtain ⟨i', hi'ne, hii'⟩ := s5c_partner_row C.P1 i
    have hc0 : (C.P1.coef i' j0)⁻¹ / (C.P1.coef i j0)⁻¹ ≠ 0 :=
      div_ne_zero (inv_ne_zero (s5c_coef1_ne C i' j0)) (inv_ne_zero (s5c_coef1_ne C i j0))
    have hT : ∀ k'' ∈ C.P2.rows petG,
        C.RowEq i i' k'' ((C.P1.coef i' j0)⁻¹ / (C.P1.coef i j0)⁻¹) := by
      intro k'' hk''
      have hsk : SameGrp (C.P2.σ k) (C.P2.σ k'') := Or.inl ⟨hk, s5c_mem_rows.1 hk''⟩
      have ht1 : C.term i k'' = C.term i k := (C.term_congr (s5c_sameGrp_refl _) hsk).symm
      have ht2 : C.term i' k'' = C.term i k := (C.term_congr hii' hsk).symm
      have e1 := s5c_highF_single C hj0 ht1
      have e2 := s5c_highF_single C hj0 ht2
      refine C.rowEq_of_high (ht1.trans ht2.symm) ?_ hc0 ?_
      · rw [e1]
        exact mul_ne_zero (mul_ne_zero hw (inv_ne_zero (s5c_coef1_ne C i j0)))
          (inv_ne_zero (s5c_coef2_ne C k'' j0))
      · rw [e1, e2]
        have := s5c_coef1_ne C i j0
        have := s5c_coef1_ne C i' j0
        field_simp
    exact hcol (C.rowEq_card_three hi'ne.symm hc0 hT (s5c_card_rows_G C.P2)).2

/-- In the cell `(A, G)` the valuation of a term is `β_j + c [j ∈ A₁]`; if `argmax β` meets `A₁`,
the highest layer is exactly `A₁ ∩ argmax β`. -/
theorem highSet_term_AG {i k : ZMod 7} (hi : C.P1.σ i ∈ petA) (hk : C.P2.σ k ∈ petG)
    (h : ¬ Disjoint (highSet C.zv) (C.P1.cols petA)) :
    highSet (C.term i k) = C.P1.cols petA ∩ highSet C.zv := by
  have hpar : 0 < C.P1.par := C.P1.hval
  have hv : ∀ j, val (C.term i k j) =
      val (C.zv j) + (if C.P1.τ j ∈ petA then C.P1.par else 0) := by
    intro j
    rw [C.val_term, s5c_patZ_A _ hi, s5c_patZ_G _ hk, C.β_eq]
    split_ifs <;> simp
  obtain ⟨j0, hj0T, hj0A⟩ := Finset.not_disjoint_iff.1 h
  have hj0T' : val (C.zv j0) = vmax C.zv := (Finset.mem_filter.1 hj0T).2
  have hj0A' : C.P1.τ j0 ∈ petA := s5c_mem_cols.1 hj0A
  have hmax : vmax (C.term i k) = vmax C.zv + C.P1.par := by
    refine s5c_vmax_eq (fun j => ?_) ⟨j0, by rw [hv, if_pos hj0A', hj0T']⟩
    rw [hv]
    have := val_le_vmax C.zv j
    split_ifs <;> linarith
  ext j
  simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    s5c_mem_cols]
  rw [hv, hmax]
  constructor
  · intro hj
    by_cases hA : C.P1.τ j ∈ petA
    · rw [if_pos hA] at hj; exact ⟨hA, by linarith⟩
    · rw [if_neg hA] at hj
      have := val_le_vmax C.zv j
      linarith
  · rintro ⟨hA, hj⟩
    rw [if_pos hA, hj]

/-- §3 of part six: if `T` meets some `A_i`, it must contain all of `A_i`, since after raising this
pair alone the highest support must still have at least two points. (The part concerning `A₁`,
using the cell `(A, G)`.) -/
theorem six_T_A1 (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) : C.TCl (C.P1.cols petA) := by
  intro hnd
  have hi : C.P1.σ (C.P1.σ.symm 3) ∈ petA := by simp [petA]
  have hk : C.P2.σ (C.P2.σ.symm 0) ∈ petG := by simp [petG]
  have h2 := C.six_supp_two_high (i := C.P1.σ.symm 3) hrow hcol (Or.inr hk)
  rw [C.highSet_term_AG hi hk hnd] at h2
  have hA2 : (C.P1.cols petA).card = 2 := by rw [C.P1.card_cols]; rfl
  have heq : C.P1.cols petA ∩ highSet C.zv = C.P1.cols petA :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  rw [← heq]
  exact Finset.inter_subset_right

/-- The part concerning `A₂` (by swapping the tables, using the cell `(G, A)`). -/
theorem six_T_A2 (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) : C.TCl (C.P2.cols petA) :=
  C.swap.six_T_A1 hcol hrow

/-- Similarly, if `L` meets `D_i`, it must contain all of `D_i` (by entrywise inversion). -/
theorem six_L_D1 (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) : C.LCl (C.P1.cols petD) := by
  have hrow' : C.inv.P1.rows petG ≠ C.inv.P3.rows petG := by
    simp only [inv_P1, inv_P3, PetPar.inv_rows_G]; exact hrow
  have hcol' : C.inv.P2.rows petG ≠ C.inv.P3.cols petG := by
    simp only [inv_P2, inv_P3, PetPar.inv_rows_G, PetPar.inv_cols_G]; exact hcol
  have h := C.inv.six_T_A1 hrow' hcol'
  simp only [inv_P1, PetPar.inv_cols_A] at h
  exact C.inv_TCl h

/-- §3 of part six: if `L` meets `D₂`, it must contain all of `D₂` (by swapping the tables). -/
theorem six_L_D2 (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) : C.LCl (C.P2.cols petD) :=
  C.swap.six_L_D1 hcol hrow

/-- §2 of part six: if they meet in one point, then in the cell `(A, D)` both the highest and the
lowest consist of a single term, which is impossible. (The leading terms in both directions are
nowhere zero, contradicting the disjointness of supports; no orientation is needed.) -/
theorem six_const_meet (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) (hc : ∀ j j', C.β j = C.β j')
    (h : (C.P1.cols petA ∩ C.P2.cols petD).card = 1) : False := by
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.1 h
  have hj0m : j0 ∈ C.P1.cols petA ∩ C.P2.cols petD := by
    rw [hj0]; exact Finset.mem_singleton_self _
  obtain ⟨hj0A, hj0D⟩ := Finset.mem_inter.1 hj0m
  have uniq : ∀ x, x ∈ C.P1.cols petA → x ∈ C.P2.cols petD → x = j0 := fun x h1 h2 => by
    have : x ∈ C.P1.cols petA ∩ C.P2.cols petD := Finset.mem_inter.2 ⟨h1, h2⟩
    rw [hj0] at this
    exact Finset.mem_singleton.1 this
  obtain ⟨a', ha'A, ha'ne⟩ :=
    Finset.exists_mem_ne (by rw [s5c_card_cols_A]; norm_num : 1 < (C.P1.cols petA).card) j0
  obtain ⟨d', hd'D, hd'ne⟩ :=
    Finset.exists_mem_ne (by rw [s5c_card_cols_D]; norm_num : 1 < (C.P2.cols petD).card) j0
  have ha'D : C.P2.τ a' ∉ petD := fun h => ha'ne (uniq a' ha'A (s5c_mem_cols.2 h))
  have hd'A : C.P1.τ d' ∉ petA := fun h => hd'ne (uniq d' (s5c_mem_cols.2 h) hd'D)
  have hA1 : ∀ x, C.P1.τ x ∈ petA → x = j0 ∨ x = a' := by
    intro x hx
    by_contra hne
    push Not at hne
    exact three_in_two_false (s5c_card_cols_A C.P1) hj0A ha'A (s5c_mem_cols.2 hx)
      (Ne.symm ha'ne) (Ne.symm hne.1) (Ne.symm hne.2)
  have hD2 : ∀ x, C.P2.τ x ∈ petD → x = j0 ∨ x = d' := by
    intro x hx
    by_contra hne
    push Not at hne
    exact three_in_two_false (s5c_card_cols_D C.P2) hj0D hd'D (s5c_mem_cols.2 hx)
      (Ne.symm hd'ne) (Ne.symm hne.1) (Ne.symm hne.2)
  have hi : C.P1.σ (C.P1.σ.symm 3) ∈ petA := by rw [Equiv.apply_symm_apply]; decide
  have hk : C.P2.σ (C.P2.σ.symm 5) ∈ petD := by rw [Equiv.apply_symm_apply]; decide
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have hv : ∀ x, val (C.term (C.P1.σ.symm 3) (C.P2.σ.symm 5) x) = C.β j0 +
      (if C.P1.τ x ∈ petA then C.P1.par else 0) - (if C.P2.τ x ∈ petD then C.P2.par else 0) := by
    intro x
    rw [C.val_term, s5c_patZ_A _ hi, s5c_patZ_D _ hk, hc x j0]
    split_ifs <;> push_cast <;> ring
  have hmax : vmax (C.term (C.P1.σ.symm 3) (C.P2.σ.symm 5)) = C.β j0 + C.P1.par := by
    refine s5c_vmax_eq (fun x => ?_) ⟨a', ?_⟩
    · rw [hv]; split_ifs <;> linarith
    · rw [hv, if_pos (s5c_mem_cols.1 ha'A), if_neg ha'D]; ring
  have hmin : vmin (C.term (C.P1.σ.symm 3) (C.P2.σ.symm 5)) = C.β j0 - C.P2.par := by
    refine s5c_vmin_eq (fun x => ?_) ⟨d', ?_⟩
    · rw [hv]; split_ifs <;> linarith
    · rw [hv, if_neg hd'A, if_pos (s5c_mem_cols.1 hd'D)]; ring
  have hH : highSet (C.term (C.P1.σ.symm 3) (C.P2.σ.symm 5)) = {a'} := by
    ext x
    simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hv, hmax]
    constructor
    · intro hx
      by_cases hA : C.P1.τ x ∈ petA
      · by_cases hD : C.P2.τ x ∈ petD
        · rw [if_pos hA, if_pos hD] at hx; linarith
        · rcases hA1 x hA with rfl | rfl
          · exact absurd (s5c_mem_cols.1 hj0D) hD
          · rfl
      · rw [if_neg hA] at hx
        split_ifs at hx <;> linarith
    · rintro rfl
      rw [if_pos (s5c_mem_cols.1 ha'A), if_neg ha'D]; ring
  have hL : lowSet (C.term (C.P1.σ.symm 3) (C.P2.σ.symm 5)) = {d'} := by
    ext x
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hv, hmin]
    constructor
    · intro hx
      by_cases hD : C.P2.τ x ∈ petD
      · by_cases hA : C.P1.τ x ∈ petA
        · rw [if_pos hA, if_pos hD] at hx; linarith
        · rcases hD2 x hD with rfl | rfl
          · exact absurd (s5c_mem_cols.1 hj0A) hA
          · rfl
      · rw [if_neg hD] at hx
        split_ifs at hx <;> linarith
    · rintro rfl
      rw [if_neg hd'A, if_pos (s5c_mem_cols.1 hd'D)]; ring
  have hl := s5c_lowF_single C hL rfl
  have hh := s5c_highF_single C hH rfl
  have hl0 : C.lowF (C.P1.σ.symm 3) (C.P2.σ.symm 5) ≠ 0 := by
    rw [hl]
    exact mul_ne_zero (mul_ne_zero (s5c_lowVec_single_ne C hL) (s5c_coef1_ne C _ _))
      (s5c_coef2_ne C _ _)
  have hh0 : C.highF (C.P1.σ.symm 3) (C.P2.σ.symm 5) ≠ 0 := by
    rw [hh]
    exact mul_ne_zero (mul_ne_zero (s5c_highVec_single_ne C hH) (inv_ne_zero (s5c_coef1_ne C _ _)))
      (inv_ne_zero (s5c_coef2_ne C _ _))
  exact hh0 (C.lowF_highF hl0)

/-- §2 of part six: if the two are disjoint, the highest support is `A₁` and the lowest support is
`D₂`, so one of the matrices vanishes identically. If the highest direction vanishes identically,
the cell `(A, G)` is nowhere zero of rank one; if the lowest direction vanishes identically, the
cell `(G, D)` leads to the same contradiction. (The distinctness of the `M_{ij}/h_j` holds for both
orientations.) -/
theorem six_const_disj (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) (hc : ∀ j j', C.β j = C.β j')
    (h : Disjoint (C.P1.cols petA) (C.P2.cols petD)) : False := by
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  obtain ⟨a1, ha1⟩ : ∃ a, C.P1.τ a = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨a2, ha2⟩ : ∃ a, C.P1.τ a = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨e1, he1⟩ : ∃ a, C.P2.τ a = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨e2, he2⟩ : ∃ a, C.P2.τ a = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have a1A : C.P1.τ a1 ∈ petA := by rw [ha1]; decide
  have a2A : C.P1.τ a2 ∈ petA := by rw [ha2]; decide
  have e1D : C.P2.τ e1 ∈ petD := by rw [he1]; decide
  have e2D : C.P2.τ e2 ∈ petD := by rw [he2]; decide
  have a12 : a1 ≠ a2 := fun e => by rw [e, ha2] at ha1; exact absurd ha1 (by decide)
  have e12 : e1 ≠ e2 := fun e => by rw [e, he2] at he1; exact absurd he1 (by decide)
  have dj : ∀ j, C.P1.τ j ∈ petA → C.P2.τ j ∉ petD := fun j h1 h2 =>
    Finset.disjoint_left.1 h (s5c_mem_cols.2 h1) (s5c_mem_cols.2 h2)
  have a1D := dj a1 a1A
  have a2D := dj a2 a2A
  have e1A : C.P1.τ e1 ∉ petA := fun h' => dj e1 h' e1D
  have e2A : C.P1.τ e2 ∉ petA := fun h' => dj e2 h' e2D
  have hA1 : ∀ j, C.P1.τ j ∈ petA → j = a1 ∨ j = a2 := fun j hj => by
    rcases s5c2_A_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans ha1.symm)
    · right; exact C.P1.τ.injective (e.trans ha2.symm)
  have hD2 : ∀ j, C.P2.τ j ∈ petD → j = e1 ∨ j = e2 := fun j hj => by
    rcases s5c2_D_cases _ hj with e | e
    · left; exact C.P2.τ.injective (e.trans he1.symm)
    · right; exact C.P2.τ.injective (e.trans he2.symm)
  obtain ⟨i3, hi3⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i4, hi4⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have i3A : C.P1.σ i3 ∈ petA := by rw [hi3]; decide
  have i4A : C.P1.σ i4 ∈ petA := by rw [hi4]; decide
  have k5D : C.P2.σ k5 ∈ petD := by rw [hk5]; decide
  have k6D : C.P2.σ k6 ∈ petD := by rw [hk6]; decide
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have pa1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ a1) = patZ (C.P1.σ x) (C.P1.τ a2) := fun x =>
    s5c2_patZ_col (Or.inl ⟨a1A, a2A⟩)
  have q33 : C.P1.coef i3 a1 = 1 := by unfold PetPar.coef; rw [hi3, ha1]; rfl
  have q34 : C.P1.coef i3 a2 = -1 := by unfold PetPar.coef; rw [hi3, ha2]; rfl
  have q43 : C.P1.coef i4 a1 = -1 := by unfold PetPar.coef; rw [hi4, ha1]; rfl
  have q44 : C.P1.coef i4 a2 = 1 := by unfold PetPar.coef; rw [hi4, ha2]; rfl
  have r55 : C.P2.coef k5 e1 = 1 := by unfold PetPar.coef; rw [hk5, he1]; rfl
  have r56 : C.P2.coef k5 e2 = -1 := by unfold PetPar.coef; rw [hk5, he2]; rfl
  have r65 : C.P2.coef k6 e1 = -1 := by unfold PetPar.coef; rw [hk6, he1]; rfl
  have r66 : C.P2.coef k6 e2 = 1 := by unfold PetPar.coef; rw [hk6, he2]; rfl
  -- the leading terms of both directions on the cell `(A, D)`
  have hAD : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD →
      (highSet (C.term i k) ⊆ {a1, a2} ∧ a1 ∈ highSet (C.term i k) ∧ a2 ∈ highSet (C.term i k)) ∧
      (lowSet (C.term i k) ⊆ {e1, e2} ∧ e1 ∈ lowSet (C.term i k) ∧ e2 ∈ lowSet (C.term i k)) := by
    intro i k hi hk
    have vA : ∀ j, C.P1.τ j ∈ petA → val (C.term i k j) = C.β a1 + C.P1.par := fun j hj => by
      rw [s5c2_vt' C (s5c2_pAA hi hj) (s5c2_pD0 hk (dj j hj)), hc j a1]; ring
    have vD : ∀ j, C.P2.τ j ∈ petD → val (C.term i k j) = C.β a1 - C.P2.par := fun j hj => by
      rw [s5c2_vt' C (s5c2_pA0 hi (fun h' => dj j h' hj)) (s5c2_pDD hk hj), hc j a1]; ring
    have v0 : ∀ j, C.P1.τ j ∉ petA → C.P2.τ j ∉ petD → val (C.term i k j) = C.β a1 :=
      fun j h1 h2 => by rw [s5c2_vt' C (s5c2_pA0 hi h1) (s5c2_pD0 hk h2), hc j a1]; ring
    obtain ⟨hH, m1⟩ := s5c2_top (x := C.term i k) (S := {a1, a2}) (a := a1)
      (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with e | e
        · rw [e]
        · rw [e, vA a2 a2A, vA a1 a1A])
      (fun j hj => by
        have h1 : C.P1.τ j ∉ petA := fun h' => by rcases hA1 j h' with e | e <;> simp [e] at hj
        rw [vA a1 a1A]
        by_cases h2 : C.P2.τ j ∈ petD
        · rw [vD j h2]; linarith
        · rw [v0 j h1 h2]; linarith)
    obtain ⟨hL, n1⟩ := s5c2_bot (x := C.term i k) (S := {e1, e2}) (a := e1)
      (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with e | e
        · rw [e]
        · rw [e, vD e2 e2D, vD e1 e1D])
      (fun j hj => by
        have h2 : C.P2.τ j ∉ petD := fun h' => by rcases hD2 j h' with e | e <;> simp [e] at hj
        rw [vD e1 e1D]
        by_cases h1 : C.P1.τ j ∈ petA
        · rw [vA j h1]; linarith
        · rw [v0 j h1 h2]; linarith)
    exact ⟨⟨hH, m1, s5c2_mem_highSet.2 ((vA a2 a2A).trans ((vA a1 a1A).symm.trans
      (s5c2_mem_highSet.1 m1)))⟩, ⟨hL, n1, s5c2_mem_lowSet.2 ((vD e2 e2D).trans
      ((vD e1 e1D).symm.trans (s5c2_mem_lowSet.1 n1)))⟩⟩
  -- within a block the term vectors coincide
  have tAD : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.term i k = C.term i3 k5 :=
    fun i k hi hk => C.term_congr (Or.inr (Or.inl ⟨hi, i3A⟩)) (Or.inr (Or.inr ⟨hk, k5D⟩))
  set X := C.term i3 k5 with hX
  have hHigh : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.highF i k =
      highVec X a1 * (C.P1.coef i a1)⁻¹ * (C.P2.coef k a1)⁻¹ +
        highVec X a2 * (C.P1.coef i a2)⁻¹ * (C.P2.coef k a2)⁻¹ := fun i k hi hk => by
    rw [s5c2_highF_sub C (hAD i k hi hk).1.1, tAD i k hi hk, Finset.sum_pair a12]
  have hLow : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petD → C.lowF i k =
      lowVec X e1 * C.P1.coef i e1 * C.P2.coef k e1 +
        lowVec X e2 * C.P1.coef i e2 * C.P2.coef k e2 := fun i k hi hk => by
    rw [s5c2_lowF_sub C (hAD i k hi hk).2.1, tAD i k hi hk, Finset.sum_pair e12]
  set Φ : ZMod 7 → k7 := fun k => highVec X a1 * (C.P2.coef k a1)⁻¹ -
    highVec X a2 * (C.P2.coef k a2)⁻¹ with hΦ
  set Ψ : ZMod 7 → k7 := fun i => lowVec X e1 * C.P1.coef i e1 - lowVec X e2 * C.P1.coef i e2
    with hΨ
  have H3 : ∀ k, C.P2.σ k ∈ petD → C.highF i3 k = Φ k := fun k hk => by
    rw [hHigh i3 k i3A hk, q33, q34, hΦ]; simp only [inv_one, inv_neg]; ring
  have H4 : ∀ k, C.P2.σ k ∈ petD → C.highF i4 k = -Φ k := fun k hk => by
    rw [hHigh i4 k i4A hk, q43, q44, hΦ]; simp only [inv_one, inv_neg]; ring
  have L5 : ∀ i, C.P1.σ i ∈ petA → C.lowF i k5 = Ψ i := fun i hi => by
    rw [hLow i k5 hi k5D, r55, r56, hΨ]; ring
  have L6 : ∀ i, C.P1.σ i ∈ petA → C.lowF i k6 = -Ψ i := fun i hi => by
    rw [hLow i k6 hi k6D, r65, r66, hΨ]; ring
  have hX1 : highVec X a1 ≠ 0 := s5c2_highVec_ne (C.term_ne i3 k5) (hAD i3 k5 i3A k5D).1.2.1
  have hX2 : highVec X a2 ≠ 0 := s5c2_highVec_ne (C.term_ne i3 k5) (hAD i3 k5 i3A k5D).1.2.2
  have hY1 : lowVec X e1 ≠ 0 := s5c2_lowVec_ne (C.term_ne i3 k5) (hAD i3 k5 i3A k5D).2.2.1
  have hY2 : lowVec X e2 ≠ 0 := s5c2_lowVec_ne (C.term_ne i3 k5) (hAD i3 k5 i3A k5D).2.2.2
  -- the two supports cannot both be nonempty
  have hcase : (Φ k5 = 0 ∧ Φ k6 = 0) ∨ (Ψ i3 = 0 ∧ Ψ i4 = 0) := by
    by_contra hno
    rw [not_or, not_and_or, not_and_or] at hno
    obtain ⟨hp, hq⟩ := hno
    have hk : ∃ k, C.P2.σ k ∈ petD ∧ Φ k ≠ 0 := by
      rcases hp with hp | hp
      · exact ⟨k5, k5D, hp⟩
      · exact ⟨k6, k6D, hp⟩
    have hi : ∃ i, C.P1.σ i ∈ petA ∧ Ψ i ≠ 0 := by
      rcases hq with hq | hq
      · exact ⟨i3, i3A, hq⟩
      · exact ⟨i4, i4A, hq⟩
    obtain ⟨k, hkD, hΦk⟩ := hk
    obtain ⟨i, hiA, hΨi⟩ := hi
    have hlow : C.lowF i k ≠ 0 := by
      rcases s5c2_D_cases _ hkD with e | e
      · rw [C.P2.σ.injective (e.trans hk5.symm), L5 i hiA]; exact hΨi
      · rw [C.P2.σ.injective (e.trans hk6.symm), L6 i hiA]; exact neg_ne_zero.2 hΨi
    have hhigh : C.highF i k ≠ 0 := by
      rcases s5c2_A_cases _ hiA with e | e
      · rw [C.P1.σ.injective (e.trans hi3.symm), H3 k hkD]; exact hΦk
      · rw [C.P1.σ.injective (e.trans hi4.symm), H4 k hkD]; exact neg_ne_zero.2 hΦk
    exact hhigh (C.lowF_highF hlow)
  rcases hcase with ⟨z5, z6⟩ | ⟨z3, z4⟩
  · -- the highest direction vanishes identically: `A₁ ⊂ G₂` with equal leading coefficients, and
    -- the cell `(A, G)` yields the triple of the outer column basis
    have hcross : C.P2.coef k5 a1 * C.P2.coef k6 a2 = C.P2.coef k5 a2 * C.P2.coef k6 a1 := by
      simp only [hΦ] at z5 z6
      have n51 := s5c_coef2_ne C k5 a1
      have n52 := s5c_coef2_ne C k5 a2
      have n61 := s5c_coef2_ne C k6 a1
      have n62 := s5c_coef2_ne C k6 a2
      have : highVec X a1 * ((C.P2.coef k5 a1)⁻¹ * (C.P2.coef k6 a2)⁻¹ -
          (C.P2.coef k5 a2)⁻¹ * (C.P2.coef k6 a1)⁻¹) = 0 := by
        linear_combination (C.P2.coef k6 a2)⁻¹ * z5 - (C.P2.coef k5 a2)⁻¹ * z6
      have e := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hX1)
      rw [← mul_inv, ← mul_inv] at e
      exact inv_inj.1 e
    have hG2 : C.P2.τ a1 ∈ petG ∧ C.P2.τ a2 ∈ petG := by
      unfold PetPar.coef at hcross
      rw [hk5, hk6] at hcross
      exact s5c2_F5a C.P2.ρ_cube a1D a2D (C.P2.τ.injective.ne a12) hcross
    have c51 : C.P2.coef k5 a1 = 1 := by
      unfold PetPar.coef; rw [s5c2_coef_symm]; exact s5c_coef_GD _ hG2.1 k5D
    have c52 : C.P2.coef k5 a2 = 1 := by
      unfold PetPar.coef; rw [s5c2_coef_symm]; exact s5c_coef_GD _ hG2.2 k5D
    have heq : highVec X a1 = highVec X a2 := by
      simp only [hΦ, c51, c52, inv_one, mul_one] at z5
      exact sub_eq_zero.1 z5
    have pa2 : patZ (C.P2.σ k5) (C.P2.τ a1) = patZ (C.P2.σ k5) (C.P2.τ a2) :=
      s5c2_patZ_col (Or.inr (Or.inr hG2))
    have hr : red (C.zv a1 / C.zv a2) = 1 := by
      have e := s5c2_highVec_ratio (C.term_ne i3 k5) (hAD i3 k5 i3A k5D).1.2.1
        (hAD i3 k5 i3A k5D).1.2.2
      rw [s5c2_term_div C (pa1 i3) pa2, ← heq] at e
      have : highVec X a1 * (red (C.zv a1 / C.zv a2) - 1) = 0 := by linear_combination -e
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hX1)
    -- the cell `(A, G)`
    have hAG : ∀ k, C.P2.σ k ∈ petG → C.RowEq i3 i4 k (-1) := by
      intro k hk
      have vA : ∀ j, C.P1.τ j ∈ petA → val (C.term i3 k j) = C.β a1 + C.P1.par := fun j hj => by
        rw [s5c2_vt' C (s5c2_pAA i3A hj) (s5c2_pG0 hk), hc j a1]; ring
      obtain ⟨hH, m1⟩ := s5c2_top (x := C.term i3 k) (S := {a1, a2}) (a := a1)
        (fun j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with e | e
          · rw [e]
          · rw [e, vA a2 a2A, vA a1 a1A])
        (fun j hj => by
          have h1 : C.P1.τ j ∉ petA := fun h' => by rcases hA1 j h' with e | e <;> simp [e] at hj
          rw [vA a1 a1A, s5c2_vt' C (s5c2_pA0 i3A h1) (s5c2_pG0 hk), hc j a1]
          linarith)
      have m2 : a2 ∈ highSet (C.term i3 k) := s5c2_mem_highSet.2 ((vA a2 a2A).trans
        ((vA a1 a1A).symm.trans (s5c2_mem_highSet.1 m1)))
      have pa2' : patZ (C.P2.σ k) (C.P2.τ a1) = patZ (C.P2.σ k) (C.P2.τ a2) :=
        s5c2_patZ_col (Or.inr (Or.inr hG2))
      refine s5c2_row_neg_high C (Or.inl ⟨i3A, i4A⟩) (by rw [hi3, hi4]; decide) (fun j hj => ?_) ?_
      · have := hH hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e <;> rw [e]
        · exact Or.inl ⟨i3A, a1A⟩
        · exact Or.inl ⟨i3A, a2A⟩
      · rw [s5c2_highF_sub C hH, Finset.sum_pair a12, q33, q34,
          s5c2_highVec_ratio (C.term_ne i3 k) m1 m2, s5c2_term_div C (pa1 i3) pa2', hr]
        simp only [inv_one, inv_neg, mul_one]
        intro hz
        have : highVec (C.term i3 k) a1 * ((C.P2.coef k a1)⁻¹ - (C.P2.coef k a2)⁻¹) = 0 := by
          linear_combination hz
        rcases mul_eq_zero.1 this with h' | h'
        · exact s5c2_highVec_ne (C.term_ne i3 k) m1 h'
        · have e := inv_inj.1 (sub_eq_zero.1 h')
          unfold PetPar.coef at e
          rw [s5c2_coef_symm _ (C.P2.σ k), s5c2_coef_symm _ (C.P2.σ k)] at e
          exact s5c2_coef_colG_ne C.P2.ρ_cube hG2.1 hG2.2 (C.P2.τ.injective.ne a12)
            (s5c2_G_notD hk) e
    exact hcol (C.rowEq_card_three (s5c2_ne_of hi3 hi4 (by decide)) hm1
      (fun k hk => hAG k (s5c_mem_rows.1 hk)) (s5c_card_rows_G C.P2)).2
  · -- the lowest direction vanishes identically: `D₂ ⊂ G₁`, and the cell `(G, D)` yields the
    -- triple of the outer row basis
    have hcross : C.P1.coef i3 e1 * C.P1.coef i4 e2 = C.P1.coef i3 e2 * C.P1.coef i4 e1 := by
      simp only [hΨ] at z3 z4
      have : lowVec X e1 * (C.P1.coef i3 e1 * C.P1.coef i4 e2 -
          C.P1.coef i3 e2 * C.P1.coef i4 e1) = 0 := by
        linear_combination C.P1.coef i4 e2 * z3 - C.P1.coef i3 e2 * z4
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hY1)
    have hG1 : C.P1.τ e1 ∈ petG ∧ C.P1.τ e2 ∈ petG := by
      unfold PetPar.coef at hcross
      rw [hi3, hi4] at hcross
      exact s5c2_F5b C.P1.ρ_cube e1A e2A (C.P1.τ.injective.ne e12) hcross
    have pe1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ e2) = patZ (C.P1.σ x) (C.P1.τ e1) := fun x =>
      s5c2_patZ_col (Or.inr (Or.inr ⟨hG1.2, hG1.1⟩))
    have pe2 : ∀ k, patZ (C.P2.σ k) (C.P2.τ e2) = patZ (C.P2.σ k) (C.P2.τ e1) := fun k =>
      s5c2_patZ_col (Or.inr (Or.inl ⟨e2D, e1D⟩))
    have hr : red (C.zv e2 / C.zv e1) * C.P1.coef i3 e2 = C.P1.coef i3 e1 := by
      have e := s5c2_lowVec_ratio (C.term_ne i3 k5) (hAD i3 k5 i3A k5D).2.2.1
        (hAD i3 k5 i3A k5D).2.2.2
      rw [s5c2_term_div C (pe1 i3) (pe2 k5)] at e
      simp only [hΨ] at z3
      rw [← hX] at e
      rw [e] at z3
      have : lowVec X e1 * (C.P1.coef i3 e1 - red (C.zv e2 / C.zv e1) * C.P1.coef i3 e2) = 0 := by
        linear_combination z3
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hY1)).symm
    have hGD : ∀ x, C.P1.σ x ∈ petG → C.ColEq x k5 k6 (-1) := by
      intro x hx
      have vD : ∀ j, C.P2.τ j ∈ petD → val (C.term x k5 j) = C.β e1 - C.P2.par := fun j hj => by
        rw [s5c2_vt' C (s5c2_pG0 hx) (s5c2_pDD k5D hj), hc j e1]; ring
      obtain ⟨hL, n1⟩ := s5c2_bot (x := C.term x k5) (S := {e1, e2}) (a := e1)
        (fun j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with e | e
          · rw [e]
          · rw [e, vD e2 e2D, vD e1 e1D])
        (fun j hj => by
          have h2 : C.P2.τ j ∉ petD := fun h' => by rcases hD2 j h' with e | e <;> simp [e] at hj
          rw [vD e1 e1D, s5c2_vt' C (s5c2_pG0 hx) (s5c2_pD0 k5D h2), hc j e1]
          linarith)
      have n2 : e2 ∈ lowSet (C.term x k5) := s5c2_mem_lowSet.2 ((vD e2 e2D).trans
        ((vD e1 e1D).symm.trans (s5c2_mem_lowSet.1 n1)))
      refine s5c2_col_neg_low C (Or.inr ⟨k5D, k6D⟩) (by rw [hk5, hk6]; decide)
        (fun j hj => ?_) ?_
      · have := hL hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e <;> rw [e]
        · exact Or.inr ⟨k5D, e1D⟩
        · exact Or.inr ⟨k5D, e2D⟩
      · rw [s5c2_lowF_sub C hL, Finset.sum_pair e12, r55, r56,
          s5c2_lowVec_ratio (C.term_ne x k5) n1 n2, s5c2_term_div C (pe1 x) (pe2 k5)]
        intro hz
        have h3e1 : C.P1.coef i3 e1 = petCoef C.P1.ρ 3 (C.P1.τ e1) := by
          unfold PetPar.coef; rw [hi3]
        have h3e2 : C.P1.coef i3 e2 = petCoef C.P1.ρ 3 (C.P1.τ e2) := by
          unfold PetPar.coef; rw [hi3]
        have hF := s5c2_F7 C.P1.ρ_cube hx hG1.1 hG1.2 (C.P1.τ.injective.ne e12)
        apply hF
        have hl0 := s5c2_lowVec_ne (C.term_ne x k5) n1
        have : lowVec (C.term x k5) e1 * (C.P1.coef x e1 * C.P1.coef i3 e2 -
            C.P1.coef x e2 * C.P1.coef i3 e1) = 0 := by
          rw [← hr]
          linear_combination C.P1.coef i3 e2 * hz
        have e := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hl0)
        rw [h3e1, h3e2] at e
        exact e
    exact hrow (C.colEq_card_three (s5c2_ne_of hk5 hk6 (by decide)) hm1
      (fun x hx => hGD x (s5c_mem_rows.1 hx)) (s5c_card_rows_G C.P1)).2

/-- Hence `A₁ = D₂`. -/
theorem six_const_AD (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) (hc : ∀ j j', C.β j = C.β j') :
    C.P1.cols petA = C.P2.cols petD := by
  rcases two_sets_cases (s := C.P1.cols petA) (t := C.P2.cols petD) (by rw [C.P1.card_cols]; rfl)
      (by rw [C.P2.card_cols]; rfl) with h | h | h
  · exact h
  · exact (C.six_const_meet hrow hcol hc h).elim
  · exact (C.six_const_disj hrow hcol hc h).elim

/-- **Exclusion of constant valuation** (§2 of part six): transposition swaps the two tables, so
likewise `A₂ = D₁`, which would give `G₁ = G₂`, a contradiction. -/
theorem six_const_false (hcom : C.P1.cols petG ≠ C.P2.cols petG)
    (hrow : C.P1.rows petG ≠ C.P3.rows petG) (hcol : C.P2.rows petG ≠ C.P3.cols petG)
    (hc : ∀ j j', C.β j = C.β j') : False := by
  have h1 := C.six_const_AD hrow hcol hc
  have h2 : C.P2.cols petA = C.P1.cols petD := C.swap.six_const_AD hcol hrow hc
  apply hcom
  rw [C.P1.cols_G_eq_compl, C.P2.cols_G_eq_compl, h1, ← h2, Finset.union_comm]

/-! ### 8.1 Private auxiliary lemmas: fibre decomposition of `R` by the first label and the rank
argument -/

/-- The low-end coefficients on the fibres of the first label: `R = ∑_a p_a ⊗ Y_a` in the cell
`(G, G)`. -/
private noncomputable def s5c3_Y (C : VConf) (k a : ZMod 7) : k7 :=
  ∑ t ∈ Finset.univ.filter (fun t => canon t = a),
    lowVec C.zv (C.P1.τ.symm t) * C.P2.coef k (C.P1.τ.symm t)

private theorem s5c3_lowF_Y (C : VConf) {i k : ZMod 7} (hi : C.P1.σ i ∈ petG)
    (hk : C.P2.σ k ∈ petG) :
    C.lowF i k = ∑ a ∈ s5c_D5, petCoef C.P1.ρ (C.P1.σ i) a * s5c3_Y C k a := by
  have e : ∀ a ∈ s5c_D5, petCoef C.P1.ρ (C.P1.σ i) a * s5c3_Y C k a =
      ∑ t ∈ Finset.univ.filter (fun t => canon t = a),
        lowVec C.zv (C.P1.τ.symm t) * C.P1.coef i (C.P1.τ.symm t) *
          C.P2.coef k (C.P1.τ.symm t) := by
    intro a _
    unfold s5c3_Y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hta : canon t = a := (Finset.mem_filter.1 ht).2
    have hc : C.P1.coef i (C.P1.τ.symm t) = petCoef C.P1.ρ (C.P1.σ i) a := by
      unfold PetPar.coef
      rw [Equiv.apply_symm_apply, s5c_canon_coef _ hi, hta]
    rw [hc]; ring
  rw [Finset.sum_congr rfl e,
    Finset.sum_fiberwise_of_maps_to (fun t _ => s5c_canon_D5 t (Finset.mem_univ t))]
  unfold lowF
  rw [s5c_term_GG C hi hk]
  exact (Equiv.sum_comp C.P1.τ.symm
    (fun j => lowVec C.zv j * C.P1.coef i j * C.P2.coef k j)).symm

private theorem s5c3_fib_G {a : ZMod 7} (ha : a ∈ petG) :
    Finset.univ.filter (fun t : ZMod 7 => canon t = a) = {a} := by
  rcases s5c_G_cases a ha with rfl | rfl | rfl <;> decide

private theorem s5c3_fib_A : Finset.univ.filter (fun t : ZMod 7 => canon t = 3) = {3, 4} := by
  decide

private theorem s5c3_fib_D : Finset.univ.filter (fun t : ZMod 7 => canon t = 5) = {5, 6} := by
  decide

private theorem s5c3_Y_G (C : VConf) {a : ZMod 7} (ha : a ∈ petG) (k : ZMod 7) :
    s5c3_Y C k a = lowVec C.zv (C.P1.τ.symm a) * C.P2.coef k (C.P1.τ.symm a) := by
  unfold s5c3_Y; rw [s5c3_fib_G ha, Finset.sum_singleton]

private theorem s5c3_Y_A (C : VConf) (k : ZMod 7) :
    s5c3_Y C k 3 = lowVec C.zv (C.P1.τ.symm 3) * C.P2.coef k (C.P1.τ.symm 3) +
      lowVec C.zv (C.P1.τ.symm 4) * C.P2.coef k (C.P1.τ.symm 4) := by
  unfold s5c3_Y; rw [s5c3_fib_A, Finset.sum_pair (by decide)]

private theorem s5c3_Y_D (C : VConf) (k : ZMod 7) :
    s5c3_Y C k 5 = lowVec C.zv (C.P1.τ.symm 5) * C.P2.coef k (C.P1.τ.symm 5) +
      lowVec C.zv (C.P1.τ.symm 6) * C.P2.coef k (C.P1.τ.symm 6) := by
  unfold s5c3_Y; rw [s5c3_fib_D, Finset.sum_pair (by decide)]

/-- Any three of the five directions of type `p` (`ρ = 4`) are independent: a relation vanishing
on two labels vanishes identically. -/
private theorem s5c3_kern3 {ρ : k7} (hρ : ρ = 4) {y : ZMod 7 → k7}
    (h : ∀ g ∈ petG, ∑ a ∈ s5c_D5, petCoef ρ g a * y a = 0)
    {a1 a2 : ZMod 7} (h1 : a1 ∈ s5c_D5) (h2 : a2 ∈ s5c_D5) (h12 : a1 ≠ a2)
    (hy1 : y a1 = 0) (hy2 : y a2 = 0) : ∀ a ∈ s5c_D5, y a = 0 := by
  have hSc : ((s5c_D5.erase a1).erase a2).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, h2⟩),
      Finset.card_erase_of_mem h1]
    decide
  obtain ⟨b1, b2, b3, hb12, hb13, hb23, hSe⟩ := Finset.card_eq_three.1 hSc
  have hsub : (s5c_D5.erase a1).erase a2 ⊆ s5c_D5 := fun x hx =>
    (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2
  have hb1 : b1 ∈ s5c_D5 := hsub (by rw [hSe]; simp)
  have hb2 : b2 ∈ s5c_D5 := hsub (by rw [hSe]; simp)
  have hb3 : b3 ∈ s5c_D5 := hsub (by rw [hSe]; simp)
  have hsum : ∀ g ∈ petG,
      petCoef ρ g b1 * y b1 + petCoef ρ g b2 * y b2 + petCoef ρ g b3 * y b3 = 0 := by
    intro g hg
    have e := h g hg
    have hz : ∀ x ∈ s5c_D5, x ∉ (s5c_D5.erase a1).erase a2 → petCoef ρ g x * y x = 0 := by
      intro x hx hxS
      have : x = a1 ∨ x = a2 := by
        by_contra hne
        push Not at hne
        exact hxS (Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2 ⟨hne.1, hx⟩⟩)
      rcases this with rfl | rfl
      · rw [hy1, mul_zero]
      · rw [hy2, mul_zero]
    rw [← Finset.sum_subset hsub hz, hSe, Finset.sum_insert (by simp [hb12, hb13]),
      Finset.sum_pair hb23] at e
    linear_combination e
  have g0 : (0 : ZMod 7) ∈ petG := by decide
  have g1 : (1 : ZMod 7) ∈ petG := by decide
  have g2 : (2 : ZMod 7) ∈ petG := by decide
  have key : ∀ x1 x2 x3 : ZMod 7, x1 ∈ s5c_D5 → x2 ∈ s5c_D5 → x3 ∈ s5c_D5 → x1 ≠ x2 →
      x1 ≠ x3 → x2 ≠ x3 → (∀ g ∈ petG, petCoef ρ g x1 * y x1 + petCoef ρ g x2 * y x2 +
        petCoef ρ g x3 * y x3 = 0) → y x1 = 0 := by
    intro x1 x2 x3 m1 m2 m3 n12 n13 n23 hs
    exact s5c_cramer (cy := y x2) (cz := y x3) (s5c_det4 hρ m1 m2 m3 n12 n13 n23)
      (by linear_combination hs 0 g0)
      (by linear_combination hs 1 g1) (by linear_combination hs 2 g2)
  have z1 := key b1 b2 b3 hb1 hb2 hb3 hb12 hb13 hb23 hsum
  have z2 := key b2 b3 b1 hb2 hb3 hb1 hb23 hb12.symm hb13.symm
    (fun g hg => by linear_combination hsum g hg)
  have z3 := key b3 b1 b2 hb3 hb1 hb2 hb13.symm hb23.symm hb12
    (fun g hg => by linear_combination hsum g hg)
  intro a ha
  by_cases e1 : a = a1
  · rw [e1]; exact hy1
  by_cases e2 : a = a2
  · rw [e2]; exact hy2
  have : a ∈ (s5c_D5.erase a1).erase a2 :=
    Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, ha⟩⟩
  rw [hSe] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl
  · exact z1
  · exact z2
  · exact z3

/-- The coefficients on the `G` rows of the second table, after `canon`. -/
private theorem s5c3_c2 (C : VConf) {k : ZMod 7} {g : ZMod 7} (hk : C.P2.σ k = g) (hg : g ∈ petG)
    (z : ZMod 7) : C.P2.coef k z = petCoef C.P2.ρ g (canon (C.P2.τ z)) := by
  unfold PetPar.coef; rw [hk, s5c_canon_coef _ hg]

/-- If `R = 0` and `Y` vanishes identically for some label, the second directions of the other two
single-point labels coincide (take a linear function on the second axis vanishing on one
direction). -/
private theorem s5c3_par (C : VConf) (h1 : C.P1.ρ = 4)
    (hR : ∀ g ∈ petG, ∀ k, C.P2.σ k ∈ petG →
      ∑ a ∈ s5c_D5, petCoef C.P1.ρ g a * s5c3_Y C k a = 0)
    {a0 a a' : ZMod 7} (h0 : a0 ∈ s5c_D5) (ha : a ∈ s5c_D5) (ha' : a' ∈ s5c_D5)
    (h0a : a0 ≠ a) (hY0 : ∀ k, C.P2.σ k ∈ petG → s5c3_Y C k a0 = 0)
    {x x' : ZMod 7} (hYa : ∀ k, s5c3_Y C k a = lowVec C.zv x * C.P2.coef k x)
    (hYa' : ∀ k, s5c3_Y C k a' = lowVec C.zv x' * C.P2.coef k x')
    (hx' : lowVec C.zv x' ≠ 0) :
    canon (C.P2.τ x) = canon (C.P2.τ x') := by
  have e1 : C.P2.σ (C.P2.σ.symm 0) = 0 := Equiv.apply_symm_apply _ _
  have e2 : C.P2.σ (C.P2.σ.symm 1) = 1 := Equiv.apply_symm_apply _ _
  have hk1 : C.P2.σ (C.P2.σ.symm 0) ∈ petG := by rw [e1]; decide
  have hk2 : C.P2.σ (C.P2.σ.symm 1) ∈ petG := by rw [e2]; decide
  have hrel : ∀ g ∈ petG, ∑ b ∈ s5c_D5, petCoef C.P1.ρ g b *
      (C.P2.coef (C.P2.σ.symm 1) x * s5c3_Y C (C.P2.σ.symm 0) b -
        C.P2.coef (C.P2.σ.symm 0) x * s5c3_Y C (C.P2.σ.symm 1) b) = 0 := by
    intro g hg
    have q1 := hR g hg _ hk1
    have q2 := hR g hg _ hk2
    have : ∑ b ∈ s5c_D5, petCoef C.P1.ρ g b *
        (C.P2.coef (C.P2.σ.symm 1) x * s5c3_Y C (C.P2.σ.symm 0) b -
          C.P2.coef (C.P2.σ.symm 0) x * s5c3_Y C (C.P2.σ.symm 1) b) =
        C.P2.coef (C.P2.σ.symm 1) x *
          ∑ b ∈ s5c_D5, petCoef C.P1.ρ g b * s5c3_Y C (C.P2.σ.symm 0) b -
        C.P2.coef (C.P2.σ.symm 0) x *
          ∑ b ∈ s5c_D5, petCoef C.P1.ρ g b * s5c3_Y C (C.P2.σ.symm 1) b := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [this, q1, q2]; ring
  have hya' := s5c3_kern3 h1 hrel h0 ha h0a
    (by simp only [hY0 _ hk1, hY0 _ hk2]; ring) (by simp only [hYa]; ring) a' ha'
  simp only [hYa'] at hya'
  rw [s5c3_c2 C e1 (by decide), s5c3_c2 C e1 (by decide), s5c3_c2 C e2 (by decide),
    s5c3_c2 C e2 (by decide)] at hya'
  by_contra hne
  have hm := s5c_minor C.P2.ρ_cube (s5c_canon_D5 _ (Finset.mem_univ (C.P2.τ x)))
    (s5c_canon_D5 _ (Finset.mem_univ (C.P2.τ x'))) hne (g := 0) (g' := 1) (by decide)
    (by decide) (by decide)
  apply hm
  have : lowVec C.zv x' * (petCoef C.P2.ρ 0 (canon (C.P2.τ x)) *
      petCoef C.P2.ρ 1 (canon (C.P2.τ x')) - petCoef C.P2.ρ 0 (canon (C.P2.τ x')) *
      petCoef C.P2.ρ 1 (canon (C.P2.τ x))) = 0 := by linear_combination -hya'
  exact (mul_eq_zero.1 this).resolve_left hx'

/-- If the `q`-side component of a sum of two points vanishes, the two have opposite leading
coefficients, and, if nonzero, the same second direction. -/
private theorem s5c3_pair_zero (C : VConf) {x x' : ZMod 7}
    (h : ∀ k, C.P2.σ k ∈ petG →
      lowVec C.zv x * C.P2.coef k x + lowVec C.zv x' * C.P2.coef k x' = 0) :
    lowVec C.zv x + lowVec C.zv x' = 0 ∧
      (lowVec C.zv x ≠ 0 → canon (C.P2.τ x) = canon (C.P2.τ x')) := by
  have e1 : C.P2.σ (C.P2.σ.symm 0) = 0 := Equiv.apply_symm_apply _ _
  have e2 : C.P2.σ (C.P2.σ.symm 1) = 1 := Equiv.apply_symm_apply _ _
  have q1 := h _ (by rw [e1]; decide)
  have q2 := h _ (by rw [e2]; decide)
  rw [s5c3_c2 C e1 (by decide), s5c3_c2 C e1 (by decide)] at q1
  rw [s5c3_c2 C e2 (by decide), s5c3_c2 C e2 (by decide)] at q2
  by_cases hb : canon (C.P2.τ x) = canon (C.P2.τ x')
  · refine ⟨?_, fun _ => hb⟩
    rw [hb] at q1
    have : (lowVec C.zv x + lowVec C.zv x') * petCoef C.P2.ρ 0 (canon (C.P2.τ x')) = 0 := by
      linear_combination q1
    exact (mul_eq_zero.1 this).resolve_right (s5c_petCoef_ne C.P2.ρ_cube _ _)
  · have hm := s5c_minor C.P2.ρ_cube (s5c_canon_D5 _ (Finset.mem_univ (C.P2.τ x)))
      (s5c_canon_D5 _ (Finset.mem_univ (C.P2.τ x'))) hb (g := 0) (g' := 1) (by decide)
      (by decide) (by decide)
    have z1 : lowVec C.zv x = 0 := by
      have : lowVec C.zv x * (petCoef C.P2.ρ 0 (canon (C.P2.τ x)) *
          petCoef C.P2.ρ 1 (canon (C.P2.τ x')) - petCoef C.P2.ρ 0 (canon (C.P2.τ x')) *
          petCoef C.P2.ρ 1 (canon (C.P2.τ x))) = 0 := by
        linear_combination petCoef C.P2.ρ 1 (canon (C.P2.τ x')) * q1 -
          petCoef C.P2.ρ 0 (canon (C.P2.τ x')) * q2
      exact (mul_eq_zero.1 this).resolve_right hm
    have z2 : lowVec C.zv x' = 0 := by
      have : lowVec C.zv x' * (petCoef C.P2.ρ 0 (canon (C.P2.τ x)) *
          petCoef C.P2.ρ 1 (canon (C.P2.τ x')) - petCoef C.P2.ρ 0 (canon (C.P2.τ x')) *
          petCoef C.P2.ρ 1 (canon (C.P2.τ x))) = 0 := by
        linear_combination petCoef C.P2.ρ 0 (canon (C.P2.τ x)) * q2 -
          petCoef C.P2.ρ 1 (canon (C.P2.τ x)) * q1
      exact (mul_eq_zero.1 this).resolve_right hm
    exact ⟨by rw [z1, z2, add_zero], fun h' => absurd z1 h'⟩

private theorem s5c3_canon3 : ∀ t t' t'' : ZMod 7, canon t = canon t' → canon t = canon t'' →
    t ≠ t' → t ≠ t'' → t' ≠ t'' → False := by decide

private theorem s5c3_canon2 : ∀ t t' : ZMod 7, canon t = canon t' → t ≠ t' →
    (t ∈ petA ∧ t' ∈ petA) ∨ (t ∈ petD ∧ t' ∈ petD) := by decide

private theorem s5c3_G_other : ∀ g0 ∈ petG, ∃ g1 ∈ petG, ∃ g2 ∈ petG,
    g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2 := by decide

private theorem s5c3_G_three : ∀ g0 ∈ petG, ∀ g1 ∈ petG, ∀ g2 ∈ petG, ∀ g ∈ petG,
    g0 ≠ g1 → g0 ≠ g2 → g1 ≠ g2 → g = g0 ∨ g = g1 ∨ g = g2 := by decide

/-- §3 of part six: this pair cannot be the `D` of either side; otherwise, lowering that `D` alone
leaves the lowest support unchanged, the block `E` turns opposite signs into equal signs, and the
leading terms of the corresponding `2 × 3` cell are nowhere zero of rank one. (The case `D₁`, using
the cell `(D, G)`.) -/
private theorem s5c3_D1_pair (C : VConf) (hcol : C.P2.rows petG ≠ C.P3.cols petG)
    {j1 j2 : ZMod 7} (hj : j1 ≠ j2) (h1 : C.P1.τ j1 ∈ petD) (h2 : C.P1.τ j2 ∈ petD)
    (hL1 : j1 ∈ lowSet C.zv) (hL2 : j2 ∈ lowSet C.zv)
    (hb : canon (C.P2.τ j1) = canon (C.P2.τ j2))
    (hu : lowVec C.zv j1 + lowVec C.zv j2 = 0) : False := by
  have hpar : 0 < C.P1.par := C.P1.hval
  have hD : ∀ j, C.P1.τ j ∈ petD → j = j1 ∨ j = j2 := by
    intro j hj'
    by_contra hne
    push Not at hne
    exact three_in_two_false (s := petD) (by decide) hj' h1 h2
      (fun e => hne.1 (C.P1.τ.injective e)) (fun e => hne.2 (C.P1.τ.injective e))
      (C.P1.τ.injective.ne hj)
  have hv1 : C.β j1 = vmin C.zv := s5c2_mem_lowSet.1 hL1
  have hv2 : C.β j2 = vmin C.zv := s5c2_mem_lowSet.1 hL2
  have hred : red (C.zv j2 / C.zv j1) = -1 := by
    have e := s5c2_lowVec_ratio C.zv_ne hL1 hL2
    have h0 := s5c2_lowVec_ne C.zv_ne hL1
    rw [e] at hu
    have : lowVec C.zv j1 * (red (C.zv j2 / C.zv j1) + 1) = 0 := by linear_combination hu
    linear_combination (mul_eq_zero.1 this).resolve_left h0
  obtain ⟨i, hi⟩ : ∃ i, C.P1.σ i = 5 := ⟨C.P1.σ.symm 5, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i', hi'⟩ : ∃ i', C.P1.σ i' = 6 := ⟨C.P1.σ.symm 6, Equiv.apply_symm_apply _ _⟩
  have hiD : C.P1.σ i ∈ petD := by rw [hi]; decide
  have hi'D : C.P1.σ i' ∈ petD := by rw [hi']; decide
  have key : ∀ k, C.P2.σ k ∈ petG → C.RowEq i i' k (-1) := by
    intro k hk
    have vD : ∀ j, C.P1.τ j ∈ petD → val (C.term i k j) = C.β j - C.P1.par := fun j hj' => by
      rw [s5c2_vt' C (s5c2_pDD hiD hj') (s5c2_pG0 hk)]; ring
    have v0 : ∀ j, C.P1.τ j ∉ petD → val (C.term i k j) = C.β j := fun j hj' => by
      rw [s5c2_vt' C (s5c2_pD0 hiD hj') (s5c2_pG0 hk)]; ring
    obtain ⟨hL, m1⟩ := s5c2_bot (x := C.term i k) (S := {j1, j2}) (a := j1)
      (fun j hj' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
        rcases hj' with e | e
        · rw [e]
        · rw [e, vD j2 h2, vD j1 h1, hv1, hv2])
      (fun j hj' => by
        have hjD : C.P1.τ j ∉ petD := fun h' => by
          rcases hD j h' with e | e <;> simp [e] at hj'
        rw [vD j1 h1, v0 j hjD, hv1]
        linarith [C.vmin_le_β j])
    have m2 : j2 ∈ lowSet (C.term i k) := s5c2_mem_lowSet.2 (by
      rw [vD j2 h2, hv2, ← hv1, ← vD j1 h1]; exact s5c2_mem_lowSet.1 m1)
    have hS : ∀ j ∈ lowSet (C.term i k), C.P1.τ j ∈ petD := fun j hj' => by
      have := hL hj'
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e
      · rw [e]; exact h1
      · rw [e]; exact h2
    have c1 : C.P1.coef i j2 = -1 * C.P1.coef i j1 := by
      unfold PetPar.coef; exact s5c2_coef_Ec _ (Or.inr ⟨hiD, h1, h2⟩) (C.P1.τ.injective.ne hj)
    have c2 : C.P2.coef k j2 = C.P2.coef k j1 := by
      unfold PetPar.coef; rw [s5c_canon_coef _ hk, s5c_canon_coef _ hk (C.P2.τ j1), hb]
    have hlow : C.lowF i k = lowVec (C.term i k) j1 * C.P1.coef i j1 * C.P2.coef k j1 * 2 := by
      rw [s5c2_lowF_sub C hL, Finset.sum_pair hj,
        s5c2_lowVec_ratio (C.term_ne i k) m1 m2,
        s5c2_term_div C (s5c2_patZ_col (Or.inr (Or.inl ⟨h2, h1⟩)))
          (by rw [s5c_patZ_G _ hk, s5c_patZ_G _ hk]), hred, c1, c2]
      ring
    have hne : C.lowF i k ≠ 0 := by
      rw [hlow]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (s5c2_lowVec_ne (C.term_ne i k) m1)
        (s5c_coef1_ne C i j1)) (s5c_coef2_ne C k j1)) s5c_k7_two_ne
    exact s5c2_row_neg_low C (Or.inr ⟨hiD, hi'D⟩) (by rw [hi, hi']; decide)
      (fun j hj' => Or.inr ⟨hiD, hS j hj'⟩) hne
  exact hcol (C.rowEq_card_three (s5c2_ne_of hi hi' (by decide)) (neg_ne_zero.2 one_ne_zero)
    (fun k hk => key k (s5c_mem_rows.1 hk)) (s5c_card_rows_G C.P2)).2

/-- §3 of part six: both are nonzero; we first prove `R ≠ 0`. (If `R = 0`, the cases
`|L| = 2, 3, 4, 5` lead respectively to `L = A₁ = A₂`, to `G₁ = G₂`, or to `T` containing only one
point of each of `A₁, D₁`, all of which are already excluded.) -/
theorem six_R_ne (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 2) (hcom : C.P1.cols petG ≠ C.P2.cols petG)
    (hrow : C.P1.rows petG ≠ C.P3.rows petG) (hcol : C.P2.rows petG ≠ C.P3.cols petG)
    (hnc : vmin C.zv < vmax C.zv) (hTA1 : C.TCl (C.P1.cols petA)) (hTA2 : C.TCl (C.P2.cols petA))
    (hLD1 : C.LCl (C.P1.cols petD)) (hLD2 : C.LCl (C.P2.cols petD))
    (hnoL : ¬ (lowSet C.zv = C.P1.cols petA ∧ C.P1.cols petA = C.P2.cols petA)) :
    C.Rrows.Nonempty := by
  by_contra hne
  have h0 : ∀ i ∈ C.P1.rows petG, ∀ k ∈ C.P2.rows petG, C.lowF i k = 0 := by
    intro i hi k hk
    by_contra h
    exact hne ⟨i, Finset.mem_filter.2 ⟨hi, k, hk, h⟩⟩
  have hR : ∀ g ∈ petG, ∀ k, C.P2.σ k ∈ petG →
      ∑ a ∈ s5c_D5, petCoef C.P1.ρ g a * s5c3_Y C k a = 0 := by
    intro g hg k hk
    have hi : C.P1.σ (C.P1.σ.symm g) ∈ petG := by rwa [Equiv.apply_symm_apply]
    have := h0 _ (s5c_mem_rows.2 hi) k (s5c_mem_rows.2 hk)
    rwa [s5c3_lowF_Y C hi hk, Equiv.apply_symm_apply] at this
  have hi0 : C.P1.σ (C.P1.σ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
  have hk0 : C.P2.σ (C.P2.σ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
  have hL2 : 2 ≤ (lowSet C.zv).card := by
    have := C.six_supp_two_low hrow hcol (i := C.P1.σ.symm 0) (k := C.P2.σ.symm 0) (Or.inl hi0)
    rwa [s5c_term_GG C hi0 hk0] at this
  have hT2 : 2 ≤ (highSet C.zv).card := by
    have := C.six_supp_two_high hrow hcol (i := C.P1.σ.symm 0) (k := C.P2.σ.symm 0) (Or.inl hi0)
    rwa [s5c_term_GG C hi0 hk0] at this
  have hdisj := s5c2_disj_LT hnc
  have hu : ∀ j, lowVec C.zv j ≠ 0 ↔ j ∈ lowSet C.zv := fun j =>
    ⟨fun h => by_contra fun h' => h (s5c2_lowVec_zero C.zv_ne h'), s5c2_lowVec_ne C.zv_ne⟩
  have hτ : ∀ t, C.P1.τ (C.P1.τ.symm t) = t := fun t => Equiv.apply_symm_apply _ _
  have hGD5 : ∀ g ∈ petG, g ∈ s5c_D5 := by decide
  have d3 : (3 : ZMod 7) ∈ s5c_D5 := by decide
  have d5 : (5 : ZMod 7) ∈ s5c_D5 := by decide
  have presG : ∀ g ∈ petG, C.P1.τ.symm g ∉ lowSet C.zv →
      ∀ k, C.P2.σ k ∈ petG → s5c3_Y C k g = 0 := fun g hg h k _ => by
    rw [s5c3_Y_G C hg, s5c2_lowVec_zero C.zv_ne h, zero_mul]
  have presA : C.P1.τ.symm 3 ∉ lowSet C.zv → C.P1.τ.symm 4 ∉ lowSet C.zv →
      ∀ k, C.P2.σ k ∈ petG → s5c3_Y C k 3 = 0 := fun h3 h4 k _ => by
    rw [s5c3_Y_A, s5c2_lowVec_zero C.zv_ne h3, s5c2_lowVec_zero C.zv_ne h4]; ring
  have presD : C.P1.τ.symm 5 ∉ lowSet C.zv → C.P1.τ.symm 6 ∉ lowSet C.zv →
      ∀ k, C.P2.σ k ∈ petG → s5c3_Y C k 5 = 0 := fun h5 h6 k _ => by
    rw [s5c3_Y_D, s5c2_lowVec_zero C.zv_ne h5, s5c2_lowVec_zero C.zv_ne h6]; ring
  have hP : ∀ s s' : ZMod 7, s ≠ s' → C.P2.τ (C.P1.τ.symm s) ≠ C.P2.τ (C.P1.τ.symm s') :=
    fun s s' h => C.P2.τ.injective.ne (C.P1.τ.symm.injective.ne h)
  have hmemP : ∀ s, ∀ j, C.P1.τ j = s → j = C.P1.τ.symm s := fun s j e => by
    rw [← e, Equiv.symm_apply_apply]
  by_cases hI : ∃ a1 ∈ s5c_D5, ∃ a2 ∈ s5c_D5, a1 ≠ a2 ∧
      (∀ k, C.P2.σ k ∈ petG → s5c3_Y C k a1 = 0) ∧ (∀ k, C.P2.σ k ∈ petG → s5c3_Y C k a2 = 0)
  · -- case one: all `Y_a` vanish
    obtain ⟨a1, m1, a2, m2, n12, z1, z2⟩ := hI
    have hall : ∀ a ∈ s5c_D5, ∀ k, C.P2.σ k ∈ petG → s5c3_Y C k a = 0 := fun a ha k hk =>
      s5c3_kern3 h1 (fun g hg => hR g hg k hk) m1 m2 n12 (z1 k hk) (z2 k hk) a ha
    have hG : ∀ j, C.P1.τ j ∈ petG → j ∉ lowSet C.zv := by
      intro j hj hjL
      have e := hall (C.P1.τ j) (hGD5 _ hj) _ hk0
      rw [s5c3_Y_G C hj, Equiv.symm_apply_apply] at e
      exact mul_ne_zero ((hu j).2 hjL) (s5c_coef2_ne C _ j) e
    obtain ⟨sA, cA⟩ := s5c3_pair_zero C (fun k hk => by rw [← s5c3_Y_A]; exact hall 3 d3 k hk)
    obtain ⟨sD, cD⟩ := s5c3_pair_zero C (fun k hk => by rw [← s5c3_Y_D]; exact hall 5 d5 k hk)
    have hP56 : C.P1.τ.symm 5 ≠ C.P1.τ.symm 6 := C.P1.τ.symm.injective.ne (by decide)
    have hP34 : C.P1.τ.symm 3 ≠ C.P1.τ.symm 4 := C.P1.τ.symm.injective.ne (by decide)
    by_cases h5 : C.P1.τ.symm 5 ∈ lowSet C.zv
    · have u5 := (hu _).2 h5
      have h6 : C.P1.τ.symm 6 ∈ lowSet C.zv :=
        (hu _).1 (fun h => u5 (by linear_combination sD - h))
      exact s5c3_D1_pair C hcol hP56 (by rw [hτ]; decide) (by rw [hτ]; decide) h5 h6 (cD u5) sD
    have h6 : C.P1.τ.symm 6 ∉ lowSet C.zv := fun h6 =>
      h5 ((hu _).1 (fun h => (hu _).2 h6 (by linear_combination sD - h)))
    have hLA : ∀ j ∈ lowSet C.zv, C.P1.τ j ∈ petA := by
      intro j hj
      rcases pet_groups (C.P1.τ j) with g | a | d
      · exact absurd hj (hG j g)
      · exact a
      · exfalso
        rcases s5c2_D_cases _ d with e | e
        · exact h5 (by rw [← hmemP 5 j e]; exact hj)
        · exact h6 (by rw [← hmemP 6 j e]; exact hj)
    have h3 : C.P1.τ.symm 3 ∈ lowSet C.zv := by
      by_contra h3
      have h4 : C.P1.τ.symm 4 ∉ lowSet C.zv := fun h4 =>
        h3 ((hu _).1 (fun h => (hu _).2 h4 (by linear_combination sA - h)))
      have hsub : lowSet C.zv ⊆ ∅ := by
        intro j hj
        exfalso
        rcases s5c2_A_cases _ (hLA j hj) with e | e
        · exact h3 (by rw [← hmemP 3 j e]; exact hj)
        · exact h4 (by rw [← hmemP 4 j e]; exact hj)
      have := Finset.card_le_card hsub
      rw [Finset.card_empty] at this
      omega
    have h4 : C.P1.τ.symm 4 ∈ lowSet C.zv :=
      (hu _).1 (fun h => (hu _).2 h3 (by linear_combination sA - h))
    rcases s5c3_canon2 _ _ (cA ((hu _).2 h3)) (C.P2.τ.injective.ne hP34) with ⟨a3, a4⟩ | ⟨e3, e4⟩
    · apply hnoL
      have hA1 : C.P1.cols petA = {C.P1.τ.symm 3, C.P1.τ.symm 4} := by
        ext j
        simp only [s5c_mem_cols, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hj
          rcases s5c2_A_cases _ hj with e | e
          · exact Or.inl (hmemP 3 j e)
          · exact Or.inr (hmemP 4 j e)
        · rintro (rfl | rfl) <;> rw [hτ] <;> decide
      have hsub : C.P1.cols petA ⊆ C.P2.cols petA := by
        rw [hA1]
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact s5c_mem_cols.2 a3
        · exact s5c_mem_cols.2 a4
      refine ⟨?_, Finset.eq_of_subset_of_card_le hsub
        (by rw [C.P1.card_cols, C.P2.card_cols])⟩
      apply Finset.Subset.antisymm
      · intro j hj; exact s5c_mem_cols.2 (hLA j hj)
      · rw [hA1]
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact h3
        · exact h4
    · exact s5c3_D1_pair C.swap hrow hP34 e3 e4 h3 h4
        (show canon (C.P1.τ (C.P1.τ.symm 3)) = canon (C.P1.τ (C.P1.τ.symm 4)) by
          rw [hτ, hτ]; decide) sA
  · -- case two: `Y` vanishes for at most one label
    have two : ∀ a1 ∈ s5c_D5, ∀ a2 ∈ s5c_D5, a1 ≠ a2 →
        (∀ k, C.P2.σ k ∈ petG → s5c3_Y C k a1 = 0) →
        (∀ k, C.P2.σ k ∈ petG → s5c3_Y C k a2 = 0) → False :=
      fun a1 m1 a2 m2 n z1 z2 => hI ⟨a1, m1, a2, m2, n, z1, z2⟩
    -- all five labels occur: there is no room for the highest support
    have Targ : (∀ g ∈ petG, C.P1.τ.symm g ∈ lowSet C.zv) →
        (C.P1.τ.symm 3 ∈ lowSet C.zv ∨ C.P1.τ.symm 4 ∈ lowSet C.zv) →
        (C.P1.τ.symm 5 ∈ lowSet C.zv ∨ C.P1.τ.symm 6 ∈ lowSet C.zv) → False := by
      intro hGL hAL hDL
      have hTD : ∀ j ∈ highSet C.zv, C.P1.τ j ∈ petD := by
        intro j hj
        have hjL : j ∉ lowSet C.zv := Finset.disjoint_right.1 hdisj hj
        rcases pet_groups (C.P1.τ j) with g | a | d
        · exfalso
          apply hjL
          rw [hmemP _ j rfl]
          exact hGL _ g
        · exfalso
          have hsub := hTA1 (Finset.not_disjoint_iff.2 ⟨j, hj, s5c_mem_cols.2 a⟩)
          rcases hAL with h | h
          · exact Finset.disjoint_left.1 hdisj h (hsub (s5c_mem_cols.2 (by rw [hτ]; decide)))
          · exact Finset.disjoint_left.1 hdisj h (hsub (s5c_mem_cols.2 (by rw [hτ]; decide)))
        · exact d
      obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.1 (by omega : 1 < (highSet C.zv).card)
      have hmem : ∀ s, s ∈ petD → (C.P1.τ.symm s = t1 ∨ C.P1.τ.symm s = t2) := by
        intro s hsD
        by_contra hno
        push Not at hno
        exact three_in_two_false (s := petD) (by decide) hsD (hTD t1 ht1) (hTD t2 ht2)
          (fun e => hno.1 (by rw [e, Equiv.symm_apply_apply]))
          (fun e => hno.2 (by rw [e, Equiv.symm_apply_apply])) (C.P1.τ.injective.ne ht12)
      have hT : ∀ s, s ∈ petD → C.P1.τ.symm s ∈ highSet C.zv := fun s hs => by
        rcases hmem s hs with e | e
        · rw [e]; exact ht1
        · rw [e]; exact ht2
      rcases hDL with h | h
      · exact Finset.disjoint_left.1 hdisj h (hT 5 (by decide))
      · exact Finset.disjoint_left.1 hdisj h (hT 6 (by decide))
    -- the only missing label is not in the triple: the three single points of the triple have
    -- the same second direction
    have allG : ∀ a0 ∈ s5c_D5, a0 ∉ petG → (∀ k, C.P2.σ k ∈ petG → s5c3_Y C k a0 = 0) →
        (∀ g ∈ petG, C.P1.τ.symm g ∈ lowSet C.zv) → False := by
      intro a0 h0 hnG hab hGL
      have g0 : (0 : ZMod 7) ∈ petG := by decide
      have g1 : (1 : ZMod 7) ∈ petG := by decide
      have g2 : (2 : ZMod 7) ∈ petG := by decide
      have p01 := s5c3_par C h1 hR h0 (hGD5 0 g0) (hGD5 1 g1) (fun e => hnG (e ▸ g0)) hab
        (s5c3_Y_G C g0) (s5c3_Y_G C g1) ((hu _).2 (hGL 1 g1))
      have p02 := s5c3_par C h1 hR h0 (hGD5 0 g0) (hGD5 2 g2) (fun e => hnG (e ▸ g0)) hab
        (s5c3_Y_G C g0) (s5c3_Y_G C g2) ((hu _).2 (hGL 2 g2))
      exact s5c3_canon3 _ _ _ p01 p02 (hP 0 1 (by decide)) (hP 0 2 (by decide))
        (hP 1 2 (by decide))
    by_cases hG3 : ∀ g ∈ petG, C.P1.τ.symm g ∈ lowSet C.zv
    · by_cases hA : C.P1.τ.symm 3 ∈ lowSet C.zv ∨ C.P1.τ.symm 4 ∈ lowSet C.zv
      · by_cases hD : C.P1.τ.symm 5 ∈ lowSet C.zv ∨ C.P1.τ.symm 6 ∈ lowSet C.zv
        · exact Targ hG3 hA hD
        · push Not at hD
          exact allG 5 d5 (by decide) (presD hD.1 hD.2) hG3
      · push Not at hA
        exact allG 3 d3 (by decide) (presA hA.1 hA.2) hG3
    · push Not at hG3
      obtain ⟨g0, hg0, hx0⟩ := hG3
      obtain ⟨g1, hg1, g2, hg2, n01, n02, n12⟩ := s5c3_G_other g0 hg0
      have ab0 := presG g0 hg0 hx0
      have hx1 : C.P1.τ.symm g1 ∈ lowSet C.zv := by
        by_contra h
        exact two g0 (hGD5 _ hg0) g1 (hGD5 _ hg1) n01 ab0 (presG g1 hg1 h)
      have hx2 : C.P1.τ.symm g2 ∈ lowSet C.zv := by
        by_contra h
        exact two g0 (hGD5 _ hg0) g2 (hGD5 _ hg2) n02 ab0 (presG g2 hg2 h)
      have p12 := s5c3_par C h1 hR (hGD5 _ hg0) (hGD5 _ hg1) (hGD5 _ hg2) n01 ab0
        (s5c3_Y_G C hg1) (s5c3_Y_G C hg2) ((hu _).2 hx2)
      have single : ∀ s ∈ s5c_D5, ∀ x, (∀ k, s5c3_Y C k s = lowVec C.zv x * C.P2.coef k x) →
          x ∈ lowSet C.zv → C.P1.τ x ∉ petG → False := by
        intro s hs x hYs hx hxG
        have p := s5c3_par C h1 hR (hGD5 _ hg0) (hGD5 _ hg1) hs n01 ab0
          (s5c3_Y_G C hg1) hYs ((hu _).2 hx)
        refine s5c3_canon3 _ _ _ p12 p (hP g1 g2 n12) ?_ ?_
        · exact C.P2.τ.injective.ne (fun e => hxG (by rw [← e, hτ]; exact hg1))
        · exact C.P2.τ.injective.ne (fun e => hxG (by rw [← e, hτ]; exact hg2))
      have hAin : C.P1.τ.symm 3 ∈ lowSet C.zv ∧ C.P1.τ.symm 4 ∈ lowSet C.zv := by
        by_cases h3 : C.P1.τ.symm 3 ∈ lowSet C.zv
        · refine ⟨h3, by_contra fun h4 => single 3 d3 _ (fun k => ?_) h3 (by rw [hτ]; decide)⟩
          rw [s5c3_Y_A, s5c2_lowVec_zero C.zv_ne h4]; ring
        · by_cases h4 : C.P1.τ.symm 4 ∈ lowSet C.zv
          · exact (single 3 d3 _ (fun k => by
              rw [s5c3_Y_A, s5c2_lowVec_zero C.zv_ne h3]; ring) h4 (by rw [hτ]; decide)).elim
          · exact (two g0 (hGD5 _ hg0) 3 d3 (fun e => by rw [e] at hg0; revert hg0; decide)
              ab0 (presA h3 h4)).elim
      have hDin : C.P1.τ.symm 5 ∈ lowSet C.zv ∧ C.P1.τ.symm 6 ∈ lowSet C.zv := by
        by_cases h5 : C.P1.τ.symm 5 ∈ lowSet C.zv
        · refine ⟨h5, by_contra fun h6 => single 5 d5 _ (fun k => ?_) h5 (by rw [hτ]; decide)⟩
          rw [s5c3_Y_D, s5c2_lowVec_zero C.zv_ne h6]; ring
        · by_cases h6 : C.P1.τ.symm 6 ∈ lowSet C.zv
          · exact (single 5 d5 _ (fun k => by
              rw [s5c3_Y_D, s5c2_lowVec_zero C.zv_ne h5]; ring) h6 (by rw [hτ]; decide)).elim
          · exact (two g0 (hGD5 _ hg0) 5 d5 (fun e => by rw [e] at hg0; revert hg0; decide)
              ab0 (presD h5 h6)).elim
      have hall : ∀ j, j ≠ C.P1.τ.symm g0 → j ∈ lowSet C.zv := by
        intro j hj
        rcases pet_groups (C.P1.τ j) with g | a | d
        · rcases s5c3_G_three g0 hg0 g1 hg1 g2 hg2 _ g n01 n02 n12 with e | e | e
          · exact absurd (hmemP _ j e) hj
          · rw [hmemP _ j e]; exact hx1
          · rw [hmemP _ j e]; exact hx2
        · rcases s5c2_A_cases _ a with e | e
          · rw [hmemP _ j e]; exact hAin.1
          · rw [hmemP _ j e]; exact hAin.2
        · rcases s5c2_D_cases _ d with e | e
          · rw [hmemP _ j e]; exact hDin.1
          · rw [hmemP _ j e]; exact hDin.2
      have : (highSet C.zv).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        have ea : a = C.P1.τ.symm g0 := by
          by_contra h; exact Finset.disjoint_left.1 hdisj (hall a h) ha
        have eb : b = C.P1.τ.symm g0 := by
          by_contra h; exact Finset.disjoint_left.1 hdisj (hall b h) hb
        rw [ea, eb]
      omega

/-- The coefficients on the `G` rows after `canon` (first table). -/
private theorem s5c3_c1' (C : VConf) {i : ZMod 7} (hi : C.P1.σ i ∈ petG) (z : ZMod 7) :
    C.P1.coef i z = petCoef C.P1.ρ (C.P1.σ i) (canon (C.P1.τ z)) := by
  unfold PetPar.coef; rw [s5c_canon_coef _ hi]

/-- The coefficients on the `G` rows after `canon` (second table). -/
private theorem s5c3_c2' (C : VConf) {k : ZMod 7} (hk : C.P2.σ k ∈ petG) (z : ZMod 7) :
    C.P2.coef k z = petCoef C.P2.ρ (C.P2.σ k) (canon (C.P2.τ z)) := by
  unfold PetPar.coef; rw [s5c_canon_coef _ hk]

/-- Restricted to two rows, any two directions of type `p` (`ρ` arbitrary) remain independent: a
relation supported on two labels vanishes identically. -/
private theorem s5c3_kern2 {ρ : k7} (hρ : ρ ^ 2 + ρ + 1 = 0) {g g' : ZMod 7} (hg : g ∈ petG)
    (hg' : g' ∈ petG) (hgg : g ≠ g') {y : ZMod 7 → k7}
    (h : ∑ b ∈ s5c_D5, petCoef ρ g b * y b = 0) (h' : ∑ b ∈ s5c_D5, petCoef ρ g' b * y b = 0)
    {a1 a2 : ZMod 7} (h1 : a1 ∈ s5c_D5) (h2 : a2 ∈ s5c_D5) (h12 : a1 ≠ a2)
    (hy : ∀ b ∈ s5c_D5, b ≠ a1 → b ≠ a2 → y b = 0) : y a1 = 0 := by
  have e : ∀ x, ∑ b ∈ s5c_D5, petCoef ρ x b * y b =
      petCoef ρ x a1 * y a1 + petCoef ρ x a2 * y a2 := fun x =>
    Finset.sum_eq_add_of_mem a1 a2 h1 h2 h12 fun c hc hne => by
      rw [hy c hc hne.1 hne.2, mul_zero]
  rw [e] at h h'
  by_contra hne
  exact s5c_two_rank1 (β := y a2) hne (s5c_minor hρ h1 h2 h12 hg hg' hgg)
    (by linear_combination h) (by linear_combination h')

/-- If the `2 × 2` minor on two rows of the second table vanishes, the two points have the same
second direction. -/
private theorem s5c3_minor_eq (C : VConf) {x x' : ZMod 7}
    (h : C.P2.coef (C.P2.σ.symm 1) x * C.P2.coef (C.P2.σ.symm 0) x' -
      C.P2.coef (C.P2.σ.symm 0) x * C.P2.coef (C.P2.σ.symm 1) x' = 0) :
    canon (C.P2.τ x) = canon (C.P2.τ x') := by
  have e1 : C.P2.σ (C.P2.σ.symm 0) = 0 := Equiv.apply_symm_apply _ _
  have e2 : C.P2.σ (C.P2.σ.symm 1) = 1 := Equiv.apply_symm_apply _ _
  rw [s5c3_c2 C e1 (by decide), s5c3_c2 C e1 (by decide), s5c3_c2 C e2 (by decide),
    s5c3_c2 C e2 (by decide)] at h
  by_contra hne
  exact s5c_minor C.P2.ρ_cube (s5c_canon_D5 _ (Finset.mem_univ (C.P2.τ x)))
    (s5c_canon_D5 _ (Finset.mem_univ (C.P2.τ x'))) hne (g := 0) (g' := 1) (by decide)
    (by decide) (by decide) (by linear_combination -h)

private theorem s5c3_lin (C : VConf) (g : ZMod 7) (c c' : k7) (k k' : ZMod 7) :
    ∑ b ∈ s5c_D5, petCoef C.P1.ρ g b * (c * s5c3_Y C k b - c' * s5c3_Y C k' b) =
      c * ∑ b ∈ s5c_D5, petCoef C.P1.ρ g b * s5c3_Y C k b -
        c' * ∑ b ∈ s5c_D5, petCoef C.P1.ρ g b * s5c3_Y C k' b := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Parallelism on two zero rows (the two-row version of `s5c3_par`). -/
private theorem s5c3_par2 (C : VConf) {g g' : ZMod 7} (hg : g ∈ petG) (hg' : g' ∈ petG)
    (hgg : g ≠ g')
    (hR : ∀ k, C.P2.σ k ∈ petG → ∑ a ∈ s5c_D5, petCoef C.P1.ρ g a * s5c3_Y C k a = 0)
    (hR' : ∀ k, C.P2.σ k ∈ petG → ∑ a ∈ s5c_D5, petCoef C.P1.ρ g' a * s5c3_Y C k a = 0)
    {a a' a'' : ZMod 7} (ha' : a' ∈ s5c_D5) (ha'' : a'' ∈ s5c_D5) (h' : a' ≠ a'')
    (hY0 : ∀ b ∈ s5c_D5, b ≠ a → b ≠ a' → b ≠ a'' → ∀ k, C.P2.σ k ∈ petG → s5c3_Y C k b = 0)
    {x x' : ZMod 7} (hYa : ∀ k, s5c3_Y C k a = lowVec C.zv x * C.P2.coef k x)
    (hYa' : ∀ k, s5c3_Y C k a' = lowVec C.zv x' * C.P2.coef k x')
    (hx' : lowVec C.zv x' ≠ 0) :
    canon (C.P2.τ x) = canon (C.P2.τ x') := by
  have hk1 : C.P2.σ (C.P2.σ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
  have hk2 : C.P2.σ (C.P2.σ.symm 1) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
  have hya' := s5c3_kern2 C.P1.ρ_cube hg hg' hgg
    (by rw [s5c3_lin, hR _ hk1, hR _ hk2]; ring) (by rw [s5c3_lin, hR' _ hk1, hR' _ hk2]; ring)
    ha' ha'' h' (y := fun b => C.P2.coef (C.P2.σ.symm 1) x * s5c3_Y C (C.P2.σ.symm 0) b -
      C.P2.coef (C.P2.σ.symm 0) x * s5c3_Y C (C.P2.σ.symm 1) b)
    (fun b hb h1' h2' => by
      by_cases ea : b = a
      · simp only [ea, hYa]; ring
      · simp only [hY0 b hb ea h1' h2' _ hk1, hY0 b hb ea h1' h2' _ hk2]; ring)
  simp only [hYa'] at hya'
  apply s5c3_minor_eq C
  have : lowVec C.zv x' * (C.P2.coef (C.P2.σ.symm 1) x * C.P2.coef (C.P2.σ.symm 0) x' -
      C.P2.coef (C.P2.σ.symm 0) x * C.P2.coef (C.P2.σ.symm 1) x') = 0 := by
    linear_combination hya'
  exact (mul_eq_zero.1 this).resolve_left hx'

/-- `Y` written as a sum over the lowest support. -/
private theorem s5c3_Y_L (C : VConf) (k b : ZMod 7) :
    s5c3_Y C k b = ∑ j ∈ lowSet C.zv,
      if canon (C.P1.τ j) = b then lowVec C.zv j * C.P2.coef k j else 0 := by
  unfold s5c3_Y
  rw [Finset.sum_filter, Finset.sum_subset (Finset.subset_univ (lowSet C.zv)) (fun j _ hj => by
    rw [s5c2_lowVec_zero C.zv_ne hj]; simp),
    ← Equiv.sum_comp C.P1.τ.symm (fun j => if canon (C.P1.τ j) = b then
      lowVec C.zv j * C.P2.coef k j else 0)]
  simp only [Equiv.apply_symm_apply]

private theorem s5c3_lab2 : ∀ a1 ∈ s5c_D5, ∀ a2 ∈ s5c_D5, ∃ b1 ∈ s5c_D5, ∃ b2 ∈ s5c_D5,
    b1 ≠ b2 ∧ (a1 = b1 ∨ a1 = b2) ∧ (a2 = b1 ∨ a2 = b2) := by decide

private theorem s5c3_lab3 : ∀ a1 ∈ s5c_D5, ∀ a2 ∈ s5c_D5, ∀ a3 ∈ s5c_D5,
    (a1 = a2 ∨ a1 = a3 ∨ a2 = a3) → ∃ b1 ∈ s5c_D5, ∃ b2 ∈ s5c_D5,
    b1 ≠ b2 ∧ (a1 = b1 ∨ a1 = b2) ∧ (a2 = b1 ∨ a2 = b2) ∧ (a3 = b1 ∨ a3 = b2) := by decide

private theorem s5c3_ne_of_or {a b b1 b2 : ZMod 7} (h : a = b1 ∨ a = b2) (h1 : b ≠ b1)
    (h2 : b ≠ b2) : ¬ a = b := fun e => by
  rcases h with h | h
  · exact h1 (e.symm.trans h)
  · exact h2 (e.symm.trans h)

/-- §4 of part six: a single active row is also impossible (for `|L| = 2`, `R` vanishes identically
or is nowhere zero; for `|T| = 2`, `S` has rank one on a `2 × 3` rectangle; for `|T| = 3`,
`A₂ ⊂ L`, the active row of `R` lies on the line of `q_*` with all three coordinates nonzero, which
forces the same row of `S` to vanish identically, contradicting the independence of three distinct
`p` directions). -/
theorem six_m_one (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 2) (hcom : C.P1.cols petG ≠ C.P2.cols petG)
    (hrow : C.P1.rows petG ≠ C.P3.rows petG) (hcol : C.P2.rows petG ≠ C.P3.cols petG)
    (hnc : vmin C.zv < vmax C.zv) (hTA1 : C.TCl (C.P1.cols petA)) (hTA2 : C.TCl (C.P2.cols petA))
    (hLD1 : C.LCl (C.P1.cols petD)) (hLD2 : C.LCl (C.P2.cols petD))
    (hnoL : ¬ (lowSet C.zv = C.P1.cols petA ∧ C.P1.cols petA = C.P2.cols petA))
    (hnoT : ¬ (highSet C.zv = C.P1.cols petD ∧ C.P1.cols petD = C.P2.cols petD))
    (hm : C.Rrows.card = 1) : False := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.1 hm
  have hi0m : i0 ∈ C.Rrows := by rw [hi0]; exact Finset.mem_singleton_self _
  obtain ⟨hi0G, k0, hk0G, hk0ne⟩ := Finset.mem_filter.1 hi0m
  have hi0G' := s5c_mem_rows.1 hi0G
  obtain ⟨g1, hg1, g2, hg2, n01, n02, n12⟩ := s5c3_G_other _ hi0G'
  have hzeroF : ∀ g ∈ petG, g ≠ C.P1.σ i0 → ∀ k, C.P2.σ k ∈ petG →
      C.lowF (C.P1.σ.symm g) k = 0 := by
    intro g hg hne k hk
    have hi : C.P1.σ (C.P1.σ.symm g) ∈ petG := by rwa [Equiv.apply_symm_apply]
    by_contra h
    have hm' : C.P1.σ.symm g ∈ C.Rrows :=
      Finset.mem_filter.2 ⟨s5c_mem_rows.2 hi, k, s5c_mem_rows.2 hk, h⟩
    rw [hi0, Finset.mem_singleton] at hm'
    apply hne
    rw [← hm', Equiv.apply_symm_apply]
  have hzero : ∀ g ∈ petG, g ≠ C.P1.σ i0 → ∀ k, C.P2.σ k ∈ petG →
      ∑ a ∈ s5c_D5, petCoef C.P1.ρ g a * s5c3_Y C k a = 0 := by
    intro g hg hne k hk
    have hi : C.P1.σ (C.P1.σ.symm g) ∈ petG := by rwa [Equiv.apply_symm_apply]
    have := hzeroF g hg hne k hk
    rwa [s5c3_lowF_Y C hi hk, Equiv.apply_symm_apply] at this
  have z1 := hzero g1 hg1 (Ne.symm n01)
  have z2 := hzero g2 hg2 (Ne.symm n02)
  -- with at most two first labels, `R` vanishes identically
  have supp2 : ∀ b1 ∈ s5c_D5, ∀ b2 ∈ s5c_D5, b1 ≠ b2 →
      (∀ b ∈ s5c_D5, b ≠ b1 → b ≠ b2 → ∀ k, C.P2.σ k ∈ petG → s5c3_Y C k b = 0) → False := by
    intro b1 m1 b2 m2 n hb
    have hall : ∀ k, C.P2.σ k ∈ petG → ∀ b ∈ s5c_D5, s5c3_Y C k b = 0 := by
      intro k hk b hbm
      by_cases e1 : b = b1
      · rw [e1]
        exact s5c3_kern2 C.P1.ρ_cube hg1 hg2 n12 (z1 k hk) (z2 k hk) m1 m2 n
          (fun b hb' h1' h2' => hb b hb' h1' h2' k hk)
      by_cases e2 : b = b2
      · rw [e2]
        exact s5c3_kern2 C.P1.ρ_cube hg1 hg2 n12 (z1 k hk) (z2 k hk) m2 m1 (Ne.symm n)
          (fun b hb' h1' h2' => hb b hb' h2' h1' k hk)
      exact hb b hbm e1 e2 k hk
    apply hk0ne
    rw [s5c3_lowF_Y C hi0G' (s5c_mem_rows.1 hk0G)]
    exact Finset.sum_eq_zero fun b hb => by rw [hall _ (s5c_mem_rows.1 hk0G) b hb, mul_zero]
  have hk0' : C.P2.σ (C.P2.σ.symm 0) ∈ petG := by rw [Equiv.apply_symm_apply]; decide
  have hL2 : 2 ≤ (lowSet C.zv).card := by
    have := C.six_supp_two_low hrow hcol (i := i0) (k := C.P2.σ.symm 0) (Or.inl hi0G')
    rwa [s5c_term_GG C hi0G' hk0'] at this
  have hT2 : 2 ≤ (highSet C.zv).card := by
    have := C.six_supp_two_high hrow hcol (i := i0) (k := C.P2.σ.symm 0) (Or.inl hi0G')
    rwa [s5c_term_GG C hi0G' hk0'] at this
  have hdisj := s5c2_disj_LT hnc
  have hcard : (lowSet C.zv).card + (highSet C.zv).card ≤ 7 := by
    have := Finset.card_le_univ (lowSet C.zv ∪ highSet C.zv)
    rwa [Finset.card_union_of_disjoint hdisj, ZMod.card] at this
  have hu : ∀ j, lowVec C.zv j ≠ 0 ↔ j ∈ lowSet C.zv := fun j =>
    ⟨fun h => by_contra fun h' => h (s5c2_lowVec_zero C.zv_ne h'), s5c2_lowVec_ne C.zv_ne⟩
  have hcD5 : ∀ j, canon (C.P1.τ j) ∈ s5c_D5 := fun j => s5c_canon_D5 _ (Finset.mem_univ _)
  have hcD5' : ∀ j, canon (C.P2.τ j) ∈ s5c_D5 := fun j => s5c_canon_D5 _ (Finset.mem_univ _)
  -- §4: `|L| ≥ 4`
  have hL4 : 4 ≤ (lowSet C.zv).card := by
    by_contra hlt
    push Not at hlt
    rcases (by omega : (lowSet C.zv).card = 2 ∨ (lowSet C.zv).card = 3) with hc | hc
    · obtain ⟨j1, j2, hj12, hLe⟩ := Finset.card_eq_two.1 hc
      obtain ⟨b1, m1, b2, m2, n, e1, e2⟩ := s5c3_lab2 _ (hcD5 j1) _ (hcD5 j2)
      refine supp2 b1 m1 b2 m2 n fun b _ hb1 hb2 k _ => ?_
      rw [s5c3_Y_L, hLe, Finset.sum_pair hj12, if_neg (s5c3_ne_of_or e1 hb1 hb2),
        if_neg (s5c3_ne_of_or e2 hb1 hb2)]
      ring
    · obtain ⟨j1, j2, j3, h12, h13, h23, hLe⟩ := Finset.card_eq_three.1 hc
      have hY : ∀ k b, s5c3_Y C k b =
          (if canon (C.P1.τ j1) = b then lowVec C.zv j1 * C.P2.coef k j1 else 0) +
          (if canon (C.P1.τ j2) = b then lowVec C.zv j2 * C.P2.coef k j2 else 0) +
          (if canon (C.P1.τ j3) = b then lowVec C.zv j3 * C.P2.coef k j3 else 0) := by
        intro k b
        rw [s5c3_Y_L, hLe, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
        ring
      by_cases hrep : canon (C.P1.τ j1) = canon (C.P1.τ j2) ∨
          canon (C.P1.τ j1) = canon (C.P1.τ j3) ∨ canon (C.P1.τ j2) = canon (C.P1.τ j3)
      · obtain ⟨b1, m1, b2, m2, n, e1, e2, e3⟩ :=
          s5c3_lab3 _ (hcD5 j1) _ (hcD5 j2) _ (hcD5 j3) hrep
        refine supp2 b1 m1 b2 m2 n fun b _ hb1 hb2 k _ => ?_
        rw [hY, if_neg (s5c3_ne_of_or e1 hb1 hb2), if_neg (s5c3_ne_of_or e2 hb1 hb2),
          if_neg (s5c3_ne_of_or e3 hb1 hb2)]
        ring
      · push Not at hrep
        obtain ⟨r12, r13, r23⟩ := hrep
        have mj2 : j2 ∈ lowSet C.zv := by rw [hLe]; simp
        have mj3 : j3 ∈ lowSet C.zv := by rw [hLe]; simp
        have hY1 : ∀ k, s5c3_Y C k (canon (C.P1.τ j1)) = lowVec C.zv j1 * C.P2.coef k j1 :=
          fun k => by rw [hY]; simp [Ne.symm r12, Ne.symm r13]
        have hY2 : ∀ k, s5c3_Y C k (canon (C.P1.τ j2)) = lowVec C.zv j2 * C.P2.coef k j2 :=
          fun k => by rw [hY]; simp [r12, Ne.symm r23]
        have hY3 : ∀ k, s5c3_Y C k (canon (C.P1.τ j3)) = lowVec C.zv j3 * C.P2.coef k j3 :=
          fun k => by rw [hY]; simp [r13, r23]
        have hY0 : ∀ b ∈ s5c_D5, b ≠ canon (C.P1.τ j1) → b ≠ canon (C.P1.τ j2) →
            b ≠ canon (C.P1.τ j3) → ∀ k, C.P2.σ k ∈ petG → s5c3_Y C k b = 0 :=
          fun b _ h1' h2' h3' k _ => by rw [hY]; simp [Ne.symm h1', Ne.symm h2', Ne.symm h3']
        have e12 := s5c3_par2 C hg1 hg2 n12 z1 z2 (hcD5 j2) (hcD5 j3) r23 hY0 hY1 hY2
          ((hu j2).2 mj2)
        have e13 := s5c3_par2 C hg1 hg2 n12 z1 z2 (hcD5 j3) (hcD5 j2) (Ne.symm r23)
          (fun b hb x y z => hY0 b hb x z y) hY1 hY3 ((hu j3).2 mj3)
        exact s5c3_canon3 _ _ _ e12 e13 (C.P2.τ.injective.ne h12) (C.P2.τ.injective.ne h13)
          (C.P2.τ.injective.ne h23)
  -- on the unique active row, `S` has at least two zeros
  have hrow2 := C.mixed_R_row_two h2 i0 hi0m
  obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.1 (by omega : 1 < (C.lowRow i0).card)
  obtain ⟨hk1G, hk1ne⟩ := Finset.mem_filter.1 hk1
  obtain ⟨hk2G, hk2ne⟩ := Finset.mem_filter.1 hk2
  have hk1G' := s5c_mem_rows.1 hk1G
  have hk2G' := s5c_mem_rows.1 hk2G
  have S1 : C.highF i0 k1 = 0 := C.lowF_highF hk1ne
  have S2 : C.highF i0 k2 = 0 := C.lowF_highF hk2ne
  have hσne : C.P2.σ k1 ≠ C.P2.σ k2 := C.P2.σ.injective.ne hk12
  have hSf : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.highF i k =
      ∑ j ∈ highSet C.zv, highVec C.zv j * (C.P1.coef i j)⁻¹ * (C.P2.coef k j)⁻¹ := by
    intro i k hi hk
    have ht := s5c_term_GG C hi hk
    rw [s5c2_highF_sub C (S := highSet C.zv) (fun j hj => by rwa [ht] at hj), ht]
  have hRf : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.lowF i k =
      ∑ j ∈ lowSet C.zv, lowVec C.zv j * C.P1.coef i j * C.P2.coef k j := by
    intro i k hi hk
    have ht := s5c_term_GG C hi hk
    rw [s5c2_lowF_sub C (S := lowSet C.zv) (fun j hj => by rwa [ht] at hj), ht]
  rcases (by omega : (highSet C.zv).card = 2 ∨ (highSet C.zv).card = 3) with hTc | hTc
  · -- `|T| = 2`: `S` is nowhere zero of rank one on a `2 × 3` rectangle
    obtain ⟨t1, t2, ht12, hTe⟩ := Finset.card_eq_two.1 hTc
    have mt1 : t1 ∈ highSet C.zv := by rw [hTe]; simp
    have hw1 := s5c2_highVec_ne C.zv_ne mt1
    have hSf2 : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG → C.highF i k =
        highVec C.zv t1 * (C.P1.coef i t1)⁻¹ * (C.P2.coef k t1)⁻¹ +
          highVec C.zv t2 * (C.P1.coef i t2)⁻¹ * (C.P2.coef k t2)⁻¹ := fun i k hi hk => by
      rw [hSf i k hi hk, hTe, Finset.sum_pair ht12]
    have hb : canon (C.P2.τ t1) = canon (C.P2.τ t2) := by
      by_contra hne
      have e1 := S1
      have e2 := S2
      rw [hSf2 i0 k1 hi0G' hk1G', s5c3_c2' C hk1G', s5c3_c2' C hk1G'] at e1
      rw [hSf2 i0 k2 hi0G' hk2G', s5c3_c2' C hk2G', s5c3_c2' C hk2G'] at e2
      exact s5c_two_rank1 (α := highVec C.zv t1 * (C.P1.coef i0 t1)⁻¹)
        (β := highVec C.zv t2 * (C.P1.coef i0 t2)⁻¹)
        (mul_ne_zero hw1 (inv_ne_zero (s5c_coef1_ne C i0 t1)))
        (s5c_minor_inv C.P2.ρ_cube (hcD5' t1) (hcD5' t2) hne hk1G' hk2G' hσne)
        (by linear_combination e1) (by linear_combination e2)
    have hc2eq : ∀ k, C.P2.σ k ∈ petG → C.P2.coef k t2 = C.P2.coef k t1 := fun k hk => by
      rw [s5c3_c2' C hk, s5c3_c2' C hk t1, hb]
    obtain ⟨s, hs⟩ : ∃ s : ZMod 7 → k7, ∀ i, s i = highVec C.zv t1 * (C.P1.coef i t1)⁻¹ +
        highVec C.zv t2 * (C.P1.coef i t2)⁻¹ := ⟨_, fun _ => rfl⟩
    have hSs : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG →
        C.highF i k = s i * (C.P2.coef k t1)⁻¹ := fun i k hi hk => by
      rw [hSf2 i k hi hk, hc2eq k hk, hs]; ring
    -- `S ≠ 0` (`six_R_ne` for the dual)
    have h1' : C.dual.P1.ρ = 4 := by rw [dual_P1, PetPar.inv_ρ, h2, k7_two_sq]
    have h2' : C.dual.P2.ρ = 2 := by rw [dual_P2, PetPar.inv_ρ, h1, k7_four_sq]
    have hcom' : C.dual.P1.cols petG ≠ C.dual.P2.cols petG := by
      simp only [dual_P1, dual_P2, PetPar.inv_cols_G]; exact fun h => hcom h.symm
    have hrow' : C.dual.P1.rows petG ≠ C.dual.P3.rows petG := by
      simp only [dual_P1, dual_P3, PetPar.inv_rows_G, PetPar.T_rows]; exact hcol
    have hcol' : C.dual.P2.rows petG ≠ C.dual.P3.cols petG := by
      simp only [dual_P2, dual_P3, PetPar.inv_rows_G, PetPar.inv_cols_G, PetPar.T_cols]
      exact hrow
    have hnc' : vmin C.dual.zv < vmax C.dual.zv := by rw [dual_vmin, dual_vmax]; linarith
    have hnoL' : ¬ (lowSet C.dual.zv = C.dual.P1.cols petA ∧
        C.dual.P1.cols petA = C.dual.P2.cols petA) := by
      simp only [dual_lowSet, dual_P1, dual_P2, PetPar.inv_cols_A]
      rintro ⟨h, h'⟩
      exact hnoT ⟨h.trans h', h'.symm⟩
    have hS : C.Scols.Nonempty := by
      rw [← C.dual_Rrows]
      exact C.dual.six_R_ne h1' h2' hcom' hrow' hcol' hnc' (C.dual.six_T_A1 hrow' hcol')
        (C.dual.six_T_A2 hrow' hcol') (C.dual.six_L_D1 hrow' hcol')
        (C.dual.six_L_D2 hrow' hcol') hnoL'
    obtain ⟨kS, hkS⟩ := hS
    have hkSG := s5c_mem_rows.1 (Finset.mem_filter.1 hkS).1
    have hcolS := C.mixed_S_col_two h1 kS hkS
    obtain ⟨ia, hia, ib, hib, hiab⟩ := Finset.one_lt_card.1 (by omega : 1 < (C.highCol kS).card)
    obtain ⟨hiaG, hSa⟩ := Finset.mem_filter.1 hia
    obtain ⟨hibG, hSb⟩ := Finset.mem_filter.1 hib
    have hiaG' := s5c_mem_rows.1 hiaG
    have hibG' := s5c_mem_rows.1 hibG
    have hsa : s ia ≠ 0 := fun h => hSa (by rw [hSs ia kS hiaG' hkSG, h, zero_mul])
    have hsb : s ib ≠ 0 := fun h => hSb (by rw [hSs ib kS hibG' hkSG, h, zero_mul])
    exact hcol (C.rowEq_card_three hiab (div_ne_zero hsb hsa) (fun k hk => by
      have hkG := s5c_mem_rows.1 hk
      have hc := s5c_coef2_ne C k t1
      refine C.rowEq_of_high (C.term_congr (Or.inl ⟨hiaG', hibG'⟩) (s5c_sameGrp_refl _)) ?_
        (div_ne_zero hsb hsa) ?_
      · rw [hSs ia k hiaG' hkG]; exact mul_ne_zero hsa (inv_ne_zero hc)
      · rw [hSs ia k hiaG' hkG, hSs ib k hibG' hkG]; field_simp) (s5c_card_rows_G C.P2)).2
  · -- `|T| = 3`
    have hL4' : (lowSet C.zv).card = 4 := by omega
    have nodup : ∀ x ∈ highSet C.zv, ∀ y ∈ highSet C.zv, ∀ z ∈ highSet C.zv, x ≠ y → x ≠ z →
        y ≠ z → canon (C.P2.τ x) = canon (C.P2.τ y) → False := by
      intro x hx y hy z hz hxy hxz hyz hb
      have hT' : highSet C.zv = {x, y, z} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> assumption
        · rw [hTc, Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
      have hzx : canon (C.P2.τ z) ≠ canon (C.P2.τ x) := fun e =>
        s5c3_canon3 _ _ _ hb e.symm (C.P2.τ.injective.ne hxy) (C.P2.τ.injective.ne hxz)
          (C.P2.τ.injective.ne hyz)
      have hyx : ∀ k, C.P2.σ k ∈ petG → C.P2.coef k y = C.P2.coef k x := fun k hk => by
        rw [s5c3_c2' C hk, s5c3_c2' C hk x, hb]
      have e1 := S1
      have e2 := S2
      rw [hSf i0 k1 hi0G' hk1G', hT', Finset.sum_insert (by simp [hxy, hxz]),
        Finset.sum_pair hyz, hyx k1 hk1G', s5c3_c2' C hk1G' x, s5c3_c2' C hk1G' z] at e1
      rw [hSf i0 k2 hi0G' hk2G', hT', Finset.sum_insert (by simp [hxy, hxz]),
        Finset.sum_pair hyz, hyx k2 hk2G', s5c3_c2' C hk2G' x, s5c3_c2' C hk2G' z] at e2
      exact s5c_two_rank1 (α := highVec C.zv z * (C.P1.coef i0 z)⁻¹)
        (β := highVec C.zv x * (C.P1.coef i0 x)⁻¹ + highVec C.zv y * (C.P1.coef i0 y)⁻¹)
        (mul_ne_zero (s5c2_highVec_ne C.zv_ne hz) (inv_ne_zero (s5c_coef1_ne C i0 z)))
        (s5c_minor_inv C.P2.ρ_cube (hcD5' z) (hcD5' x) hzx hk1G' hk2G' hσne)
        (by linear_combination e1) (by linear_combination e2)
    obtain ⟨t1, t2, t3, ht12, ht13, ht23, hTe⟩ := Finset.card_eq_three.1 hTc
    have mt1 : t1 ∈ highSet C.zv := by rw [hTe]; simp
    have mt2 : t2 ∈ highSet C.zv := by rw [hTe]; simp
    have mt3 : t3 ∈ highSet C.zv := by rw [hTe]; simp
    have b12 : canon (C.P2.τ t1) ≠ canon (C.P2.τ t2) :=
      nodup t1 mt1 t2 mt2 t3 mt3 ht12 ht13 ht23
    have b13 : canon (C.P2.τ t1) ≠ canon (C.P2.τ t3) :=
      nodup t1 mt1 t3 mt3 t2 mt2 ht13 ht12 (Ne.symm ht23)
    have b23 : canon (C.P2.τ t2) ≠ canon (C.P2.τ t3) :=
      nodup t2 mt2 t3 mt3 t1 mt1 ht23 (Ne.symm ht12) (Ne.symm ht13)
    -- `T` does not meet `A₂`, hence `A₂ ⊂ L`
    have hTA : ∀ j ∈ highSet C.zv, C.P2.τ j ∉ petA := by
      intro j hj hjA
      have hsub := hTA2 (Finset.not_disjoint_iff.2 ⟨j, hj, s5c_mem_cols.2 hjA⟩)
      have m3 : C.P2.τ.symm 3 ∈ highSet C.zv :=
        hsub (s5c_mem_cols.2 (by rw [Equiv.apply_symm_apply]; decide))
      have m4 : C.P2.τ.symm 4 ∈ highSet C.zv :=
        hsub (s5c_mem_cols.2 (by rw [Equiv.apply_symm_apply]; decide))
      have n34 : C.P2.τ.symm 3 ≠ C.P2.τ.symm 4 := C.P2.τ.symm.injective.ne (by decide)
      obtain ⟨z, hz, hz3, hz4⟩ := s5c_third hTc m3 m4 n34
      exact nodup _ m3 _ m4 z hz n34 (Ne.symm hz3) (Ne.symm hz4)
        (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; decide)
    have hLT : ∀ j, j ∉ highSet C.zv → j ∈ lowSet C.zv := by
      intro j hj
      by_contra hjL
      have hsub : lowSet C.zv ∪ highSet C.zv ⊆ Finset.univ.erase j := fun x hx =>
        Finset.mem_erase.2 ⟨fun e => by
          rw [e] at hx
          rcases Finset.mem_union.1 hx with h | h
          · exact hjL h
          · exact hj h, Finset.mem_univ _⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card] at this
      omega
    obtain ⟨α, hα⟩ : ∃ α, C.P2.τ α = 3 := ⟨C.P2.τ.symm 3, Equiv.apply_symm_apply _ _⟩
    obtain ⟨α', hα'⟩ : ∃ α', C.P2.τ α' = 4 := ⟨C.P2.τ.symm 4, Equiv.apply_symm_apply _ _⟩
    have nα : α ≠ α' := fun e => by rw [e, hα'] at hα; exact absurd hα (by decide)
    have mα : α ∈ lowSet C.zv := hLT α (fun h => hTA α h (by rw [hα]; decide))
    have mα' : α' ∈ lowSet C.zv := hLT α' (fun h => hTA α' h (by rw [hα']; decide))
    have hE : (((lowSet C.zv).erase α).erase α').card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm nα, mα'⟩),
        Finset.card_erase_of_mem mα, hL4']
    obtain ⟨l1, l2, hl12, hle⟩ := Finset.card_eq_two.1 hE
    have ml : ∀ l, l ∈ ({l1, l2} : Finset (ZMod 7)) → l ∈ lowSet C.zv ∧ l ≠ α ∧ l ≠ α' := by
      intro l hl
      rw [← hle] at hl
      obtain ⟨h1', hl'⟩ := Finset.mem_erase.1 hl
      obtain ⟨h2', hl''⟩ := Finset.mem_erase.1 hl'
      exact ⟨hl'', h2', h1'⟩
    obtain ⟨ml1, nl1, nl1'⟩ := ml l1 (by simp)
    obtain ⟨ml2, nl2, nl2'⟩ := ml l2 (by simp)
    have hLsum : ∀ f : ZMod 7 → k7, ∑ j ∈ lowSet C.zv, f j = f α + f α' + f l1 + f l2 := by
      intro f
      rw [← Finset.insert_erase mα, Finset.sum_insert (Finset.notMem_erase _ _),
        ← Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm nα, mα'⟩),
        Finset.sum_insert (Finset.notMem_erase _ _), hle, Finset.sum_pair hl12]
      ring
    have hcanA : ∀ t : ZMod 7, canon t = 3 → t ∈ petA := by decide
    have hlA : ∀ l, l ≠ α → l ≠ α' → C.P2.τ l ∉ petA := by
      intro l h1' h2' hA
      rcases s5c2_A_cases _ hA with e | e
      · exact h1' (C.P2.τ.injective (e.trans hα.symm))
      · exact h2' (C.P2.τ.injective (e.trans hα'.symm))
    have e0 : C.P2.σ (C.P2.σ.symm 0) = 0 := Equiv.apply_symm_apply _ _
    have e1 : C.P2.σ (C.P2.σ.symm 1) = 1 := Equiv.apply_symm_apply _ _
    have e2 : C.P2.σ (C.P2.σ.symm 2) = 2 := Equiv.apply_symm_apply _ _
    have hq0 : C.P2.σ (C.P2.σ.symm 0) ∈ petG := by rw [e0]; decide
    have hq1 : C.P2.σ (C.P2.σ.symm 1) ∈ petG := by rw [e1]; decide
    have hq2 : C.P2.σ (C.P2.σ.symm 2) ∈ petG := by rw [e2]; decide
    have cαα' : ∀ k, C.P2.σ k ∈ petG → C.P2.coef k α' = C.P2.coef k α := fun k hk => by
      rw [s5c3_c2' C hk, s5c3_c2' C hk α, hα, hα', show canon (4 : ZMod 7) = canon 3 by decide]
    obtain ⟨M, hM⟩ : ∃ M : ZMod 7 → k7, ∀ j, M j =
        C.P2.coef (C.P2.σ.symm 1) α * C.P2.coef (C.P2.σ.symm 0) j -
          C.P2.coef (C.P2.σ.symm 0) α * C.P2.coef (C.P2.σ.symm 1) j := ⟨_, fun _ => rfl⟩
    have hmne : ∀ l, l ≠ α → l ≠ α' → M l ≠ 0 := by
      intro l h1' h2' h0
      rw [hM] at h0
      have := s5c3_minor_eq C h0
      rw [hα] at this
      exact hlA l h1' h2' (hcanA _ (by rw [← this]; decide))
    have hψ : ∀ i, C.P1.σ i ∈ petG →
        C.P2.coef (C.P2.σ.symm 1) α * C.lowF i (C.P2.σ.symm 0) -
          C.P2.coef (C.P2.σ.symm 0) α * C.lowF i (C.P2.σ.symm 1) =
        lowVec C.zv l1 * C.P1.coef i l1 * M l1 + lowVec C.zv l2 * C.P1.coef i l2 * M l2 := by
      intro i hi
      rw [hRf i _ hi hq0, hRf i _ hi hq1, hLsum, hLsum, cαα' _ hq0, cαα' _ hq1, hM, hM]
      ring
    have hi1 : C.P1.σ (C.P1.σ.symm g1) ∈ petG := by rwa [Equiv.apply_symm_apply]
    have hi2 : C.P1.σ (C.P1.σ.symm g2) ∈ petG := by rwa [Equiv.apply_symm_apply]
    have w1 := hψ _ hi1
    have w2 := hψ _ hi2
    rw [hzeroF g1 hg1 (Ne.symm n01) _ hq0, hzeroF g1 hg1 (Ne.symm n01) _ hq1] at w1
    rw [hzeroF g2 hg2 (Ne.symm n02) _ hq0, hzeroF g2 hg2 (Ne.symm n02) _ hq1] at w2
    have ha12 : canon (C.P1.τ l1) = canon (C.P1.τ l2) := by
      by_contra hne
      have w1' := w1
      have w2' := w2
      rw [s5c3_c1' C hi1, s5c3_c1' C hi1, Equiv.apply_symm_apply] at w1'
      rw [s5c3_c1' C hi2, s5c3_c1' C hi2, Equiv.apply_symm_apply] at w2'
      exact s5c_two_rank1 (α := lowVec C.zv l1 * M l1) (β := lowVec C.zv l2 * M l2)
        (mul_ne_zero ((hu l1).2 ml1) (hmne l1 nl1 nl1'))
        (s5c_minor C.P1.ρ_cube (hcD5 l1) (hcD5 l2) hne hg1 hg2 n12)
        (by linear_combination -w1') (by linear_combination -w2')
    have hc1eq : ∀ i, C.P1.σ i ∈ petG → C.P1.coef i l2 = C.P1.coef i l1 := fun i hi => by
      rw [s5c3_c1' C hi, s5c3_c1' C hi l1, ha12]
    have hsum0 : lowVec C.zv l1 * M l1 + lowVec C.zv l2 * M l2 = 0 := by
      rw [hc1eq _ hi1] at w1
      have : C.P1.coef (C.P1.σ.symm g1) l1 *
          (lowVec C.zv l1 * M l1 + lowVec C.zv l2 * M l2) = 0 := by linear_combination -w1
      exact (mul_eq_zero.1 this).resolve_left (s5c_coef1_ne C _ l1)
    have hψ0 : C.P2.coef (C.P2.σ.symm 1) α * C.lowF i0 (C.P2.σ.symm 0) -
        C.P2.coef (C.P2.σ.symm 0) α * C.lowF i0 (C.P2.σ.symm 1) = 0 := by
      rw [hψ i0 hi0G', hc1eq i0 hi0G']
      linear_combination C.P1.coef i0 l1 * hsum0
    -- the active row lies on the line of `q_*`, with all three coordinates nonzero
    have hrel := s5c_row_rel_low C h2 hi0G'
    have hqrel : 4 * C.P2.coef (C.P2.σ.symm 0) α + C.P2.coef (C.P2.σ.symm 1) α +
        2 * C.P2.coef (C.P2.σ.symm 2) α = 0 := by
      unfold PetPar.coef; rw [e0, e1, e2]; exact s5c_phi2 h2 _
    have hr0 : C.lowF i0 (C.P2.σ.symm 0) ≠ 0 := by
      intro h0
      have h1'' : C.lowF i0 (C.P2.σ.symm 1) = 0 := by
        rw [h0] at hψ0
        have : C.P2.coef (C.P2.σ.symm 0) α * C.lowF i0 (C.P2.σ.symm 1) = 0 := by
          linear_combination -hψ0
        exact (mul_eq_zero.1 this).resolve_left (s5c_coef2_ne C _ α)
      have h2'' : C.lowF i0 (C.P2.σ.symm 2) = 0 := by
        rw [h0, h1''] at hrel
        have : 2 * C.lowF i0 (C.P2.σ.symm 2) = 0 := by linear_combination hrel
        exact (mul_eq_zero.1 this).resolve_left s5c_k7_two_ne
      apply hk0ne
      rcases s5c_G_cases _ (s5c_mem_rows.1 hk0G) with e | e | e
      · rw [show k0 = C.P2.σ.symm 0 by rw [← e, Equiv.symm_apply_apply]]; exact h0
      · rw [show k0 = C.P2.σ.symm 1 by rw [← e, Equiv.symm_apply_apply]]; exact h1''
      · rw [show k0 = C.P2.σ.symm 2 by rw [← e, Equiv.symm_apply_apply]]; exact h2''
    have hr1 : C.lowF i0 (C.P2.σ.symm 1) ≠ 0 := by
      intro h1z
      rw [h1z] at hψ0
      have : C.P2.coef (C.P2.σ.symm 1) α * C.lowF i0 (C.P2.σ.symm 0) = 0 := by
        linear_combination hψ0
      exact mul_ne_zero (s5c_coef2_ne C _ α) hr0 this
    have hr2 : C.lowF i0 (C.P2.σ.symm 2) ≠ 0 := by
      intro h2z
      have : 2 * (C.P2.coef (C.P2.σ.symm 2) α * C.lowF i0 (C.P2.σ.symm 0)) = 0 := by
        linear_combination C.lowF i0 (C.P2.σ.symm 0) * hqrel -
          C.P2.coef (C.P2.σ.symm 0) α * hrel - hψ0 + 2 * C.P2.coef (C.P2.σ.symm 0) α * h2z
      exact mul_ne_zero s5c_k7_two_ne (mul_ne_zero (s5c_coef2_ne C _ α) hr0) this
    -- hence this row of `S` vanishes identically, contradicting the independence of three distinct
    -- `p` directions
    have hS3 : ∀ g, C.P2.σ (C.P2.σ.symm g) = g → C.P2.σ (C.P2.σ.symm g) ∈ petG →
        C.lowF i0 (C.P2.σ.symm g) ≠ 0 →
        highVec C.zv t1 * (C.P1.coef i0 t1)⁻¹ * (petCoef C.P2.ρ g (canon (C.P2.τ t1)))⁻¹ +
          highVec C.zv t2 * (C.P1.coef i0 t2)⁻¹ * (petCoef C.P2.ρ g (canon (C.P2.τ t2)))⁻¹ +
          highVec C.zv t3 * (C.P1.coef i0 t3)⁻¹ * (petCoef C.P2.ρ g (canon (C.P2.τ t3)))⁻¹ =
          0 := by
      intro g eg hg hne
      have := C.lowF_highF hne
      rw [hSf i0 _ hi0G' hg, hTe, Finset.sum_insert (by simp [ht12, ht13]),
        Finset.sum_pair ht23, s5c3_c2' C hg, s5c3_c2' C hg, s5c3_c2' C hg, eg] at this
      linear_combination this
    have hx := s5c_cramer (cx := highVec C.zv t1 * (C.P1.coef i0 t1)⁻¹)
      (cy := highVec C.zv t2 * (C.P1.coef i0 t2)⁻¹)
      (cz := highVec C.zv t3 * (C.P1.coef i0 t3)⁻¹)
      (s5c_det2inv h2 (hcD5' t1) (hcD5' t2) (hcD5' t3) b12 b13 b23)
      (by linear_combination hS3 0 e0 hq0 hr0) (by linear_combination hS3 1 e1 hq1 hr1)
      (by linear_combination hS3 2 e2 hq2 hr2)
    exact mul_ne_zero (s5c2_highVec_ne C.zv_ne mt1) (inv_ne_zero (s5c_coef1_ne C i0 t1)) hx

/-- **The proposition of part six**. Assembly: constant valuation is excluded by §2; assuming that
neither kind of support occurs, we have `R ≠ 0` and `S ≠ 0` (the latter by `six_R_ne` for the dual
data), and both `m = 1` and `n = 1` are impossible (§4 and its dual), contradicting the count
`m ≤ 1 ∨ n ≤ 1`. -/
theorem mixed_support (h1 : C.P1.ρ = 4) (h2 : C.P2.ρ = 2)
    (hcom : C.P1.cols petG ≠ C.P2.cols petG) (hrow : C.P1.rows petG ≠ C.P3.rows petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) :
    vmin C.zv < vmax C.zv ∧
      ((lowSet C.zv = C.P1.cols petA ∧ C.P1.cols petA = C.P2.cols petA) ∨
        (highSet C.zv = C.P1.cols petD ∧ C.P1.cols petD = C.P2.cols petD)) := by
  have hnc : vmin C.zv < vmax C.zv := by
    by_contra hle
    push Not at hle
    apply C.six_const_false hcom hrow hcol
    intro j j'
    have := C.vmin_le_β j
    have := C.β_le_vmax j
    have := C.vmin_le_β j'
    have := C.β_le_vmax j'
    linarith
  refine ⟨hnc, ?_⟩
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hnoL, hnoT⟩ := hno
  have hR := C.six_R_ne h1 h2 hcom hrow hcol hnc (C.six_T_A1 hrow hcol) (C.six_T_A2 hrow hcol)
    (C.six_L_D1 hrow hcol) (C.six_L_D2 hrow hcol) hnoL
  have hm1 : C.Rrows.card ≠ 1 := fun h => C.six_m_one h1 h2 hcom hrow hcol hnc
    (C.six_T_A1 hrow hcol) (C.six_T_A2 hrow hcol) (C.six_L_D1 hrow hcol) (C.six_L_D2 hrow hcol)
    hnoL hnoT h
  have h1' : C.dual.P1.ρ = 4 := by rw [dual_P1, PetPar.inv_ρ, h2, k7_two_sq]
  have h2' : C.dual.P2.ρ = 2 := by rw [dual_P2, PetPar.inv_ρ, h1, k7_four_sq]
  have hcom' : C.dual.P1.cols petG ≠ C.dual.P2.cols petG := by
    simp only [dual_P1, dual_P2, PetPar.inv_cols_G]; exact fun h => hcom h.symm
  have hrow' : C.dual.P1.rows petG ≠ C.dual.P3.rows petG := by
    simp only [dual_P1, dual_P3, PetPar.inv_rows_G, PetPar.T_rows]; exact hcol
  have hcol' : C.dual.P2.rows petG ≠ C.dual.P3.cols petG := by
    simp only [dual_P2, dual_P3, PetPar.inv_rows_G, PetPar.inv_cols_G, PetPar.T_cols]; exact hrow
  have hnc' : vmin C.dual.zv < vmax C.dual.zv := by rw [dual_vmin, dual_vmax]; linarith
  have hnoL' : ¬ (lowSet C.dual.zv = C.dual.P1.cols petA ∧
      C.dual.P1.cols petA = C.dual.P2.cols petA) := by
    simp only [dual_lowSet, dual_P1, dual_P2, PetPar.inv_cols_A]
    rintro ⟨h, h'⟩
    exact hnoT ⟨h.trans h', h'.symm⟩
  have hnoT' : ¬ (highSet C.dual.zv = C.dual.P1.cols petD ∧
      C.dual.P1.cols petD = C.dual.P2.cols petD) := by
    simp only [dual_highSet, dual_P1, dual_P2, PetPar.inv_cols_D]
    rintro ⟨h, h'⟩
    exact hnoL ⟨h.trans h', h'.symm⟩
  have hS : C.Scols.Nonempty := by
    rw [← C.dual_Rrows]
    exact C.dual.six_R_ne h1' h2' hcom' hrow' hcol' hnc' (C.dual.six_T_A1 hrow' hcol')
      (C.dual.six_T_A2 hrow' hcol') (C.dual.six_L_D1 hrow' hcol') (C.dual.six_L_D2 hrow' hcol')
      hnoL'
  have hn1 : C.Scols.card ≠ 1 := fun h => C.dual.six_m_one h1' h2' hcom' hrow' hcol' hnc'
    (C.dual.six_T_A1 hrow' hcol') (C.dual.six_T_A2 hrow' hcol') (C.dual.six_L_D1 hrow' hcol')
    (C.dual.six_L_D2 hrow' hcol') hnoL' hnoT' (by rw [C.dual_Rrows]; exact h)
  have hR0 := Finset.card_pos.2 hR
  have hS0 := Finset.card_pos.2 hS
  rcases C.mixed_count h1 h2 with h | h <;> omega

end VConf

/-! ## 9. Shared pairs and the conclusion (part seven of the four-base note)

**Proposition**: assume `G₁ ≠ G₂` and that the two triples at the outer column basis are distinct
(at the outer row basis they may coincide). Then `D₁ = D₂ = D` with `argmax β = D` is impossible;
likewise `A₁ = A₂` with `argmin β = A₁` is impossible (by entrywise inversion). No assumption on
the orientation is needed. -/

namespace VConf

variable (C : VConf)

/-- §1 of part seven: the highest layer of the cell `(G, G)` is given by `D`, and the inverse
leading term is the all-ones matrix times `1/z₅ + 1/z₆`. If it were nonzero, it would give a `3 × 3`
matrix of rank one; hence `z₅ = -z₆`. -/
theorem seven_D_opp (hD : C.P1.cols petD = C.P2.cols petD)
    (hT : highSet C.zv = C.P1.cols petD) :
    ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, j ≠ j' → ‖ι (C.z j') / ι (C.z j) + 1‖ < 1 := by
  intro j hj j' hj' hjj'
  have hD1 : C.P1.cols petD = {j, j'} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [s5c_card_cols_D, Finset.card_pair hjj']
  have hF : ∀ i k, C.P1.σ i ∈ petG → C.P2.σ k ∈ petG →
      C.highF i k = highVec C.zv j + highVec C.zv j' := by
    intro i k hi hk
    unfold highF
    rw [s5c_term_GG C hi hk, ← Finset.sum_subset (Finset.subset_univ (C.P1.cols petD))
      (fun l _ hl => by rw [s5c_highVec_zero C.zv_ne (by rw [hT]; exact hl)]; ring), hD1,
      Finset.sum_pair hjj']
    have c1 : ∀ l ∈ C.P1.cols petD, C.P1.coef i l = 1 := fun l hl =>
      s5c_coef_GD _ hi (s5c_mem_cols.1 hl)
    have c2 : ∀ l ∈ C.P1.cols petD, C.P2.coef k l = 1 := fun l hl =>
      s5c_coef_GD _ hk (s5c_mem_cols.1 (by rw [← hD]; exact hl))
    rw [c1 j hj, c1 j' hj', c2 j hj, c2 j' hj']
    simp
  have hs : highVec C.zv j + highVec C.zv j' = 0 := by
    by_contra hs
    have hG : ∀ h ∈ petG, C.P1.σ (C.P1.σ.symm h) ∈ petG := fun h hh => by
      rwa [Equiv.apply_symm_apply]
    have hrow : ∀ i', C.P1.σ i' ∈ petG → ∀ k ∈ C.P2.rows petG,
        C.RowEq (C.P1.σ.symm 0) i' k 1 := by
      intro i' hi' k hk
      have hk' := s5c_mem_rows.1 hk
      have h0 := hG 0 (by decide)
      refine C.rowEq_of_high (C.term_congr (Or.inl ⟨h0, hi'⟩) (s5c_sameGrp_refl _)) ?_
        one_ne_zero ?_
      · rw [hF _ _ h0 hk']; exact hs
      · rw [hF _ _ hi' hk', hF _ _ h0 hk', one_mul]
    exact C.rowEq_three_false (s5c_symm_ne C.P1 (by decide)) (s5c_symm_ne C.P1 (by decide))
      (s5c_symm_ne C.P1 (by decide)) (s5c_card_rows_G C.P2) one_ne_zero one_ne_zero
      (hrow _ (hG 1 (by decide))) (hrow _ (hG 2 (by decide)))
  have hjT : j ∈ highSet C.zv := by rw [hT]; exact hj
  have hj'T : j' ∈ highSet C.zv := by rw [hT]; exact hj'
  exact s5c_opp_of_high C.zv_ne hjT hj'T hs

/-- §1 of part seven: in the cell `(A, G)`, if the highest support were only `D`, the inverse
leading term would be a nowhere-zero `2 × 3` matrix of rank one, so the triples at the outer column
basis would coincide, a contradiction. Hence `u + c ≥ b`, where `u = max_{A₁} β`. -/
theorem seven_uc_ge (hcol : C.P2.rows petG ≠ C.P3.cols petG)
    (hD : C.P1.cols petD = C.P2.cols petD) (hT : highSet C.zv = C.P1.cols petD)
    (hopp : ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, j ≠ j' →
      ‖ι (C.z j') / ι (C.z j) + 1‖ < 1) :
    ∃ j ∈ C.P1.cols petA, vmax C.zv ≤ C.β j + C.P1.par := by
  by_contra hno
  push Not at hno
  obtain ⟨j, j', hjj', hD1⟩ := Finset.card_eq_two.1 (s5c_card_cols_D C.P1)
  have hj : j ∈ C.P1.cols petD := by rw [hD1]; simp
  have hj' : j' ∈ C.P1.cols petD := by rw [hD1]; simp
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hval : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petG → ∀ l,
      val (C.term i k l) = val (C.zv l) + (if C.P1.τ l ∈ petA then C.P1.par else 0) := by
    intro i k hi hk l
    rw [C.val_term, s5c_patZ_A _ hi, s5c_patZ_G _ hk, C.β_eq]
    split_ifs <;> simp
  have hHS : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petG →
      highSet (C.term i k) = C.P1.cols petD := by
    intro i k hi hk
    have hjT : val (C.zv j) = vmax C.zv := by
      have : j ∈ highSet C.zv := by rw [hT]; exact hj
      exact (Finset.mem_filter.1 this).2
    have hmax : vmax (C.term i k) = vmax C.zv := by
      refine s5c_vmax_eq (fun l => ?_) ⟨j, ?_⟩
      · rw [hval i k hi hk]
        split_ifs with h
        · have := hno l (s5c_mem_cols.2 h); rw [C.β_eq] at this; linarith
        · rw [add_zero]; exact val_le_vmax _ _
      · rw [hval i k hi hk, if_neg (fun h => s5c_cols_AD C.P1 (s5c_mem_cols.2 h) hj), add_zero,
          hjT]
    ext l
    rw [← hT]
    simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hval i k hi hk, hmax]
    split_ifs with h
    · have := hno l (s5c_mem_cols.2 h)
      rw [C.β_eq] at this
      constructor <;> intro e <;> linarith
    · simp
  have hterm : ∀ i k l, C.P1.σ i ∈ petA → C.P2.σ k ∈ petG → l ∈ C.P1.cols petD →
      C.term i k l = C.zv l := by
    intro i k l hi hk hl
    have hlA : C.P1.τ l ∉ petA := fun h => s5c_cols_AD C.P1 (s5c_mem_cols.2 h) hl
    simp only [term, zv, s5c_patZ_A _ hi, s5c_patZ_G _ hk, if_neg hlA, zpow_zero, mul_one]
  have hw : ‖C.zv j' / C.zv j + 1‖ < 1 := hopp j hj j' hj' hjj'
  have hwn : ‖C.zv j' / C.zv j‖ = 1 := by
    have h1 : ‖C.zv j' / C.zv j + 1‖ ≠ ‖(-1 : ℂ_[7])‖ := by rw [norm_neg, norm_one]; exact hw.ne
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
    rw [show C.zv j' / C.zv j + 1 + -1 = C.zv j' / C.zv j by ring, norm_neg, norm_one,
      max_eq_right hw.le] at this
    exact this
  have hwr : red (C.zv j' / C.zv j) = -1 := by
    have hle : ‖C.zv j' / C.zv j + 1‖ ≤ 1 := hw.le
    have := (red_eq_zero_iff hle).2 hw
    rw [red_add hwn.le (by rw [norm_one]), red_one] at this
    linear_combination this
  have hneg : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petG →
      highVec (C.term i k) j' = -highVec (C.term i k) j := by
    intro i k hi hk
    set l0 := lowIdx fun m => (C.term i k m)⁻¹
    have hinv : ∀ m, (C.term i k m)⁻¹ ≠ 0 := fun m => inv_ne_zero (C.term_ne i k m)
    have hl0 : val ((C.term i k l0)⁻¹) = -vmax (C.term i k) := by
      have := val_lowIdx hinv
      rw [vmin_inv (C.term_ne i k)] at this
      exact this
    have hn : ∀ m ∈ highSet (C.term i k), ‖(C.term i k m)⁻¹ / (C.term i k l0)⁻¹‖ = 1 := by
      intro m hm
      rw [s5c_norm_one_iff_val (hinv m) (hinv l0), hl0, val_inv, (Finset.mem_filter.1 hm).2]
    have hjH : j ∈ highSet (C.term i k) := by rw [hHS i k hi hk]; exact hj
    have hj'H : j' ∈ highSet (C.term i k) := by rw [hHS i k hi hk]; exact hj'
    have e1 : highVec (C.term i k) j = red ((C.term i k j)⁻¹ / (C.term i k l0)⁻¹) := rfl
    have e2 : highVec (C.term i k) j' = red ((C.term i k j')⁻¹ / (C.term i k l0)⁻¹) := rfl
    have hq : (C.term i k j')⁻¹ / (C.term i k l0)⁻¹ =
        ((C.term i k j)⁻¹ / (C.term i k l0)⁻¹) * (C.zv j' / C.zv j)⁻¹ := by
      rw [hterm i k j hi hk hj, hterm i k j' hi hk hj']
      have := C.zv_ne j; have := C.zv_ne j'; have := C.term_ne i k l0
      field_simp
    rw [e1, e2, hq, red_mul (hn j hjH).le (by rw [norm_inv, hwn, inv_one]), red_inv hwn, hwr]
    ring
  have hi1 : C.P1.σ (C.P1.σ.symm 3) ∈ petA := by rw [Equiv.apply_symm_apply]; decide
  have hi2 : C.P1.σ (C.P1.σ.symm 4) ∈ petA := by rw [Equiv.apply_symm_apply]; decide
  have hτj : C.P1.τ j ∈ petD := s5c_mem_cols.1 hj
  have hτj' : C.P1.τ j' ∈ petD := s5c_mem_cols.1 hj'
  have hτne : C.P1.τ j ≠ C.P1.τ j' := C.P1.τ.injective.ne hjj'
  have hδ : ∀ i, C.P1.σ i ∈ petA → (C.P1.coef i j)⁻¹ - (C.P1.coef i j')⁻¹ ≠ 0 := by
    intro i hi h
    apply s5c_coef_AD_ne C.P1.ρ_cube hi hτj hτj' hτne
    have := sub_eq_zero.1 h
    exact inv_inj.1 this
  have hF : ∀ i k, C.P1.σ i ∈ petA → C.P2.σ k ∈ petG →
      C.highF i k = highVec (C.term i k) j * ((C.P1.coef i j)⁻¹ - (C.P1.coef i j')⁻¹) := by
    intro i k hi hk
    unfold highF
    rw [← Finset.sum_subset (Finset.subset_univ (C.P1.cols petD))
      (fun l _ hl => by
        rw [s5c_highVec_zero (C.term_ne i k) (by rw [hHS i k hi hk]; exact hl), zero_mul,
          zero_mul]), hD1, Finset.sum_pair hjj']
    have c2 : ∀ l ∈ C.P1.cols petD, C.P2.coef k l = 1 := fun l hl =>
      s5c_coef_GD _ hk (s5c_mem_cols.1 (by rw [← hD]; exact hl))
    rw [c2 j hj, c2 j' hj', hneg i k hi hk]
    ring
  have hT3 : ∀ k ∈ C.P2.rows petG, C.RowEq (C.P1.σ.symm 3) (C.P1.σ.symm 4) k
      (((C.P1.coef (C.P1.σ.symm 4) j)⁻¹ - (C.P1.coef (C.P1.σ.symm 4) j')⁻¹) /
        ((C.P1.coef (C.P1.σ.symm 3) j)⁻¹ - (C.P1.coef (C.P1.σ.symm 3) j')⁻¹)) := by
    intro k hk
    have hk' := s5c_mem_rows.1 hk
    have ht : C.term (C.P1.σ.symm 3) k = C.term (C.P1.σ.symm 4) k :=
      C.term_congr (Or.inr (Or.inl ⟨hi1, hi2⟩)) (s5c_sameGrp_refl _)
    have hjH : j ∈ highSet (C.term (C.P1.σ.symm 3) k) := by rw [hHS _ _ hi1 hk']; exact hj
    have hH0 : highVec (C.term (C.P1.σ.symm 3) k) j ≠ 0 := by
      have : j ∈ vsupp (highVec (C.term (C.P1.σ.symm 3) k)) := by
        rw [vsupp_highVec (C.term_ne _ k)]; exact hjH
      simpa [vsupp] using this
    refine C.rowEq_of_high ht ?_ (div_ne_zero (hδ _ hi2) (hδ _ hi1)) ?_
    · rw [hF _ _ hi1 hk']; exact mul_ne_zero hH0 (hδ _ hi1)
    · rw [hF _ _ hi2 hk', hF _ _ hi1 hk', ← ht, div_mul_eq_mul_div, eq_div_iff (hδ _ hi1)]
      ring
  exact hcol (C.rowEq_card_three (s5c_symm_ne C.P1 (by decide))
    (div_ne_zero (hδ _ hi2) (hδ _ hi1)) hT3 (s5c_card_rows_G C.P2)).2

/-- §1 of part seven: both values on `A₁` equal `u`. Otherwise the highest layer of the cell
`(A, D)` is the unique high point in `A₁`; considering also the cell `(A, G)` and combining the two
cells, the same row ratio occurs at least four times, a contradiction. (The hypothesis on the outer
column basis is not used, so this also applies to the swapped data.) -/
theorem seven_A1_const (hD : C.P1.cols petD = C.P2.cols petD)
    (hT : highSet C.zv = C.P1.cols petD)
    (hopp : ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, j ≠ j' →
      ‖ι (C.z j') / ι (C.z j) + 1‖ < 1)
    (huc : ∃ j ∈ C.P1.cols petA, vmax C.zv ≤ C.β j + C.P1.par) :
    ∀ j ∈ C.P1.cols petA, ∀ j' ∈ C.P1.cols petA, C.β j = C.β j' := by
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have tD : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hD j
    simpa only [s5c_mem_cols] using this
  obtain ⟨d1, hd1⟩ : ∃ a, C.P1.τ a = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨d2, hd2⟩ : ∃ a, C.P1.τ a = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have d1D : C.P1.τ d1 ∈ petD := by rw [hd1]; decide
  have d2D : C.P1.τ d2 ∈ petD := by rw [hd2]; decide
  have d1D' := (tD d1).1 d1D
  have d2D' := (tD d2).1 d2D
  have d12 : d1 ≠ d2 := fun e => by rw [e, hd2] at hd1; exact absurd hd1 (by decide)
  have hD1 : ∀ j, C.P1.τ j ∈ petD → j = d1 ∨ j = d2 := fun j hj => by
    rcases s5c2_D_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans hd1.symm)
    · right; exact C.P1.τ.injective (e.trans hd2.symm)
  have hβD : ∀ j, C.P1.τ j ∈ petD → C.β j = vmax C.zv := fun j hj => by
    have : j ∈ highSet C.zv := by rw [hT]; exact s5c_mem_cols.2 hj
    exact (C.β_eq j).trans (s5c2_mem_highSet.1 this)
  have hβlt : ∀ j, C.P1.τ j ∉ petD → C.β j < vmax C.zv := fun j hj => by
    refine lt_of_le_of_ne (C.β_le_vmax j) fun e => ?_
    have : j ∈ highSet C.zv := s5c2_mem_highSet.2 e
    rw [hT] at this
    exact hj (s5c_mem_cols.1 this)
  have hrd : red (C.zv d1 / C.zv d2) = -1 :=
    (s5c2_red_of_opp (hopp d2 (s5c_mem_cols.2 d2D) d1 (s5c_mem_cols.2 d1D) d12.symm)).2
  obtain ⟨i, hi⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i', hi'⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k0, hk0⟩ : ∃ k, C.P2.σ k = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k1, hk1⟩ : ∃ k, C.P2.σ k = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k2, hk2⟩ : ∃ k, C.P2.σ k = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hiA : C.P1.σ i ∈ petA := by rw [hi]; decide
  have hi'A : C.P1.σ i' ∈ petA := by rw [hi']; decide
  have hii' : i ≠ i' := s5c2_ne_of hi hi' (by decide)
  have hp : (C.P1.σ i ∈ petA ∧ C.P1.σ i' ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.σ i' ∈ petD) :=
    Or.inl ⟨hiA, hi'A⟩
  have hσ : C.P1.σ i ≠ C.P1.σ i' := by rw [hi, hi']; decide
  have hsg : SameGrp (C.P1.σ i) (C.P1.σ i') := Or.inr (Or.inl ⟨hiA, hi'A⟩)
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have key : ∀ a a', C.P1.τ a ∈ petA → C.P1.τ a' ∈ petA → C.β a' < C.β a → False := by
    intro a a' ha ha' hlt
    have haa' : a ≠ a' := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    have hA1 : ∀ j, C.P1.τ j ∈ petA → j = a ∨ j = a' := fun j hj => by
      by_contra hne
      push Not at hne
      exact three_in_two_false (s5c_card_cols_A C.P1) (s5c_mem_cols.2 ha) (s5c_mem_cols.2 ha')
        (s5c_mem_cols.2 hj) haa' (Ne.symm hne.1) (Ne.symm hne.2)
    obtain ⟨j0, hj0A, hj0⟩ := huc
    have hbu : vmax C.zv ≤ C.β a + C.P1.par := by
      rcases hA1 j0 (s5c_mem_cols.1 hj0A) with e | e <;> rw [e] at hj0 <;> linarith
    have haD : C.P2.τ a ∉ petD := fun h => s5c2_A_notD ha ((tD a).2 h)
    have ha'D : C.P2.τ a' ∉ petD := fun h => s5c2_A_notD ha' ((tD a').2 h)
    -- the cell `(A, D)`: the highest layer consists only of `a`
    have RD : ∀ k, C.P2.σ k ∈ petD → C.RowEq i i' k (-1) := by
      intro k hk
      obtain ⟨hH, haH⟩ := s5c2_top (x := C.term i k) (S := {a}) (a := a)
        (fun j hj => by rw [Finset.mem_singleton.1 hj]) (fun j hj => by
          have hja : j ≠ a := fun e => hj (by rw [e]; exact Finset.mem_singleton_self _)
          rw [s5c2_vt' C (s5c2_pAA hiA ha) (s5c2_pD0 hk haD)]
          rcases pet_groups (C.P1.τ j) with g | g | g
          · have g2 : C.P2.τ j ∉ petD := fun h => s5c2_G_notD g ((tD j).2 h)
            rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_G_notA g)) (s5c2_pD0 hk g2)]
            linarith [hβlt j (s5c2_G_notD g)]
          · have hj' : j = a' := (hA1 j g).resolve_left hja
            rw [hj', s5c2_vt' C (s5c2_pAA hiA ha') (s5c2_pD0 hk ha'D)]
            linarith
          · rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA g)) (s5c2_pDD hk ((tD j).1 g)), hβD j g]
            linarith)
      have hne : C.highF i k ≠ 0 := by
        rw [s5c2_highF_sub C hH, Finset.sum_singleton]
        exact mul_ne_zero (mul_ne_zero (s5c2_highVec_ne (C.term_ne i k) haH)
          (inv_ne_zero (s5c_coef1_ne C i a))) (inv_ne_zero (s5c_coef2_ne C k a))
      exact s5c2_row_neg_high C hp hσ
        (fun j hj => by rw [Finset.mem_singleton.1 (hH hj)]; exact Or.inl ⟨hiA, ha⟩) hne
    -- the cell `(A, G)`: the highest layer contains `a` and is contained in `{a, d1, d2}`
    have hAG : ∀ k, C.P2.σ k ∈ petG →
        highSet (C.term i k) ⊆ {a, d1, d2} ∧ a ∈ highSet (C.term i k) := by
      intro k hk
      refine s5c2_top (fun j hj => ?_) (fun j hj => ?_)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [s5c2_vt' C (s5c2_pAA hiA ha) (s5c2_pG0 hk)]
        rcases hj with e | e | e <;> rw [e]
        · rw [s5c2_vt' C (s5c2_pAA hiA ha) (s5c2_pG0 hk)]
        · rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA d1D)) (s5c2_pG0 hk), hβD d1 d1D]; linarith
        · rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA d2D)) (s5c2_pG0 hk), hβD d2 d2D]; linarith
      · rw [s5c2_vt' C (s5c2_pAA hiA ha) (s5c2_pG0 hk)]
        rcases pet_groups (C.P1.τ j) with g | g | g
        · rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_G_notA g)) (s5c2_pG0 hk)]
          linarith [hβlt j (s5c2_G_notD g)]
        · have hja : j ≠ a := fun e => hj (by rw [e]; simp)
          rw [(hA1 j g).resolve_left hja, s5c2_vt' C (s5c2_pAA hiA ha') (s5c2_pG0 hk)]
          linarith
        · rcases hD1 j g with e | e <;> simp [e] at hj
    have pz1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ d1) = patZ (C.P1.σ x) (C.P1.τ d2) := fun x =>
      s5c2_patZ_col (Or.inr (Or.inl ⟨d1D, d2D⟩))
    have pz2 : ∀ k, patZ (C.P2.σ k) (C.P2.τ d1) = patZ (C.P2.σ k) (C.P2.τ d2) := fun k =>
      s5c2_patZ_col (Or.inr (Or.inl ⟨d1D', d2D'⟩))
    have hvd : ∀ k, C.P2.σ k ∈ petG → highVec (C.term i k) d2 = -highVec (C.term i k) d1 := by
      intro k hk
      have hv : val (C.term i k d1) = val (C.term i k d2) := by
        rw [C.val_term, C.val_term, pz1 i, pz2 k, hβD d1 d1D, hβD d2 d2D]
      by_cases m1 : d1 ∈ highSet (C.term i k)
      · have m2 : d2 ∈ highSet (C.term i k) :=
          s5c2_mem_highSet.2 (hv ▸ s5c2_mem_highSet.1 m1)
        rw [s5c2_highVec_ratio (C.term_ne i k) m1 m2, s5c2_term_div C (pz1 i) (pz2 k), hrd]
        ring
      · have m2 : d2 ∉ highSet (C.term i k) := fun h =>
          m1 (s5c2_mem_highSet.2 (hv.symm ▸ s5c2_mem_highSet.1 h))
        rw [s5c2_highVec_zero (C.term_ne i k) m1, s5c2_highVec_zero (C.term_ne i k) m2, neg_zero]
    have ca : C.P1.coef i' a = -1 * C.P1.coef i a := by
      unfold PetPar.coef; exact s5c2_coef_E _ (Or.inl ⟨hiA, hi'A, ha⟩) hσ
    have q35 : C.P1.coef i d1 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi, hd1]; rfl
    have q36 : C.P1.coef i d2 = C.P1.ρ := by unfold PetPar.coef; rw [hi, hd2]; rfl
    have q45 : C.P1.coef i' d1 = C.P1.ρ := by unfold PetPar.coef; rw [hi', hd1]; rfl
    have q46 : C.P1.coef i' d2 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi', hd2]; rfl
    have had1 : a ∉ ({d1, d2} : Finset (ZMod 7)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => s5c2_A_notD ha (e ▸ d1D), fun e => s5c2_A_notD ha (e ▸ d2D)⟩
    have FG : ∀ k, C.P2.σ k ∈ petG → C.highF i k =
        highVec (C.term i k) a * (C.P1.coef i a)⁻¹ * (C.P2.coef k a)⁻¹ +
          highVec (C.term i k) d1 * ((C.P1.ρ ^ 2)⁻¹ - C.P1.ρ⁻¹) ∧
        C.highF i' k = -C.highF i k := by
      intro k hk
      have c1 : C.P2.coef k d1 = 1 := s5c_coef_GD _ hk d1D'
      have c2 : C.P2.coef k d2 = 1 := s5c_coef_GD _ hk d2D'
      have e5 : C.highF i k = highVec (C.term i k) a * (C.P1.coef i a)⁻¹ * (C.P2.coef k a)⁻¹ +
          highVec (C.term i k) d1 * ((C.P1.ρ ^ 2)⁻¹ - C.P1.ρ⁻¹) := by
        rw [s5c2_highF_sub C (hAG k hk).1, Finset.sum_insert had1, Finset.sum_pair d12, hvd k hk,
          c1, c2, q35, q36]
        ring
      refine ⟨e5, ?_⟩
      have ht : C.term i' k = C.term i k := (C.term_congr hsg (s5c_sameGrp_refl _)).symm
      rw [s5c2_highF_sub C (S := {a, d1, d2}) (by rw [ht]; exact (hAG k hk).1), ht,
        Finset.sum_insert had1, Finset.sum_pair d12, hvd k hk, c1, c2, q45, q46, ca, e5]
      simp only [mul_inv, inv_neg, inv_one]
      ring
    have twoG : ∀ k k', C.P2.σ k ∈ petG → C.P2.σ k' ∈ petG → C.P2.σ k ≠ C.P2.σ k' →
        C.highF i k ≠ 0 ∨ C.highF i k' ≠ 0 := by
      intro k k' hk hk' hkk'
      by_contra hno
      push Not at hno
      obtain ⟨z1, z2⟩ := hno
      have ht : C.term i k' = C.term i k := C.term_congr (s5c_sameGrp_refl _) (Or.inl ⟨hk', hk⟩)
      rw [(FG k hk).1] at z1
      rw [(FG k' hk').1, ht] at z2
      have h0 := s5c2_highVec_ne (C.term_ne i k) (hAG k hk).2
      have : highVec (C.term i k) a * (C.P1.coef i a)⁻¹ *
          ((C.P2.coef k a)⁻¹ - (C.P2.coef k' a)⁻¹) = 0 := by linear_combination z1 - z2
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact h0 h'
        · exact inv_ne_zero (s5c_coef1_ne C i a) h'
      · exact s5c2_coef_colG_ne C.P2.ρ_cube hk hk' hkk' haD (inv_inj.1 (sub_eq_zero.1 h))
    have RG : ∀ k, C.P2.σ k ∈ petG → C.highF i k ≠ 0 → C.RowEq i i' k (-1) := fun k hk hne => by
      have := C.rowEq_of_high (C.term_congr hsg (s5c_sameGrp_refl _)) hne hm1
        (by rw [(FG k hk).2]; ring)
      exact this
    have G0 : C.P2.σ k0 ∈ petG := by rw [hk0]; decide
    have G1 : C.P2.σ k1 ∈ petG := by rw [hk1]; decide
    have G2 : C.P2.σ k2 ∈ petG := by rw [hk2]; decide
    have r5 := RD k5 (by rw [hk5]; decide)
    have r6 := RD k6 (by rw [hk6]; decide)
    rcases twoG k0 k1 G0 G1 (by rw [hk0, hk1]; decide) with n0 | n1
    · rcases twoG k1 k2 G1 G2 (by rw [hk1, hk2]; decide) with n1 | n2
      · exact C.s5c2_four_σ hii' hm1 hk5 hk6 hk0 hk1 (by decide) r5 r6 (RG k0 G0 n0) (RG k1 G1 n1)
      · exact C.s5c2_four_σ hii' hm1 hk5 hk6 hk0 hk2 (by decide) r5 r6 (RG k0 G0 n0) (RG k2 G2 n2)
    · rcases twoG k0 k2 G0 G2 (by rw [hk0, hk2]; decide) with n0 | n2
      · exact C.s5c2_four_σ hii' hm1 hk5 hk6 hk0 hk1 (by decide) r5 r6 (RG k0 G0 n0) (RG k1 G1 n1)
      · exact C.s5c2_four_σ hii' hm1 hk5 hk6 hk1 hk2 (by decide) r5 r6 (RG k1 G1 n1) (RG k2 G2 n2)
  intro j hj j' hj'
  rcases lt_trichotomy (C.β j) (C.β j') with h | h | h
  · exact (key j' j (s5c_mem_cols.1 hj') (s5c_mem_cols.1 hj) h).elim
  · exact h
  · exact (key j j' (s5c_mem_cols.1 hj) (s5c_mem_cols.1 hj') h).elim

/-- Consequence of equation (1) of §1 of part seven, `max_{A₂} β + d < b`: the highest layer of the
cell `(G, A)` is only `D`, and the inverse leading term is a nowhere-zero `3 × 2` matrix of rank
one. Hence the `A` at the outer column basis is a complete pair of the third edge. Moreover,
`RR' = 7` shows that the lowest layer of the forward direction on `(G, A)` must cancel at all six
positions. -/
theorem seven_case1 (hD : C.P1.cols petD = C.P2.cols petD) (hT : highSet C.zv = C.P1.cols petD)
    (hopp : ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, j ≠ j' →
      ‖ι (C.z j') / ι (C.z j) + 1‖ < 1)
    (h1 : ∀ j ∈ C.P2.cols petA, C.β j + C.P2.par < vmax C.zv) :
    (C.P2.rows petA = C.P3.cols petA ∨ C.P2.rows petA = C.P3.cols petD) ∧
      ∀ i ∈ C.P1.rows petG, ∀ k ∈ C.P2.rows petA, C.lowF i k = 0 := by
  have hc2 : 0 < C.P2.par := C.P2.hval
  have tD : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hD j
    simpa only [s5c_mem_cols] using this
  obtain ⟨d1, hd1⟩ : ∃ a, C.P1.τ a = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨d2, hd2⟩ : ∃ a, C.P1.τ a = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have d1D : C.P1.τ d1 ∈ petD := by rw [hd1]; decide
  have d2D : C.P1.τ d2 ∈ petD := by rw [hd2]; decide
  have d1D' := (tD d1).1 d1D
  have d2D' := (tD d2).1 d2D
  have d12 : d1 ≠ d2 := fun e => by rw [e, hd2] at hd1; exact absurd hd1 (by decide)
  have hD1 : ∀ j, C.P1.τ j ∈ petD → j = d1 ∨ j = d2 := fun j hj => by
    rcases s5c2_D_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans hd1.symm)
    · right; exact C.P1.τ.injective (e.trans hd2.symm)
  have hβD : ∀ j, C.P1.τ j ∈ petD → C.β j = vmax C.zv := fun j hj => by
    have : j ∈ highSet C.zv := by rw [hT]; exact s5c_mem_cols.2 hj
    exact (C.β_eq j).trans (s5c2_mem_highSet.1 this)
  have hβlt : ∀ j, C.P1.τ j ∉ petD → C.β j < vmax C.zv := fun j hj => by
    refine lt_of_le_of_ne (C.β_le_vmax j) fun e => ?_
    have : j ∈ highSet C.zv := s5c2_mem_highSet.2 e
    rw [hT] at this
    exact hj (s5c_mem_cols.1 this)
  have hrd : red (C.zv d1 / C.zv d2) = -1 :=
    (s5c2_red_of_opp (hopp d2 (s5c_mem_cols.2 d2D) d1 (s5c_mem_cols.2 d1D) d12.symm)).2
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have k3A : C.P2.σ k3 ∈ petA := by rw [hk3]; decide
  have k4A : C.P2.σ k4 ∈ petA := by rw [hk4]; decide
  have hk34 : k3 ≠ k4 := s5c2_ne_of hk3 hk4 (by decide)
  have rowsA : ∀ k, k ∈ C.P2.rows petA ↔ k = k3 ∨ k = k4 := fun k => by
    rw [s5c_mem_rows]
    constructor
    · intro h
      rcases s5c2_A_cases _ h with e | e
      · left; exact C.P2.σ.injective (e.trans hk3.symm)
      · right; exact C.P2.σ.injective (e.trans hk4.symm)
    · rintro (rfl | rfl)
      · exact k3A
      · exact k4A
  -- the cell `(G, A)`: the highest layer is exactly `D`
  have hS : ∀ x k, C.P1.σ x ∈ petG → C.P2.σ k ∈ petA →
      highSet (C.term x k) ⊆ {d1, d2} ∧ d1 ∈ highSet (C.term x k) ∧ d2 ∈ highSet (C.term x k) := by
    intro x k hx hk
    have vd : ∀ j, C.P1.τ j ∈ petD → val (C.term x k j) = vmax C.zv := fun j hj => by
      rw [s5c2_vt' C (s5c2_pG0 hx) (s5c2_pA0 hk (s5c2_D_notA ((tD j).1 hj))), hβD j hj]; ring
    obtain ⟨h1', h2'⟩ := s5c2_top (x := C.term x k) (S := {d1, d2}) (a := d1)
      (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with e | e
        · rw [e]
        · rw [e, vd d1 d1D, vd d2 d2D])
      (fun j hj => by
        have hjD : C.P1.τ j ∉ petD := fun h => by rcases hD1 j h with e | e <;> simp [e] at hj
        rw [vd d1 d1D]
        by_cases hA : C.P2.τ j ∈ petA
        · rw [s5c2_vt' C (s5c2_pG0 hx) (s5c2_pAA hk hA)]
          linarith [h1 j (s5c_mem_cols.2 hA)]
        · rw [s5c2_vt' C (s5c2_pG0 hx) (s5c2_pA0 hk hA)]
          linarith [hβlt j hjD])
    exact ⟨h1', h2', s5c2_mem_highSet.2 ((vd d2 d2D).trans ((vd d1 d1D).symm.trans
      (s5c2_mem_highSet.1 h2')))⟩
  have pz1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ d1) = patZ (C.P1.σ x) (C.P1.τ d2) := fun x =>
    s5c2_patZ_col (Or.inr (Or.inl ⟨d1D, d2D⟩))
  have pz2 : ∀ k, patZ (C.P2.σ k) (C.P2.τ d1) = patZ (C.P2.σ k) (C.P2.τ d2) := fun k =>
    s5c2_patZ_col (Or.inr (Or.inl ⟨d1D', d2D'⟩))
  have F : ∀ x k, C.P1.σ x ∈ petG → C.P2.σ k ∈ petA → C.highF x k =
      highVec (C.term x k) d1 * ((C.P2.coef k d1)⁻¹ - (C.P2.coef k d2)⁻¹) := by
    intro x k hx hk
    obtain ⟨hS', m1, m2⟩ := hS x k hx hk
    rw [s5c2_highF_sub C hS', Finset.sum_pair d12,
      s5c2_highVec_ratio (C.term_ne x k) m1 m2, s5c2_term_div C (pz1 x) (pz2 k), hrd,
      show C.P1.coef x d1 = 1 from s5c_coef_GD _ hx d1D,
      show C.P1.coef x d2 = 1 from s5c_coef_GD _ hx d2D]
    ring
  have hne : ∀ x k, C.P1.σ x ∈ petG → C.P2.σ k ∈ petA → C.highF x k ≠ 0 := by
    intro x k hx hk
    rw [F x k hx hk]
    refine mul_ne_zero (s5c2_highVec_ne (C.term_ne x k) (hS x k hx hk).2.1) fun h => ?_
    exact s5c_coef_AD_ne C.P2.ρ_cube hk d1D' d2D' (C.P2.τ.injective.ne d12)
      (inv_inj.1 (sub_eq_zero.1 h))
  have hden : (C.P2.coef k3 d1)⁻¹ - (C.P2.coef k3 d2)⁻¹ ≠ 0 := fun h =>
    s5c_coef_AD_ne C.P2.ρ_cube k3A d1D' d2D' (C.P2.τ.injective.ne d12) (inv_inj.1 (sub_eq_zero.1 h))
  have hnum : (C.P2.coef k4 d1)⁻¹ - (C.P2.coef k4 d2)⁻¹ ≠ 0 := fun h =>
    s5c_coef_AD_ne C.P2.ρ_cube k4A d1D' d2D' (C.P2.τ.injective.ne d12) (inv_inj.1 (sub_eq_zero.1 h))
  set w := ((C.P2.coef k4 d1)⁻¹ - (C.P2.coef k4 d2)⁻¹) /
    ((C.P2.coef k3 d1)⁻¹ - (C.P2.coef k3 d2)⁻¹) with hw
  have hw0 : w ≠ 0 := div_ne_zero hnum hden
  have hcol : ∀ x ∈ C.P1.rows petG, C.ColEq x k3 k4 w := by
    intro x hx
    have hxG := s5c_mem_rows.1 hx
    have ht : C.term x k3 = C.term x k4 :=
      C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inl ⟨k3A, k4A⟩))
    refine C.colEq_of_high ht (hne x k3 hxG k3A) hw0 ?_
    rw [F x k4 hxG k4A, F x k3 hxG k3A, ← ht, hw, div_mul_eq_mul_div, eq_div_iff hden]
    ring
  obtain ⟨hpair, -⟩ := C.colEq_card_three hk34 hw0 hcol (s5c_card_rows_G C.P1)
  refine ⟨?_, fun x hx k hk => ?_⟩
  · have cA := s5c_card_cols_A C.P3
    have cD := s5c_card_cols_D C.P3
    have c2 := s5c_card_rows_A C.P2
    rcases hpair with ⟨a, b⟩ | ⟨a, b⟩
    · left
      refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (by omega)
      rcases (rowsA k).1 hk with rfl | rfl
      · exact a
      · exact b
    · right
      refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (by omega)
      rcases (rowsA k).1 hk with rfl | rfl
      · exact a
      · exact b
  · by_contra h
    exact hne x k (s5c_mem_rows.1 hx) (s5c_mem_rows.1 hk) (C.lowF_highF h)

/-- Part seven: if `D₁ = D₂` and `G₁ ≠ G₂`, the two triples meet in two points (`A₁, A₂` meet in
exactly one point) or in one point (`A₁ ⊂ G₂`, `A₂ ⊂ G₁`). -/
theorem seven_meet_cases (hD : C.P1.cols petD = C.P2.cols petD)
    (hcom : C.P1.cols petG ≠ C.P2.cols petG) :
    (C.P1.cols petA ∩ C.P2.cols petA).card = 1 ∨
      (C.P1.cols petA ⊆ C.P2.cols petG ∧ C.P2.cols petA ⊆ C.P1.cols petG) := by
  have hA1 := s5c_card_cols_A C.P1
  have hA2 := s5c_card_cols_A C.P2
  have hle : (C.P1.cols petA ∩ C.P2.cols petA).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hA1.le
  rcases (by omega : (C.P1.cols petA ∩ C.P2.cols petA).card = 0 ∨
      (C.P1.cols petA ∩ C.P2.cols petA).card = 1 ∨
      (C.P1.cols petA ∩ C.P2.cols petA).card = 2) with h0 | h1 | h2
  · right
    have hdisj : ∀ x ∈ C.P1.cols petA, x ∉ C.P2.cols petA := fun x hx hx' => by
      rw [Finset.card_eq_zero] at h0
      have : x ∈ C.P1.cols petA ∩ C.P2.cols petA := Finset.mem_inter.2 ⟨hx, hx'⟩
      rw [h0] at this
      exact Finset.notMem_empty _ this
    constructor
    · intro x hx
      rcases s5c_cols_cases C.P2 x with h | h | h
      · exact h
      · exact (hdisj x hx h).elim
      · rw [← hD] at h; exact (s5c_cols_AD C.P1 hx h).elim
    · intro x hx
      rcases s5c_cols_cases C.P1 x with h | h | h
      · exact h
      · exact (hdisj x h hx).elim
      · rw [hD] at h; exact (s5c_cols_AD C.P2 hx h).elim
  · left; exact h1
  · exfalso
    apply hcom
    have e1 : C.P1.cols petA = C.P2.cols petA := by
      have h' : C.P1.cols petA ∩ C.P2.cols petA = C.P1.cols petA :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h'' : C.P1.cols petA ∩ C.P2.cols petA = C.P2.cols petA :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← h', h'']
    rw [C.P1.cols_G_eq_compl, C.P2.cols_G_eq_compl, e1, hD]

/-- §2 of part seven (triples meeting in two points): in the cell `(A, A)` the common point takes
the value `u + c + d`, strictly higher than all other terms; this highest single term makes both row
ratios and both column ratios `-1`. In the cell `(A, D)` the highest support is exactly `A₁`, which
adds at least one more column with row ratio `-1`. Three equal ratios force the `A` at the outer
column basis to be contained in the triple of the third edge. (At the same time the `A` at the outer
row basis is a complete pair of the third edge.) -/
theorem seven_meet_two (hD : C.P1.cols petD = C.P2.cols petD)
    (hT : highSet C.zv = C.P1.cols petD)
    (hopp : ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, j ≠ j' →
      ‖ι (C.z j') / ι (C.z j) + 1‖ < 1)
    (hm : (C.P1.cols petA ∩ C.P2.cols petA).card = 1)
    (hA1 : ∀ j ∈ C.P1.cols petA, ∀ j' ∈ C.P1.cols petA, C.β j = C.β j')
    (huc : ∃ j ∈ C.P1.cols petA, vmax C.zv ≤ C.β j + C.P1.par) :
    (C.P1.rows petA = C.P3.rows petA ∨ C.P1.rows petA = C.P3.rows petD) ∧
      C.P2.rows petA ⊆ C.P3.cols petG := by
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have tD : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hD j
    simpa only [s5c_mem_cols] using this
  have hβlt : ∀ j, C.P1.τ j ∉ petD → C.β j < vmax C.zv := fun j hj => by
    refine lt_of_le_of_ne (C.β_le_vmax j) fun e => ?_
    have : j ∈ highSet C.zv := s5c2_mem_highSet.2 e
    rw [hT] at this
    exact hj (s5c_mem_cols.1 this)
  obtain ⟨m, hm'⟩ := Finset.card_eq_one.1 hm
  have hmm : m ∈ C.P1.cols petA ∩ C.P2.cols petA := by rw [hm']; exact Finset.mem_singleton_self _
  obtain ⟨mA1, mA2⟩ := Finset.mem_inter.1 hmm
  have uniq : ∀ x, C.P1.τ x ∈ petA → C.P2.τ x ∈ petA → x = m := fun x h1 h2 => by
    have : x ∈ C.P1.cols petA ∩ C.P2.cols petA :=
      Finset.mem_inter.2 ⟨s5c_mem_cols.2 h1, s5c_mem_cols.2 h2⟩
    rw [hm'] at this
    exact Finset.mem_singleton.1 this
  obtain ⟨m2, hm2A, hm2ne⟩ :=
    Finset.exists_mem_ne (by rw [s5c_card_cols_A]; norm_num : 1 < (C.P1.cols petA).card) m
  have mA := s5c_mem_cols.1 mA1
  have mA' := s5c_mem_cols.1 mA2
  have m2A := s5c_mem_cols.1 hm2A
  have m2nA : C.P2.τ m2 ∉ petA := fun h => hm2ne (uniq m2 m2A h)
  have m2nD : C.P2.τ m2 ∉ petD := fun h => s5c2_A_notD m2A ((tD m2).2 h)
  have m2G : C.P2.τ m2 ∈ petG := by
    rcases pet_groups (C.P2.τ m2) with h | h | h
    · exact h
    · exact absurd h m2nA
    · exact absurd h m2nD
  have hA1m : ∀ j, C.P1.τ j ∈ petA → j = m ∨ j = m2 := fun j hj => by
    by_contra hne
    push Not at hne
    exact three_in_two_false (s5c_card_cols_A C.P1) mA1 hm2A (s5c_mem_cols.2 hj)
      hm2ne.symm (Ne.symm hne.1) (Ne.symm hne.2)
  have hβu : C.β m2 = C.β m := hA1 m mA1 m2 hm2A |>.symm
  obtain ⟨j0, hj0A, hj0⟩ := huc
  have hbu : vmax C.zv ≤ C.β m + C.P1.par := by
    rw [hA1 m mA1 j0 hj0A]; exact hj0
  obtain ⟨i, hi⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i', hi'⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hiA : C.P1.σ i ∈ petA := by rw [hi]; decide
  have hi'A : C.P1.σ i' ∈ petA := by rw [hi']; decide
  have hii' : i ≠ i' := s5c2_ne_of hi hi' (by decide)
  have hp : (C.P1.σ i ∈ petA ∧ C.P1.σ i' ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.σ i' ∈ petD) :=
    Or.inl ⟨hiA, hi'A⟩
  have hσ : C.P1.σ i ≠ C.P1.σ i' := by rw [hi, hi']; decide
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  -- the cell `(A, A)`: the highest layer consists only of `m`
  have hAA : ∀ k, C.P2.σ k ∈ petA → C.RowEq i i' k (-1) := by
    intro k hk
    obtain ⟨hH, hmH⟩ := s5c2_top (x := C.term i k) (S := {m}) (a := m)
      (fun j hj => by rw [Finset.mem_singleton.1 hj]) (fun j hj => by
        have hjm : j ≠ m := fun e => hj (by rw [e]; exact Finset.mem_singleton_self _)
        rw [s5c2_vt' C (s5c2_pAA hiA mA) (s5c2_pAA hk mA')]
        by_cases h1 : C.P1.τ j ∈ petA
        · have h2 : C.P2.τ j ∉ petA := fun h2 => hjm (uniq j h1 h2)
          have hj2 : j = m2 := (hA1m j h1).resolve_left hjm
          rw [s5c2_vt' C (s5c2_pAA hiA h1) (s5c2_pA0 hk h2), hj2, hβu]
          linarith
        · by_cases h2 : C.P2.τ j ∈ petA
          · have hjD : C.P1.τ j ∉ petD := fun h => s5c2_A_notD h2 ((tD j).1 h)
            rw [s5c2_vt' C (s5c2_pA0 hiA h1) (s5c2_pAA hk h2)]
            linarith [hβlt j hjD]
          · rw [s5c2_vt' C (s5c2_pA0 hiA h1) (s5c2_pA0 hk h2)]
            linarith [C.β_le_vmax j])
    have hne : C.highF i k ≠ 0 := by
      rw [s5c2_highF_sub C hH, Finset.sum_singleton]
      exact mul_ne_zero (mul_ne_zero (s5c2_highVec_ne (C.term_ne i k) hmH)
        (inv_ne_zero (s5c_coef1_ne C i m))) (inv_ne_zero (s5c_coef2_ne C k m))
    exact s5c2_row_neg_high C hp hσ
      (fun j hj => by rw [Finset.mem_singleton.1 (hH hj)]; exact Or.inl ⟨hiA, mA⟩) hne
  -- the cell `(A, D)`: the highest layer is exactly `A₁`
  have hAD : ∀ k, C.P2.σ k ∈ petD → highSet (C.term i k) ⊆ {m, m2} ∧ m ∈ highSet (C.term i k) := by
    intro k hk
    refine s5c2_top (fun j hj => ?_) (fun j hj => ?_)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with e | e
      · rw [e]
      · rw [e, s5c2_vt' C (s5c2_pAA hiA mA) (s5c2_pD0 hk (s5c2_A_notD mA')),
          s5c2_vt' C (s5c2_pAA hiA m2A) (s5c2_pD0 hk m2nD), hβu]
    · have h1 : C.P1.τ j ∉ petA := fun h => by rcases hA1m j h with e | e <;> simp [e] at hj
      rw [s5c2_vt' C (s5c2_pAA hiA mA) (s5c2_pD0 hk (s5c2_A_notD mA'))]
      by_cases hjD : C.P1.τ j ∈ petD
      · rw [s5c2_vt' C (s5c2_pA0 hiA h1) (s5c2_pDD hk ((tD j).1 hjD))]
        linarith [C.β_le_vmax j]
      · rw [s5c2_vt' C (s5c2_pA0 hiA h1) (s5c2_pD0 hk (fun h => hjD ((tD j).2 h)))]
        linarith [hβlt j hjD]
  have e1 : C.P1.coef i m2 = -1 * C.P1.coef i m := by
    unfold PetPar.coef
    exact s5c2_coef_Ec _ (Or.inl ⟨hiA, mA, m2A⟩) (C.P1.τ.injective.ne hm2ne.symm)
  have FD : ∀ k, C.P2.σ k ∈ petD → C.highF i k = (C.P1.coef i m)⁻¹ *
      (highVec (C.term i k) m * (C.P2.coef k m)⁻¹ - highVec (C.term i k) m2) := by
    intro k hk
    rw [s5c2_highF_sub C (hAD k hk).1, Finset.sum_pair hm2ne.symm, e1,
      show C.P2.coef k m2 = 1 by
        unfold PetPar.coef
        rw [s5c2_coef_symm]
        exact s5c_coef_GD _ m2G hk]
    simp only [mul_inv, inv_neg, inv_one]
    ring
  have hk5D : C.P2.σ k5 ∈ petD := by rw [hk5]; decide
  have hk6D : C.P2.σ k6 ∈ petD := by rw [hk6]; decide
  have t56 : C.term i k6 = C.term i k5 :=
    C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inr ⟨hk6D, hk5D⟩))
  have two : C.highF i k5 ≠ 0 ∨ C.highF i k6 ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨z5, z6⟩ := hno
    rw [FD k5 hk5D] at z5
    rw [FD k6 hk6D, t56] at z6
    have hc0 := inv_ne_zero (s5c_coef1_ne C i m)
    have z5' := (mul_eq_zero.1 z5).resolve_left hc0
    have z6' := (mul_eq_zero.1 z6).resolve_left hc0
    have : highVec (C.term i k5) m * ((C.P2.coef k5 m)⁻¹ - (C.P2.coef k6 m)⁻¹) = 0 := by
      linear_combination z5' - z6'
    rcases mul_eq_zero.1 this with h | h
    · exact s5c2_highVec_ne (C.term_ne i k5) (hAD k5 hk5D).2 h
    · apply s5c_coef_AD_ne C.P2.ρ_cube mA' hk5D hk6D (by rw [hk5, hk6]; decide)
      have := inv_inj.1 (sub_eq_zero.1 h)
      unfold PetPar.coef at this
      rwa [s5c2_coef_symm _ (C.P2.σ k5), s5c2_coef_symm _ (C.P2.σ k6)] at this
  have RD : ∀ k, C.P2.σ k ∈ petD → C.highF i k ≠ 0 → C.RowEq i i' k (-1) := fun k hk hne =>
    s5c2_row_neg_high C hp hσ (fun j hj => by
      have := (hAD k hk).1 hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e <;> rw [e]
      · exact Or.inl ⟨hiA, mA⟩
      · exact Or.inl ⟨hiA, m2A⟩) hne
  obtain ⟨kd, vd, hkd, hkdD, hRd⟩ : ∃ kd, ∃ v : ZMod 7, C.P2.σ kd = v ∧ v ∈ petD ∧
      C.RowEq i i' kd (-1) := by
    rcases two with n | n
    · exact ⟨k5, 5, hk5, by decide, RD k5 hk5D n⟩
    · exact ⟨k6, 6, hk6, by decide, RD k6 hk6D n⟩
  have h3n : kd ≠ k3 := s5c2_ne_of hkd hk3 (fun e => by rw [e] at hkdD; exact absurd hkdD (by decide))
  have h4n : kd ≠ k4 := s5c2_ne_of hkd hk4 (fun e => by rw [e] at hkdD; exact absurd hkdD (by decide))
  have h34 : k3 ≠ k4 := s5c2_ne_of hk3 hk4 (by decide)
  have hT3 : ({k3, k4, kd} : Finset (ZMod 7)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h34, h3n.symm]), Finset.card_pair h4n.symm]
  obtain ⟨hpair, hTG⟩ := C.rowEq_card_three hii' hm1 (T := {k3, k4, kd}) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with e | e | e <;> rw [e]
    · exact hAA k3 (by rw [hk3]; decide)
    · exact hAA k4 (by rw [hk4]; decide)
    · exact hRd) hT3
  have rowsA : ∀ x, x ∈ C.P1.rows petA → x = i ∨ x = i' := fun x hx => by
    rcases s5c2_A_cases _ (s5c_mem_rows.1 hx) with e | e
    · left; exact C.P1.σ.injective (e.trans hi.symm)
    · right; exact C.P1.σ.injective (e.trans hi'.symm)
  refine ⟨?_, fun k hk => ?_⟩
  · have cA := C.P3.card_rows petA
    have cD := C.P3.card_rows petD
    have c2 := s5c_card_rows_A C.P1
    have hA2 : petA.card = 2 := rfl
    have hD2 : petD.card = 2 := rfl
    rcases hpair with ⟨a, b⟩ | ⟨a, b⟩
    · left
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by omega)
      rcases rowsA x hx with rfl | rfl
      · exact a
      · exact b
    · right
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by omega)
      rcases rowsA x hx with rfl | rfl
      · exact a
      · exact b
  · rw [← hTG]
    rcases s5c2_A_cases _ (s5c_mem_rows.1 hk) with e | e
    · rw [C.P2.σ.injective (e.trans hk3.symm)]; simp
    · rw [C.P2.σ.injective (e.trans hk4.symm)]; simp

/-- Equation (2) of §3 of part seven (triples meeting in one point, `A₁ = {l, m} ⊂ G₂`):
`z_l⁰ h'_l + z_m⁰ h'_m = 0`. Two cases according to whether (1) holds: if (1) fails, use the lowest
single term of the cell `(A, A)` and the cell `(G, A)`; if (1) holds, the lowest layer of the cell
`(G, A)` cancels completely, and we take the difference of two columns. -/
theorem seven_eq2 (hD : C.P1.cols petD = C.P2.cols petD) (hT : highSet C.zv = C.P1.cols petD)
    (hopp : ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, j ≠ j' →
      ‖ι (C.z j') / ι (C.z j) + 1‖ < 1)
    (hA1s : C.P1.cols petA ⊆ C.P2.cols petG) (hA2s : C.P2.cols petA ⊆ C.P1.cols petG)
    (hA1 : ∀ j ∈ C.P1.cols petA, ∀ j' ∈ C.P1.cols petA, C.β j = C.β j')
    (huc : ∃ j ∈ C.P1.cols petA, vmax C.zv ≤ C.β j + C.P1.par)
    (hcase : ((∀ j ∈ C.P2.cols petA, ∀ j' ∈ C.P2.cols petA, C.β j = C.β j') ∧
        ∃ j ∈ C.P2.cols petA, vmax C.zv ≤ C.β j + C.P2.par) ∨
      ∀ i ∈ C.P1.rows petG, ∀ k ∈ C.P2.rows petA, C.lowF i k = 0) :
    ∀ l ∈ C.P1.cols petA, ∀ m ∈ C.P1.cols petA, l ≠ m →
      C.hG2 l + red (ι (C.z m) / ι (C.z l)) * C.hG2 m = 0 := by
  intro l hlA1 m hmA1 hlm
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have tD : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hD j
    simpa only [s5c_mem_cols] using this
  have hβlt : ∀ j, C.P1.τ j ∉ petD → C.β j < vmax C.zv := fun j hj => by
    refine lt_of_le_of_ne (C.β_le_vmax j) fun e => ?_
    have : j ∈ highSet C.zv := s5c2_mem_highSet.2 e
    rw [hT] at this
    exact hj (s5c_mem_cols.1 this)
  have hβD : ∀ j, C.P1.τ j ∈ petD → C.β j = vmax C.zv := fun j hj => by
    have : j ∈ highSet C.zv := by rw [hT]; exact s5c_mem_cols.2 hj
    exact (C.β_eq j).trans (s5c2_mem_highSet.1 this)
  have lA := s5c_mem_cols.1 hlA1
  have mA := s5c_mem_cols.1 hmA1
  have lG : C.P2.τ l ∈ petG := s5c_mem_cols.1 (hA1s hlA1)
  have mG : C.P2.τ m ∈ petG := s5c_mem_cols.1 (hA1s hmA1)
  have hA1' : ∀ j, C.P1.τ j ∈ petA → j = l ∨ j = m := fun j hj => by
    by_contra hne
    push Not at hne
    exact three_in_two_false (s5c_card_cols_A C.P1) hlA1 hmA1 (s5c_mem_cols.2 hj) hlm
      (Ne.symm hne.1) (Ne.symm hne.2)
  have hβlm : C.β m = C.β l := hA1 l hlA1 m hmA1 |>.symm
  have hbu : vmax C.zv ≤ C.β l + C.P1.par := by
    obtain ⟨j0, hj0A, hj0⟩ := huc
    rw [hA1 l hlA1 j0 hj0A]; exact hj0
  have hul : C.β l < vmax C.zv := hβlt l (s5c2_A_notD lA)
  -- `A₂ = {p, q}` and the common point `x0`
  obtain ⟨p, hp⟩ : ∃ a, C.P2.τ a = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨q, hq⟩ : ∃ a, C.P2.τ a = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have pA : C.P2.τ p ∈ petA := by rw [hp]; decide
  have qA : C.P2.τ q ∈ petA := by rw [hq]; decide
  have pG : C.P1.τ p ∈ petG := s5c_mem_cols.1 (hA2s (s5c_mem_cols.2 pA))
  have qG : C.P1.τ q ∈ petG := s5c_mem_cols.1 (hA2s (s5c_mem_cols.2 qA))
  have pq : p ≠ q := fun e => by rw [e, hq] at hp; exact absurd hp (by decide)
  obtain ⟨x0, hx0G, hx0p, hx0q⟩ := s5c_third (s5c_card_cols_G C.P1) (s5c_mem_cols.2 pG)
    (s5c_mem_cols.2 qG) pq
  have x0G := s5c_mem_cols.1 hx0G
  have x0nA : C.P2.τ x0 ∉ petA := fun h => by
    rcases s5c2_A_cases _ h with e | e
    · exact hx0p (C.P2.τ.injective (e.trans hp.symm))
    · exact hx0q (C.P2.τ.injective (e.trans hq.symm))
  have x0G' : C.P2.τ x0 ∈ petG := by
    rcases pet_groups (C.P2.τ x0) with h | h | h
    · exact h
    · exact absurd h x0nA
    · exact absurd ((tD x0).2 h) (s5c2_G_notD x0G)
  have hG1 : C.P1.cols petG = {x0, p, q} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact hx0G
      · exact s5c_mem_cols.2 pG
      · exact s5c_mem_cols.2 qG
    · rw [s5c_card_cols_G, Finset.card_insert_of_notMem (by simp [hx0p, hx0q]),
        Finset.card_pair pq]
  have hβx0 : C.β x0 < vmax C.zv := hβlt x0 (s5c2_G_notD x0G)
  -- the five points are distinct, and the remaining points lie in `D`
  have nlx : l ≠ x0 := fun e => s5c2_G_notA x0G (e ▸ lA)
  have nmx : m ≠ x0 := fun e => s5c2_G_notA x0G (e ▸ mA)
  have nlp : l ≠ p := fun e => s5c2_G_notA pG (e ▸ lA)
  have nmp : m ≠ p := fun e => s5c2_G_notA pG (e ▸ mA)
  have nlq : l ≠ q := fun e => s5c2_G_notA qG (e ▸ lA)
  have nmq : m ≠ q := fun e => s5c2_G_notA qG (e ▸ mA)
  have cls : ∀ j, j ∉ ({l, m, x0, p, q} : Finset (ZMod 7)) → C.P1.τ j ∈ petD := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases pet_groups (C.P1.τ j) with g | g | g
    · have hjG : j ∈ C.P1.cols petG := s5c_mem_cols.2 g
      rw [hG1] at hjG
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjG
      rcases hjG with e | e | e
      · exact absurd e hj.2.2.1
      · exact absurd e hj.2.2.2.1
      · exact absurd e hj.2.2.2.2
    · rcases hA1' j g with e | e
      · exact absurd e hj.1
      · exact absurd e hj.2.1
    · exact g
  -- rows and columns
  obtain ⟨y0, hy0⟩ : ∃ i, C.P1.σ i = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨y1, hy1⟩ : ∃ i, C.P1.σ i = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨y2, hy2⟩ : ∃ i, C.P1.σ i = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i3, hi3⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i4, hi4⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k3, hk3⟩ : ∃ k, C.P2.σ k = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k4, hk4⟩ : ∃ k, C.P2.σ k = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have k3A : C.P2.σ k3 ∈ petA := by rw [hk3]; decide
  have k4A : C.P2.σ k4 ∈ petA := by rw [hk4]; decide
  have hk34 : k3 ≠ k4 := s5c2_ne_of hk3 hk4 (by decide)
  have one0 : (1 : k7) ≠ 0 := one_ne_zero
  -- the coefficients of the `A` rows of the second table on the `G` columns
  have c2G : ∀ k j, C.P2.σ k ∈ petA → C.P2.τ j ∈ petG → C.P2.coef k j = C.hG2 j := by
    intro k j hk hj
    unfold PetPar.coef hG2
    rw [s5c2_coef_pairG _ (Or.inl ⟨(by decide : (3 : ZMod 7) ∈ petA), hk⟩) hj, one_mul]
  -- the coefficients of the `G` rows of the first table on the `A` columns
  have c1A : ∀ x j, C.P1.σ x ∈ petG → C.P1.τ j ∈ petA →
      C.P1.coef x j = petCoef C.P1.ρ (C.P1.σ x) 3 := by
    intro x j hx hj
    unfold PetPar.coef
    rw [s5c2_coef_symm _ _ (C.P1.τ j), s5c2_coef_symm _ _ 3,
      s5c2_coef_pairG _ (Or.inl ⟨(by decide : (3 : ZMod 7) ∈ petA), hj⟩) hx, one_mul]
  have pl1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ l) = patZ (C.P1.σ x) (C.P1.τ m) := fun x =>
    s5c2_patZ_col (Or.inl ⟨lA, mA⟩)
  have pl2 : ∀ k, patZ (C.P2.σ k) (C.P2.τ l) = patZ (C.P2.σ k) (C.P2.τ m) := fun k =>
    s5c2_patZ_col (Or.inr (Or.inr ⟨lG, mG⟩))
  -- source of the conclusion: `l, m` both lie in the lowest layer of the cell `(G, A)`, and their
  -- weighted sum vanishes
  have fin : ∀ x k, l ∈ lowSet (C.term x k) → m ∈ lowSet (C.term x k) →
      lowVec (C.term x k) l * C.hG2 l + lowVec (C.term x k) m * C.hG2 m = 0 →
      C.hG2 l + red (ι (C.z m) / ι (C.z l)) * C.hG2 m = 0 := by
    intro x k h1 h2 h0
    rw [s5c2_lowVec_ratio (C.term_ne x k) h1 h2, s5c2_term_div C (pl1 x).symm (pl2 k).symm] at h0
    have hl0 := s5c2_lowVec_ne (C.term_ne x k) h1
    have : lowVec (C.term x k) l * (C.hG2 l + red (C.zv m / C.zv l) * C.hG2 m) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left hl0
  -- the valuations of the terms in the cell `(G, A)`
  have vGA : ∀ x k j, C.P1.σ x ∈ petG → C.P2.σ k ∈ petA → val (C.term x k j) =
      C.β j + C.P2.par * (patZ (C.P2.σ k) (C.P2.τ j) : ℝ) := fun x k j hx hk => by
    rw [C.val_term, s5c2_pG0 hx]; ring
  have S5 : ∀ x k, C.P1.σ x ∈ petG → C.P2.σ k ∈ petA →
      lowSet (C.term x k) ⊆ {l, m, x0, p, q} := by
    intro x k hx hk
    refine s5c2_lowSet_sub fun j hj => ⟨l, ?_⟩
    have hjD := cls j hj
    rw [vGA x k j hx hk, vGA x k l hx hk, s5c2_pA0 hk (s5c2_G_notA lG),
      s5c2_pA0 hk (s5c2_D_notA ((tD j).1 hjD)), hβD j hjD]
    linarith
  have n5 : l ∉ ({m, x0, p, q} : Finset (ZMod 7)) ∧ m ∉ ({x0, p, q} : Finset (ZMod 7)) ∧
      x0 ∉ ({p, q} : Finset (ZMod 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hlm, nlx, nlp, nlq⟩, ⟨nmx, nmp, nmq⟩, hx0p, hx0q⟩
  have LGA : ∀ x k, C.P1.σ x ∈ petG → C.P2.σ k ∈ petA → C.lowF x k =
      (lowVec (C.term x k) l * C.hG2 l + lowVec (C.term x k) m * C.hG2 m) *
          petCoef C.P1.ρ (C.P1.σ x) 3 +
        lowVec (C.term x k) x0 * C.P1.coef x x0 * C.hG2 x0 +
        (lowVec (C.term x k) p * C.P1.coef x p * C.P2.coef k p +
          lowVec (C.term x k) q * C.P1.coef x q * C.P2.coef k q) := by
    intro x k hx hk
    rw [s5c2_lowF_sub C (S5 x k hx hk), Finset.sum_insert n5.1, Finset.sum_insert n5.2.1,
      Finset.sum_insert n5.2.2, Finset.sum_pair pq, c1A x l hx lA, c1A x m hx mA,
      c2G k l hk lG, c2G k m hk mG, c2G k x0 hk x0G']
    ring
  -- the rows of `G`
  have Y0 : C.P1.σ y0 ∈ petG := by rw [hy0]; decide
  have Y1 : C.P1.σ y1 ∈ petG := by rw [hy1]; decide
  have Y2 : C.P1.σ y2 ∈ petG := by rw [hy2]; decide
  have tGA : ∀ x k, C.P1.σ x ∈ petG → C.P2.σ k ∈ petA → C.term x k = C.term y0 k3 :=
    fun x k hx hk => C.term_congr (Or.inl ⟨hx, Y0⟩) (Or.inr (Or.inl ⟨hk, k3A⟩))
  set T := C.term y0 k3 with hT'
  rcases hcase with ⟨hA2c, j1, hj1A, hj1⟩ | hzero
  · -- (1) fails: the lowest single term of the cell `(A, A)` gives column ratio one twice
    have hβA2 : ∀ j, C.P2.τ j ∈ petA → vmax C.zv ≤ C.β j + C.P2.par := fun j hj => by
      rw [hA2c j (s5c_mem_cols.2 hj) j1 hj1A]; exact hj1
    have colAA : ∀ i, C.P1.σ i ∈ petA → C.ColEq i k3 k4 1 := by
      intro i hi
      obtain ⟨hL, hx0L⟩ := s5c2_bot (x := C.term i k3) (S := {x0}) (a := x0)
        (fun j hj => by rw [Finset.mem_singleton.1 hj]) (fun j hj => by
          have hjx : j ≠ x0 := fun e => hj (by rw [e]; exact Finset.mem_singleton_self _)
          rw [s5c2_vt' C (s5c2_pA0 hi (s5c2_G_notA x0G)) (s5c2_pA0 k3A x0nA)]
          rcases pet_groups (C.P1.τ j) with g | g | g
          · by_cases g2 : C.P2.τ j ∈ petA
            · rw [s5c2_vt' C (s5c2_pA0 hi (s5c2_G_notA g)) (s5c2_pAA k3A g2)]
              linarith [hβA2 j g2]
            · have hjG : j ∈ C.P1.cols petG := s5c_mem_cols.2 g
              rw [hG1] at hjG
              simp only [Finset.mem_insert, Finset.mem_singleton] at hjG
              rcases hjG with e | e | e
              · exact absurd e hjx
              · exact absurd (e ▸ pA) g2
              · exact absurd (e ▸ qA) g2
          · rw [s5c2_vt' C (s5c2_pAA hi g) (s5c2_pA0 k3A (s5c2_G_notA (by
              rcases hA1' j g with e | e <;> rw [e] <;> assumption)))]
            rcases hA1' j g with e | e <;> rw [e]
            · linarith
            · rw [hβlm]; linarith
          · rw [s5c2_vt' C (s5c2_pA0 hi (s5c2_D_notA g)) (s5c2_pA0 k3A (s5c2_D_notA ((tD j).1 g))),
              hβD j g]
            linarith)
      have ht : C.term i k3 = C.term i k4 :=
        C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inl ⟨k3A, k4A⟩))
      have l3 : C.lowF i k3 = lowVec (C.term i k3) x0 * C.P1.coef i x0 * C.hG2 x0 := by
        rw [s5c2_lowF_sub C hL, Finset.sum_singleton, c2G k3 x0 k3A x0G']
      have l4 : C.lowF i k4 = lowVec (C.term i k3) x0 * C.P1.coef i x0 * C.hG2 x0 := by
        rw [s5c2_lowF_sub C (S := {x0}) (by rw [← ht]; exact hL), Finset.sum_singleton,
          c2G k4 x0 k4A x0G', ← ht]
      have := C.colEq_of_low ht (by
        rw [l3]
        exact mul_ne_zero (mul_ne_zero (s5c2_lowVec_ne (C.term_ne i k3) hx0L)
          (s5c_coef1_ne C i x0)) (s5c_petCoef_ne C.P2.ρ_cube _ _)) one0
        (by rw [l3, l4, one_mul])
      rwa [inv_one] at this
    have cA3 := colAA i3 (by rw [hi3]; decide)
    have cA4 := colAA i4 (by rw [hi4]; decide)
    have colG : ∀ x, C.P1.σ x ∈ petG → C.lowF x k3 ≠ 0 → C.ColEq x k3 k4 1 := by
      intro x hx hne
      have ht : C.term x k3 = C.term x k4 :=
        C.term_congr (s5c_sameGrp_refl _) (Or.inr (Or.inl ⟨k3A, k4A⟩))
      have hlow : ∀ j ∈ lowSet (C.term x k3), C.P2.coef k4 j = 1 * C.P2.coef k3 j := by
        intro j hj
        have hj5 := S5 x k3 hx k3A hj
        have hjp : j ≠ p ∧ j ≠ q := by
          constructor <;> intro e <;> subst e <;> {
            have v := s5c2_mem_lowSet.1 hj
            have vl := vmin_le_val (C.term x k3) l
            rw [vGA x k3 _ hx k3A, s5c2_pAA k3A (by assumption)] at v
            rw [vGA x k3 l hx k3A, s5c2_pA0 k3A (s5c2_G_notA lG)] at vl
            first
            | (rw [hA2c _ (s5c_mem_cols.2 pA) j1 hj1A] at v; linarith)
            | (rw [hA2c _ (s5c_mem_cols.2 qA) j1 hj1A] at v; linarith) }
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj5
        have hjG : C.P2.τ j ∈ petG := by
          rcases hj5 with e | e | e | e | e
          · rw [e]; exact lG
          · rw [e]; exact mG
          · rw [e]; exact x0G'
          · exact absurd e hjp.1
          · exact absurd e hjp.2
        rw [c2G k4 j k4A hjG, c2G k3 j k3A hjG, one_mul]
      have := s5c2_colEq_low C ht one0 hlow hne
      rwa [inv_one] at this
    by_cases hxu : C.β x0 ≤ C.β l
    · -- the common point lies in the lowest layer: column ratio one on at least two rows
      have hx0L : x0 ∈ lowSet T := by
        refine s5c2_mem_lowSet_of fun j => ?_
        rw [hT', vGA y0 k3 x0 Y0 k3A, vGA y0 k3 j Y0 k3A, s5c2_pA0 k3A x0nA]
        by_cases hj5 : j ∈ ({l, m, x0, p, q} : Finset (ZMod 7))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hj5
          rcases hj5 with e | e | e | e | e <;> rw [e]
          · rw [s5c2_pA0 k3A (s5c2_G_notA lG)]; linarith
          · rw [s5c2_pA0 k3A (s5c2_G_notA mG), hβlm]; linarith
          · rw [s5c2_pA0 k3A x0nA]
          · rw [s5c2_pAA k3A pA, hA2c p (s5c_mem_cols.2 pA) j1 hj1A]; linarith
          · rw [s5c2_pAA k3A qA, hA2c q (s5c_mem_cols.2 qA) j1 hj1A]; linarith
        · have hjD := cls j hj5
          rw [s5c2_pA0 k3A (s5c2_D_notA ((tD j).1 hjD)), hβD j hjD]; linarith
      have hpq0 : lowVec T p = 0 ∧ lowVec T q = 0 := by
        constructor <;> refine s5c2_lowVec_zero (C.term_ne y0 k3) fun h => ?_ <;>
          have v := s5c2_mem_lowSet.1 h <;> have vx := s5c2_mem_lowSet.1 hx0L
        · rw [vGA y0 k3 p Y0 k3A, s5c2_pAA k3A pA, hA2c p (s5c_mem_cols.2 pA) j1 hj1A] at v
          rw [hT', vGA y0 k3 x0 Y0 k3A, s5c2_pA0 k3A x0nA] at vx
          linarith
        · rw [vGA y0 k3 q Y0 k3A, s5c2_pAA k3A qA, hA2c q (s5c_mem_cols.2 qA) j1 hj1A] at v
          rw [hT', vGA y0 k3 x0 Y0 k3A, s5c2_pA0 k3A x0nA] at vx
          linarith
      have F : ∀ x, C.P1.σ x ∈ petG → C.lowF x k3 =
          (lowVec T l * C.hG2 l + lowVec T m * C.hG2 m) * petCoef C.P1.ρ (C.P1.σ x) 3 +
            lowVec T x0 * C.P1.coef x x0 * C.hG2 x0 := fun x hx => by
        rw [LGA x k3 hx k3A, tGA x k3 hx k3A, hpq0.1, hpq0.2]; ring
      have hα : lowVec T x0 * C.hG2 x0 ≠ 0 :=
        mul_ne_zero (s5c2_lowVec_ne (C.term_ne y0 k3) hx0L) (s5c_petCoef_ne C.P2.ρ_cube _ _)
      have twoR : ∀ x x', C.P1.σ x ∈ petG → C.P1.σ x' ∈ petG → C.P1.σ x ≠ C.P1.σ x' →
          C.lowF x k3 ≠ 0 ∨ C.lowF x' k3 ≠ 0 := by
        intro x x' hx hx' hxx
        by_contra hno
        push Not at hno
        obtain ⟨z1, z2⟩ := hno
        rw [F x hx] at z1
        rw [F x' hx'] at z2
        have hF7 := s5c2_F7 C.P1.ρ_cube x0G hx hx' hxx
        apply hF7
        unfold PetPar.coef at z1 z2
        rw [s5c2_coef_symm _ (C.P1.σ x) (C.P1.τ x0), s5c2_coef_symm _ (C.P1.σ x) 3] at z1
        rw [s5c2_coef_symm _ (C.P1.σ x') (C.P1.τ x0), s5c2_coef_symm _ (C.P1.σ x') 3] at z2
        have : lowVec T x0 * C.hG2 x0 * (petCoef C.P1.ρ (C.P1.τ x0) (C.P1.σ x) *
            petCoef C.P1.ρ 3 (C.P1.σ x') - petCoef C.P1.ρ (C.P1.τ x0) (C.P1.σ x') *
            petCoef C.P1.ρ 3 (C.P1.σ x)) = 0 := by
          linear_combination petCoef C.P1.ρ 3 (C.P1.σ x') * z1 -
            petCoef C.P1.ρ 3 (C.P1.σ x) * z2
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hα)
      exfalso
      rcases twoR y0 y1 Y0 Y1 (by rw [hy0, hy1]; decide) with n0 | n1
      · rcases twoR y1 y2 Y1 Y2 (by rw [hy1, hy2]; decide) with n1 | n2
        · exact C.s5c2_four_col_σ hk34 one0 hi3 hi4 hy0 hy1 (by decide) cA3 cA4
            (colG y0 Y0 n0) (colG y1 Y1 n1)
        · exact C.s5c2_four_col_σ hk34 one0 hi3 hi4 hy0 hy2 (by decide) cA3 cA4
            (colG y0 Y0 n0) (colG y2 Y2 n2)
      · rcases twoR y0 y2 Y0 Y2 (by rw [hy0, hy2]; decide) with n0 | n2
        · exact C.s5c2_four_col_σ hk34 one0 hi3 hi4 hy0 hy1 (by decide) cA3 cA4
            (colG y0 Y0 n0) (colG y1 Y1 n1)
        · exact C.s5c2_four_col_σ hk34 one0 hi3 hi4 hy1 hy2 (by decide) cA3 cA4
            (colG y1 Y1 n1) (colG y2 Y2 n2)
    · -- the common point lies above `u`: the lowest layer is exactly `A₁`
      push Not at hxu
      have vl : val (T l) = C.β l := by
        rw [hT', vGA y0 k3 l Y0 k3A, s5c2_pA0 k3A (s5c2_G_notA lG)]; ring
      obtain ⟨hL, hlL⟩ := s5c2_bot (x := T) (S := {l, m}) (a := l)
        (fun j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with e | e
          · rw [e]
          · rw [e, vl, hT', vGA y0 k3 m Y0 k3A, s5c2_pA0 k3A (s5c2_G_notA mG), hβlm]; linarith)
        (fun j hj => by
          rw [vl, hT', vGA y0 k3 j Y0 k3A]
          by_cases hj5 : j ∈ ({l, m, x0, p, q} : Finset (ZMod 7))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hj5
            rcases hj5 with e | e | e | e | e
            · rw [e] at hj; simp at hj
            · rw [e] at hj; simp at hj
            · rw [e, s5c2_pA0 k3A x0nA]; linarith
            · rw [e, s5c2_pAA k3A pA, hA2c p (s5c_mem_cols.2 pA) j1 hj1A]; linarith
            · rw [e, s5c2_pAA k3A qA, hA2c q (s5c_mem_cols.2 qA) j1 hj1A]; linarith
          · have hjD := cls j hj5
            rw [s5c2_pA0 k3A (s5c2_D_notA ((tD j).1 hjD)), hβD j hjD]; linarith)
      have hmL : m ∈ lowSet T := s5c2_mem_lowSet.2 (by
        rw [hT', vGA y0 k3 m Y0 k3A, s5c2_pA0 k3A (s5c2_G_notA mG), hβlm, ← s5c2_mem_lowSet.1 hlL,
          vl]; ring)
      by_contra hS
      apply hS
      refine fin y0 k3 hlL hmL ?_
      by_contra hS'
      have l0 : ∀ x, C.P1.σ x ∈ petG → C.lowF x k3 ≠ 0 := by
        intro x hx
        have hLx : lowSet (C.term x k3) ⊆ {l, m} := by rw [tGA x k3 hx k3A]; exact hL
        rw [s5c2_lowF_sub C hLx, Finset.sum_pair hlm, tGA x k3 hx k3A, c1A x l hx lA,
          c1A x m hx mA, c2G k3 l k3A lG, c2G k3 m k3A mG]
        have hne := s5c_petCoef_ne C.P1.ρ_cube (C.P1.σ x) 3
        intro hz
        apply hS'
        have : (lowVec T l * C.hG2 l + lowVec T m * C.hG2 m) * petCoef C.P1.ρ (C.P1.σ x) 3 = 0 := by
          linear_combination hz
        exact (mul_eq_zero.1 this).resolve_right hne
      exact C.s5c2_four_col_σ hk34 one0 hi3 hi4 hy0 hy1 (by decide) cA3 cA4
        (colG y0 Y0 (l0 y0 Y0)) (colG y1 Y1 (l0 y1 Y1))
  · -- (1) holds: the lowest layer of the cell `(G, A)` cancels completely
    have z : ∀ x, C.P1.σ x ∈ petG → ∀ k, C.P2.σ k ∈ petA → C.lowF x k = 0 := fun x hx k hk =>
      hzero x (s5c_mem_rows.2 hx) k (s5c_mem_rows.2 hk)
    have c4p : C.P2.coef k4 p = -1 * C.P2.coef k3 p := by
      unfold PetPar.coef; exact s5c2_coef_E _ (Or.inl ⟨k3A, k4A, pA⟩) (by rw [hk3, hk4]; decide)
    have c4q : C.P2.coef k4 q = -1 * C.P2.coef k3 q := by
      unfold PetPar.coef; exact s5c2_coef_E _ (Or.inl ⟨k3A, k4A, qA⟩) (by rw [hk3, hk4]; decide)
    -- in the difference of the two columns only `p, q` remain
    have hdiff : ∀ x, C.P1.σ x ∈ petG →
        lowVec T p * C.P2.coef k3 p * C.P1.coef x p + lowVec T q * C.P2.coef k3 q * C.P1.coef x q
          = 0 := by
      intro x hx
      have e3 := LGA x k3 hx k3A
      have e4 := LGA x k4 hx k4A
      rw [z x hx k3 k3A, tGA x k3 hx k3A] at e3
      rw [z x hx k4 k4A, tGA x k4 hx k4A, c4p, c4q] at e4
      have h2 : (2 : k7) * (lowVec T p * C.P2.coef k3 p * C.P1.coef x p +
          lowVec T q * C.P2.coef k3 q * C.P1.coef x q) = 0 := by
        linear_combination e4 - e3
      exact (mul_eq_zero.1 h2).resolve_left s5c_k7_two_ne'
    have hmin := s5c_minor C.P1.ρ_cube (b1 := C.P1.τ p) (b2 := C.P1.τ q) (g := 0) (g' := 1)
      (by rcases s5c_G_cases _ pG with e | e | e <;> rw [e] <;> decide)
      (by rcases s5c_G_cases _ qG with e | e | e <;> rw [e] <;> decide)
      (C.P1.τ.injective.ne pq) (by decide) (by decide) (by decide)
    have d0 := hdiff y0 Y0
    have d1 := hdiff y1 Y1
    unfold PetPar.coef at d0 d1
    rw [hy0] at d0
    rw [hy1] at d1
    have hp0 : lowVec T p * C.P2.coef k3 p = 0 := by
      have : lowVec T p * C.P2.coef k3 p * (petCoef C.P1.ρ 0 (C.P1.τ p) * petCoef C.P1.ρ 1 (C.P1.τ q) -
          petCoef C.P1.ρ 0 (C.P1.τ q) * petCoef C.P1.ρ 1 (C.P1.τ p)) = 0 := by
        unfold PetPar.coef
        linear_combination petCoef C.P1.ρ 1 (C.P1.τ q) * d0 - petCoef C.P1.ρ 0 (C.P1.τ q) * d1
      exact (mul_eq_zero.1 this).resolve_right hmin
    have hq0 : lowVec T q * C.P2.coef k3 q = 0 := by
      have : lowVec T q * C.P2.coef k3 q * (petCoef C.P1.ρ 0 (C.P1.τ p) * petCoef C.P1.ρ 1 (C.P1.τ q) -
          petCoef C.P1.ρ 0 (C.P1.τ q) * petCoef C.P1.ρ 1 (C.P1.τ p)) = 0 := by
        unfold PetPar.coef
        linear_combination petCoef C.P1.ρ 0 (C.P1.τ p) * d1 - petCoef C.P1.ρ 1 (C.P1.τ p) * d0
      exact (mul_eq_zero.1 this).resolve_right hmin
    have lp : lowVec T p = 0 := (mul_eq_zero.1 hp0).resolve_right (s5c_coef2_ne C k3 p)
    have lq : lowVec T q = 0 := (mul_eq_zero.1 hq0).resolve_right (s5c_coef2_ne C k3 q)
    -- what remains is `x0` and `A₁`
    have hrest : ∀ x, C.P1.σ x ∈ petG →
        (lowVec T l * C.hG2 l + lowVec T m * C.hG2 m) * petCoef C.P1.ρ (C.P1.σ x) 3 +
          lowVec T x0 * C.hG2 x0 * petCoef C.P1.ρ (C.P1.σ x) (C.P1.τ x0) = 0 := by
      intro x hx
      have e3 := LGA x k3 hx k3A
      rw [z x hx k3 k3A, tGA x k3 hx k3A, lp, lq] at e3
      unfold PetPar.coef at e3
      linear_combination -e3
    have hmin2 := s5c_minor C.P1.ρ_cube (b1 := 3) (b2 := C.P1.τ x0) (g := 0) (g' := 1)
      (by decide) (by rcases s5c_G_cases _ x0G with e | e | e <;> rw [e] <;> decide)
      (fun e => s5c2_G_notA x0G (e ▸ (by decide : (3 : ZMod 7) ∈ petA))) (by decide) (by decide)
      (by decide)
    have r0 := hrest y0 Y0
    have r1 := hrest y1 Y1
    rw [hy0] at r0
    rw [hy1] at r1
    have hS0 : lowVec T l * C.hG2 l + lowVec T m * C.hG2 m = 0 := by
      have : (lowVec T l * C.hG2 l + lowVec T m * C.hG2 m) *
          (petCoef C.P1.ρ 0 3 * petCoef C.P1.ρ 1 (C.P1.τ x0) -
            petCoef C.P1.ρ 0 (C.P1.τ x0) * petCoef C.P1.ρ 1 3) = 0 := by
        linear_combination petCoef C.P1.ρ 1 (C.P1.τ x0) * r0 - petCoef C.P1.ρ 0 (C.P1.τ x0) * r1
      exact (mul_eq_zero.1 this).resolve_right hmin2
    have hx00 : lowVec T x0 * C.hG2 x0 = 0 := by
      have : lowVec T x0 * C.hG2 x0 * (petCoef C.P1.ρ 0 3 * petCoef C.P1.ρ 1 (C.P1.τ x0) -
          petCoef C.P1.ρ 0 (C.P1.τ x0) * petCoef C.P1.ρ 1 3) = 0 := by
        linear_combination petCoef C.P1.ρ 0 3 * r1 - petCoef C.P1.ρ 1 3 * r0
      exact (mul_eq_zero.1 this).resolve_right hmin2
    have lx : lowVec T x0 = 0 := (mul_eq_zero.1 hx00).resolve_right (s5c_petCoef_ne C.P2.ρ_cube _ _)
    -- `l, m` both lie in the lowest layer
    have hLT : lowSet T ⊆ {l, m} := by
      intro j hj
      have h5 := S5 y0 k3 Y0 k3A hj
      have hv := s5c2_lowVec_ne (C.term_ne y0 k3) hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
      rcases h5 with e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · rw [e] at hv; exact absurd lx hv
      · rw [e] at hv; exact absurd lp hv
      · rw [e] at hv; exact absurd lq hv
    have both : l ∈ lowSet T ∧ m ∈ lowSet T := by
      rcases s5c2_pair_low_ne (C.term_ne y0 k3) hLT with h | h
      · have hm' : lowVec T m ≠ 0 := fun e => by
          rw [e, zero_mul, add_zero] at hS0
          exact mul_ne_zero h (s5c_petCoef_ne C.P2.ρ_cube _ _) hS0
        exact ⟨s5c2_mem_lowSet_of_ne (C.term_ne y0 k3) h, s5c2_mem_lowSet_of_ne (C.term_ne y0 k3) hm'⟩
      · have hl' : lowVec T l ≠ 0 := fun e => by
          rw [e, zero_mul, zero_add] at hS0
          exact mul_ne_zero h (s5c_petCoef_ne C.P2.ρ_cube _ _) hS0
        exact ⟨s5c2_mem_lowSet_of_ne (C.term_ne y0 k3) hl', s5c2_mem_lowSet_of_ne (C.term_ne y0 k3) h⟩
    exact fin y0 k3 both.1 both.2 hS0

/-- End of §3 of part seven: in the cell `(A, D)` the highest support is exactly `A₁`. By (2) and
`h'_l/h'_m ≠ -1` we have `z_l ≠ z_m`, so both columns are nonzero with row ratio `-1`. In the cell
`(A, G)` the three values `h'_l/M'_{lk} + h'_m/M'_{mk}` are pairwise distinct (a permutation of
`0, 4, 5` for `ρ' = 4` and of `0, 6, 3` for `ρ' = 2`), so the row ratio `-1` occurs at least four
times, a contradiction. -/
theorem seven_meet_one_false (hD : C.P1.cols petD = C.P2.cols petD)
    (hT : highSet C.zv = C.P1.cols petD)
    (hopp : ∀ j ∈ C.P1.cols petD, ∀ j' ∈ C.P1.cols petD, j ≠ j' →
      ‖ι (C.z j') / ι (C.z j) + 1‖ < 1)
    (hA1s : C.P1.cols petA ⊆ C.P2.cols petG) (hA2s : C.P2.cols petA ⊆ C.P1.cols petG)
    (hA1 : ∀ j ∈ C.P1.cols petA, ∀ j' ∈ C.P1.cols petA, C.β j = C.β j')
    (huc : ∃ j ∈ C.P1.cols petA, vmax C.zv ≤ C.β j + C.P1.par)
    (h2 : ∀ l ∈ C.P1.cols petA, ∀ m ∈ C.P1.cols petA, l ≠ m →
      C.hG2 l + red (ι (C.z m) / ι (C.z l)) * C.hG2 m = 0) : False := by
  have hc1 : 0 < C.P1.par := C.P1.hval
  have hc2 : 0 < C.P2.par := C.P2.hval
  have tD : ∀ j, C.P1.τ j ∈ petD ↔ C.P2.τ j ∈ petD := fun j => by
    have := Finset.ext_iff.1 hD j
    simpa only [s5c_mem_cols] using this
  obtain ⟨l, hl⟩ : ∃ a, C.P1.τ a = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨m, hm⟩ : ∃ a, C.P1.τ a = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨d1, hd1⟩ : ∃ a, C.P1.τ a = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨d2, hd2⟩ : ∃ a, C.P1.τ a = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have lA : C.P1.τ l ∈ petA := by rw [hl]; decide
  have mA : C.P1.τ m ∈ petA := by rw [hm]; decide
  have d1D : C.P1.τ d1 ∈ petD := by rw [hd1]; decide
  have d2D : C.P1.τ d2 ∈ petD := by rw [hd2]; decide
  have lG : C.P2.τ l ∈ petG := s5c_mem_cols.1 (hA1s (s5c_mem_cols.2 lA))
  have mG : C.P2.τ m ∈ petG := s5c_mem_cols.1 (hA1s (s5c_mem_cols.2 mA))
  have d1D' := (tD d1).1 d1D
  have d2D' := (tD d2).1 d2D
  have lm : l ≠ m := fun e => by rw [e, hm] at hl; exact absurd hl (by decide)
  have d12 : d1 ≠ d2 := fun e => by rw [e, hd2] at hd1; exact absurd hd1 (by decide)
  have hA1' : ∀ j, C.P1.τ j ∈ petA → j = l ∨ j = m := fun j hj => by
    rcases s5c2_A_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans hl.symm)
    · right; exact C.P1.τ.injective (e.trans hm.symm)
  have hD1 : ∀ j, C.P1.τ j ∈ petD → j = d1 ∨ j = d2 := fun j hj => by
    rcases s5c2_D_cases _ hj with e | e
    · left; exact C.P1.τ.injective (e.trans hd1.symm)
    · right; exact C.P1.τ.injective (e.trans hd2.symm)
  have hβD : ∀ j, C.P1.τ j ∈ petD → C.β j = vmax C.zv := fun j hj => by
    have : j ∈ highSet C.zv := by rw [hT]; exact s5c_mem_cols.2 hj
    exact (C.β_eq j).trans (s5c2_mem_highSet.1 this)
  have hβlt : ∀ j, C.P1.τ j ∉ petD → C.β j < vmax C.zv := fun j hj => by
    refine lt_of_le_of_ne (C.β_le_vmax j) fun e => ?_
    have : j ∈ highSet C.zv := s5c2_mem_highSet.2 e
    rw [hT] at this
    exact hj (s5c_mem_cols.1 this)
  have hβlm : C.β m = C.β l := hA1 l (s5c_mem_cols.2 lA) m (s5c_mem_cols.2 mA) |>.symm
  have hbu : vmax C.zv ≤ C.β l + C.P1.par := by
    obtain ⟨j0, hj0A, hj0⟩ := huc
    rw [hA1 l (s5c_mem_cols.2 lA) j0 hj0A]; exact hj0
  have hrd : red (C.zv d1 / C.zv d2) = -1 :=
    (s5c2_red_of_opp (hopp d2 (s5c_mem_cols.2 d2D) d1 (s5c_mem_cols.2 d1D) d12.symm)).2
  -- `r = red (z_m / z_l)`
  have hn : ‖C.zv m / C.zv l‖ = 1 :=
    (s5c_norm_one_iff_val (C.zv_ne m) (C.zv_ne l)).2 (by rw [← C.β_eq, ← C.β_eq, hβlm])
  set r := red (C.zv m / C.zv l) with hr
  have hr0 : r ≠ 0 := red_ne_zero_of_norm_eq_one hn
  have hrinv : red (C.zv l / C.zv m) = r⁻¹ := by
    rw [show C.zv l / C.zv m = (C.zv m / C.zv l)⁻¹ by rw [inv_div], red_inv hn]
  have h2' : C.hG2 l + r * C.hG2 m = 0 := h2 l (s5c_mem_cols.2 lA) m (s5c_mem_cols.2 mA) lm
  have hr1 : r ≠ 1 := fun e => by
    rw [e, one_mul] at h2'
    exact s5c2_F8 C.P2.ρ_cube lG mG (C.P2.τ.injective.ne lm) h2'
  obtain ⟨i, hi⟩ : ∃ i, C.P1.σ i = 3 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i', hi'⟩ : ∃ i, C.P1.σ i = 4 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k0, hk0⟩ : ∃ k, C.P2.σ k = 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k1, hk1⟩ : ∃ k, C.P2.σ k = 1 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k2, hk2⟩ : ∃ k, C.P2.σ k = 2 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k5, hk5⟩ : ∃ k, C.P2.σ k = 5 := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨k6, hk6⟩ : ∃ k, C.P2.σ k = 6 := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hiA : C.P1.σ i ∈ petA := by rw [hi]; decide
  have hi'A : C.P1.σ i' ∈ petA := by rw [hi']; decide
  have hii' : i ≠ i' := s5c2_ne_of hi hi' (by decide)
  have hp : (C.P1.σ i ∈ petA ∧ C.P1.σ i' ∈ petA) ∨ (C.P1.σ i ∈ petD ∧ C.P1.σ i' ∈ petD) :=
    Or.inl ⟨hiA, hi'A⟩
  have hσ : C.P1.σ i ≠ C.P1.σ i' := by rw [hi, hi']; decide
  have hsg : SameGrp (C.P1.σ i) (C.P1.σ i') := Or.inr (Or.inl ⟨hiA, hi'A⟩)
  have hm1 : (-1 : k7) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have q33 : C.P1.coef i l = 1 := by unfold PetPar.coef; rw [hi, hl]; rfl
  have q34 : C.P1.coef i m = -1 := by unfold PetPar.coef; rw [hi, hm]; rfl
  have q43 : C.P1.coef i' l = -1 := by unfold PetPar.coef; rw [hi', hl]; rfl
  have q44 : C.P1.coef i' m = 1 := by unfold PetPar.coef; rw [hi', hm]; rfl
  have q35 : C.P1.coef i d1 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi, hd1]; rfl
  have q36 : C.P1.coef i d2 = C.P1.ρ := by unfold PetPar.coef; rw [hi, hd2]; rfl
  have q45 : C.P1.coef i' d1 = C.P1.ρ := by unfold PetPar.coef; rw [hi', hd1]; rfl
  have q46 : C.P1.coef i' d2 = C.P1.ρ ^ 2 := by unfold PetPar.coef; rw [hi', hd2]; rfl
  have pl1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ l) = patZ (C.P1.σ x) (C.P1.τ m) := fun x =>
    s5c2_patZ_col (Or.inl ⟨lA, mA⟩)
  have pl2 : ∀ k, patZ (C.P2.σ k) (C.P2.τ l) = patZ (C.P2.σ k) (C.P2.τ m) := fun k =>
    s5c2_patZ_col (Or.inr (Or.inr ⟨lG, mG⟩))
  have pd1 : ∀ x, patZ (C.P1.σ x) (C.P1.τ d1) = patZ (C.P1.σ x) (C.P1.τ d2) := fun x =>
    s5c2_patZ_col (Or.inr (Or.inl ⟨d1D, d2D⟩))
  have pd2 : ∀ k, patZ (C.P2.σ k) (C.P2.τ d1) = patZ (C.P2.σ k) (C.P2.τ d2) := fun k =>
    s5c2_patZ_col (Or.inr (Or.inl ⟨d1D', d2D'⟩))
  -- `l, m` always lie in the highest layer together (if one of them does)
  have hlm : ∀ k, l ∈ highSet (C.term i k) → highVec (C.term i k) m = highVec (C.term i k) l * r⁻¹ ∧
      m ∈ highSet (C.term i k) := by
    intro k hk
    have hv : val (C.term i k l) = val (C.term i k m) := by
      rw [C.val_term, C.val_term, pl1 i, pl2 k, hβlm]
    have mk : m ∈ highSet (C.term i k) := s5c2_mem_highSet.2 (hv ▸ s5c2_mem_highSet.1 hk)
    refine ⟨?_, mk⟩
    rw [s5c2_highVec_ratio (C.term_ne i k) hk mk, s5c2_term_div C (pl1 i) (pl2 k), hrinv]
  -- the cell `(A, D)`: the two columns have opposite signs
  have RD : ∀ k, C.P2.σ k ∈ petD → C.RowEq i i' k (-1) := by
    intro k hk
    obtain ⟨hH, lH⟩ := s5c2_top (x := C.term i k) (S := {l, m}) (a := l)
      (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with e | e
        · rw [e]
        · rw [e, s5c2_vt' C (s5c2_pAA hiA lA) (s5c2_pD0 hk (s5c2_G_notD lG)),
            s5c2_vt' C (s5c2_pAA hiA mA) (s5c2_pD0 hk (s5c2_G_notD mG)), hβlm])
      (fun j hj => by
        rw [s5c2_vt' C (s5c2_pAA hiA lA) (s5c2_pD0 hk (s5c2_G_notD lG))]
        rcases pet_groups (C.P1.τ j) with g | g | g
        · have g2 : C.P2.τ j ∉ petD := fun h' => s5c2_G_notD g ((tD j).2 h')
          rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_G_notA g)) (s5c2_pD0 hk g2)]
          linarith [hβlt j (s5c2_G_notD g)]
        · rcases hA1' j g with e | e <;> simp [e] at hj
        · rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA g)) (s5c2_pDD hk ((tD j).1 g)), hβD j g]
          linarith)
    refine s5c2_row_neg_high C hp hσ (fun j hj => ?_) ?_
    · have := hH hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e <;> rw [e]
      · exact Or.inl ⟨hiA, lA⟩
      · exact Or.inl ⟨hiA, mA⟩
    · have c1 : C.P2.coef k l = 1 := by
        unfold PetPar.coef; rw [s5c2_coef_symm]; exact s5c_coef_GD _ lG hk
      have c2 : C.P2.coef k m = 1 := by
        unfold PetPar.coef; rw [s5c2_coef_symm]; exact s5c_coef_GD _ mG hk
      rw [s5c2_highF_sub C hH, Finset.sum_pair lm, q33, q34, c1, c2, (hlm k lH).1]
      have hl0 := s5c2_highVec_ne (C.term_ne i k) lH
      intro hz
      simp only [inv_one, inv_neg, mul_one] at hz
      have : highVec (C.term i k) l * (1 - r⁻¹) = 0 := by linear_combination hz
      rcases mul_eq_zero.1 this with h' | h'
      · exact hl0 h'
      · exact hr1 (inv_eq_one.1 (sub_eq_zero.1 h').symm)
  -- the cell `(A, G)`: the two rows are negatives of each other
  have hAG : ∀ k, C.P2.σ k ∈ petG →
      highSet (C.term i k) ⊆ {l, m, d1, d2} ∧ l ∈ highSet (C.term i k) := by
    intro k hk
    refine s5c2_top (fun j hj => ?_) (fun j hj => ?_)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [s5c2_vt' C (s5c2_pAA hiA lA) (s5c2_pG0 hk)]
      rcases hj with e | e | e | e <;> rw [e]
      · rw [s5c2_vt' C (s5c2_pAA hiA lA) (s5c2_pG0 hk)]
      · rw [s5c2_vt' C (s5c2_pAA hiA mA) (s5c2_pG0 hk), hβlm]
      · rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA d1D)) (s5c2_pG0 hk), hβD d1 d1D]; linarith
      · rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_D_notA d2D)) (s5c2_pG0 hk), hβD d2 d2D]; linarith
    · rw [s5c2_vt' C (s5c2_pAA hiA lA) (s5c2_pG0 hk)]
      rcases pet_groups (C.P1.τ j) with g | g | g
      · rw [s5c2_vt' C (s5c2_pA0 hiA (s5c2_G_notA g)) (s5c2_pG0 hk)]
        linarith [hβlt j (s5c2_G_notD g)]
      · rcases hA1' j g with e | e <;> simp [e] at hj
      · rcases hD1 j g with e | e <;> simp [e] at hj
  have hvd : ∀ k, C.P2.σ k ∈ petG → highVec (C.term i k) d2 = -highVec (C.term i k) d1 := by
    intro k hk
    have hv : val (C.term i k d1) = val (C.term i k d2) := by
      rw [C.val_term, C.val_term, pd1 i, pd2 k, hβD d1 d1D, hβD d2 d2D]
    by_cases m1 : d1 ∈ highSet (C.term i k)
    · have m2 : d2 ∈ highSet (C.term i k) := s5c2_mem_highSet.2 (hv ▸ s5c2_mem_highSet.1 m1)
      rw [s5c2_highVec_ratio (C.term_ne i k) m1 m2, s5c2_term_div C (pd1 i) (pd2 k), hrd]
      ring
    · have m2 : d2 ∉ highSet (C.term i k) := fun h =>
        m1 (s5c2_mem_highSet.2 (hv.symm ▸ s5c2_mem_highSet.1 h))
      rw [s5c2_highVec_zero (C.term_ne i k) m1, s5c2_highVec_zero (C.term_ne i k) m2, neg_zero]
  have hnS : l ∉ ({m, d1, d2} : Finset (ZMod 7)) ∧ m ∉ ({d1, d2} : Finset (ZMod 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨lm, fun e => s5c2_A_notD lA (e ▸ d1D), fun e => s5c2_A_notD lA (e ▸ d2D)⟩,
      fun e => s5c2_A_notD mA (e ▸ d1D), fun e => s5c2_A_notD mA (e ▸ d2D)⟩
  have FG : ∀ k, C.P2.σ k ∈ petG → C.highF i k =
      highVec (C.term i k) l * ((C.P2.coef k l)⁻¹ - r⁻¹ * (C.P2.coef k m)⁻¹) +
        highVec (C.term i k) d1 * ((C.P1.ρ ^ 2)⁻¹ - C.P1.ρ⁻¹) ∧
      C.highF i' k = -C.highF i k := by
    intro k hk
    have c1 : C.P2.coef k d1 = 1 := s5c_coef_GD _ hk d1D'
    have c2 : C.P2.coef k d2 = 1 := s5c_coef_GD _ hk d2D'
    have hm' := (hlm k (hAG k hk).2).1
    have e5 : C.highF i k =
        highVec (C.term i k) l * ((C.P2.coef k l)⁻¹ - r⁻¹ * (C.P2.coef k m)⁻¹) +
          highVec (C.term i k) d1 * ((C.P1.ρ ^ 2)⁻¹ - C.P1.ρ⁻¹) := by
      rw [s5c2_highF_sub C (hAG k hk).1, Finset.sum_insert hnS.1, Finset.sum_insert hnS.2,
        Finset.sum_pair d12, hm', hvd k hk, c1, c2, q33, q34, q35, q36]
      simp only [inv_one, inv_neg]
      ring
    refine ⟨e5, ?_⟩
    have ht : C.term i' k = C.term i k := (C.term_congr hsg (s5c_sameGrp_refl _)).symm
    rw [s5c2_highF_sub C (S := {l, m, d1, d2}) (by rw [ht]; exact (hAG k hk).1), ht,
      Finset.sum_insert hnS.1, Finset.sum_insert hnS.2, Finset.sum_pair d12, hm', hvd k hk,
      c1, c2, q43, q44, q45, q46, e5]
    simp only [inv_one, inv_neg]
    ring
  have hlG0 : C.hG2 l ≠ 0 := s5c_petCoef_ne C.P2.ρ_cube _ _
  have hrel : r⁻¹ * C.hG2 l = -C.hG2 m := by
    field_simp
    linear_combination h2'
  have twoG : ∀ k k', C.P2.σ k ∈ petG → C.P2.σ k' ∈ petG → C.P2.σ k ≠ C.P2.σ k' →
      C.highF i k ≠ 0 ∨ C.highF i k' ≠ 0 := by
    intro k k' hk hk' hkk'
    by_contra hno
    push Not at hno
    obtain ⟨z1, z2⟩ := hno
    have ht : C.term i k' = C.term i k := C.term_congr (s5c_sameGrp_refl _) (Or.inl ⟨hk', hk⟩)
    rw [(FG k hk).1] at z1
    rw [(FG k' hk').1, ht] at z2
    have h0 := s5c2_highVec_ne (C.term_ne i k) (hAG k hk).2
    have e1 : highVec (C.term i k) l * (((C.P2.coef k l)⁻¹ - r⁻¹ * (C.P2.coef k m)⁻¹) -
        ((C.P2.coef k' l)⁻¹ - r⁻¹ * (C.P2.coef k' m)⁻¹)) = 0 := by linear_combination z1 - z2
    have e2 := sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left h0)
    apply s5c2_F9 C.P2.ρ_cube lG mG (C.P2.τ.injective.ne lm) hk hk' hkk'
    change C.hG2 l * (C.P2.coef k l)⁻¹ + C.hG2 m * (C.P2.coef k m)⁻¹ =
      C.hG2 l * (C.P2.coef k' l)⁻¹ + C.hG2 m * (C.P2.coef k' m)⁻¹
    rw [← neg_neg (C.hG2 m), ← hrel]
    linear_combination C.hG2 l * e2
  have RG : ∀ k, C.P2.σ k ∈ petG → C.highF i k ≠ 0 → C.RowEq i i' k (-1) := fun k hk hne =>
    C.rowEq_of_high (C.term_congr hsg (s5c_sameGrp_refl _)) hne hm1 (by rw [(FG k hk).2]; ring)
  have G0 : C.P2.σ k0 ∈ petG := by rw [hk0]; decide
  have G1 : C.P2.σ k1 ∈ petG := by rw [hk1]; decide
  have G2 : C.P2.σ k2 ∈ petG := by rw [hk2]; decide
  have r5 := RD k5 (by rw [hk5]; decide)
  have r6 := RD k6 (by rw [hk6]; decide)
  rcases twoG k0 k1 G0 G1 (by rw [hk0, hk1]; decide) with n0 | n1
  · rcases twoG k1 k2 G1 G2 (by rw [hk1, hk2]; decide) with n1 | n2
    · exact C.s5c2_four_σ hii' hm1 hk5 hk6 hk0 hk1 (by decide) r5 r6 (RG k0 G0 n0) (RG k1 G1 n1)
    · exact C.s5c2_four_σ hii' hm1 hk5 hk6 hk0 hk2 (by decide) r5 r6 (RG k0 G0 n0) (RG k2 G2 n2)
  · rcases twoG k0 k2 G0 G2 (by rw [hk0, hk2]; decide) with n0 | n2
    · exact C.s5c2_four_σ hii' hm1 hk5 hk6 hk0 hk1 (by decide) r5 r6 (RG k0 G0 n0) (RG k1 G1 n1)
    · exact C.s5c2_four_σ hii' hm1 hk5 hk6 hk1 hk2 (by decide) r5 r6 (RG k1 G1 n1) (RG k2 G2 n2)

/-- **A shared `D` whose highest support is `D` is impossible** (first half of the proposition of
part seven). Assembly: the three assertions of §1. If the triples meet in two points, these data
show that the `A` at the outer column basis is contained in the triple of the third edge, while
`seven_case1` (if (1) holds) or `seven_meet_two` for the swapped data (if (1) fails) shows that it
is a complete pair of the third edge, a contradiction; if they meet in one point, use equation
(2). -/
theorem shared_D_false (hcom : C.P1.cols petG ≠ C.P2.cols petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) (hD : C.P1.cols petD = C.P2.cols petD)
    (hT : highSet C.zv = C.P1.cols petD) : False := by
  have hopp := C.seven_D_opp hD hT
  have huc := C.seven_uc_ge hcol hD hT hopp
  have hA1 := C.seven_A1_const hD hT hopp huc
  have hTs : highSet C.swap.zv = C.swap.P1.cols petD := by
    rw [swap_zv, swap_P1, ← hD]; exact hT
  rcases C.seven_meet_cases hD hcom with hm | ⟨hA1s, hA2s⟩
  · obtain ⟨-, hsub⟩ := C.seven_meet_two hD hT hopp hm hA1 huc
    have hpair : C.P2.rows petA = C.P3.cols petA ∨ C.P2.rows petA = C.P3.cols petD := by
      by_cases h1 : ∃ j ∈ C.P2.cols petA, vmax C.zv ≤ C.β j + C.P2.par
      · have hoppS := C.swap.seven_D_opp hD.symm hTs
        have hA2 := C.swap.seven_A1_const hD.symm hTs hoppS h1
        have hmS : (C.swap.P1.cols petA ∩ C.swap.P2.cols petA).card = 1 := by
          simp only [swap_P1, swap_P2]; rw [Finset.inter_comm]; exact hm
        exact (C.swap.seven_meet_two hD.symm hTs hoppS hmS hA2 h1).1
      · push Not at h1
        exact (C.seven_case1 hD hT hopp h1).1
    have hk : C.P2.σ.symm 3 ∈ C.P2.rows petA := by simp [PetPar.rows, petA]
    have hkG := hsub hk
    rcases hpair with h | h <;> rw [h] at hk
    · exact notG_of_A (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hkG).2
    · exact notG_of_D (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hkG).2
  · have hcase : ((∀ j ∈ C.P2.cols petA, ∀ j' ∈ C.P2.cols petA, C.β j = C.β j') ∧
          ∃ j ∈ C.P2.cols petA, vmax C.zv ≤ C.β j + C.P2.par) ∨
        ∀ i ∈ C.P1.rows petG, ∀ k ∈ C.P2.rows petA, C.lowF i k = 0 := by
      by_cases h1 : ∃ j ∈ C.P2.cols petA, vmax C.zv ≤ C.β j + C.P2.par
      · exact Or.inl ⟨C.swap.seven_A1_const hD.symm hTs (C.swap.seven_D_opp hD.symm hTs) h1, h1⟩
      · push Not at h1
        exact Or.inr (C.seven_case1 hD hT hopp h1).2
    exact C.seven_meet_one_false hD hT hopp hA1s hA2s hA1 huc
      (C.seven_eq2 hD hT hopp hA1s hA2s hA1 huc hcase)

/-- **A shared `A` whose lowest support is `A` is impossible** (second half of the proposition of
part seven): inverting the whole triangle and swapping the two pairs returns to the previous
case. -/
theorem shared_A_false (hcom : C.P1.cols petG ≠ C.P2.cols petG)
    (hcol : C.P2.rows petG ≠ C.P3.cols petG) (hA : C.P1.cols petA = C.P2.cols petA)
    (hL : lowSet C.zv = C.P1.cols petA) : False := by
  apply C.inv.shared_D_false
  · simp only [inv_P1, inv_P2, PetPar.inv_cols_G]; exact hcom
  · simp only [inv_P2, inv_P3, PetPar.inv_rows_G, PetPar.inv_cols_G]; exact hcol
  · simp only [inv_P1, inv_P2, PetPar.inv_cols_D]; exact hA
  · rw [C.inv_highSet]; simp only [inv_P1, PetPar.inv_cols_D]; exact hL

end VConf

/-! ## 10. Assembly: extracting the data of three vertices from a complete set -/

/-- §3 of part one of the four-base note: by the change of basis around the triangle and the modulus
conditions, `R` equals the entrywise inverse of the third table up to row and column factors;
multiply the directed transitions by `√7` and normalize independently. Concretely,
`gram U V = A_i B_j P1(i,j)` etc. (`|A_i| = 1`, `|B_j| = 7^{-1/2}`), and `gram_mul` gives
`∑ⱼ (√7 B_j A'_j) P1 P2 = √7 A''_i B''_k/(A_i B'_k) P3`; the second table is folded to `P2.T`
(common endpoint on the columns) using the symmetry of `petrescuMat`. -/
theorem exists_vconf (S : CompleteMUB) {U V W : Fin 8} (hUV : U ≠ V) (hVW : V ≠ W) (hUW : U ≠ W)
    {P1 P2 P3 : PetPar} (h1 : IsPetForm S U V P1) (h2 : IsPetForm S V W P2)
    (h3 : IsPetForm S U W P3) : ∃ C : VConf, C.P1 = P1 ∧ C.P2 = P2.T ∧ C.P3 = P3 := by
  obtain ⟨d1, d2, hd1, hd2, e1⟩ := h1
  obtain ⟨d3, d4, hd3, hd4, e2⟩ := h2
  obtain ⟨d5, d6, hd5, hd6, e3⟩ := h3
  have dec : ∀ {a b : Fin 8}, a ≠ b → ∀ i j, gram S a b i j =
      cross S a b i j * (gram S a b i 0 * (gram S a b 0 j / gram S a b 0 0)) := by
    intro a b hab i j
    have h00 := gram_ne_zero S hab 0 0
    have hi0 := gram_ne_zero S hab i 0
    have h0j := gram_ne_zero S hab 0 j
    unfold cross
    field_simp
  have nsq : ∀ {a b : Fin 8}, a ≠ b → ∀ i j, ‖gram S a b i j‖ ^ 2 = 1 / 7 := by
    intro a b hab i j
    rw [← Complex.normSq_eq_norm_sq]
    exact gram_normSq S hab i j
  have nrat : ∀ {a b : Fin 8}, a ≠ b → ∀ j, ‖gram S a b 0 j / gram S a b 0 0‖ = 1 := by
    intro a b hab j
    rw [norm_div]
    have e : ‖gram S a b 0 j‖ = ‖gram S a b 0 0‖ := by
      have h1 := nsq hab 0 j
      have h2 := nsq hab 0 0
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by rw [h1, h2])
    rw [e, div_self (norm_ne_zero_iff.2 (gram_ne_zero S hab 0 0))]
  have nz : ∀ {d : ZMod 7 → ℂ}, (∀ i, ‖d i‖ = 1) → ∀ i, d i ≠ 0 := fun hd i h => by
    have := hd i
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have g1 : ∀ i j, gram S U V i j =
      (gram S U V i 0 * d1 i) * (gram S U V 0 j / gram S U V 0 0 * d2 j) * P1.Q i j := by
    intro i j; rw [dec hUV, e1]; ring
  have g2 : ∀ j k, gram S V W j k =
      (gram S V W j 0 * d3 j) * (gram S V W 0 k / gram S V W 0 0 * d4 k) * P2.Q j k := by
    intro j k; rw [dec hVW, e2]; ring
  have g3 : ∀ i k, gram S U W i k =
      (gram S U W i 0 * d5 i) * (gram S U W 0 k / gram S U W 0 0 * d6 k) * P3.Q i k := by
    intro i k; rw [dec hUW, e3]; ring
  have key : ∀ i k, gram S U W i k = ∑ j, gram S U V i j * gram S V W j k := fun i k => by
    rw [← gram_mul S U V W, Matrix.mul_apply]
  have s7 : ‖(Real.sqrt 7 : ℂ)‖ ^ 2 = 7 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  refine ⟨⟨P1, P2.T, P3,
    fun j => (Real.sqrt 7 : ℂ) * (gram S U V 0 j / gram S U V 0 0 * d2 j) * (gram S V W j 0 * d3 j),
    fun i => (Real.sqrt 7 : ℂ) * (gram S U W i 0 * d5 i) / (gram S U V i 0 * d1 i),
    fun k => (gram S U W 0 k / gram S U W 0 0 * d6 k) / (gram S V W 0 k / gram S V W 0 0 * d4 k),
    ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro j
    have : ‖(Real.sqrt 7 : ℂ) * (gram S U V 0 j / gram S U V 0 0 * d2 j) *
        (gram S V W j 0 * d3 j)‖ ^ 2 = 1 := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, nrat hUV, hd2, hd3, mul_one, mul_one, mul_one,
        mul_pow, s7, nsq hVW]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  · intro i k
    have hA1 : ‖gram S U V i 0 * d1 i‖ ^ 2 = 1 / 7 := by rw [norm_mul, hd1, mul_one, nsq hUV]
    have hA3 : ‖gram S U W i 0 * d5 i‖ ^ 2 = 1 / 7 := by rw [norm_mul, hd5, mul_one, nsq hUW]
    have hB : ‖(gram S U W 0 k / gram S U W 0 0 * d6 k) /
        (gram S V W 0 k / gram S V W 0 0 * d4 k)‖ = 1 := by
      rw [norm_div, norm_mul, norm_mul, nrat hUW, nrat hVW, hd6, hd4]
      norm_num
    rw [norm_mul, hB, mul_one, norm_div, norm_mul, div_pow, mul_pow, s7, hA1, hA3]
    norm_num
  · intro i k
    have hA1 : gram S U V i 0 * d1 i ≠ 0 := mul_ne_zero (gram_ne_zero S hUV i 0) (nz hd1 i)
    have hB2 : gram S V W 0 k / gram S V W 0 0 * d4 k ≠ 0 :=
      mul_ne_zero (div_ne_zero (gram_ne_zero S hVW 0 k) (gram_ne_zero S hVW 0 0)) (nz hd4 k)
    have hk : (gram S U W i 0 * d5 i) * (gram S U W 0 k / gram S U W 0 0 * d6 k) * P3.Q i k =
        ∑ j, ((gram S U V i 0 * d1 i) * (gram S U V 0 j / gram S U V 0 0 * d2 j) * P1.Q i j) *
          ((gram S V W j 0 * d3 j) * (gram S V W 0 k / gram S V W 0 0 * d4 k) * P2.Q j k) := by
      rw [← g3 i k, key i k]
      exact Finset.sum_congr rfl fun j _ => by rw [← g1 i j, ← g2 j k]
    have e : ∑ j, (Real.sqrt 7 : ℂ) * (gram S U V 0 j / gram S U V 0 0 * d2 j) *
        (gram S V W j 0 * d3 j) * P1.Q i j * P2.T.Q k j =
        (Real.sqrt 7 : ℂ) / ((gram S U V i 0 * d1 i) * (gram S V W 0 k / gram S V W 0 0 * d4 k)) *
          ∑ j, (gram S U V i 0 * d1 i) * (gram S U V 0 j / gram S U V 0 0 * d2 j) * P1.Q i j *
            ((gram S V W j 0 * d3 j) * (gram S V W 0 k / gram S V W 0 0 * d4 k) * P2.Q j k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [P2.T_Q j k]
      generalize gram S U V i 0 * d1 i = a1 at hA1 ⊢
      generalize gram S V W 0 k / gram S V W 0 0 * d4 k = b2 at hB2 ⊢
      generalize gram S U V 0 j / gram S U V 0 0 * d2 j = b1
      generalize gram S V W j 0 * d3 j = a2
      field_simp
    rw [e, ← hk]
    generalize gram S U V i 0 * d1 i = a1 at hA1 ⊢
    generalize gram S V W 0 k / gram S V W 0 0 * d4 k = b2 at hB2 ⊢
    generalize gram S U W i 0 * d5 i = a3
    generalize gram S U W 0 k / gram S U W 0 0 * d6 k = b3
    field_simp

/-- **There is no transitive `P` triangle with consistently oriented edges** (conclusion of the
four-base note, §5.2 of the main proof). Let `a → b`, `b → c`, `a → c`. Part four at `a` (a mixed
vertex, using the swapped data) and at `c` (a mixed vertex), and part five at `b` (the middle
vertex), show that the triples are distinct at all three vertices; then parts six and seven apply at
`c`. -/
theorem no_transitive (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (oab : orient S a b) (obc : orient S b c) (oac : orient S a c) : False := by
  obtain ⟨Pab, fab, rab⟩ := orient_form oab
  obtain ⟨Pbc, fbc, rbc⟩ := orient_form obc
  obtain ⟨Pac, fac, rac⟩ := orient_form oac
  have fca := isPetForm_rev S hac fac
  have fba := isPetForm_rev S hab fab
  have fcb := isPetForm_rev S hbc fbc
  have r2 : ∀ P : PetPar, P.ρ = 4 → P.rev.ρ = 2 := fun P h => by rw [P.rev_ρ, h, k7_four_sq]
  obtain ⟨Cb, hb1, hb2, hb3⟩ := exists_vconf S hab hbc hac fab fbc fac
  obtain ⟨Cc, hc1, hc2, hc3⟩ := exists_vconf S hbc hac.symm hab.symm fbc fca fba
  obtain ⟨Ca, ha1, ha2, -⟩ := exists_vconf S hac.symm hab hbc.symm fca fab fcb
  -- part four: the vertex `a` (after swapping, `ρ = (4, 2)`)
  have hA : Pab.rows petG ≠ Pac.rows petG := by
    have h := Ca.swap.mixed_groups_ne (by rw [VConf.swap_P1, ha2, PetPar.T_ρ, rab])
      (by rw [VConf.swap_P2, ha1, r2 Pac rac])
    rw [VConf.swap_P1, VConf.swap_P2, ha1, ha2, PetPar.T_cols, PetPar.rev_cols_G] at h
    exact h
  -- part four: the vertex `c`
  have hC : Pbc.cols petG ≠ Pac.cols petG := by
    have h := Cc.mixed_groups_ne (by rw [hc1, rbc]) (by rw [hc2, PetPar.T_ρ, r2 Pac rac])
    rw [hc1, hc2, PetPar.T_cols, PetPar.rev_rows_G] at h
    exact h
  -- part five: the vertex `b`
  have hB : Pab.cols petG ≠ Pbc.rows petG := by
    have h := Cb.middle_groups_ne (by rw [hb1, rab]) (by rw [hb2, PetPar.T_ρ, rbc])
      (by rw [hb1, hb3]; exact hA) (by rw [hb2, hb3, PetPar.T_rows]; exact hC)
    rw [hb1, hb2, PetPar.T_cols] at h
    exact h
  -- parts six and seven: the vertex `c`
  have hcom : Cc.P1.cols petG ≠ Cc.P2.cols petG := by
    rw [hc1, hc2, PetPar.T_cols, PetPar.rev_rows_G]; exact hC
  have hrow : Cc.P1.rows petG ≠ Cc.P3.rows petG := by
    rw [hc1, hc3, PetPar.rev_rows_G]; exact fun h => hB h.symm
  have hcol : Cc.P2.rows petG ≠ Cc.P3.cols petG := by
    rw [hc2, hc3, PetPar.T_rows, PetPar.rev_cols_G, PetPar.rev_cols_G]; exact fun h => hA h.symm
  obtain ⟨-, hL | hT⟩ := Cc.mixed_support (by rw [hc1, rbc])
    (by rw [hc2, PetPar.T_ρ, r2 Pac rac]) hcom hrow hcol
  · exact Cc.shared_A_false hcom hcol hL.2 hL.1
  · exact Cc.shared_D_false hcom hcol hT.2 hT.1

end Sec5C

set_option linter.unusedVariables false in
/-- §5.2 of the main proof (`notes/petrescu-four-bases.md`): orient the `P` edges by the rank of the
leading `3 × 3` block; then there is no transitive triangle all of whose edges are `P`. The
statement is identical to `MUB7Main.P_orientation`. The orientation is `Sec5C.orient`: the leading
`3 × 3` block of a Petrescu form of the transition `a → b` is invertible (`ρ = 4`). -/
theorem P_orientation' (S : CompleteMUB) (hS : ¬ IsStandard S) :
    ∃ o : Fin 8 → Fin 8 → Prop,
      (∀ a b, a ≠ b → label S a b = .P → o a b ∨ o b a) ∧
      (∀ a b c, a ≠ b → b ≠ c → a ≠ c →
        label S a b = .P → label S b c = .P → label S a c = .P →
        o a b → o b c → o a c → False) :=
  ⟨Sec5C.orient S, fun _ _ hab h => Sec5C.orient_total S hab h,
    fun _ _ _ hab hbc hac _ _ _ oab obc oac => Sec5C.no_transitive S hab hbc hac oab obc oac⟩

end MUB7
