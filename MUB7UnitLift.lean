import MUB7Res
import MUB7Unit4

/-!
# §5 of the unit-pair theorem: simultaneously swapping a pair of repeated rows and columns

§5 of `notes/unit-pair.md`. The input is a dephased complex Hadamard matrix `H` (unimodular
entries) all of whose entries are units in ℂ₇ (via `ι`). The reduction `M = red ∘ ι ∘ H`
satisfies `ResHad` over the residue field `k7`. This section excludes `rank M = rank M⁻ = 3`:

* By §4, `M` has exactly one pair of repeated rows `r, r'` and one pair of repeated columns
  `c, c'`, and (applying §4 to `Mᵀ`) `U₀ ∩ V₀ = ⟨1⟩`, so `(U₀ + V₀)^⊥ = ⟨1, e⟩` (equation (6)).
* Let `H'` be the matrix obtained by swapping these two rows and these two columns. If `H' ≠ H`,
  take `η` of minimal depth; then `D = red((H'/H - 1)/η) ≠ 0` satisfies `S D Bᵀ = -D`. The row
  ratio sums give `D_r - D_r' ⊥ U₀ + V₀`; invariance under the column swap and the vanishing of
  the first coordinate give `D_r = D_r'`, and likewise after transposing, so `D = -D`, a
  contradiction.
* If `H' = H`, the two swapped columns agree on the five fixed rows, and complex orthogonality
  would require two unimodular complex numbers to sum to `-5`, which is impossible.
-/

open Matrix

namespace MUB7

/-- A dephased complex Hadamard matrix (unimodular entries, orthogonal rows and columns). -/
structure CHad (H : Matrix (ZMod 7) (ZMod 7) ℂ) : Prop where
  norm_one : ∀ i j, ‖H i j‖ = 1
  row0 : ∀ j, H 0 j = 1
  col0 : ∀ i, H i 0 = 1
  row_orth : ∀ i i', ∑ j, H i j / H i' j = if i = i' then 7 else 0
  col_orth : ∀ j j', ∑ i, H i j / H i j' = if j = j' then 7 else 0

/-- The reduced matrix `M = red ∘ ι ∘ H`. -/
noncomputable def redMat (H : Matrix (ZMod 7) (ZMod 7) ℂ) : Matrix (ZMod 7) (ZMod 7) k7 :=
  Matrix.of fun i j => red (ι (H i j))

theorem CHad.transpose {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H) : CHad Hᵀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa [Matrix.transpose_apply] using h.norm_one j i
  · intro j
    simpa [Matrix.transpose_apply] using h.col0 j
  · intro i
    simpa [Matrix.transpose_apply] using h.row0 i
  · intro i i'
    simpa [Matrix.transpose_apply] using h.col_orth i i'
  · intro j j'
    simpa [Matrix.transpose_apply] using h.row_orth j j'

theorem redMat_transpose (H : Matrix (ZMod 7) (ZMod 7) ℂ) : redMat Hᵀ = (redMat H)ᵀ := by
  ext i j
  simp [redMat, Matrix.transpose_apply]

/-- Bridge: if all entries are units in ℂ₇, the reduction satisfies `ResHad`. -/
theorem CHad.resHad {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1) : ResHad (redMat H) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa [redMat, Matrix.of_apply] using red_ne_zero_of_norm_eq_one (hu i j)
  · intro j
    simp only [redMat, Matrix.of_apply, h.row0 j]
    rw [map_one ι, red_one]
  · intro i
    simp only [redMat, Matrix.of_apply, h.col0 i]
    rw [map_one ι, red_one]
  · intro i i'
    have hterm : ∀ j, ‖ι (H i j) / ι (H i' j)‖ ≤ 1 := by
      intro j
      rw [div_eq_mul_inv, norm_mul, norm_inv]
      simp [hu i j, hu i' j]
    have hmap : (∑ j, ι (H i j) / ι (H i' j)) =
        (if i = i' then (7 : ℂ_[7]) else 0) := by
      have h := congrArg ι (h.row_orth i i')
      simp only [map_sum, map_div₀] at h
      by_cases hii : i = i'
      · simpa [hii, map_ofNat] using h
      · simpa [hii, map_zero] using h
    calc
      (∑ j, redMat H i j * (redMat H i' j)⁻¹)
          = ∑ j, red (ι (H i j) / ι (H i' j)) := by
              apply Finset.sum_congr rfl
              intro j hj
              simp only [redMat, Matrix.of_apply]
              rw [div_eq_mul_inv,
                  red_mul (x := ι (H i j)) (y := (ι (H i' j))⁻¹)
                    (le_of_eq (hu i j))
                    (by rw [norm_inv, hu i' j]; norm_num),
                  red_inv (hu i' j)]
      _ = red (∑ j, ι (H i j) / ι (H i' j)) := by
              simpa using (red_sum Finset.univ
                (fun j => ι (H i j) / ι (H i' j))
                (fun j hj => hterm j)).symm
      _ = red (if i = i' then (7 : ℂ_[7]) else 0) := by
              rw [hmap]
      _ = 0 := by
              by_cases hii : i = i'
              · simp [hii, red_seven]
              · simp [hii, red_zero]
  · intro j j'
    have hterm : ∀ i, ‖ι (H i j) / ι (H i j')‖ ≤ 1 := by
      intro i
      rw [div_eq_mul_inv, norm_mul, norm_inv]
      simp [hu i j, hu i j']
    have hmap : (∑ i, ι (H i j) / ι (H i j')) =
        (if j = j' then (7 : ℂ_[7]) else 0) := by
      have h := congrArg ι (h.col_orth j j')
      simp only [map_sum, map_div₀] at h
      by_cases hjj' : j = j'
      · simpa [hjj', map_ofNat] using h
      · simpa [hjj', map_zero] using h
    calc
      (∑ i, redMat H i j * (redMat H i j')⁻¹)
          = ∑ i, red (ι (H i j) / ι (H i j')) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp only [redMat, Matrix.of_apply]
              rw [div_eq_mul_inv,
                  red_mul (x := ι (H i j)) (y := (ι (H i j'))⁻¹)
                    (le_of_eq (hu i j))
                    (by rw [norm_inv, hu i j']; norm_num),
                  red_inv (hu i j')]
      _ = red (∑ i, ι (H i j) / ι (H i j')) := by
              simpa using (red_sum Finset.univ
                (fun i => ι (H i j) / ι (H i j'))
                (fun i hi => hterm i)).symm
      _ = red (if j = j' then (7 : ℂ_[7]) else 0) := by
              rw [hmap]
      _ = 0 := by
              by_cases hjj' : j = j'
              · simp [hjj', red_seven]
              · simp [hjj', red_zero]

end MUB7
