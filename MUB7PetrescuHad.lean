import MUB7Petrescu

/-!
# The Petrescu matrices are complex Hadamard matrices

A sanity check of the definition `MUB7Petrescu.petrescuMat`: if `r² + r + 1 = 0`, `conj r = r²`
and `conj u = u⁻¹`, then `H_r(u) H_r(u)ᴴ = 7 I`.
-/

set_option maxHeartbeats 1000000

open Matrix

namespace MUB7

/-- The Petrescu matrix indexed by `Fin 7`, convenient for entrywise computation. -/
private noncomputable def petrescuMatFin (r u : ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  !![ -1, r, 1, r, r, 1, 1;
      r, -r, r ^ 2, r ^ 2, r ^ 2, 1, 1;
      1, r ^ 2, -r ^ 2, 1, 1, 1, 1;
      r, r ^ 2, 1, u, -u, r ^ 2, r;
      r, r ^ 2, 1, -u, u, r, r ^ 2;
      1, 1, 1, r ^ 2, r, u⁻¹, -u⁻¹;
      1, 1, 1, r, r ^ 2, -u⁻¹, u⁻¹ ]

/-- A sum over `Fin 7` expanded into seven explicit terms. -/
private lemma fin_sum_univ_seven {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    (∑ i : Fin 7, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  have h : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [h]
  simp [Finset.sum_insert]

private lemma petrescuMatFin_mul_conjTranspose (r u : ℂ) (hr : r ^ 2 + r + 1 = 0)
    (hrc : starRingEnd ℂ r = r ^ 2) (hu0 : u ≠ 0) (huc : starRingEnd ℂ u = u⁻¹) :
    petrescuMatFin r u * (petrescuMatFin r u)ᴴ
      = (7 : ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) := by
  -- The two conjugation rules, converted to the `star` notation.
  have hstar_r : star r = r ^ 2 := by simpa using hrc
  have hstar_u : star u = u⁻¹ := by simpa using huc
  have hstar_r2 : star (r ^ 2) = r := by
    rw [← hstar_r]
    exact star_star r
  have hstar_u_inv : star (u⁻¹) = u := by
    rw [← hstar_u]
    exact star_star u
  -- Consequences of `r ^ 2 + r + 1 = 0`.
  have hr2 : r ^ 2 = -r - 1 := by linear_combination hr
  have hr3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have hr4 : r ^ 4 = r := by
    calc
      r ^ 4 = r * r ^ 3 := by ring
      _ = r * 1 := by rw [hr3]
      _ = r := by ring
  -- Consequences of `u ≠ 0`.
  have hu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  -- Now everything lives over `Fin 7`, so sums expand cleanly.
  ext i j
  rw [Matrix.mul_apply]
  rw [fin_sum_univ_seven (fun k => petrescuMatFin r u i k * (petrescuMatFin r u)ᴴ k j)]
  fin_cases i <;> fin_cases j <;>
    simp [petrescuMatFin, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, hstar_r, hstar_r2, hstar_u, hstar_u_inv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val'] <;>
    ring_nf <;>
    simp only [hr2, hr3, hr4, hu] <;>
    ring_nf

theorem petrescuMat_mul_conjTranspose (r u : ℂ) (hr : r ^ 2 + r + 1 = 0)
    (hrc : starRingEnd ℂ r = r ^ 2) (hu0 : u ≠ 0) (huc : starRingEnd ℂ u = u⁻¹) :
    petrescuMat r u * (petrescuMat r u)ᴴ = (7 : ℂ) • (1 : Matrix (ZMod 7) (ZMod 7) ℂ) := by
  change petrescuMatFin r u * (petrescuMatFin r u)ᴴ
      = (7 : ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ)
  exact petrescuMatFin_mul_conjTranspose r u hr hrc hu0 huc

end MUB7
