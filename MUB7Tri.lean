import MUB7TriBase
import MUB7TriRank
import MUB7Lift5

/-!
# §4 of the main proof: there is no triangle of `U` edges

A `U` edge is one whose cross-ratios are all units and whose reduction has rank greater than one.
The argument follows §§1, 2 and 4 of `notes/unit-triangle.md`.

Write `u_AB(i,j) = α_i β_j c_ij` (`c = ι(cross)` a unit) and form the triangle product
`T_ijk = u_AB(i,j) u_BC(j,k) u_CA(k,i) = x_i y_j z_k · c^AB_ij c^BC_jk c^CA_ki`,
where `x_i = α^AB_i β^CA_i`, `y_j = β^AB_j α^BC_j`, `z_k = β^BC_k α^CA_k`.
Put `h_ijk = val x_i + val y_j + val z_k`.

* A non-constant axis: after reversing the orientation if necessary (`(A,C,B)` changes the sign of
  the valuations of `x`), the lowest layer `I` has at most three points. The product of
  `L = M^CA[:, I]` (up to a nonzero scalar) and `M = M^AB[I, :]` is nonzero, and the lowest layer
  gives `supp(LM) = argmax z × argmax y`. A constant axis would force `|h| ≤ 3`, so all three axes
  are non-constant, `|I| = 3`, and both ranks equal two. The lowest layer of `y` has at least three
  points, so `M^AB` has a `3 × 3` submatrix of rank one, contradicting
  `ResHad.two_le_rank_submatrix`.
* All three axes constant: `7K = 63 - Σ d`, so `|K| ≤ 9/7`. At each vertex the two outgoing blocks
  can be scaled simultaneously to units; the cross pairings of columns and inverse columns have
  valuation `3 ± K > 0`, so the residual column space and inverse column space of the two outgoing
  blocks are orthogonal and the blocks have the same rank. Orienting by rank four, every vertex is
  a source or a sink, which is impossible in a triangle.
-/

open Matrix

namespace MUB7

/-- The row factor in `u_AB(i,j) = α_i β_j ι(cross_ij)`. -/
noncomputable def αf (S : CompleteMUB) (A B : Fin 8) (i : ZMod 7) : ℂ_[7] :=
  ι gC * ι (gram S A B i 0) / ι (gram S A B 0 0)

/-- The column factor. -/
noncomputable def βf (S : CompleteMUB) (A B : Fin 8) (j : ZMod 7) : ℂ_[7] :=
  ι (gram S A B 0 j)

noncomputable def tx (S : CompleteMUB) (A B C : Fin 8) (i : ZMod 7) : ℂ_[7] :=
  αf S A B i * βf S C A i

noncomputable def ty (S : CompleteMUB) (A B C : Fin 8) (j : ZMod 7) : ℂ_[7] :=
  βf S A B j * αf S B C j

noncomputable def tz (S : CompleteMUB) (A B C : Fin 8) (k : ZMod 7) : ℂ_[7] :=
  βf S B C k * αf S C A k

/-- `uu S A B i j = αf S A B i * βf S A B j * ι (cross S A B i j)`, the row/column decomposition of
`uu_eq_cross`. -/
theorem uu_cross_factor (S : CompleteMUB) {A B : Fin 8} (h : A ≠ B) (i j : ZMod 7) :
    uu S A B i j = αf S A B i * βf S A B j * ι (cross S A B i j) := by
  rw [uu_eq_cross S h i j]
  rfl

/-- Decomposition of the triangle product. -/
theorem tri_eq (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A)
    (i j k : ZMod 7) :
    uu S A B i j * uu S B C j k * uu S C A k i =
      tx S A B C i * ty S A B C j * tz S A B C k *
        (ι (cross S A B i j) * ι (cross S B C j k) * ι (cross S C A k i)) := by
  rw [uu_cross_factor S hAB i j, uu_cross_factor S hBC j k, uu_cross_factor S hCA k i]
  simp only [tx, ty, tz]
  ring

/-! ## Decomposition of the constant case (`tri_const_false`) -/

/-- `M_AB = redMat (Matrix.of (cross S A B))`, the reduction of `cross` to the residue field
`k7`. -/
noncomputable def Mmat (S : CompleteMUB) (A B : Fin 8) : Matrix (ZMod 7) (ZMod 7) k7 :=
  redMat (Matrix.of (cross S A B))

/-- Swapping: `M_BA = (einv M_AB)ᵀ`, so its rank equals `rank (einv M_AB)`. -/
lemma tri_rank_reverse (S : CompleteMUB) (A B : Fin 8) (h : A ≠ B)
    (hU : label S A B = .U) :
    (Mmat S B A).rank = (einv (Mmat S A B)).rank := by
  have hunit : ∀ i j, ‖ι (cross S A B i j)‖ = 1 :=
    (label_eq_U_iff S h).mp hU |>.1
  have hext : Mmat S B A = (einv (Mmat S A B))ᵀ := by
    ext i j
    simp only [Mmat, redMat, einv, Matrix.of_apply, Matrix.transpose_apply]
    rw [cross_swap S h i j, map_inv₀]
    exact red_inv (hunit j i)
  rw [hext, Matrix.rank_transpose]

/-- For a `U` edge `X Y`, the two reduced ranks are `{3,4}` and complementary. -/
lemma tri_rank_pair (S : CompleteMUB) (X Y : Fin 8) (hXY : X ≠ Y) (hU : label S X Y = .U) :
    ((Mmat S X Y).rank = 3 ∧ (einv (Mmat S X Y)).rank = 4) ∨
    ((Mmat S X Y).rank = 4 ∧ (einv (Mmat S X Y)).rank = 3) := by
  have hU' := (label_eq_U_iff S hXY).mp hU
  have hunit : ∀ i j, ‖ι (cross S X Y i j)‖ = 1 := hU'.1
  have hnotAll : redMat (Matrix.of (cross S X Y)) ≠ allOnes := hU'.2
  have hunitM : ∀ i j, ‖ι ((Matrix.of (cross S X Y)) i j)‖ = 1 := by
    intro i j
    simpa [Matrix.of_apply] using hunit i j
  have hup := CHad.unit_pair' (cross_chad S hXY) hunitM
  rcases hup with hJ | hR
  · exact False.elim (hnotAll hJ)
  · rcases hR.1 with hL | hL
    · exact Or.inl hL
    · exact Or.inr hL

/-- Rank under swapping: `rank M_XY = 7 - rank M_YX` (ranks in `{3,4}`). -/
lemma tri_rank_reverse_sub (S : CompleteMUB) (X Y : Fin 8) (hXY : X ≠ Y) (hU : label S X Y = .U) :
    (Mmat S Y X).rank = 7 - (Mmat S X Y).rank := by
  rw [tri_rank_reverse S X Y hXY hU]
  rcases tri_rank_pair S X Y hXY hU with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2]

/-- If the three values `d = 6 (7 - rank)` lie in `{18, 24}`, then `|63 - (a + b + c)| ≤ 9`. -/
lemma tri_K_abs_bound_aux {a b c : ℝ} (ha : a = 18 ∨ a = 24) (hb : b = 18 ∨ b = 24)
    (hc : c = 18 ∨ c = 24) : |63 - (a + b + c)| ≤ 9 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rw [abs_le] <;> constructor <;> nlinarith

/-! Decomposition lemmas for step (i) of the constant case. -/

/-! Auxiliary lemmas for step (i) (`val_det_uu_three`): the reduction of the product of the
triangle matrices is `(ι gC)^3 • 1`. -/

lemma tri_gC_ne_zero : gC ≠ 0 := by
  intro h
  have hcontra : (0 : ℂ) ^ 2 ≠ -7 := by norm_num
  exact hcontra (by simpa [h] using gC_sq)

lemma tri_ι_gC_ne_zero : ι gC ≠ 0 := by
  intro h
  apply tri_gC_ne_zero
  have h0 : ι.symm (ι gC) = ι.symm (0 : ℂ_[7]) := by rw [h]
  simpa using h0

lemma tri_gram_self_eq_delta (S : CompleteMUB) (A : Fin 8) (i j : ZMod 7) :
    gram S A A i j = if i = j then (1 : ℂ) else 0 := by
  rw [gram_self S A, Matrix.one_apply]

lemma tri_uu_mat_mul_BC (S : CompleteMUB) (A B C : Fin 8) :
    (Matrix.of (fun i j => uu S A B i j)) * (Matrix.of (fun i j => uu S B C i j)) =
      ι gC • (Matrix.of (fun i j => uu S A C i j)) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply]
  exact sum_uu_mul S A B C i k

lemma tri_smul_mat_mul (a : ℂ_[7]) (M N : Matrix (ZMod 7) (ZMod 7) ℂ_[7]) :
    (a • M) * N = a • (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply]
  change (∑ k, (a * M i k) * N k j) = a * (∑ k, M i k * N k j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma tri_uu_mat_AA_smul_one (S : CompleteMUB) (A : Fin 8) :
    (Matrix.of (fun i j => uu S A A i j)) = ι gC • (1 : Matrix (ZMod 7) (ZMod 7) ℂ_[7]) := by
  ext i j
  change ι (gC * gram S A A i j) = ι gC * ((1 : Matrix (ZMod 7) (ZMod 7) ℂ_[7]) i j)
  rw [Matrix.one_apply, tri_gram_self_eq_delta S A i j]
  by_cases hij : i = j <;> simp [hij]

lemma tri_uu_mat_triple_eq (S : CompleteMUB) (A B C : Fin 8) :
    (Matrix.of (fun i j => uu S A B i j)) * (Matrix.of (fun i j => uu S B C i j)) *
      (Matrix.of (fun i j => uu S C A i j)) =
      ((ι gC) ^ 3) • (1 : Matrix (ZMod 7) (ZMod 7) ℂ_[7]) := by
  rw [tri_uu_mat_mul_BC S A B C]
  rw [tri_smul_mat_mul]
  rw [tri_uu_mat_mul_BC S A C A]
  rw [smul_smul]
  rw [tri_uu_mat_AA_smul_one S A]
  rw [smul_smul]
  rw [show (ι gC * ι gC) * ι gC = (ι gC) ^ 3 by ring]

/-- `det(u_AB u_BC u_CA) = (ι gC)^21`, so its valuation is `21 · 3 = 63`. -/
lemma val_det_uu_three (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) :
    val (det ((Matrix.of (fun i j => uu S A B i j)) * (Matrix.of (fun i j => uu S B C i j)) *
        (Matrix.of (fun i j => uu S C A i j)))) = 63 := by
  rw [tri_uu_mat_triple_eq S A B C]
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  rw [ZMod.card]
  rw [← pow_mul]
  rw [show (3 * 7 : ℕ) = 21 by norm_num]
  rw [val_pow tri_ι_gC_ne_zero 21, val_ι_gC]
  norm_num

/-! Decomposition lemmas for step (i) (`val_det_three_eq_sum`). -/

/-- `val` is additive on a product of three factors. -/
lemma tri_val_mul_three {a b c : ℂ_[7]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    val (a * b * c) = val a + val b + val c := by
  rw [val_mul (mul_ne_zero ha hb) hc, val_mul ha hb]

/-- For distinct bases the entries of `gram` are nonzero (from `uu_ne_zero` and injectivity of
`ι`). -/
lemma tri_gram_ne_zero (S : CompleteMUB) {A B : Fin 8} (h : A ≠ B) (i j : ZMod 7) :
    gram S A B i j ≠ 0 := by
  have huu : uu S A B i j ≠ 0 := uu_ne_zero S h i j
  have hι : ι (gC * gram S A B i j) ≠ 0 := by
    change uu S A B i j ≠ 0
    exact uu_ne_zero S h i j
  have hprod : gC * gram S A B i j ≠ 0 := by
    intro h0
    apply hι
    simpa [h0]
  intro hg
  apply hprod
  simpa [hg]

/-- `ι (gram ...)` is nonzero. -/
lemma tri_ι_gram_ne_zero (S : CompleteMUB) {A B : Fin 8} (h : A ≠ B) (i j : ZMod 7) :
    ι (gram S A B i j) ≠ 0 := by
  intro h0
  have hg : gram S A B i j = 0 := by
    simpa using (congrArg ι.symm h0)
  exact tri_gram_ne_zero S h i j hg

/-- The row factor `αf` is nonzero. -/
lemma tri_alphaf_ne_zero (S : CompleteMUB) {A B : Fin 8} (h : A ≠ B) (i : ZMod 7) :
    αf S A B i ≠ 0 := by
  unfold αf
  rw [div_eq_mul_inv]
  exact mul_ne_zero (mul_ne_zero tri_ι_gC_ne_zero (tri_ι_gram_ne_zero S h i 0))
    (inv_ne_zero (tri_ι_gram_ne_zero S h 0 0))

/-- The column factor `βf` is nonzero. -/
lemma tri_betaf_ne_zero (S : CompleteMUB) {A B : Fin 8} (h : A ≠ B) (j : ZMod 7) :
    βf S A B j ≠ 0 := by
  unfold βf
  exact tri_ι_gram_ne_zero S h 0 j

/-- The valuation sum of the axis `tx` = row sum of `αf_AB` + column sum of `βf_CA`. -/
lemma tri_sum_val_tx_aux (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hCA : C ≠ A) :
    (∑ i, val (tx S A B C i)) = (∑ i, val (αf S A B i)) + (∑ i, val (βf S C A i)) := by
  calc
    (∑ i, val (tx S A B C i)) = ∑ i, (val (αf S A B i) + val (βf S C A i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [tx, val_mul (tri_alphaf_ne_zero S hAB i) (tri_betaf_ne_zero S hCA i)]
    _ = (∑ i, val (αf S A B i)) + (∑ i, val (βf S C A i)) := by
      rw [Finset.sum_add_distrib]

/-- The valuation sum of the axis `ty` = column sum of `βf_AB` + row sum of `αf_BC`. -/
lemma tri_sum_val_ty_aux (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hBC : B ≠ C) :
    (∑ j, val (ty S A B C j)) = (∑ j, val (βf S A B j)) + (∑ j, val (αf S B C j)) := by
  calc
    (∑ j, val (ty S A B C j)) = ∑ j, (val (βf S A B j) + val (αf S B C j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ty, val_mul (tri_betaf_ne_zero S hAB j) (tri_alphaf_ne_zero S hBC j)]
    _ = (∑ j, val (βf S A B j)) + (∑ j, val (αf S B C j)) := by
      rw [Finset.sum_add_distrib]

/-- The valuation sum of the axis `tz` = column sum of `βf_BC` + row sum of `αf_CA`. -/
lemma tri_sum_val_tz_aux (S : CompleteMUB) (A B C : Fin 8) (hBC : B ≠ C) (hCA : C ≠ A) :
    (∑ k, val (tz S A B C k)) = (∑ k, val (βf S B C k)) + (∑ k, val (αf S C A k)) := by
  calc
    (∑ k, val (tz S A B C k)) = ∑ k, (val (βf S B C k) + val (αf S C A k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [tz, val_mul (tri_betaf_ne_zero S hBC k) (tri_alphaf_ne_zero S hCA k)]
    _ = (∑ k, val (βf S B C k)) + (∑ k, val (αf S C A k)) := by
      rw [Finset.sum_add_distrib]

/-- `U_AB * U_BA = (ι gC)^2 • 1`, from `sum_uu_mul` and `uu S A A = ι gC • 1`. -/
lemma tri_uu_mat_mul_reverse (S : CompleteMUB) (A B : Fin 8) :
    (Matrix.of (fun i j => uu S A B i j)) * (Matrix.of (fun i j => uu S B A i j)) =
      (ι gC) ^ 2 • (1 : Matrix (ZMod 7) (ZMod 7) ℂ_[7]) := by
  rw [tri_uu_mat_mul_BC S A B A]
  rw [tri_uu_mat_AA_smul_one S A]
  rw [smul_smul]
  rw [show ι gC * ι gC = (ι gC) ^ 2 by ring]

/-- The determinant of the matrix `u_AB` is nonzero: `U_AB * U_BA = (ι gC)^2 • 1` gives a product
of determinants equal to `(ι gC)^14 ≠ 0`. -/
lemma tri_uu_mat_det_ne_zero (S : CompleteMUB) (A B : Fin 8) (hAB : A ≠ B) (hU : label S A B = .U) :
    det (Matrix.of (fun i j => uu S A B i j)) ≠ 0 := by
  have hprod : det (Matrix.of (fun i j => uu S A B i j)) *
        det (Matrix.of (fun i j => uu S B A i j)) = ((ι gC) ^ 2) ^ 7 := by
    rw [← Matrix.det_mul]
    rw [tri_uu_mat_mul_reverse S A B]
    rw [Matrix.det_smul, Matrix.det_one, mul_one, ZMod.card]
  have hne : ((ι gC) ^ 2) ^ 7 ≠ 0 := by
    rw [← pow_mul]
    rw [show (2 * 7 : ℕ) = 14 by norm_num]
    exact pow_ne_zero 14 tri_ι_gC_ne_zero
  intro hdet0
  have hzero : det (Matrix.of (fun i j => uu S A B i j)) *
      det (Matrix.of (fun i j => uu S B A i j)) = 0 := by
    rw [hdet0, zero_mul]
  have hcontra : ((ι gC) ^ 2) ^ 7 = 0 := hprod.symm.trans hzero
  exact hne hcontra

/-! Decomposition lemmas for the valuation of the determinant of a single edge. -/

/-- `val` is additive on finite products of nonzero factors. -/
lemma val_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ_[7]) (hf : ∀ i ∈ s, f i ≠ 0) :
    val (s.prod f) = s.sum (fun i => val (f i)) := by
  classical
  revert hf
  revert f
  refine Finset.induction_on s ?_ ?_
  · intro f hf
    simp [val_one]
  · intro a s has ih f hf
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have hprod : s.prod f ≠ 0 := (Finset.prod_ne_zero_iff).mpr hfs
    rw [val_mul (hf a (Finset.mem_insert_self a s)) hprod]
    rw [ih f hfs]

/-- `val` is additive on nonzero products over a finite type. -/
lemma val_prod_univ {ι : Type*} [Fintype ι] (f : ι → ℂ_[7]) (hf : ∀ i, f i ≠ 0) :
    val (∏ i, f i) = ∑ i, val (f i) := by
  simpa using val_prod (Finset.univ : Finset ι) f (fun i _ => hf i)

/-- For a `U` edge, the two reduced ranks sum to seven. -/
lemma tri_rank_pair_sum (S : CompleteMUB) (X Y : Fin 8) (hXY : X ≠ Y) (hU : label S X Y = .U) :
    (Mmat S X Y).rank + (einv (Mmat S X Y)).rank = 7 := by
  rcases tri_rank_pair S X Y hXY hU with ⟨hr, he⟩ | ⟨hr, he⟩ <;> omega

/-- Left multiplication by a diagonal matrix: `(diagonal d * M) i j = d i * M i j`. -/
lemma tri_diagonal_mul_apply (d : ZMod 7 → ℂ_[7]) (M : Matrix (ZMod 7) (ZMod 7) ℂ_[7])
    (i j : ZMod 7) :
    (Matrix.diagonal d * M) i j = d i * M i j := by
  classical
  rw [Matrix.mul_apply]
  calc
    (∑ k, (Matrix.diagonal d) i k * M k j)
        = (Matrix.diagonal d) i i * M i j := by
          exact Finset.sum_eq_single i
            (by intro b hb hbi; simp [Matrix.diagonal_apply, hbi.symm])
            (by intro h; exact False.elim (h (Finset.mem_univ i)))
    _ = d i * M i j := by simp [Matrix.diagonal_apply]

/-- Right multiplication by a diagonal matrix: `(M * diagonal d) i j = M i j * d j`. -/
lemma tri_mul_diagonal_apply (d : ZMod 7 → ℂ_[7]) (M : Matrix (ZMod 7) (ZMod 7) ℂ_[7])
    (i j : ZMod 7) :
    (M * Matrix.diagonal d) i j = M i j * d j := by
  classical
  rw [Matrix.mul_apply]
  calc
    (∑ k, M i k * (Matrix.diagonal d) k j)
        = M i j * (Matrix.diagonal d) j j := by
          exact Finset.sum_eq_single j
            (by intro b hb hbj; simp [Matrix.diagonal_apply, hbj])
            (by intro h; exact False.elim (h (Finset.mem_univ j)))
    _ = M i j * d j := by simp [Matrix.diagonal_apply]

/-- `det(u_AB) = (∏ α) · det(ι ∘ cross) · (∏ β)`: the determinant splits into row factors and
column factors. (`A ≠ B` makes `uu_cross_factor` applicable.) -/
lemma tri_det_uu_factor_ne (S : CompleteMUB) {A B : Fin 8} (hAB : A ≠ B) :
    det (Matrix.of (fun i j => uu S A B i j)) =
      (∏ i, αf S A B i) * det (Matrix.of (fun i j => ι (cross S A B i j))) * (∏ j, βf S A B j) := by
  have hdecomp : Matrix.of (fun i j => uu S A B i j) =
      (Matrix.diagonal (fun i => αf S A B i)) *
        (Matrix.of (fun i j => ι (cross S A B i j))) *
        (Matrix.diagonal (fun j => βf S A B j)) := by
    ext i j
    simp only [Matrix.of_apply]
    calc
      uu S A B i j = αf S A B i * βf S A B j * ι (cross S A B i j) := by
        rw [uu_cross_factor S hAB i j]
      _ = (αf S A B i * ι (cross S A B i j)) * βf S A B j := by ring
      _ = ((Matrix.diagonal (fun i => αf S A B i)) *
            (Matrix.of (fun i j => ι (cross S A B i j)))) i j * βf S A B j := by
            rw [tri_diagonal_mul_apply (fun i => αf S A B i) (Matrix.of (fun i j => ι (cross S A B i j))) i j]
            simp only [Matrix.of_apply]
      _ = ((Matrix.diagonal (fun i => αf S A B i)) *
            (Matrix.of (fun i j => ι (cross S A B i j))) *
            (Matrix.diagonal (fun j => βf S A B j))) i j := by
            rw [tri_mul_diagonal_apply (fun j => βf S A B j)
              (Matrix.diagonal (fun i => αf S A B i) * Matrix.of (fun i j => ι (cross S A B i j))) i j]
  rw [hdecomp]
  rw [Matrix.det_mul, Matrix.det_mul]
  rw [Matrix.det_diagonal, Matrix.det_diagonal]

/-- A single edge: `val det(u_AB) = Σ val α + Σ val β + 6 (7 - rank)`. -/
lemma tri_val_det_uu_single (S : CompleteMUB) (A B : Fin 8) (hAB : A ≠ B) (hU : label S A B = .U) :
    val (det (Matrix.of (fun i j => uu S A B i j))) =
      (∑ i, val (αf S A B i)) + (∑ j, val (βf S A B j)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S A B).rank : ℝ)) := by
  rw [tri_det_uu_factor_ne S hAB]
  have hprodα_ne : (∏ i, αf S A B i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact tri_alphaf_ne_zero S hAB i
  have hprodβ_ne : (∏ j, βf S A B j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact tri_betaf_ne_zero S hAB j
  have hdetC_ne : det (Matrix.of (fun i j => ι (cross S A B i j))) ≠ 0 := by
    intro h0
    apply (tri_uu_mat_det_ne_zero S A B hAB hU)
    rw [tri_det_uu_factor_ne S hAB, h0]
    simp
  have hdetC : val (det (Matrix.of (fun i j => ι (cross S A B i j)))) =
      (6 : ℝ) * ((7 : ℝ) - ((Mmat S A B).rank : ℝ)) := by
    have hch := CHad.val_det (H := Matrix.of (cross S A B)) (cross_chad S hAB)
      (by
        intro i j
        simpa [Matrix.of_apply] using (label_eq_U_iff S hAB).mp hU |>.1 i j)
      (by simpa [Mmat] using (tri_rank_pair_sum S A B hAB hU))
    simpa [Matrix.of_apply, Mmat] using hch
  rw [tri_val_mul_three hprodα_ne hdetC_ne hprodβ_ne,
      val_prod_univ (fun i => αf S A B i) (fun i => tri_alphaf_ne_zero S hAB i),
      val_prod_univ (fun j => βf S A B j) (fun j => tri_betaf_ne_zero S hAB j),
      hdetC]
  ring

/-- The valuation of the determinant of the triangle-product matrix equals the sum of the
valuations of the three axes plus three depth terms `6 (7 - rank)`. -/
lemma val_det_three_eq_sum (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U) :
    val (det ((Matrix.of (fun i j => uu S A B i j)) * (Matrix.of (fun i j => uu S B C i j)) *
        (Matrix.of (fun i j => uu S C A i j)))) =
      (∑ i, val (tx S A B C i)) + (∑ j, val (ty S A B C j)) + (∑ k, val (tz S A B C k)) +
        ((6 : ℝ) * ((7 : ℝ) - ((Mmat S A B).rank : ℝ)) +
         (6 : ℝ) * ((7 : ℝ) - ((Mmat S B C).rank : ℝ)) +
         (6 : ℝ) * ((7 : ℝ) - ((Mmat S C A).rank : ℝ))) := by
  have hval : val (det ((Matrix.of (fun i j => uu S A B i j)) * (Matrix.of (fun i j => uu S B C i j)) *
        (Matrix.of (fun i j => uu S C A i j)))) =
      val (det (Matrix.of (fun i j => uu S A B i j))) + val (det (Matrix.of (fun i j => uu S B C i j))) +
        val (det (Matrix.of (fun i j => uu S C A i j))) := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact tri_val_mul_three
      (tri_uu_mat_det_ne_zero S A B hAB h1)
      (tri_uu_mat_det_ne_zero S B C hBC h2)
      (tri_uu_mat_det_ne_zero S C A hCA h3)
  have hA : val (det (Matrix.of (fun i j => uu S A B i j))) =
      (∑ i, val (αf S A B i)) + (∑ j, val (βf S A B j)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S A B).rank : ℝ)) :=
    tri_val_det_uu_single S A B hAB h1
  have hB : val (det (Matrix.of (fun i j => uu S B C i j))) =
      (∑ j, val (αf S B C j)) + (∑ k, val (βf S B C k)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S B C).rank : ℝ)) :=
    tri_val_det_uu_single S B C hBC h2
  have hC : val (det (Matrix.of (fun i j => uu S C A i j))) =
      (∑ k, val (αf S C A k)) + (∑ i, val (βf S C A i)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S C A).rank : ℝ)) :=
    tri_val_det_uu_single S C A hCA h3
  have htx : (∑ i, val (tx S A B C i)) = (∑ i, val (αf S A B i)) + (∑ i, val (βf S C A i)) :=
    tri_sum_val_tx_aux S A B C hAB hCA
  have hty : (∑ j, val (ty S A B C j)) = (∑ j, val (βf S A B j)) + (∑ j, val (αf S B C j)) :=
    tri_sum_val_ty_aux S A B C hAB hBC
  have htz : (∑ k, val (tz S A B C k)) = (∑ k, val (βf S B C k)) + (∑ k, val (αf S C A k)) :=
    tri_sum_val_tz_aux S A B C hBC hCA
  nlinarith [hval, hA, hB, hC, htx, hty, htz]

/-- Summing a constant real over `ZMod 7` gives seven times the constant. -/
lemma sum_const_zmod7 (c : ℝ) : (∑ _i : ZMod 7, c) = 7 * c := by
  simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- On a constant axis, the sum of the valuations equals `7 · val(0)`. -/
lemma sum_val_tx_const (S : CompleteMUB) (A B C : Fin 8)
    (hx : ∀ i i', val (tx S A B C i) = val (tx S A B C i')) :
    (∑ i, val (tx S A B C i)) = 7 * val (tx S A B C (0 : ZMod 7)) := by
  calc
    (∑ i, val (tx S A B C i)) = ∑ i : ZMod 7, val (tx S A B C (0 : ZMod 7)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hx i (0 : ZMod 7)
    _ = 7 * val (tx S A B C (0 : ZMod 7)) :=
      sum_const_zmod7 (val (tx S A B C (0 : ZMod 7)))

lemma sum_val_ty_const (S : CompleteMUB) (A B C : Fin 8)
    (hy : ∀ j j', val (ty S A B C j) = val (ty S A B C j')) :
    (∑ j, val (ty S A B C j)) = 7 * val (ty S A B C (0 : ZMod 7)) := by
  calc
    (∑ j, val (ty S A B C j)) = ∑ j : ZMod 7, val (ty S A B C (0 : ZMod 7)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hy j (0 : ZMod 7)
    _ = 7 * val (ty S A B C (0 : ZMod 7)) :=
      sum_const_zmod7 (val (ty S A B C (0 : ZMod 7)))

lemma sum_val_tz_const (S : CompleteMUB) (A B C : Fin 8)
    (hz : ∀ k k', val (tz S A B C k) = val (tz S A B C k')) :
    (∑ k, val (tz S A B C k)) = 7 * val (tz S A B C (0 : ZMod 7)) := by
  calc
    (∑ k, val (tz S A B C k)) = ∑ k : ZMod 7, val (tz S A B C (0 : ZMod 7)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hz k (0 : ZMod 7)
    _ = 7 * val (tz S A B C (0 : ZMod 7)) :=
      sum_const_zmod7 (val (tz S A B C (0 : ZMod 7)))

/-- Core of step (i) of the constant case: `7K = 63 - d_AB - d_BC - d_CA`,
where `K = val (tx 0) + val (ty 0) + val (tz 0)` and `d = 6 (7 - rank)`.
(Determinant argument: `det(u_AB u_BC u_CA) = (ι g)^21`, `val det u = Σ val α + Σ val β + d`, and
the constant axes relate the sums over α/β to `7K`.) -/
lemma tri_const_7K_eq (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (hx : ∀ i i', val (tx S A B C i) = val (tx S A B C i'))
    (hy : ∀ j j', val (ty S A B C j) = val (ty S A B C j'))
    (hz : ∀ k k', val (tz S A B C k) = val (tz S A B C k')) :
    (7 : ℝ) * (val (tx S A B C (0 : ZMod 7)) + val (ty S A B C (0 : ZMod 7)) +
      val (tz S A B C (0 : ZMod 7))) =
      63 - ((6 : ℝ) * ((7 : ℝ) - ((Mmat S A B).rank : ℝ)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S B C).rank : ℝ)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S C A).rank : ℝ))) := by
  have hdet : val (det ((Matrix.of (fun i j => uu S A B i j)) * (Matrix.of (fun i j => uu S B C i j)) *
        (Matrix.of (fun i j => uu S C A i j)))) = 63 :=
    val_det_uu_three S A B C hAB hBC hCA
  have hsum : val (det ((Matrix.of (fun i j => uu S A B i j)) * (Matrix.of (fun i j => uu S B C i j)) *
        (Matrix.of (fun i j => uu S C A i j)))) =
      (∑ i, val (tx S A B C i)) + (∑ j, val (ty S A B C j)) + (∑ k, val (tz S A B C k)) +
        ((6 : ℝ) * ((7 : ℝ) - ((Mmat S A B).rank : ℝ)) +
         (6 : ℝ) * ((7 : ℝ) - ((Mmat S B C).rank : ℝ)) +
         (6 : ℝ) * ((7 : ℝ) - ((Mmat S C A).rank : ℝ))) :=
    val_det_three_eq_sum S A B C hAB hBC hCA h1 h2 h3
  have hstx : (∑ i, val (tx S A B C i)) = 7 * val (tx S A B C (0 : ZMod 7)) :=
    sum_val_tx_const S A B C hx
  have hsty : (∑ j, val (ty S A B C j)) = 7 * val (ty S A B C (0 : ZMod 7)) :=
    sum_val_ty_const S A B C hy
  have hstz : (∑ k, val (tz S A B C k)) = 7 * val (tz S A B C (0 : ZMod 7)) :=
    sum_val_tz_const S A B C hz
  nlinarith [hsum, hdet, hstx, hsty, hstz]

/-- Step (i) of the constant case: with `K = val (tx 0) + val (ty 0) + val (tz 0)`, the
determinant argument gives `7K = 63 - d_AB - d_BC - d_CA` (`d = 6(7 - rank) ∈ {18,24}`), hence
`|K| ≤ 9/7 < 3`. -/
lemma tri_const_K_bound (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (hx : ∀ i i', val (tx S A B C i) = val (tx S A B C i'))
    (hy : ∀ j j', val (ty S A B C j) = val (ty S A B C j'))
    (hz : ∀ k k', val (tz S A B C k) = val (tz S A B C k')) :
    |val (tx S A B C (0 : ZMod 7)) + val (ty S A B C (0 : ZMod 7)) +
      val (tz S A B C (0 : ZMod 7))| ≤ (9 : ℝ) / 7 := by
  have h7K : (7 : ℝ) * (val (tx S A B C (0 : ZMod 7)) + val (ty S A B C (0 : ZMod 7)) +
      val (tz S A B C (0 : ZMod 7))) =
      63 - ((6 : ℝ) * ((7 : ℝ) - ((Mmat S A B).rank : ℝ)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S B C).rank : ℝ)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S C A).rank : ℝ))) :=
    tri_const_7K_eq S A B C hAB hBC hCA h1 h2 h3 hx hy hz
  have hbound : |63 - ((6 : ℝ) * ((7 : ℝ) - ((Mmat S A B).rank : ℝ)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S B C).rank : ℝ)) +
        (6 : ℝ) * ((7 : ℝ) - ((Mmat S C A).rank : ℝ)))| ≤ 9 := by
    apply tri_K_abs_bound_aux
    · rcases tri_rank_pair S A B hAB h1 with h | h
      · right; rw [h.1]; norm_num
      · left; rw [h.1]; norm_num
    · rcases tri_rank_pair S B C hBC h2 with h | h
      · right; rw [h.1]; norm_num
      · left; rw [h.1]; norm_num
    · rcases tri_rank_pair S C A hCA h3 with h | h
      · right; rw [h.1]; norm_num
      · left; rw [h.1]; norm_num
  have h7Kabs : |(7 : ℝ) * (val (tx S A B C (0 : ZMod 7)) + val (ty S A B C (0 : ZMod 7)) +
      val (tz S A B C (0 : ZMod 7)))| ≤ 9 := by
    rw [h7K]
    exact hbound
  have h7abs : 7 * |val (tx S A B C (0 : ZMod 7)) + val (ty S A B C (0 : ZMod 7)) +
      val (tz S A B C (0 : ZMod 7))| ≤ 9 := by
    have h := h7Kabs
    rw [abs_mul] at h
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 7 by norm_num)] at h
    simpa using h
  have hfinal : |val (tx S A B C (0 : ZMod 7)) + val (ty S A B C (0 : ZMod 7)) +
      val (tz S A B C (0 : ZMod 7))| ≤ (9 : ℝ) / 7 := by
    nlinarith [show (0 : ℝ) < 7 by norm_num]
  exact hfinal

/-- If `max r s + max (7 - r) (7 - s) ≤ 7`, then `r = s` (the purely combinatorial end of the
dichotomy `{3,4}` for the ranks). -/
lemma tri_rank_eq_of_max_bound {r s : ℕ}
    (h : max r s + max (7 - r) (7 - s) ≤ 7) : r = s := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : s + (7 - r) ≤ 7 := by
      rw [← max_eq_right hlt.le]
      rw [← max_eq_left (Nat.sub_le_sub_left hlt.le 7)]
      exact h
    omega
  · have h1 : r + (7 - s) ≤ 7 := by
      rw [← max_eq_left hgt.le]
      rw [← max_eq_right (Nat.sub_le_sub_left hgt.le 7)]
      exact h
    omega

/-- If all terms are integral and the sum has positive valuation, then the reduced sum is zero. -/
private lemma red_sum_eq_zero_of_val_pos (f : ZMod 7 → ℂ_[7]) (hf : ∀ i, ‖f i‖ ≤ 1)
    {s : ℂ_[7]} (hs : ∑ i, f i = s) (hs0 : s ≠ 0) (hv : 0 < val s) :
    ∑ i, red (f i) = 0 := by
  rw [← red_sum Finset.univ f (fun i _ => hf i), hs]
  have hlt : ‖s‖ < 1 := (val_pos_iff hs0).mp hv
  exact (red_eq_zero_iff hlt.le).mpr hlt

/-- The linear-algebraic part of the dimension bound at a vertex: if the cross pairing of two
residual matrices vanishes after a row scaling `e`, then the sum of the column spaces of the two
blocks is orthogonal to the sum of their inverse column spaces, so
`max r₁ r₂ + max (7-r₁) (7-r₂) ≤ 7`. -/
private lemma vertex_dim_bound (M1 M2 : Matrix (ZMod 7) (ZMod 7) k7) (h1 : ResHad M1)
    (h2 : ResHad M2) (e : ZMod 7 → k7) (he : ∀ i, e i ≠ 0)
    (P1 : ∀ j k, ∑ i, M1 i j / M2 i k * (e i)⁻¹ = 0)
    (P2 : ∀ j k, ∑ i, M2 i k / M1 i j * e i = 0)
    (hs1 : M1.rank + (einv M1).rank = 7) (hs2 : M2.rank + (einv M2).rank = 7) :
    max M1.rank M2.rank + max (7 - M1.rank) (7 - M2.rank) ≤ 7 := by
  classical
  let B : LinearMap.BilinForm k7 (ZMod 7 → k7) :=
    (LinearMap.mul k7 (ZMod 7 → k7)).compr₂ (sumFun k7)
  have hBapp : ∀ x y, B x y = ∑ i, x i * y i := fun x y => rfl
  have hnd : B.Nondegenerate := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · funext i
      have := hx (Pi.single i 1)
      rw [hBapp] at this
      simpa [Pi.single_apply] using this
    · funext i
      have := hx (Pi.single i 1)
      rw [hBapp] at this
      simpa [Pi.single_apply, mul_comm] using this
  -- generators
  let c1 : ZMod 7 → (ZMod 7 → k7) := fun j i => M1 i j
  let c2 : ZMod 7 → (ZMod 7 → k7) := fun k i => e i * M2 i k
  let d1 : ZMod 7 → (ZMod 7 → k7) := fun j i => (M1 i j)⁻¹
  let d2 : ZMod 7 → (ZMod 7 → k7) := fun k i => (e i)⁻¹ * (M2 i k)⁻¹
  let U : Submodule k7 (ZMod 7 → k7) := Submodule.span k7 (Set.range c1 ∪ Set.range c2)
  let V : Submodule k7 (ZMod 7 → k7) := Submodule.span k7 (Set.range d1 ∪ Set.range d2)
  -- orthogonality: first for the generators
  have hgen : ∀ x ∈ Set.range c1 ∪ Set.range c2, ∀ y ∈ Set.range d1 ∪ Set.range d2,
      B x y = 0 := by
    rintro x (⟨j, rfl⟩ | ⟨k, rfl⟩) y (⟨j', rfl⟩ | ⟨k', rfl⟩) <;> rw [hBapp]
    · simpa [c1, d1] using h1.col_orth j j'
    · have := P1 j k'
      simpa [c1, d2, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    · have := P2 j' k
      simpa [c2, d1, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    · have := h2.col_orth k k'
      have hrw : ∀ i, e i * M2 i k * ((e i)⁻¹ * (M2 i k')⁻¹) = M2 i k * (M2 i k')⁻¹ := by
        intro i; field_simp [he i]
      simpa [c2, d2, hrw] using this
  have horth : V ≤ B.orthogonal U := by
    rw [Submodule.span_le]
    intro y hy
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    show B x y = 0
    induction hx using Submodule.span_induction with
    | mem x hx => exact hgen x hx y hy
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply, hx, hz, add_zero]
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hdim : Module.finrank k7 U + Module.finrank k7 V ≤ 7 := by
    have h := Submodule.finrank_mono horth
    rw [LinearMap.BilinForm.finrank_orthogonal hnd, Module.finrank_fintype_fun_eq_card,
      ZMod.card] at h
    have hU7 : Module.finrank k7 U ≤ 7 := by
      have := Submodule.finrank_le U
      rwa [Module.finrank_fintype_fun_eq_card, ZMod.card] at this
    omega
  -- lower bound
  have hdiag : ∀ (N : Matrix (ZMod 7) (ZMod 7) k7) (f : ZMod 7 → k7), (∀ i, f i ≠ 0) →
      Module.finrank k7 (Submodule.span k7 (Set.range fun k i => f i * N i k)) = N.rank := by
    intro N f hf
    have hu : IsUnit (Matrix.diagonal f).det := by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun i _ => hf i
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ N hu, ← Matrix.finrank_span_range_col]
    have hfun : (fun k i => f i * N i k) = (Matrix.diagonal f * N).col := by
      funext k i; simp [Matrix.col, Matrix.diagonal_mul]
    rw [hfun]
  have hc1 : M1.rank ≤ Module.finrank k7 U := by
    rw [← Matrix.finrank_span_range_col M1]
    exact Submodule.finrank_mono (Submodule.span_mono (fun x hx => Or.inl hx))
  have hc2 : M2.rank ≤ Module.finrank k7 U := by
    rw [← hdiag M2 e he]
    exact Submodule.finrank_mono (Submodule.span_mono Set.subset_union_right)
  have hd1 : (einv M1).rank ≤ Module.finrank k7 V := by
    rw [← Matrix.finrank_span_range_col (einv M1)]
    exact Submodule.finrank_mono (Submodule.span_mono (by
      rintro _ ⟨j, rfl⟩; exact Or.inl ⟨j, by funext i; simp [d1, einv, Matrix.col]⟩))
  have hd2 : (einv M2).rank ≤ Module.finrank k7 V := by
    rw [← hdiag (einv M2) (fun i => (e i)⁻¹) (fun i => inv_ne_zero (he i))]
    exact Submodule.finrank_mono (Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩; exact Or.inr ⟨k, by funext i; simp [d2, einv]⟩))
  omega

/-- Core of step (ii) of the constant case: at the vertex `X`, the (reduced) normalized column
spaces and inverse column spaces of the two outgoing blocks are orthogonal, so
`max rXY rXZ + max (7 - rXY) (7 - rXZ) ≤ 7`.
(Since `X` is constant, both outgoing blocks can be normalized simultaneously by a common row
scaling (according to valuations) and column scalings; the cross pairings `∑_i x̃_i/ỹ_i` have
valuations `3 - K > 0` and `3 + K > 0` and reduce to zero; the pairing within the same basis is
`7δ` (valuation ≥ 6) and also reduces to zero.) -/
lemma tri_vertex_rank_bound (S : CompleteMUB) (X Y Z : Fin 8)
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hZX : Z ≠ X)
    (h1 : label S X Y = .U) (h2 : label S Y Z = .U) (h3 : label S Z X = .U)
    (hx : ∀ i i', val (tx S X Y Z i) = val (tx S X Y Z i'))
    (hy : ∀ j j', val (ty S X Y Z j) = val (ty S X Y Z j'))
    (hz : ∀ k k', val (tz S X Y Z k) = val (tz S X Y Z k')) :
    max (Mmat S X Y).rank (Mmat S X Z).rank +
      max (7 - (Mmat S X Y).rank) (7 - (Mmat S X Z).rank) ≤ 7 := by
  have hXZ : X ≠ Z := fun h => hZX h.symm
  have hZY : Z ≠ Y := fun h => hYZ h.symm
  have hYX : Y ≠ X := fun h => hXY h.symm
  have h3' : label S X Z = .U := (label_symm S X Z).trans h3
  have hcXY : ∀ i j, ‖ι (cross S X Y i j)‖ = 1 := ((label_eq_U_iff S hXY).mp h1).1
  have hcYZ : ∀ i j, ‖ι (cross S Y Z i j)‖ = 1 := ((label_eq_U_iff S hYZ).mp h2).1
  have hcZX : ∀ i j, ‖ι (cross S Z X i j)‖ = 1 := ((label_eq_U_iff S hZX).mp h3).1
  have hcXZ : ∀ i j, ‖ι (cross S X Z i j)‖ = 1 := ((label_eq_U_iff S hXZ).mp h3').1
  have hR1 : ResHad (Mmat S X Y) :=
    CHad.resHad (cross_chad S hXY) (fun i j => by simpa [Matrix.of_apply] using hcXY i j)
  have hR2 : ResHad (Mmat S X Z) :=
    CHad.resHad (cross_chad S hXZ) (fun i j => by simpa [Matrix.of_apply] using hcXZ i j)
  have htx0 : ∀ i, tx S X Y Z i ≠ 0 := fun i => by
    unfold tx; exact mul_ne_zero (tri_alphaf_ne_zero S hXY i) (tri_betaf_ne_zero S hZX i)
  have hty0 : ∀ j, ty S X Y Z j ≠ 0 := fun j => by
    unfold ty; exact mul_ne_zero (tri_betaf_ne_zero S hXY j) (tri_alphaf_ne_zero S hYZ j)
  have htz0 : ∀ k, tz S X Y Z k ≠ 0 := fun k => by
    unfold tz; exact mul_ne_zero (tri_betaf_ne_zero S hYZ k) (tri_alphaf_ne_zero S hZX k)
  have hc0 : ∀ j k, ι (cross S Y Z j k) ≠ 0 := fun j k h => by
    have := hcYZ j k; rw [h, norm_zero] at this; exact zero_ne_one this
  have hcv : ∀ j k, val (ι (cross S Y Z j k)) = 0 := fun j k =>
    (val_eq_zero_iff (hc0 j k)).mpr (hcYZ j k)
  -- ratio of the row scalings
  let r : ZMod 7 → ℂ_[7] := fun i => tx S X Y Z i / tx S X Y Z 0
  have hr0 : ∀ i, r i ≠ 0 := fun i => div_ne_zero (htx0 i) (htx0 0)
  have hrn : ∀ i, ‖r i‖ = 1 := by
    intro i
    rw [← val_eq_zero_iff (hr0 i)]
    show val (tx S X Y Z i / tx S X Y Z 0) = 0
    rw [val_div (htx0 i) (htx0 0), hx i 0, sub_self]
  let f : ZMod 7 → ZMod 7 → ZMod 7 → ℂ_[7] := fun j k i =>
    ι (cross S X Y i j) * ι (cross S Z X k i) * r i
  have hfn : ∀ j k i, ‖f j k i‖ = 1 := by
    intro j k i
    show ‖ι (cross S X Y i j) * ι (cross S Z X k i) * r i‖ = 1
    rw [norm_mul, norm_mul, hcXY, hcZX, hrn, one_mul, one_mul]
  have hf0 : ∀ j k i, f j k i ≠ 0 := fun j k i h => by
    have := hfn j k i; rw [h, norm_zero] at this; exact zero_ne_one this
  -- two identities
  let T : ZMod 7 → ZMod 7 → ℂ_[7] := fun j k =>
    ty S X Y Z j * tz S X Y Z k * ι (cross S Y Z j k) * tx S X Y Z 0
  have hT0 : ∀ j k, T j k ≠ 0 := fun j k =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hty0 j) (htz0 k)) (hc0 j k)) (htx0 0)
  have hTv : ∀ j k, val (T j k) = val (tx S X Y Z 0) + val (ty S X Y Z 0) +
      val (tz S X Y Z 0) := by
    intro j k
    show val (ty S X Y Z j * tz S X Y Z k * ι (cross S Y Z j k) * tx S X Y Z 0) = _
    rw [val_mul (mul_ne_zero (mul_ne_zero (hty0 j) (htz0 k)) (hc0 j k)) (htx0 0),
      val_mul (mul_ne_zero (hty0 j) (htz0 k)) (hc0 j k), val_mul (hty0 j) (htz0 k),
      hcv, hy j 0, hz k 0]
    ring
  have hidA : ∀ j k, ∑ i, f j k i = -ι gC / T j k := by
    intro j k
    have hterm : ∀ i, f j k i =
        uu S X Y i j * uu S Y Z j k * uu S Z X k i / T j k := by
      intro i
      rw [tri_eq S hXY hYZ hZX i j k]
      show ι (cross S X Y i j) * ι (cross S Z X k i) * (tx S X Y Z i / tx S X Y Z 0) =
        tx S X Y Z i * ty S X Y Z j * tz S X Y Z k *
          (ι (cross S X Y i j) * ι (cross S Y Z j k) * ι (cross S Z X k i)) /
          (ty S X Y Z j * tz S X Y Z k * ι (cross S Y Z j k) * tx S X Y Z 0)
      field_simp [htx0 0, hty0 j, htz0 k, hc0 j k]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div, sum_tri S hXY hYZ hZX j k]
  have hidB : ∀ j k, ∑ i, (f j k i)⁻¹ = ι gC * T j k := by
    intro j k
    have hterm : ∀ i, (f j k i)⁻¹ =
        -T j k * (uu S X Z i k * uu S Z Y k j * uu S Y X j i) := by
      intro i
      have he := tri_eq S hXY hYZ hZX i j k
      have hu1 := uu_ne_zero S hXY i j
      have hu2 := uu_ne_zero S hYZ j k
      have hu3 := uu_ne_zero S hZX k i
      rw [uu_swap S hXY i j, uu_swap S hYZ j k, uu_swap S hZX k i]
      have hprod : (f j k i) * (uu S X Y i j * uu S Y Z j k * uu S Z X k i)⁻¹ * T j k = 1 := by
        rw [he]
        show ι (cross S X Y i j) * ι (cross S Z X k i) * (tx S X Y Z i / tx S X Y Z 0) *
          (tx S X Y Z i * ty S X Y Z j * tz S X Y Z k *
            (ι (cross S X Y i j) * ι (cross S Y Z j k) * ι (cross S Z X k i)))⁻¹ *
          (ty S X Y Z j * tz S X Y Z k * ι (cross S Y Z j k) * tx S X Y Z 0) = 1
        have hc1 : ι (cross S X Y i j) ≠ 0 := fun h => by
          have := hcXY i j; rw [h, norm_zero] at this; exact zero_ne_one this
        have hc2 : ι (cross S Z X k i) ≠ 0 := fun h => by
          have := hcZX k i; rw [h, norm_zero] at this; exact zero_ne_one this
        field_simp [htx0 0, htx0 i, hty0 j, htz0 k, hc0 j k, hc1, hc2]
      have hinv : (f j k i)⁻¹ = (uu S X Y i j * uu S Y Z j k * uu S Z X k i)⁻¹ * T j k :=
        inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hprod)
      rw [hinv]
      field_simp [hu1, hu2, hu3, hT0 j k]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum,
      sum_tri S hXZ hZY hYX k j]
    ring
  -- valuations
  have hK := abs_le.mp (tri_const_K_bound S X Y Z hXY hYZ hZX h1 h2 h3 hx hy hz)
  have hvA : ∀ j k, 0 < val (-ι gC / T j k) := by
    intro j k
    rw [val_div (neg_ne_zero.mpr tri_ι_gC_ne_zero) (hT0 j k), val_neg, val_ι_gC, hTv]
    linarith [hK.2]
  have hvB : ∀ j k, 0 < val (ι gC * T j k) := by
    intro j k
    rw [val_mul tri_ι_gC_ne_zero (hT0 j k), val_ι_gC, hTv]
    linarith [hK.1]
  -- reduction
  have hred_f : ∀ j k i,
      red (f j k i) = Mmat S X Y i j * (Mmat S X Z i k)⁻¹ * red (r i) := by
    intro j k i
    have hM2 : Mmat S X Z i k = (red (ι (cross S Z X k i)))⁻¹ := by
      show red (ι (cross S X Z i k)) = _
      rw [cross_swap S hZX i k, map_inv₀, red_inv (hcZX k i)]
    rw [hM2, inv_inv]
    show red (ι (cross S X Y i j) * ι (cross S Z X k i) * r i) =
      red (ι (cross S X Y i j)) * red (ι (cross S Z X k i)) * red (r i)
    have h12 : ‖ι (cross S X Y i j) * ι (cross S Z X k i)‖ ≤ 1 := by
      rw [norm_mul, hcXY, hcZX, one_mul]
    rw [red_mul h12 (hrn i).le, red_mul (hcXY i j).le (hcZX k i).le]
  let e : ZMod 7 → k7 := fun i => (red (r i))⁻¹
  have he : ∀ i, e i ≠ 0 := fun i => inv_ne_zero (red_ne_zero_of_norm_eq_one (hrn i))
  apply vertex_dim_bound (Mmat S X Y) (Mmat S X Z) hR1 hR2 e he
  · intro j k
    have hsum := red_sum_eq_zero_of_val_pos (f j k) (fun i => (hfn j k i).le) (hidA j k)
      (div_ne_zero (neg_ne_zero.mpr tri_ι_gC_ne_zero) (hT0 j k)) (hvA j k)
    rw [← hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hred_f]
    show _ * ((red (r i))⁻¹)⁻¹ = _
    rw [inv_inv, div_eq_mul_inv]
  · intro j k
    have hsum := red_sum_eq_zero_of_val_pos (fun i => (f j k i)⁻¹)
      (fun i => by rw [norm_inv, hfn j k i, inv_one]) (hidB j k)
      (mul_ne_zero tri_ι_gC_ne_zero (hT0 j k)) (hvB j k)
    rw [← hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [red_inv (hfn j k i), hred_f]
    show _ * (red (r i))⁻¹ = _
    rw [mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
    ring
  · exact tri_rank_pair_sum S X Y hXY h1
  · exact tri_rank_pair_sum S X Z hXZ h3'

/-- Step (ii) of the constant case (vertex version): for a triple `(X,Y,Z)` whose three axes all
have constant valuation, the two outgoing edges `XY`, `XZ` at `X` have equal reduced ranks. -/
lemma tri_const_rank_eq_vertex (S : CompleteMUB) (X Y Z : Fin 8)
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hZX : Z ≠ X)
    (h1 : label S X Y = .U) (h2 : label S Y Z = .U) (h3 : label S Z X = .U)
    (hx : ∀ i i', val (tx S X Y Z i) = val (tx S X Y Z i'))
    (hy : ∀ j j', val (ty S X Y Z j) = val (ty S X Y Z j'))
    (hz : ∀ k k', val (tz S X Y Z k) = val (tz S X Y Z k')) :
    (Mmat S X Y).rank = (Mmat S X Z).rank := by
  exact tri_rank_eq_of_max_bound
    (tri_vertex_rank_bound S X Y Z hXY hYZ hZX h1 h2 h3 hx hy hz)

/-! Correspondence of the three axes under the rotations `(B,C,A)` and `(C,A,B)`. -/

lemma tx_bca_eq_ty (S : CompleteMUB) (A B C : Fin 8) (j : ZMod 7) :
    tx S B C A j = ty S A B C j := by
  simp [tx, ty, mul_comm]

lemma ty_bca_eq_tz (S : CompleteMUB) (A B C : Fin 8) (j : ZMod 7) :
    ty S B C A j = tz S A B C j := by
  rfl

lemma tz_bca_eq_tx (S : CompleteMUB) (A B C : Fin 8) (i : ZMod 7) :
    tz S B C A i = tx S A B C i := by
  simp [tz, tx, mul_comm]

lemma tx_cab_eq_tz (S : CompleteMUB) (A B C : Fin 8) (k : ZMod 7) :
    tx S C A B k = tz S A B C k := by
  simp [tx, tz, mul_comm]

lemma ty_cab_eq_tx (S : CompleteMUB) (A B C : Fin 8) (j : ZMod 7) :
    ty S C A B j = tx S A B C j := by
  simp [ty, tx, mul_comm]

lemma tz_cab_eq_ty (S : CompleteMUB) (A B C : Fin 8) (k : ZMod 7) :
    tz S C A B k = ty S A B C k := by
  rfl

/-- Step (ii) of the constant case: at the vertex `A`, the outgoing blocks `u_AB`, `u_AC` have
equal reduced ranks. -/
lemma tri_const_rank_eq_AB_AC (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (hx : ∀ i i', val (tx S A B C i) = val (tx S A B C i'))
    (hy : ∀ j j', val (ty S A B C j) = val (ty S A B C j'))
    (hz : ∀ k k', val (tz S A B C k) = val (tz S A B C k')) :
    (Mmat S A B).rank = (Mmat S A C).rank := by
  exact tri_const_rank_eq_vertex S A B C hAB hBC hCA h1 h2 h3 hx hy hz

/-- Step (ii) of the constant case: at the vertex `B`, the outgoing blocks `u_BC`, `u_BA` have
equal reduced ranks. -/
lemma tri_const_rank_eq_BC_BA (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (hx : ∀ i i', val (tx S A B C i) = val (tx S A B C i'))
    (hy : ∀ j j', val (ty S A B C j) = val (ty S A B C j'))
    (hz : ∀ k k', val (tz S A B C k) = val (tz S A B C k')) :
    (Mmat S B C).rank = (Mmat S B A).rank := by
  refine tri_const_rank_eq_vertex S B C A hBC hCA hAB h2 h3 h1 ?_ ?_ ?_
  · intro i i'
    rw [tx_bca_eq_ty S A B C i, tx_bca_eq_ty S A B C i']
    exact hy i i'
  · intro j j'
    rw [ty_bca_eq_tz S A B C j, ty_bca_eq_tz S A B C j']
    exact hz j j'
  · intro k k'
    rw [tz_bca_eq_tx S A B C k, tz_bca_eq_tx S A B C k']
    exact hx k k'

/-- Step (ii) of the constant case: at the vertex `C`, the outgoing blocks `u_CA`, `u_CB` have
equal reduced ranks. -/
lemma tri_const_rank_eq_CA_CB (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (hx : ∀ i i', val (tx S A B C i) = val (tx S A B C i'))
    (hy : ∀ j j', val (ty S A B C j) = val (ty S A B C j'))
    (hz : ∀ k k', val (tz S A B C k) = val (tz S A B C k')) :
    (Mmat S C A).rank = (Mmat S C B).rank := by
  refine tri_const_rank_eq_vertex S C A B hCA hAB hBC h3 h1 h2 ?_ ?_ ?_
  · intro i i'
    rw [tx_cab_eq_tz S A B C i, tx_cab_eq_tz S A B C i']
    exact hz i i'
  · intro j j'
    rw [ty_cab_eq_tx S A B C j, ty_cab_eq_tx S A B C j']
    exact hx j j'
  · intro k k'
    rw [tz_cab_eq_ty S A B C k, tz_cab_eq_ty S A B C k']
    exact hy k k'

/-- Step (iii) of the constant case: equal ranks at the three vertices, together with the rank
relation under swapping `rank M_BA = rank (einv M_AB) = 7 - rank M_AB` (ranks in `{3,4}`), force
`a = 7 - a`, a contradiction. -/
lemma tri_const_orient_false (S : CompleteMUB) (A B C : Fin 8) (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (hrA : (Mmat S A B).rank = (Mmat S A C).rank)
    (hrB : (Mmat S B C).rank = (Mmat S B A).rank)
    (hrC : (Mmat S C A).rank = (Mmat S C B).rank) : False := by
  have hBA : (Mmat S B A).rank = 7 - (Mmat S A B).rank :=
    tri_rank_reverse_sub S A B hAB h1
  have hCB : (Mmat S C B).rank = 7 - (Mmat S B C).rank :=
    tri_rank_reverse_sub S B C hBC h2
  have hAC : (Mmat S A C).rank = 7 - (Mmat S C A).rank :=
    tri_rank_reverse_sub S C A hCA h3
  rcases tri_rank_pair S A B hAB h1 with hA | hA
  · have hAB3 : (Mmat S A B).rank = 3 := hA.1
    have hBA4 : (Mmat S B A).rank = 4 := by
      rw [hBA, hAB3]
    have hBC4 : (Mmat S B C).rank = 4 := by
      rw [hrB, hBA4]
    have hCB3 : (Mmat S C B).rank = 3 := by
      rw [hCB, hBC4]
    have hCA3 : (Mmat S C A).rank = 3 := by
      rw [hrC, hCB3]
    have hAC4 : (Mmat S A C).rank = 4 := by
      rw [hAC, hCA3]
    have hcontra : (Mmat S A B).rank = 4 := by
      rw [hrA, hAC4]
    rw [hAB3] at hcontra
    omega
  · have hAB4 : (Mmat S A B).rank = 4 := hA.1
    have hBA3 : (Mmat S B A).rank = 3 := by
      rw [hBA, hAB4]
    have hBC3 : (Mmat S B C).rank = 3 := by
      rw [hrB, hBA3]
    have hCB4 : (Mmat S C B).rank = 4 := by
      rw [hCB, hBC3]
    have hCA4 : (Mmat S C A).rank = 4 := by
      rw [hrC, hCB4]
    have hAC3 : (Mmat S A C).rank = 3 := by
      rw [hAC, hCA4]
    have hcontra : (Mmat S A B).rank = 3 := by
      rw [hrA, hAC3]
    rw [hAB4] at hcontra
    omega

/-! ## The non-constant case (`tri_X_const`)

§2 of `notes/unit-triangle.md`: the support of the product `LM`, with the lowest layer between
`R_CA` and `R_AB`, is determined by the lowest layer; if `|I| ≤ 3` then `LM ≠ 0`, so `y` is
non-constant and `|I| = 3`. The columns of `y` outside the highest layer lie in `ker L`, and there
are at most two of them, since otherwise `R_AB` has a `3 × 3` submatrix of rank one. Applying
this in both orientations, the lowest layer and the highest layer each have at least four points,
a contradiction. -/

private lemma tri_tx_ne (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hCA : C ≠ A)
    (i : ZMod 7) : tx S A B C i ≠ 0 := by
  unfold tx; exact mul_ne_zero (tri_alphaf_ne_zero S hAB i) (tri_betaf_ne_zero S hCA i)

private lemma tri_ty_ne (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hBC : B ≠ C)
    (j : ZMod 7) : ty S A B C j ≠ 0 := by
  unfold ty; exact mul_ne_zero (tri_betaf_ne_zero S hAB j) (tri_alphaf_ne_zero S hBC j)

private lemma tri_tz_ne (S : CompleteMUB) {A B C : Fin 8} (hBC : B ≠ C) (hCA : C ≠ A)
    (k : ZMod 7) : tz S A B C k ≠ 0 := by
  unfold tz; exact mul_ne_zero (tri_betaf_ne_zero S hBC k) (tri_alphaf_ne_zero S hCA k)

/-- The valuation of the triangle product: `val T_ijk = val x_i + val y_j + val z_k`. -/
private lemma tri_val_T (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (i j k : ZMod 7) :
    val (uu S A B i j * uu S B C j k * uu S C A k i) =
      val (tx S A B C i) + val (ty S A B C j) + val (tz S A B C k) := by
  have hc : ∀ {P Q : Fin 8} (_ : P ≠ Q), label S P Q = .U → ∀ a b,
      ι (cross S P Q a b) ≠ 0 ∧ val (ι (cross S P Q a b)) = 0 := by
    intro P Q hPQ hl a b
    have hn := ((label_eq_U_iff S hPQ).mp hl).1 a b
    have h0 : ι (cross S P Q a b) ≠ 0 := fun h => by
      rw [h, norm_zero] at hn; exact zero_ne_one hn
    exact ⟨h0, (val_eq_zero_iff h0).mpr hn⟩
  obtain ⟨c1, v1⟩ := hc hAB h1 i j
  obtain ⟨c2, v2⟩ := hc hBC h2 j k
  obtain ⟨c3, v3⟩ := hc hCA h3 k i
  have htx := tri_tx_ne S hAB hCA i
  have hty := tri_ty_ne S hAB hBC j
  have htz := tri_tz_ne S hBC hCA k
  rw [tri_eq S hAB hBC hCA i j k, val_mul (mul_ne_zero (mul_ne_zero htx hty) htz)
      (mul_ne_zero (mul_ne_zero c1 c2) c3), val_mul (mul_ne_zero htx hty) htz, val_mul htx hty,
    val_mul (mul_ne_zero c1 c2) c3, val_mul c1 c2, v1, v2, v3]
  ring

/-- The lowest layer: if `i₀` minimizes the valuation of `x`, then
`val x_{i₀} + val y_j + val z_k ≤ 3`, and the reduced sum over the lowest layer vanishes if and
only if this value is less than three. -/
private lemma tri_low_layer (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (i₀ : ZMod 7) (hmin : ∀ i, val (tx S A B C i₀) ≤ val (tx S A B C i)) (j k : ZMod 7) :
    val (tx S A B C i₀) + val (ty S A B C j) + val (tz S A B C k) ≤ 3 ∧
    ((∑ i, red (tx S A B C i / tx S A B C i₀) * (Mmat S C A k i * Mmat S A B i j)) = 0 ↔
      val (tx S A B C i₀) + val (ty S A B C j) + val (tz S A B C k) < 3) := by
  have hcAB : ∀ a b, ‖ι (cross S A B a b)‖ = 1 := ((label_eq_U_iff S hAB).mp h1).1
  have hcBC : ∀ a b, ‖ι (cross S B C a b)‖ = 1 := ((label_eq_U_iff S hBC).mp h2).1
  have hcCA : ∀ a b, ‖ι (cross S C A a b)‖ = 1 := ((label_eq_U_iff S hCA).mp h3).1
  have htx := tri_tx_ne S hAB hCA
  have hty := tri_ty_ne S hAB hBC j
  have htz := tri_tz_ne S hBC hCA k
  have hw0 : tx S A B C i₀ * ty S A B C j * tz S A B C k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (htx i₀) hty) htz
  have hratio : ∀ i, ‖tx S A B C i / tx S A B C i₀‖ ≤ 1 := by
    intro i
    refine (val_nonneg_iff (div_ne_zero (htx i) (htx i₀))).mp ?_
    rw [val_div (htx i) (htx i₀)]; linarith [hmin i]
  have hprod1 : ∀ i,
      ‖ι (cross S A B i j) * ι (cross S B C j k) * ι (cross S C A k i)‖ = 1 := by
    intro i; rw [norm_mul, norm_mul, hcAB, hcBC, hcCA]; norm_num
  let t : ZMod 7 → ℂ_[7] := fun i => tx S A B C i / tx S A B C i₀ *
    (ι (cross S A B i j) * ι (cross S B C j k) * ι (cross S C A k i))
  have htn : ∀ i, ‖t i‖ ≤ 1 := by
    intro i
    show ‖tx S A B C i / tx S A B C i₀ *
      (ι (cross S A B i j) * ι (cross S B C j k) * ι (cross S C A k i))‖ ≤ 1
    rw [norm_mul, hprod1, mul_one]; exact hratio i
  have hsum : ∑ i, t i = -ι gC / (tx S A B C i₀ * ty S A B C j * tz S A B C k) := by
    have hterm : ∀ i, t i = uu S A B i j * uu S B C j k * uu S C A k i /
        (tx S A B C i₀ * ty S A B C j * tz S A B C k) := by
      intro i
      rw [tri_eq S hAB hBC hCA i j k]
      show tx S A B C i / tx S A B C i₀ *
        (ι (cross S A B i j) * ι (cross S B C j k) * ι (cross S C A k i)) = _
      field_simp [htx i₀, hty, htz]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div, sum_tri S hAB hBC hCA j k]
  have hq0 : -ι gC / (tx S A B C i₀ * ty S A B C j * tz S A B C k) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr tri_ι_gC_ne_zero) hw0
  have hvq : val (-ι gC / (tx S A B C i₀ * ty S A B C j * tz S A B C k)) =
      3 - (val (tx S A B C i₀) + val (ty S A B C j) + val (tz S A B C k)) := by
    rw [val_div (neg_ne_zero.mpr tri_ι_gC_ne_zero) hw0, val_neg, val_ι_gC,
      val_mul (mul_ne_zero (htx i₀) hty) htz, val_mul (htx i₀) hty]
  have hvq0 : 0 ≤ val (-ι gC / (tx S A B C i₀ * ty S A B C j * tz S A B C k)) := by
    rw [← hsum]
    exact le_val_sum _ _ 0 (fun i _ hti => (val_nonneg_iff hti).2 (htn i))
      (by rw [hsum]; exact hq0)
  have hqn := (val_nonneg_iff hq0).1 hvq0
  refine ⟨by linarith, ?_⟩
  have hred : red (-ι gC / (tx S A B C i₀ * ty S A B C j * tz S A B C k)) = Mmat S B C j k *
      ∑ i, red (tx S A B C i / tx S A B C i₀) * (Mmat S C A k i * Mmat S A B i j) := by
    rw [← hsum, red_sum _ _ (fun i _ => htn i), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show red (tx S A B C i / tx S A B C i₀ *
      (ι (cross S A B i j) * ι (cross S B C j k) * ι (cross S C A k i))) = _
    have h12 : ‖ι (cross S A B i j) * ι (cross S B C j k)‖ ≤ 1 := by
      rw [norm_mul, hcAB, hcBC, one_mul]
    rw [red_mul (hratio i) (hprod1 i).le, red_mul h12 (hcCA k i).le,
      red_mul (hcAB i j).le (hcBC j k).le]
    simp only [Mmat, redMat, Matrix.of_apply]
    ring
  have hBC0 : Mmat S B C j k ≠ 0 := red_ne_zero_of_norm_eq_one (hcBC j k)
  constructor
  · intro hs
    have hr0 : red (-ι gC / (tx S A B C i₀ * ty S A B C j * tz S A B C k)) = 0 := by
      rw [hred, hs, mul_zero]
    have hlt := (red_eq_zero_iff hqn).mp hr0
    have := (val_pos_iff hq0).mpr hlt
    linarith
  · intro hlt
    have hpos : 0 < val (-ι gC / (tx S A B C i₀ * ty S A B C j * tz S A B C k)) := by
      linarith
    have hr0 := (red_eq_zero_iff hqn).mpr ((val_pos_iff hq0).mp hpos)
    rw [hred] at hr0
    exact (mul_eq_zero.mp hr0).resolve_left hBC0

/-- If the axis `y` is constant, summing over `j` gives `h ≤ 3` everywhere. -/
private lemma tri_le_three_of_const_y (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B)
    (hBC : B ≠ C) (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U)
    (h3 : label S C A = .U) (j : ZMod 7)
    (hy : ∀ j', val (ty S A B C j') = val (ty S A B C j)) (i k : ZMod 7) :
    val (tx S A B C i) + val (ty S A B C j) + val (tz S A B C k) ≤ 3 := by
  have hsum := sum_tri S hBC hCA hAB k i
  calc val (tx S A B C i) + val (ty S A B C j) + val (tz S A B C k)
      ≤ val (∑ j', uu S B C j' k * uu S C A k i * uu S A B i j') := by
        refine le_val_sum _ _ _ (fun j' _ _ => ?_)
          (by rw [hsum]; exact neg_ne_zero.mpr tri_ι_gC_ne_zero)
        rw [show uu S B C j' k * uu S C A k i * uu S A B i j' =
            uu S A B i j' * uu S B C j' k * uu S C A k i by ring,
          tri_val_T S hAB hBC hCA h1 h2 h3 i j' k, hy j']
    _ = 3 := by rw [hsum, val_neg, val_ι_gC]

private lemma tri_one_le_rank_of_entry {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [Fintype n] (X : Matrix m n K) (i : m) (t : n) (h : X i t ≠ 0) : 1 ≤ X.rank := by
  rw [← Matrix.finrank_span_range_col, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero,
    Submodule.span_eq_bot]
  intro hall
  exact h (congrFun (hall (X.col t) ⟨t, rfl⟩) i)

private lemma tri_min_two_le_rank_cols {K : Type*} [Field K] {T : Finset (ZMod 7)}
    (X : Matrix (ZMod 7) T K) (h0 : ∀ t, X 0 t = 1)
    (hinj : ∀ t t' : T, (fun i => X i t) = (fun i => X i t') → t = t') :
    min T.card 2 ≤ X.rank := by
  classical
  rcases Nat.lt_or_ge T.card 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos T.card with h0c | hpos
    · rw [h0c]; simp
    · obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      have := tri_one_le_rank_of_entry X 0 ⟨t, ht⟩ (by rw [h0]; exact one_ne_zero)
      omega
  · obtain ⟨t, ht, t', ht', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have := two_le_rank_of_two_cols X ⟨t, ht⟩ ⟨t', ht'⟩ (h0 _) (h0 _)
      (fun e => hne (congrArg Subtype.val (hinj _ _ e)))
    omega

private lemma tri_cols_inj {K : Type*} [Field K] {M : Matrix (ZMod 7) (ZMod 7) K}
    (h : numCols M = 7) (j j' : ZMod 7) (e : (fun i => M i j) = (fun i => M i j')) : j = j' := by
  classical
  have himg : (Finset.univ.image fun j : ZMod 7 => fun i : ZMod 7 => M i j).card = 7 := by
    unfold numCols at h
    convert h using 2
  have hinjOn := Finset.card_image_iff.mp (by rw [himg]; simp)
  exact hinjOn (Finset.mem_coe.2 (Finset.mem_univ j)) (Finset.mem_coe.2 (Finset.mem_univ j')) e

private lemma tri_rows_inj {K : Type*} [Field K] {M : Matrix (ZMod 7) (ZMod 7) K}
    (h : numRows M = 7) (i i' : ZMod 7) (e : (fun j => M i j) = (fun j => M i' j)) : i = i' := by
  classical
  have himg : (Finset.univ.image fun i : ZMod 7 => fun j : ZMod 7 => M i j).card = 7 := by
    unfold numRows at h
    convert h using 2
  have hinjOn := Finset.card_image_iff.mp (by rw [himg]; simp)
  exact hinjOn (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ i')) e

private lemma tri_U_facts (S : CompleteMUB) {A B : Fin 8} (hAB : A ≠ B) (h : label S A B = .U) :
    ResHad (Mmat S A B) ∧ numRows (Mmat S A B) = 7 ∧ numCols (Mmat S A B) = 7 ∧
      (Mmat S A B).rank + (einv (Mmat S A B)).rank = 7 := by
  have hU' := (label_eq_U_iff S hAB).mp h
  have hunitM : ∀ i j, ‖ι ((Matrix.of (cross S A B)) i j)‖ = 1 := by
    intro i j; simpa [Matrix.of_apply] using hU'.1 i j
  rcases CHad.unit_pair' (cross_chad S hAB) hunitM with hJ | hR
  · exact absurd hJ hU'.2
  · exact ⟨CHad.resHad (cross_chad S hAB) hunitM, hR.2.1, hR.2.2, tri_rank_pair_sum S A B hAB h⟩

/-- The lowest layer of a real-valued function. -/
private noncomputable def triMinLayer (f : ZMod 7 → ℝ) : Finset (ZMod 7) :=
  Finset.univ.filter (fun i => ∀ i', f i ≤ f i')

/-- Core of the extremal layers: if `x` is non-constant and its lowest layer has at most three
points, then the lowest layer has exactly three points, `y` is non-constant, and `y` has at most
two points outside its highest layer. -/
private lemma tri_layer_core (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (hnc : ∃ i i', val (tx S A B C i) < val (tx S A B C i'))
    (hs : (triMinLayer fun i => val (tx S A B C i)).card ≤ 3) :
    (triMinLayer fun i => val (tx S A B C i)).card = 3 ∧
      (∃ j j', val (ty S A B C j) < val (ty S A B C j')) ∧
      (Finset.univ.filter
        (fun j => ∃ j', val (ty S A B C j) < val (ty S A B C j'))).card ≤ 2 := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => val (tx S A B C i))
    Finset.univ_nonempty
  have hmin : ∀ i, val (tx S A B C i₀) ≤ val (tx S A B C i) := fun i => hi₀ i (Finset.mem_univ i)
  set I := triMinLayer fun i => val (tx S A B C i) with hIdef
  have hmem : ∀ i, i ∈ I ↔ val (tx S A B C i) = val (tx S A B C i₀) := by
    intro i
    simp only [hIdef, triMinLayer, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact le_antisymm (h i₀) (hmin i)
    · intro h i'; rw [h]; exact hmin i'
  have hi₀I : i₀ ∈ I := (hmem i₀).2 rfl
  have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hi₀I⟩
  have htx := tri_tx_ne S hAB hCA
  let d : ZMod 7 → k7 := fun i => red (tx S A B C i / tx S A B C i₀)
  have hratio_val : ∀ i, val (tx S A B C i / tx S A B C i₀) =
      val (tx S A B C i) - val (tx S A B C i₀) := fun i => val_div (htx i) (htx i₀)
  have hdI : ∀ i, i ∉ I → d i = 0 := by
    intro i hi
    have hne : val (tx S A B C i) ≠ val (tx S A B C i₀) := fun h => hi ((hmem i).2 h)
    have hpos : 0 < val (tx S A B C i / tx S A B C i₀) := by
      rw [hratio_val]; exact sub_pos.mpr (lt_of_le_of_ne (hmin i) (Ne.symm hne))
    have hlt := (val_pos_iff (div_ne_zero (htx i) (htx i₀))).mp hpos
    exact (red_eq_zero_iff hlt.le).mpr hlt
  have hd0 : ∀ i, i ∈ I → d i ≠ 0 := by
    intro i hi
    refine red_ne_zero_of_norm_eq_one ((val_eq_zero_iff (div_ne_zero (htx i) (htx i₀))).mp ?_)
    rw [hratio_val, (hmem i).1 hi, sub_self]
  obtain ⟨hRAB, hrowAB, hcolAB, hsumAB⟩ := tri_U_facts S hAB h1
  obtain ⟨hRCA, -, hcolCA, -⟩ := tri_U_facts S hCA h3
  let L : Matrix (ZMod 7) I k7 := fun k i => Mmat S C A k i * d i
  let M : Matrix I (ZMod 7) k7 := fun i j => Mmat S A B i j
  have hLM : ∀ k j, (L * M) k j =
      ∑ i, red (tx S A B C i / tx S A B C i₀) * (Mmat S C A k i * Mmat S A B i j) := by
    intro k j
    rw [Matrix.mul_apply]
    show ∑ i : I, Mmat S C A k i * d i * Mmat S A B i j = _
    rw [Finset.sum_coe_sort I (fun i => Mmat S C A k i * d i * Mmat S A B i j),
      Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by simp [hdI i hi])]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show Mmat S C A k i * red (tx S A B C i / tx S A B C i₀) * Mmat S A B i j = _
    ring
  have hLM0 : ∀ k j, (L * M) k j = 0 ↔
      val (tx S A B C i₀) + val (ty S A B C j) + val (tz S A B C k) < 3 := by
    intro k j; rw [hLM]; exact (tri_low_layer S hAB hBC hCA h1 h2 h3 i₀ hmin j k).2
  have hle3 : ∀ j k, val (tx S A B C i₀) + val (ty S A B C j) + val (tz S A B C k) ≤ 3 :=
    fun j k => (tri_low_layer S hAB hBC hCA h1 h2 h3 i₀ hmin j k).1
  -- rank lower bound
  have hrankL : min I.card 2 ≤ L.rank := by
    have hdiag : L = (Mmat S C A).submatrix id (fun i : I => (i : ZMod 7)) *
        Matrix.diagonal (fun i : I => d i) := by
      ext k i
      simp [L, Matrix.mul_diagonal]
    have hu : IsUnit (Matrix.diagonal (fun i : I => d i)).det := by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun i _ => hd0 i i.2
    rw [hdiag, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu]
    refine tri_min_two_le_rank_cols _ (fun t => by simp [hRCA.row0]) ?_
    intro t t' e
    exact Subtype.ext (tri_cols_inj hcolCA t t' e)
  have hrankM : min I.card 2 ≤ M.rank := by
    rw [← Matrix.rank_transpose]
    refine tri_min_two_le_rank_cols Mᵀ (fun t => hRAB.col0 t) ?_
    intro t t' e
    exact Subtype.ext (tri_rows_inj hrowAB t t' e)
  -- `LM ≠ 0`
  have hLMne : ∃ k j, (L * M) k j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : L * M = 0 := by ext k j; exact hcon k j
    have hsyl := rank_add_rank_le_rank_mul_add_card L M
    rw [h0, Matrix.rank_zero, Fintype.card_coe] at hsyl
    omega
  obtain ⟨ks, js, hne⟩ := hLMne
  have h3eq : val (tx S A B C i₀) + val (ty S A B C js) + val (tz S A B C ks) = 3 :=
    le_antisymm (hle3 js ks) (not_lt.mp (fun h => hne ((hLM0 ks js).2 h)))
  -- `y` is non-constant
  have hYnc : ∃ j j', val (ty S A B C j) < val (ty S A B C j') := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₁, i₁', hlt⟩ := hnc
    have hconst : ∀ j', val (ty S A B C j') = val (ty S A B C js) :=
      fun j' => le_antisymm (hcon js j') (hcon j' js)
    have hb := tri_le_three_of_const_y S hAB hBC hCA h1 h2 h3 js hconst i₁' ks
    have := hmin i₁
    linarith
  have hcolzero : ∀ j, (∃ j', val (ty S A B C j) < val (ty S A B C j')) →
      ∀ k, (L * M) k j = 0 := by
    rintro j ⟨j', hj'⟩ k
    rw [hLM0]
    linarith [hle3 j' k]
  obtain ⟨j₀, j₀', hj₀⟩ := hYnc
  have hs3 : 3 ≤ I.card := by
    let N : Matrix I (Fin 1) k7 := fun i _ => M i j₀
    have hLN : L * N = 0 := by
      ext k u
      have := hcolzero j₀ ⟨j₀', hj₀⟩ k
      rw [Matrix.mul_apply] at this ⊢
      exact this
    have hsyl := rank_add_rank_le_rank_mul_add_card L N
    rw [hLN, Matrix.rank_zero, Fintype.card_coe] at hsyl
    have hN1 : 1 ≤ N.rank := tri_one_le_rank_of_entry N ⟨i₀, hi₀I⟩ 0 (hRAB.ne_zero i₀ j₀)
    omega
  refine ⟨by omega, ⟨j₀, j₀', hj₀⟩, ?_⟩
  by_contra hJ
  push Not at hJ
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from hJ)
  let N : Matrix I J k7 := fun i j => M i j
  have hLN : L * N = 0 := by
    ext k j
    have hj := (Finset.mem_filter.mp (hJsub j.2)).2
    have := hcolzero j hj k
    rw [Matrix.mul_apply] at this ⊢
    exact this
  have hsyl := rank_add_rank_le_rank_mul_add_card L N
  rw [hLN, Matrix.rank_zero, Fintype.card_coe] at hsyl
  have hN2 : 2 ≤ N.rank :=
    hRAB.two_le_rank_submatrix hsumAB hrowAB hcolAB I J (by omega) hJcard
  omega

private lemma tri_min_layer_ge_three (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B)
    (hBC : B ≠ C) (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U)
    (h3 : label S C A = .U) (hnc : ∃ i i', val (tx S A B C i) < val (tx S A B C i')) :
    3 ≤ (triMinLayer fun i => val (tx S A B C i)).card := by
  by_contra h
  push Not at h
  have := (tri_layer_core S hAB hBC hCA h1 h2 h3 hnc (by omega)).1
  omega

private lemma tri_min_layer_ge_four (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B)
    (hBC : B ≠ C) (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U)
    (h3 : label S C A = .U) (hnc : ∃ i i', val (tx S A B C i) < val (tx S A B C i')) :
    4 ≤ (triMinLayer fun i => val (tx S A B C i)).card := by
  classical
  by_contra h
  push Not at h
  obtain ⟨-, hYnc, hcard⟩ := tri_layer_core S hAB hBC hCA h1 h2 h3 hnc (by omega)
  have hYnc' : ∃ j j', val (tx S B C A j) < val (tx S B C A j') := by
    obtain ⟨j, j', hj⟩ := hYnc
    exact ⟨j, j', by rw [tx_bca_eq_ty, tx_bca_eq_ty]; exact hj⟩
  have h3' := tri_min_layer_ge_three S hBC hCA hAB h2 h3 h1 hYnc'
  have hsub : (triMinLayer fun j => val (tx S B C A j)) ⊆
      Finset.univ.filter (fun j => ∃ j', val (ty S A B C j) < val (ty S A B C j')) := by
    intro j hj
    simp only [triMinLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨a, b, hab⟩ := hYnc
    refine ⟨b, ?_⟩
    have := hj a
    rw [tx_bca_eq_ty, tx_bca_eq_ty] at this
    linarith
  have := Finset.card_le_card hsub
  omega

/-- Reversing the bases: `αf_AB(i) βf_BA(i)` does not depend on `i`. -/
private lemma tri_alpha_beta_swap (S : CompleteMUB) {A B : Fin 8} (h : A ≠ B) (i : ZMod 7) :
    αf S A B i * βf S B A i = -(αf S B A 0 * βf S A B 0)⁻¹ := by
  have hBA : B ≠ A := fun e => h e.symm
  have hs := uu_swap S h i 0
  rw [uu_cross_factor S hBA 0 i, uu_cross_factor S h i 0, cross_zero_left S hBA i,
    cross_zero_right S h i, map_one, mul_one, mul_one] at hs
  have ha := tri_alphaf_ne_zero S h i
  have hb := tri_betaf_ne_zero S h 0
  have ha' := tri_alphaf_ne_zero S hBA 0
  have hb' : βf S B A i = -(αf S A B i * βf S A B 0)⁻¹ * (αf S B A 0)⁻¹ := by
    rw [← hs]; field_simp
  rw [hb']
  field_simp

private lemma tri_tx_mul_tx_rev (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hCA : C ≠ A)
    (i : ZMod 7) : tx S A B C i * tx S A C B i = tx S A B C 0 * tx S A C B 0 := by
  have hAC : A ≠ C := fun h => hCA h.symm
  have key : ∀ a, tx S A B C a * tx S A C B a =
      (αf S A B a * βf S B A a) * (αf S A C a * βf S C A a) := by
    intro a; unfold tx; ring
  rw [key, key, tri_alpha_beta_swap S hAB i, tri_alpha_beta_swap S hAC i,
    tri_alpha_beta_swap S hAB 0, tri_alpha_beta_swap S hAC 0]

/-- The non-constant case: the axis `x` has constant valuation. -/
theorem tri_X_const (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (i i' : ZMod 7) : val (tx S A B C i) = val (tx S A B C i') := by
  classical
  by_contra hne
  have hnc : ∃ a b, val (tx S A B C a) < val (tx S A B C b) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, i', h⟩
    · exact ⟨i', i, h⟩
  have hAC : A ≠ C := fun h => hCA h.symm
  have hCB : C ≠ B := fun h => hBC h.symm
  have hBA : B ≠ A := fun h => hAB h.symm
  have hrev : ∀ a, val (tx S A C B a) =
      val (tx S A B C 0) + val (tx S A C B 0) - val (tx S A B C a) := by
    intro a
    have e := congrArg val (tri_tx_mul_tx_rev S hAB hCA a)
    rw [val_mul (tri_tx_ne S hAB hCA a) (tri_tx_ne S hAC hBA a),
      val_mul (tri_tx_ne S hAB hCA 0) (tri_tx_ne S hAC hBA 0)] at e
    linarith
  have hnc' : ∃ a b, val (tx S A C B a) < val (tx S A C B b) := by
    obtain ⟨a, b, h⟩ := hnc
    exact ⟨b, a, by have := hrev a; have := hrev b; linarith⟩
  have h4 := tri_min_layer_ge_four S hAB hBC hCA h1 h2 h3 hnc
  have h4' := tri_min_layer_ge_four S hAC hCB hBA ((label_symm S A C).trans h3)
    ((label_symm S C B).trans h2) ((label_symm S B A).trans h1) hnc'
  have hdisj : Disjoint (triMinLayer fun a => val (tx S A B C a))
      (triMinLayer fun a => val (tx S A C B a)) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    simp only [triMinLayer, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
    obtain ⟨p, q, hpq⟩ := hnc
    have e1 := ha p
    have e2 := ha' q
    have := hrev a
    have := hrev q
    linarith
  have hu := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_univ (triMinLayer (fun a => val (tx S A B C a)) ∪
    triMinLayer (fun a => val (tx S A C B a)))
  rw [ZMod.card] at hle
  omega

/-- The constant case is impossible. -/
theorem tri_const_false (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U)
    (hx : ∀ i i', val (tx S A B C i) = val (tx S A B C i'))
    (hy : ∀ j j', val (ty S A B C j) = val (ty S A B C j'))
    (hz : ∀ k k', val (tz S A B C k) = val (tz S A B C k')) : False := by
  have hrA : (Mmat S A B).rank = (Mmat S A C).rank :=
    tri_const_rank_eq_AB_AC S A B C hAB hBC hCA h1 h2 h3 hx hy hz
  have hrB : (Mmat S B C).rank = (Mmat S B A).rank :=
    tri_const_rank_eq_BC_BA S A B C hAB hBC hCA h1 h2 h3 hx hy hz
  have hrC : (Mmat S C A).rank = (Mmat S C B).rank :=
    tri_const_rank_eq_CA_CB S A B C hAB hBC hCA h1 h2 h3 hx hy hz
  exact tri_const_orient_false S A B C hAB hBC hCA h1 h2 h3 hrA hrB hrC

/-- Rotation: the axis `x` of `(B, C, A)` is the axis `y` of `(A, B, C)`. -/
theorem tx_rotate (S : CompleteMUB) (A B C : Fin 8) (j : ZMod 7) :
    tx S B C A j = ty S A B C j := by
  simp [tx, ty, mul_comm]

theorem tx_rotate₂ (S : CompleteMUB) (A B C : Fin 8) (k : ZMod 7) :
    tx S C A B k = tz S A B C k := by
  simp [tx, tz, mul_comm]

/-- **§4 of the main proof**: there is no triangle all three of whose edges are `U`. -/
theorem no_U_triangle (S : CompleteMUB) {A B C : Fin 8} (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (h1 : label S A B = .U) (h2 : label S B C = .U) (h3 : label S C A = .U) :
    False := by
  refine tri_const_false S hAB hBC hCA h1 h2 h3
    (tri_X_const S hAB hBC hCA h1 h2 h3) (fun j j' => ?_) (fun k k' => ?_)
  · rw [← tx_rotate, ← tx_rotate]
    exact tri_X_const S hBC hCA hAB h2 h3 h1 j j'
  · rw [← tx_rotate₂, ← tx_rotate₂]
    exact tri_X_const S hCA hAB hBC h3 h1 h2 k k'

end MUB7
