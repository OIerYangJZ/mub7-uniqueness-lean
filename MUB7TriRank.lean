import MUB7UnitLift

/-!
# Two rank results used for unit triangles

* T0: if the two residual ranks are `{3,4}` and the rows and columns are pairwise distinct, every
  `3 × 3` submatrix has rank at least two.
* T3: for a matrix satisfying `CHad` whose two reduced ranks sum to seven,
  `val det = 6 (7 - rank)` (just before equation (3) in §1 of `notes/unit-triangle.md`; a Schur
  complement argument).
-/

open Matrix

namespace MUB7

variable {K : Type*} [Field K]

/-- The entrywise inverse (general index types). -/
noncomputable def invMat {ι ι' : Type*} (B : Matrix ι ι' K) : Matrix ι ι' K :=
  Matrix.of fun i j => (B i j)⁻¹

/-- `einv` commutes with taking submatrices (expressed via `invMat`). -/
lemma invMat_submatrix (M : Matrix (ZMod 7) (ZMod 7) K)
    {ι ι' : Type*} (f : ι → ZMod 7) (g : ι' → ZMod 7) :
    (einv M).submatrix f g = invMat (M.submatrix f g) := by
  ext i j
  simp [einv, invMat]

/-- In a field, the entrywise inverse commutes with multiplication (including zero entries). -/
lemma inv_mul_eq_mul_inv (a b : K) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      apply mul_left_cancel₀ hab
      rw [mul_inv_cancel₀ hab]
      rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ring]
      simp [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]

/-- An outer-product matrix has rank at most one. -/
lemma rank_le_one_of_outer {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (p : ι → K) (q : ι' → K) :
    (Matrix.of fun i j => p i * q j).rank ≤ 1 := by
  let cP : Matrix ι Unit K := Matrix.of fun i _ => p i
  let rQ : Matrix Unit ι' K := Matrix.of fun _ j => q j
  have h : cP * rQ = Matrix.of fun i j => p i * q j := by
    ext i j
    simp [cP, rQ, Matrix.mul_apply, Matrix.of_apply]
  rw [← h]
  exact (Matrix.rank_mul_le_left cP rQ).trans
    ((Matrix.rank_le_card_width cP).trans (by simp))

/-- `mulVecLin` applied to a standard basis vector gives column `j`. -/
lemma mulVecLin_single_apply {ι ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (B : Matrix ι ι' K) (i : ι) (j : ι') :
    (B.mulVecLin (Pi.single j 1)) i = B i j := by
  classical
  change (B *ᵥ Pi.single j 1) i = B i j
  simpa using congrFun (Matrix.mulVec_single_one B j) i

/-- A matrix of rank at most one is an outer product (rank one means `B_ij = p_i q_j`). -/
lemma exists_outer_of_rank_le_one {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (B : Matrix ι ι' K) (h : B.rank ≤ 1) :
    ∃ (p : ι → K) (q : ι' → K), B = Matrix.of fun i j => p i * q j := by
  classical
  have hf : Module.finrank K (B.mulVecLin).range ≤ 1 := by
    rw [Matrix.finrank_range_mulVecLin B]
    exact h
  rcases (Submodule.finrank_le_one_iff_isPrincipal (B.mulVecLin).range).mp hf with ⟨v, hv⟩
  have hq : ∀ j : ι', ∃ r : K, r • v = B.mulVecLin (Pi.single j 1) := by
    intro j
    have hmem : B.mulVecLin (Pi.single j 1) ∈ (B.mulVecLin).range :=
      (B.mulVecLin).mem_range_self (Pi.single j 1)
    have hsp : B.mulVecLin (Pi.single j 1) ∈ K ∙ v := by
      simpa [hv] using hmem
    exact (Submodule.mem_span_singleton.mp hsp)
  let q : ι' → K := fun j => Classical.choose (hq j)
  have hq' : ∀ j : ι', q j • v = B.mulVecLin (Pi.single j 1) := by
    intro j
    exact Classical.choose_spec (hq j)
  refine ⟨v, q, ?_⟩
  ext i j
  have hcol : (B.mulVecLin (Pi.single j 1)) i = B i j := mulVecLin_single_apply B i j
  rw [← hcol, ← hq' j]
  simp [Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.of_apply]

/-- Sylvester's rank inequality: `rank A + rank B ≤ rank (A * B) + card n`. -/
lemma rank_add_rank_le_rank_mul_add_card {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix m n K) (B : Matrix n p K) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card n := by
  classical
  set fA := A.mulVecLin
  set fB := B.mulVecLin
  have hAB : (A * B).rank = Module.finrank K (LinearMap.range (fA ∘ₗ fB)) := by
    rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul]
  rw [hAB, LinearMap.range_comp]
  set X := LinearMap.range fB
  have h1 := LinearMap.finrank_range_add_finrank_ker (fA.domRestrict X)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have hk : Module.finrank K (Submodule.comap X.subtype (LinearMap.ker fA)) ≤
      Module.finrank K (LinearMap.ker fA) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have h2 := LinearMap.finrank_range_add_finrank_ker fA
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have hrA : A.rank = Module.finrank K (LinearMap.range fA) :=
    (Matrix.finrank_range_mulVecLin A).symm
  have hrB : B.rank = Module.finrank K X := (Matrix.finrank_range_mulVecLin B).symm
  omega

/-- Full-rank factorization: `M = P * Q` with `P` of size `7×r` and `Q` of size `r×7`, where
`r = rank M`. -/
lemma exists_full_rank_factorization_7 (M : Matrix (ZMod 7) (ZMod 7) K) :
    ∃ (P : Matrix (ZMod 7) (Fin M.rank) K) (Q : Matrix (Fin M.rank) (ZMod 7) K),
      M = P * Q := by
  classical
  set W := LinearMap.range M.mulVecLin with hW
  let b : Module.Basis (Fin M.rank) K W :=
    Module.finBasisOfFinrankEq K W (Matrix.finrank_range_mulVecLin M)
  have hcol : ∀ j, (fun i => M i j) ∈ W := by
    intro j
    refine ⟨Pi.single j 1, ?_⟩
    funext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨Matrix.of fun i k => (b k : ZMod 7 → K) i,
    Matrix.of fun k j => b.repr ⟨_, hcol j⟩ k, ?_⟩
  ext i j
  have := congrArg (fun w : W => (w : ZMod 7 → K) i) (b.sum_repr ⟨_, hcol j⟩)
  simp only [Matrix.mul_apply, Matrix.of_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- The Sylvester/Frobenius rank inequality (additive form): the rank of a block plus the rank of
the whole matrix is at least the sum of the ranks of its row and column restrictions. -/
lemma rank_submatrix_le_rank_add_rank (M : Matrix (ZMod 7) (ZMod 7) K)
    (I J : Finset (ZMod 7)) :
    (M.submatrix (fun i : I => (i : ZMod 7)) id).rank
      + (M.submatrix id (fun j : J => (j : ZMod 7))).rank
      ≤ (M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank + M.rank := by
  classical
  rcases exists_full_rank_factorization_7 M with ⟨P, Q, hPQ⟩
  have hsub_row : (P * Q).submatrix (fun i : I => (i : ZMod 7)) id =
      P.submatrix (fun i : I => (i : ZMod 7)) id * Q := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply]
  have hsub_col : (P * Q).submatrix id (fun j : J => (j : ZMod 7)) =
      P * Q.submatrix id (fun j : J => (j : ZMod 7)) := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply]
  have hsub_blk : (P * Q).submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7)) =
      P.submatrix (fun i : I => (i : ZMod 7)) id *
        Q.submatrix id (fun j : J => (j : ZMod 7)) := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply]
  have hMr : M.submatrix (fun i : I => (i : ZMod 7)) id =
      P.submatrix (fun i : I => (i : ZMod 7)) id * Q := by
    calc
      M.submatrix (fun i : I => (i : ZMod 7)) id
          = (P * Q).submatrix (fun i : I => (i : ZMod 7)) id := by
              exact congrArg (fun X : Matrix (ZMod 7) (ZMod 7) K =>
                X.submatrix (fun i : I => (i : ZMod 7)) id) hPQ
      _ = P.submatrix (fun i : I => (i : ZMod 7)) id * Q := hsub_row
  have hMc : M.submatrix id (fun j : J => (j : ZMod 7)) =
      P * Q.submatrix id (fun j : J => (j : ZMod 7)) := by
    calc
      M.submatrix id (fun j : J => (j : ZMod 7))
          = (P * Q).submatrix id (fun j : J => (j : ZMod 7)) := by
              exact congrArg (fun X : Matrix (ZMod 7) (ZMod 7) K =>
                X.submatrix id (fun j : J => (j : ZMod 7))) hPQ
      _ = P * Q.submatrix id (fun j : J => (j : ZMod 7)) := hsub_col
  have hMb : M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7)) =
      P.submatrix (fun i : I => (i : ZMod 7)) id *
        Q.submatrix id (fun j : J => (j : ZMod 7)) := by
    calc
      M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))
          = (P * Q).submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7)) := by
              exact congrArg (fun X : Matrix (ZMod 7) (ZMod 7) K =>
                X.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))) hPQ
      _ = P.submatrix (fun i : I => (i : ZMod 7)) id *
            Q.submatrix id (fun j : J => (j : ZMod 7)) := hsub_blk
  have hrI : (M.submatrix (fun i : I => (i : ZMod 7)) id).rank
        ≤ (P.submatrix (fun i : I => (i : ZMod 7)) id).rank := by
    rw [hMr]
    exact Matrix.rank_mul_le_left _ _
  have hcJ : (M.submatrix id (fun j : J => (j : ZMod 7))).rank
        ≤ (Q.submatrix id (fun j : J => (j : ZMod 7))).rank := by
    rw [hMc]
    exact Matrix.rank_mul_le_right _ _
  have hSyl : (P.submatrix (fun i : I => (i : ZMod 7)) id).rank
        + (Q.submatrix id (fun j : J => (j : ZMod 7))).rank
        ≤ (P.submatrix (fun i : I => (i : ZMod 7)) id *
            Q.submatrix id (fun j : J => (j : ZMod 7))).rank
            + Fintype.card (Fin M.rank) :=
    rank_add_rank_le_rank_mul_add_card
      (P.submatrix (fun i : I => (i : ZMod 7)) id)
      (Q.submatrix id (fun j : J => (j : ZMod 7)))
  have hcard : Fintype.card (Fin M.rank) = M.rank := by simp
  calc
    (M.submatrix (fun i : I => (i : ZMod 7)) id).rank
        + (M.submatrix id (fun j : J => (j : ZMod 7))).rank
        ≤ (P.submatrix (fun i : I => (i : ZMod 7)) id).rank
            + (Q.submatrix id (fun j : J => (j : ZMod 7))).rank := add_le_add hrI hcJ
    _ ≤ (P.submatrix (fun i : I => (i : ZMod 7)) id *
            Q.submatrix id (fun j : J => (j : ZMod 7))).rank
            + Fintype.card (Fin M.rank) := hSyl
    _ = (M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank + M.rank := by
          rw [← hMb, hcard]

/-- If a matrix has rank at most one, so does its entrywise inverse (rank one means
`M_ij = p_i q_j`). -/
lemma rank_invMat_le_of_rank_le_one {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (B : Matrix ι ι' K) :
    B.rank ≤ 1 → (invMat B).rank ≤ 1 := by
  intro hB
  rcases exists_outer_of_rank_le_one B hB with ⟨p, q, hp⟩
  rw [hp]
  have hinv : invMat (Matrix.of fun i j => p i * q j) =
      Matrix.of fun i j => (p i)⁻¹ * (q j)⁻¹ := by
    ext i j
    simp only [invMat, Matrix.of_apply]
    exact inv_mul_eq_mul_inv (p i) (q j)
  rw [hinv]
  exact rank_le_one_of_outer (fun i => (p i)⁻¹) (fun j => (q j)⁻¹)

/-- Any three rows: the ranks of the matrix and of its entrywise inverse restricted to these three
rows sum to at least five. -/
lemma three_rows_rank_add_ge_five [CharP K 7] {M : Matrix (ZMod 7) (ZMod 7) K}
    (h : ResHad M) (hrows : numRows M = 7) (I : Finset (ZMod 7)) (hI : I.card = 3) :
    5 ≤ (M.submatrix (fun i : I => (i : ZMod 7)) id).rank
        + ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).rank := by
  classical
  have hT := h.transpose
  -- the rows are distinct
  have hrowinj : Function.Injective (fun i : ZMod 7 => fun j : ZMod 7 => M i j) := by
    have himg : (Finset.univ.image fun i : ZMod 7 => fun j : ZMod 7 => M i j).card = 7 := by
      unfold numRows at hrows
      convert hrows using 2
    have hinjOn := Finset.card_image_iff.mp (by rw [himg]; simp)
    exact fun a b hab => hinjOn (Finset.mem_coe.2 (Finset.mem_univ a))
      (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  have hdist : ∀ j ∈ I, ∀ j' ∈ I, j ≠ j' → colv Mᵀ j ≠ colv Mᵀ j' :=
    fun j _ j' _ hne heq => hne (hrowinj heq)
  set X : Matrix (ZMod 7) I K := Matrix.of fun (j : ZMod 7) (i : I) => Mᵀ j i with hX
  set Y : Matrix (ZMod 7) I K := Matrix.of fun (j : ZMod 7) (i : I) => (Mᵀ j i)⁻¹ with hY
  have e1 : (M.submatrix (fun i : I => (i : ZMod 7)) id).rank = X.rank := by
    rw [← Matrix.rank_transpose]; rfl
  have e2 : ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).rank = Y.rank := by
    rw [← Matrix.rank_transpose]; rfl
  rw [e1, e2]
  obtain ⟨j, hj, j', hj', hjj'⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hX2 : 2 ≤ X.rank := two_le_rank_of_two_cols X ⟨j, hj⟩ ⟨j', hj'⟩ (by simp [hX, h.col0])
    (by simp [hX, h.col0]) (fun heq => hdist j hj j' hj' hjj' heq)
  have hY2 : 2 ≤ Y.rank := by
    refine two_le_rank_of_two_cols Y ⟨j, hj⟩ ⟨j', hj'⟩ (by simp [hY, h.col0])
      (by simp [hY, h.col0]) (fun heq => hdist j hj j' hj' hjj' ?_)
    funext x
    have := congrFun heq x
    simp only [hY, Matrix.of_apply] at this
    exact inv_injective this
  by_cases hX3 : X.rank = 2
  · have hli := inv_cols_indep_local hT I hdist hX3 I (subset_refl _) (by omega)
    have hY3 : 3 ≤ Y.rank := by
      rw [← Matrix.finrank_span_range_col]
      have h3 := finrank_span_eq_card hli
      rw [Fintype.card_coe, hI] at h3
      rw [← h3]
      exact le_of_eq rfl
    omega
  · omega

/-! The following three small lemmas reduce the case of three columns to the case of three rows. -/


/-- `numRows` commutes with transposition. -/
lemma numRows_transpose (M : Matrix (ZMod 7) (ZMod 7) K) :
    numRows Mᵀ = numCols M := by
  have h := numCols_transpose (M := Mᵀ)
  rw [Matrix.transpose_transpose] at h
  exact h.symm

/-- Transposition commutes with taking submatrices (a row restriction becomes a column
restriction). -/
lemma submatrix_transpose (M : Matrix (ZMod 7) (ZMod 7) K) (J : Finset (ZMod 7)) :
    (Mᵀ).submatrix (fun i : J => (i : ZMod 7)) id =
      (M.submatrix id (fun j : J => (j : ZMod 7)))ᵀ := by
  ext i j
  simp [Matrix.transpose_apply, Matrix.submatrix_apply]

/-- Any three columns: the ranks of the matrix and of its entrywise inverse restricted to these
three columns sum to at least five. -/
lemma three_cols_rank_add_ge_five [CharP K 7] {M : Matrix (ZMod 7) (ZMod 7) K}
    (h : ResHad M) (hcols : numCols M = 7) (J : Finset (ZMod 7)) (hJ : J.card = 3) :
    5 ≤ (M.submatrix id (fun j : J => (j : ZMod 7))).rank
        + ((einv M).submatrix id (fun j : J => (j : ZMod 7))).rank := by
  have hrowsT : numRows Mᵀ = 7 := by
    rw [numRows_transpose M]
    exact hcols
  have hmain := three_rows_rank_add_ge_five (M := Mᵀ) h.transpose hrowsT J hJ
  rw [einv_transpose M] at hmain
  rw [submatrix_transpose M J] at hmain
  rw [submatrix_transpose (einv M) J] at hmain
  simp_rw [Matrix.rank_transpose] at hmain
  exact hmain

/-! ## T0: `3 × 3` blocks -/

/-- If the two ranks sum to seven and the rows and columns are pairwise distinct, every `3 × 3`
submatrix has rank at least two.
Proof: any three rows have rank sum at least five in the matrix and its entrywise inverse; by
Sylvester's inequality the two blocks have rank sum at least `5 + 5 - 7 = 3`; and the entrywise
inverse of a rank-one block has rank one. -/
theorem ResHad.two_le_rank_submatrix {K : Type*} [Field K] [CharP K 7]
    {M : Matrix (ZMod 7) (ZMod 7) K} (h : ResHad M) (hr : M.rank + (einv M).rank = 7)
    (hrows : numRows M = 7) (hcols : numCols M = 7)
    (I J : Finset (ZMod 7)) (hI : I.card = 3) (hJ : J.card = 3) :
    2 ≤ (M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank := by
  have h1 : (M.submatrix (fun i : I => (i : ZMod 7)) id).rank
        + (M.submatrix id (fun j : J => (j : ZMod 7))).rank
        ≤ (M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank + M.rank :=
    rank_submatrix_le_rank_add_rank M I J
  have h1e : ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).rank
        + ((einv M).submatrix id (fun j : J => (j : ZMod 7))).rank
        ≤ ((einv M).submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank
            + (einv M).rank :=
    rank_submatrix_le_rank_add_rank (einv M) I J
  have hA : 5 ≤ (M.submatrix (fun i : I => (i : ZMod 7)) id).rank
        + ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).rank :=
    three_rows_rank_add_ge_five h hrows I hI
  have hB : 5 ≤ (M.submatrix id (fun j : J => (j : ZMod 7))).rank
        + ((einv M).submatrix id (fun j : J => (j : ZMod 7))).rank :=
    three_cols_rank_add_ge_five h hcols J hJ
  have hsum : 3 ≤ (M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank
        + ((einv M).submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank := by
    omega
  by_cases hble : (M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank ≤ 1
  · have heb : ((einv M).submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank ≤ 1 := by
      rw [invMat_submatrix M (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))]
      exact rank_invMat_le_of_rank_le_one
        (M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))) hble
    have hle2 : (M.submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank
        + ((einv M).submatrix (fun i : I => (i : ZMod 7)) (fun j : J => (j : ZMod 7))).rank ≤ 2 := by
      omega
    omega
  · omega

/-! ## T3: depth of the determinant -/

/-- The determinant of an integral matrix (entries of norm at most one) is integral, and
reduction commutes with the determinant. -/
private lemma det_integral {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ_[7])
    (hY : ∀ i j, ‖Y i j‖ ≤ 1) :
    ‖Y.det‖ ≤ 1 ∧ red Y.det = (Y.map red).det := by
  let Y' : Matrix n n 𝓞_ℂ_[7] := Matrix.of fun i j => ⟨Y i j, (mem_integers_iff _).2 (hY i j)⟩
  have hmap : (𝓞_ℂ_[7]).subtype.mapMatrix Y' = Y := by
    ext i j
    rfl
  have hdet : Y.det = ((Y'.det : 𝓞_ℂ_[7]) : ℂ_[7]) := by
    rw [← hmap, ← RingHom.map_det]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hdet]
    exact (mem_integers_iff _).1 (Y'.det).2
  · rw [hdet, red_coe, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [← red_coe]
    rfl

/-- An integral element with nonzero reduction has norm one. -/
private lemma norm_eq_one_of_red_ne_zero {x : ℂ_[7]} (hx : ‖x‖ ≤ 1) (h : red x ≠ 0) :
    ‖x‖ = 1 := by
  by_contra hne
  exact h ((red_eq_zero_iff hx).2 (lt_of_le_of_ne hx hne))

/-- Schur complement: if `X N = 7`, `N` is integral and the upper-left block has unit
determinant, then `val det X ≤ 6 · (size of the lower-right block)`. -/
private lemma val_det_le_of_blocks {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (X N : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℂ_[7])
    (hXN : X * N = (7 : ℂ_[7]) • (1 : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℂ_[7]))
    (hN : ∀ i j, ‖N i j‖ ≤ 1) (hA : ‖X.toBlocks₁₁.det‖ = 1) :
    val X.det ≤ 6 * (Fintype.card m₂ : ℝ) := by
  set A := X.toBlocks₁₁ with hAdef
  set B := X.toBlocks₁₂ with hBdef
  set C := X.toBlocks₂₁ with hCdef
  set D := X.toBlocks₂₂ with hDdef
  set Q := N.toBlocks₁₂ with hQdef
  set S := N.toBlocks₂₂ with hSdef
  have hA0 : A.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hA
    exact zero_ne_one hA
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA0)
  have hX : X = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks X).symm
  have hNb : N = Matrix.fromBlocks N.toBlocks₁₁ Q N.toBlocks₂₁ S :=
    (Matrix.fromBlocks_toBlocks N).symm
  have hprod : Matrix.fromBlocks A B C D * Matrix.fromBlocks N.toBlocks₁₁ Q N.toBlocks₂₁ S =
      Matrix.fromBlocks ((7 : ℂ_[7]) • 1) 0 0 ((7 : ℂ_[7]) • 1) := by
    rw [← hX, ← hNb, hXN, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
  rw [Matrix.fromBlocks_multiply] at hprod
  obtain ⟨-, h12, -, h22⟩ := Matrix.fromBlocks_inj.mp hprod
  have hQ : Q = -(⅟A * B * S) := by
    have hAQ : A * Q = -(B * S) := eq_neg_of_add_eq_zero_left h12
    calc Q = ⅟A * (A * Q) := by rw [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
      _ = -(⅟A * B * S) := by rw [hAQ, Matrix.mul_neg, Matrix.mul_assoc]
  have hS : (D - C * ⅟A * B) * S = (7 : ℂ_[7]) • 1 := by
    rw [← h22, hQ]
    simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_neg]
    abel
  have hdetS : (D - C * ⅟A * B).det * S.det = (7 : ℂ_[7]) ^ Fintype.card m₂ := by
    rw [← Matrix.det_mul, hS, Matrix.det_smul, Matrix.det_one, mul_one]
  have hdetX : X.det = A.det * (D - C * ⅟A * B).det := by
    rw [hX]
    exact Matrix.det_fromBlocks₁₁ A B C D
  have key : X.det * S.det = A.det * (7 : ℂ_[7]) ^ Fintype.card m₂ := by
    rw [hdetX, mul_assoc, hdetS]
  have h7 : (7 : ℂ_[7]) ≠ 0 := by norm_num
  have hrhs : A.det * (7 : ℂ_[7]) ^ Fintype.card m₂ ≠ 0 := mul_ne_zero hA0 (pow_ne_zero _ h7)
  rw [← key] at hrhs
  have hX0 : X.det ≠ 0 := left_ne_zero_of_mul hrhs
  have hS0 : S.det ≠ 0 := right_ne_zero_of_mul hrhs
  have hval := congrArg val key
  rw [val_mul hX0 hS0, val_mul hA0 (pow_ne_zero _ h7), val_pow h7, val_seven,
    (val_eq_zero_iff hA0).2 hA] at hval
  have hSint : ∀ i j, ‖S i j‖ ≤ 1 := by
    intro i j
    exact hN _ _
  have hSnn : 0 ≤ val S.det := (val_nonneg_iff hS0).2 (det_integral S hSint).1
  linarith

/-- Extend an injection `f : Fin r → n` to `n ≃ Fin r ⊕ Fin (card n - r)` whose left component
corresponds to `f`. -/
private lemma exists_equiv_sum_fin {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (f : Fin r → n) (hf : Function.Injective f) :
    ∃ e : n ≃ Fin r ⊕ Fin (Fintype.card n - r), ∀ k, e.symm (Sum.inl k) = f k := by
  classical
  have hcard : Fintype.card {x // x ∉ Set.range f} = Fintype.card n - r := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective hf, Fintype.card_fin]
  let e2 : {x // x ∉ Set.range f} ≃ Fin (Fintype.card n - r) := Fintype.equivFinOfCardEq hcard
  let e1 : Fin r ≃ Set.range f := Equiv.ofInjective f hf
  refine ⟨((Equiv.sumCongr e1 e2.symm).trans
    (Equiv.sumCompl (fun x => x ∈ Set.range f))).symm, ?_⟩
  intro k
  simp [e1]

/-- Choose `rank`-many linearly independent columns. -/
private lemma exists_cols_li {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n F) (r : ℕ) (hr : B.rank = r) :
    ∃ g : Fin r → n, Function.Injective g ∧ LinearIndependent F (B.col ∘ g) := by
  classical
  subst hr
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F B.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = B.rank := by
    rw [← Matrix.finrank_span_range_col, ← hsp, finrank_span_eq_card hli]
  let e : κ ≃ Fin B.rank := Fintype.equivFinOfCardEq hcard
  exact ⟨a ∘ e.symm, ha.comp e.symm.injective, hli.comp e.symm e.symm.injective⟩

/-- A matrix of rank `r` has a nonzero minor of order `r`. -/
private lemma exists_minor_ne_zero {F : Type*} [Field F] (M : Matrix (ZMod 7) (ZMod 7) F) :
    ∃ f g : Fin M.rank → ZMod 7, Function.Injective f ∧ Function.Injective g ∧
      (M.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨g, hg, hli⟩ := exists_cols_li M M.rank rfl
  set M₁ : Matrix (ZMod 7) (Fin M.rank) F := M.submatrix id g with hM₁
  have hcol : M₁.col = M.col ∘ g := rfl
  have hr1 : M₁ᵀ.rank = M.rank := by
    rw [Matrix.rank_transpose, ← Matrix.finrank_span_range_col, hcol, finrank_span_eq_card hli,
      Fintype.card_fin]
  obtain ⟨f, hf, hli2⟩ := exists_cols_li M₁ᵀ M.rank hr1
  refine ⟨f, g, hf, hg, ?_⟩
  have hsq : M.submatrix f g = (M₁ᵀ.submatrix id f)ᵀ := by
    ext i j
    rfl
  have hcol2 : (M₁ᵀ.submatrix id f).col = M₁ᵀ.col ∘ f := rfl
  have hunit : IsUnit (M₁ᵀ.submatrix id f) := by
    rw [← Matrix.linearIndependent_col_iff_isUnit, hcol2]
    exact hli2
  rw [hsq, Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- If `Y Z = 7` with both matrices integral, then `val det Y ≤ 6 (7 - rank (red Y))`. -/
private lemma val_det_le_of_mul (Y Z : Matrix (ZMod 7) (ZMod 7) ℂ_[7])
    (hYZ : Y * Z = (7 : ℂ_[7]) • (1 : Matrix (ZMod 7) (ZMod 7) ℂ_[7]))
    (hY : ∀ i j, ‖Y i j‖ ≤ 1) (hZ : ∀ i j, ‖Z i j‖ ≤ 1) :
    val Y.det ≤ 6 * (7 - ((Y.map red).rank : ℝ)) := by
  classical
  set M := Y.map red with hM
  obtain ⟨f, g, hf, hg, hdet⟩ := exists_minor_ne_zero M
  obtain ⟨er, her⟩ := exists_equiv_sum_fin f hf
  obtain ⟨ec, hec⟩ := exists_equiv_sum_fin g hg
  set Y' := Y.submatrix er.symm ec.symm with hY'
  set Z' := Z.submatrix ec.symm er.symm with hZ'
  have hYZ' : Y' * Z' = (7 : ℂ_[7]) • 1 := by
    rw [hY', hZ', Matrix.submatrix_mul_equiv, hYZ]
    rw [show ((7 : ℂ_[7]) • (1 : Matrix (ZMod 7) (ZMod 7) ℂ_[7])).submatrix er.symm er.symm =
        (7 : ℂ_[7]) • ((1 : Matrix (ZMod 7) (ZMod 7) ℂ_[7]).submatrix er.symm er.symm) from rfl,
      Matrix.submatrix_one_equiv]
  have hblk : Y'.toBlocks₁₁ = Y.submatrix f g := by
    ext i j
    simp [hY', Matrix.toBlocks₁₁, her, hec]
  have hAint : ∀ i j, ‖(Y.submatrix f g) i j‖ ≤ 1 := fun i j => hY _ _
  obtain ⟨hAle, hAred⟩ := det_integral (Y.submatrix f g) hAint
  have hAred' : (Y.submatrix f g).map red = M.submatrix f g := rfl
  have hA1 : ‖Y'.toBlocks₁₁.det‖ = 1 := by
    rw [hblk]
    refine norm_eq_one_of_red_ne_zero hAle ?_
    rw [hAred, hAred']
    exact hdet
  have hle := val_det_le_of_blocks Y' Z' hYZ' (fun i j => hZ _ _) hA1
  have hperm : Y' = (Y.submatrix id (er.trans ec.symm)).submatrix er.symm er.symm := by
    ext i j
    simp [hY']
  have hdetY' : val Y'.det = val Y.det := by
    rw [hperm, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign (er.trans ec.symm)) with hs | hs
    · rw [hs]
      simp
    · rw [hs]
      simp [val_neg]
  rw [hdetY'] at hle
  have hrank : M.rank ≤ 7 := by
    have := Matrix.rank_le_card_width M
    simpa using this
  rw [Fintype.card_fin, ZMod.card, Nat.cast_sub hrank] at hle
  push_cast at hle
  exact hle

/-- If the two reduced ranks sum to seven, then `val det(ι ∘ H) = 6 (7 - rank M)` (a Schur
complement argument). -/
theorem CHad.val_det {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1)
    (hr : (redMat H).rank + (einv (redMat H)).rank = 7) :
    val (det (Matrix.of fun i j => ι (H i j))) = 6 * (7 - ((redMat H).rank : ℝ)) := by
  classical
  set X : Matrix (ZMod 7) (ZMod 7) ℂ_[7] := Matrix.of fun i j => ι (H i j) with hXdef
  set N : Matrix (ZMod 7) (ZMod 7) ℂ_[7] := Matrix.of fun i j => (ι (H j i))⁻¹ with hNdef
  have hXN : X * N = (7 : ℂ_[7]) • (1 : Matrix (ZMod 7) (ZMod 7) ℂ_[7]) := by
    ext i i'
    have hrow := congrArg ι (h.row_orth i i')
    rw [map_sum] at hrow
    simp only [map_div₀] at hrow
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [hXdef, hNdef, Matrix.of_apply, ← div_eq_mul_inv]
    rw [hrow]
    by_cases hii : i = i'
    · simp [hii, ι_seven]
    · simp [hii]
  have hNX : N * X = (7 : ℂ_[7]) • (1 : Matrix (ZMod 7) (ZMod 7) ℂ_[7]) := by
    ext j j'
    have hcol := congrArg ι (h.col_orth j' j)
    rw [map_sum] at hcol
    simp only [map_div₀] at hcol
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [hXdef, hNdef, Matrix.of_apply]
    have hsw : ∀ i, (ι (H i j))⁻¹ * ι (H i j') = ι (H i j') / ι (H i j) := by
      intro i
      rw [div_eq_mul_inv, mul_comm]
    simp only [hsw]
    rw [hcol]
    by_cases hjj : j = j'
    · simp [hjj, ι_seven]
    · simp [hjj, Ne.symm hjj]
  have hXint : ∀ i j, ‖X i j‖ ≤ 1 := fun i j => (hu i j).le
  have hNint : ∀ i j, ‖N i j‖ ≤ 1 := by
    intro i j
    simp [hNdef, norm_inv, hu j i]
  have hredX : X.map red = redMat H := by
    ext i j
    rfl
  have hredN : N.map red = (einv (redMat H))ᵀ := by
    ext i j
    simp [hNdef, einv, redMat, red_inv (hu j i)]
  have h1 := val_det_le_of_mul X N hXN hXint hNint
  have h2 := val_det_le_of_mul N X hNX hNint hXint
  rw [hredX] at h1
  rw [hredN, Matrix.rank_transpose] at h2
  have hdet : X.det * N.det = (7 : ℂ_[7]) ^ 7 := by
    rw [← Matrix.det_mul, hXN, Matrix.det_smul, Matrix.det_one, mul_one, ZMod.card]
  have h7 : (7 : ℂ_[7]) ≠ 0 := by norm_num
  have h77 : X.det * N.det ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero _ h7
  have hX0 : X.det ≠ 0 := left_ne_zero_of_mul h77
  have hN0 : N.det ≠ 0 := right_ne_zero_of_mul h77
  have hsum : val X.det + val N.det = 42 := by
    rw [← val_mul hX0 hN0, hdet, val_pow h7, val_seven]
    norm_num
  have hr' : ((einv (redMat H)).rank : ℝ) = 7 - ((redMat H).rank : ℝ) := by
    have : ((redMat H).rank : ℝ) + ((einv (redMat H)).rank : ℝ) = 7 := by
      exact_mod_cast hr
    linarith
  rw [hr'] at h2
  linarith

end MUB7
