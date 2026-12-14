import MUB7UnitRank

/-!
# §3 of the unit-pair theorem: the five-dimensional tensor space in the case three plus three

§3 of `notes/unit-pair.md`. Assume `rank M = rank M⁻ = 3`. Write `x_j` for column `j`, `y_j` for
its entrywise inverse, and `p_j = x_j y_jᵀ` (a `7 × 7` matrix representing the tensor
`x_j ⊗ y_j`).
-/

open Matrix

namespace MUB7

variable {K : Type*} [Field K] {M : Matrix (ZMod 7) (ZMod 7) K}

/-- Column `j`. -/
def colv (M : Matrix (ZMod 7) (ZMod 7) K) (j : ZMod 7) : ZMod 7 → K := fun i => M i j

/-- The entrywise inverse of column `j`. -/
def icolv (M : Matrix (ZMod 7) (ZMod 7) K) (j : ZMod 7) : ZMod 7 → K := fun i => (M i j)⁻¹

/-- The tensor `p_j = x_j ⊗ y_j`, written as the matrix `x_j y_jᵀ`. -/
def ptens (M : Matrix (ZMod 7) (ZMod 7) K) (j : ZMod 7) : Matrix (ZMod 7) (ZMod 7) K :=
  vecMulVec (colv M j) (icolv M j)

/-- The column space `L` and the inverse column space `L'`. -/
def colSpace (M : Matrix (ZMod 7) (ZMod 7) K) : Submodule K (ZMod 7 → K) :=
  Submodule.span K (Set.range (colv M))

def icolSpace (M : Matrix (ZMod 7) (ZMod 7) K) : Submodule K (ZMod 7 → K) :=
  Submodule.span K (Set.range (icolv M))

/-- The inverse column space is the column space of `einv M`. -/
theorem icolSpace_eq_colSpace_einv :
    icolSpace M = colSpace (einv M) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨j, rfl⟩
    have hx : icolv M j = colv (einv M) j := by
      ext i
      simp [icolv, colv, einv]
    rw [hx]
    exact Submodule.subset_span ⟨j, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨j, rfl⟩
    have hx : colv (einv M) j = icolv M j := by
      ext i
      simp [icolv, colv, einv]
    rw [hx]
    exact Submodule.subset_span ⟨j, rfl⟩

/-- A first-order tangent direction at column `c` (equation (5)): `u ∈ L`, `v ∈ L'`,
`u_i y_{c,i} + x_{c,i} v_i = 0`. -/
def IsTangent (M : Matrix (ZMod 7) (ZMod 7) K) (c : ZMod 7) (u v : ZMod 7 → K) : Prop :=
  u ∈ colSpace M ∧ v ∈ icolSpace M ∧ ∀ i, u i * (M i c)⁻¹ + M i c * v i = 0

/-- There is no nontrivial tangent direction at column `c`. -/
def NoTangent (M : Matrix (ZMod 7) (ZMod 7) K) (c : ZMod 7) : Prop :=
  ∀ u v, IsTangent M c u v → ∃ t : K, u = t • colv M c

/-- The space `W` of matrices with columns in `L` and rows in `L'`. -/
def tangSpace (M : Matrix (ZMod 7) (ZMod 7) K) : Submodule K (Matrix (ZMod 7) (ZMod 7) K) where
  carrier := { T | (∀ j, colv T j ∈ colSpace M) ∧ (∀ i, (fun j => T i j) ∈ icolSpace M) }
  zero_mem' := by
    constructor
    · intro j
      have hcol : colv (0 : Matrix (ZMod 7) (ZMod 7) K) j = 0 := rfl
      rw [hcol]
      exact (colSpace M).zero_mem
    · intro i
      have hrow : (fun j => (0 : Matrix (ZMod 7) (ZMod 7) K) i j) = 0 := rfl
      rw [hrow]
      exact (icolSpace M).zero_mem
  add_mem' := by
    rintro T U ⟨hTc, hTr⟩ ⟨hUc, hUr⟩
    constructor
    · intro j
      have hcol : colv (T + U) j = colv T j + colv U j := rfl
      rw [hcol]
      exact (colSpace M).add_mem (hTc j) (hUc j)
    · intro i
      have hrow : (fun j => (T + U) i j) = (fun j => T i j) + (fun j => U i j) := rfl
      rw [hrow]
      exact (icolSpace M).add_mem (hTr i) (hUr i)
  smul_mem' := by
    rintro c T ⟨hTc, hTr⟩
    constructor
    · intro j
      have hcol : colv (c • T) j = c • colv T j := rfl
      rw [hcol]
      exact (colSpace M).smul_mem c (hTc j)
    · intro i
      have hrow : (fun j => (c • T) i j) = c • (fun j => T i j) := rfl
      rw [hrow]
      exact (icolSpace M).smul_mem c (hTr i)

/-- Each tensor formed from a column and its pointwise inverse has diagonal entries one. -/
private theorem ptens_diag (h : ResHad M) (j i : ZMod 7) :
    ptens M j i i = 1 := by
  simp [ptens, colv, icolv, Matrix.vecMulVec_apply, h.ne_zero i j]

/-- A relation between these tensors has coefficient sum zero. -/
private theorem sum_coeff_eq_zero (h : ResHad M) (S : Finset (ZMod 7))
    (a : ZMod 7 → K) (ha : ∑ j ∈ S, a j • ptens M j = 0) :
    ∑ j ∈ S, a j = 0 := by
  have he := congrArg (fun T : Matrix (ZMod 7) (ZMod 7) K => T 0 0) ha
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ptens_diag h,
    mul_one, Matrix.zero_apply] using he

/-- A nonzero coefficient cannot be the sole coefficient in a tensor relation. -/
private theorem ptens_coeff_ne_zero (h : ResHad M) (j : ZMod 7) (a : K)
    (ha : a • ptens M j = 0) : a = 0 := by
  have he := congrArg (fun T : Matrix (ZMod 7) (ZMod 7) K => T 0 0) ha
  simpa only [Matrix.smul_apply, smul_eq_mul, ptens_diag h, mul_one,
    Matrix.zero_apply] using he

/-- A relation supported at no more than one column is trivial. -/
private theorem ptens_indep_of_card_le_one (h : ResHad M) (S : Finset (ZMod 7))
    (hcard : S.card ≤ 1) (a : ZMod 7 → K)
    (ha : ∑ j ∈ S, a j • ptens M j = 0) :
    ∀ j ∈ S, a j = 0 := by
  intro j hj
  have hsingle : S = {j} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    constructor
    · exact hj
    · intro k hk
      by_contra hne
      have htwo : ({j, k} : Finset (ZMod 7)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hj
        · exact hk
      have hcardtwo : 2 ≤ S.card := by
        have hc : ({j, k} : Finset (ZMod 7)).card = 2 := by
          simp [Ne.symm hne]
        rw [← hc]
        exact Finset.card_le_card htwo
      omega
  rw [hsingle] at ha
  exact ptens_coeff_ne_zero h j (a j) (by simpa using ha)

/-- The matrix form of a tensor relation: `X diag(a) Yᵀ = 0` forces `rank X + rank Y ≤ |T|`. -/
private lemma rank_add_rank_le_of_ptens_relation (T : Finset (ZMod 7)) (a : ZMod 7 → K)
    (ha : (∑ j ∈ T, a j • ptens M j) = 0) (hanz : ∀ j ∈ T, a j ≠ 0) :
    (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank +
      (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank ≤ T.card := by
  classical
  set X : Matrix (ZMod 7) T K := Matrix.of fun (i : ZMod 7) (j : T) => M i j with hX
  set Y : Matrix (ZMod 7) T K := Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹ with hY
  set B : Matrix T (ZMod 7) K := Matrix.diagonal (fun j : T => a j) * Yᵀ with hB
  have hXB : X * B = 0 := by
    ext i i'
    have hentry := congrFun (congrFun ha i) i'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, ptens,
      Matrix.vecMulVec_apply, colv, icolv] at hentry
    simp only [hB, hX, hY, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.zero_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [← hentry, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hdet : IsUnit (Matrix.diagonal (fun j : T => a j)).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hanz j j.2)
  have hrB : B.rank = Y.rank := by
    rw [hB, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet, Matrix.rank_transpose]
  have := rank_add_rank_le_of_mul_eq_zero X B hXB
  rw [hrB, Fintype.card_coe] at this
  exact this

/-- Two distinct dephased columns (row 0 equal to one) are linearly independent. -/
lemma pair_indep_of_row0 (v w : ZMod 7 → K) (hv : v 0 = 1) (hw : w 0 = 1) (hvw : v ≠ w) :
    LinearIndependent K ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv, hw, mul_one, Pi.zero_apply] at h0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by
    by_contra hcon
    push Not at hcon
    exact hvw (funext hcon)
  have hi' := congrFun hst i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi'
  have ht : t = -s := by linear_combination h0
  rw [ht] at hi'
  have hs : s * (v i - w i) = 0 := by linear_combination hi'
  have hs0 : s = 0 := by
    rcases mul_eq_zero.mp hs with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hi
  exact ⟨hs0, by rw [ht, hs0, neg_zero]⟩

/-- If two columns of a `7 × T` matrix are dephased and distinct, its rank is at least two. -/
lemma two_le_rank_of_two_cols {T : Finset (ZMod 7)}
    (X : Matrix (ZMod 7) T K) (j j' : T) (hj0 : X 0 j = 1) (hj'0 : X 0 j' = 1)
    (hne : (fun i => X i j) ≠ (fun i => X i j')) : 2 ≤ X.rank := by
  classical
  rw [← Matrix.finrank_span_range_col]
  have hli := pair_indep_of_row0 (fun i => X i j) (fun i => X i j') hj0 hj'0 hne
  have hle : Submodule.span K (Set.range ![(fun i => X i j), (fun i => X i j')]) ≤
      Submodule.span K (Set.range X.col) := by
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact ⟨j, rfl⟩
    · exact ⟨j', rfl⟩
  have h2 : Module.finrank K
      (Submodule.span K (Set.range ![(fun i => X i j), (fun i => X i j')])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  calc 2 = _ := h2.symm
    _ ≤ _ := Submodule.finrank_mono hle

/-- Two distinct columns of a ResHad matrix are independent, so the rank is at least two. -/
private lemma rank_cols_ge_two (h : ResHad M) (T : Finset (ZMod 7))
    (hcard : 2 ≤ T.card)
    (hdist : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv M j ≠ colv M j') :
    2 ≤ (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank := by
  classical
  obtain ⟨j, hj, j', hj', hjj'⟩ := Finset.one_lt_card.mp hcard
  refine two_le_rank_of_two_cols _ ⟨j, hj⟩ ⟨j', hj'⟩ (by simp [h.row0]) (by simp [h.row0]) ?_
  exact fun heq => hdist j hj j' hj' hjj' heq

/-- Two distinct inverse columns are independent, so the inverse rank is at least two. -/
private lemma rank_icols_ge_two (h : ResHad M) (T : Finset (ZMod 7))
    (hcard : 2 ≤ T.card)
    (hdist : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv M j ≠ colv M j') :
    2 ≤ (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank := by
  classical
  obtain ⟨j, hj, j', hj', hjj'⟩ := Finset.one_lt_card.mp hcard
  refine two_le_rank_of_two_cols _ ⟨j, hj⟩ ⟨j', hj'⟩ (by simp [h.row0]) (by simp [h.row0]) ?_
  intro heq
  apply hdist j hj j' hj' hjj'
  funext i
  have := congrFun heq i
  simp only [Matrix.of_apply] at this
  simpa [colv] using inv_injective this

/-- Local form of §1: if the column space has rank two, the entrywise inverses of at most four
distinct dephased columns are linearly independent. -/
lemma inv_cols_indep_local [CharP K 7] (h : ResHad M) (T : Finset (ZMod 7))
    (hdist : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv M j ≠ colv M j')
    (hrk : (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank = 2)
    (S : Finset (ZMod 7)) (hST : S ⊆ T) (hS : S.card ≤ 4) :
    LinearIndependent K (fun j : S => icolv M j) := by
  classical
  set X : Matrix (ZMod 7) T K := Matrix.of fun (i : ZMod 7) (j : T) => M i j with hX
  -- two distinct columns
  have hT2 : 2 ≤ T.card := by
    have := Matrix.rank_le_card_width X
    rw [hrk, Fintype.card_coe] at this
    exact this
  obtain ⟨j1, hj1, j2, hj2, h12⟩ := Finset.one_lt_card.mp hT2
  have hli12 := pair_indep_of_row0 (colv M j1) (colv M j2) (h.row0 j1) (h.row0 j2)
    (hdist j1 hj1 j2 hj2 h12)
  -- they span the whole column space
  have hspan : Submodule.span K (Set.range ![colv M j1, colv M j2]) =
      Submodule.span K (Set.range X.col) := by
    have hle : Submodule.span K (Set.range ![colv M j1, colv M j2]) ≤
        Submodule.span K (Set.range X.col) := by
      apply Submodule.span_mono
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact ⟨⟨j1, hj1⟩, rfl⟩
      · exact ⟨⟨j2, hj2⟩, rfl⟩
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hli12, Fintype.card_fin, Matrix.finrank_span_range_col, hrk]
  have hmem : ∀ j ∈ T, ∃ a b : K, colv M j = a • colv M j1 + b • colv M j2 := by
    intro j hj
    have : colv M j ∈ Submodule.span K (Set.range X.col) :=
      Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    rw [← hspan, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      ← Set.insert_eq, Submodule.mem_span_pair] at this
    obtain ⟨a, b, hab⟩ := this
    exact ⟨a, b, hab.symm⟩
  choose! α β hαβ using hmem
  -- the ratio `z_i = M i j2 / M i j1` takes at least four values
  set z : ZMod 7 → K := fun i => M i j2 / M i j1 with hz
  have hz4 : 4 ≤ (Finset.univ.image z).card :=
    h.four_le_card_ratio (j := j2) (j' := j1) (fun e => hdist j2 hj2 j1 hj1 (Ne.symm h12) e)
  -- choose `S.card` nodes with distinct values and the corresponding rows
  set q := S.card with hq
  obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.image z)
    (n := q) (by omega)
  let ν : Fin q → K := fun k => ((V.equivFin.symm (Fin.cast hVcard.symm k)) : K)
  have hν : Function.Injective ν := by
    intro a b hab
    have := Subtype.ext hab
    have := (V.equivFin.symm).injective this
    exact Fin.cast_injective _ this
  have hνmem : ∀ k, ∃ i, z i = ν k := by
    intro k
    have : ν k ∈ Finset.univ.image z := hVsub (V.equivFin.symm (Fin.cast hVcard.symm k)).2
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
    exact ⟨i, hi⟩
  choose row hrow using hνmem
  -- enumerate `S`
  let e : S ≃ Fin q := S.equivFin
  let α' : Fin q → K := fun a => α (e.symm a)
  let β' : Fin q → K := fun a => β (e.symm a)
  have hentry : ∀ (a : Fin q) (i : ZMod 7),
      M i (e.symm a) = M i j1 * (α' a + β' a * z i) := by
    intro a i
    have h1 := congrFun (hαβ (e.symm a) (hST (e.symm a).2)) i
    simp only [colv, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    have hne : M i j1 ≠ 0 := h.ne_zero i j1
    simp only [α', β', hz]
    field_simp
  have hL : ∀ a k, α' a + β' a * ν k ≠ 0 := by
    intro a k
    rw [← hrow k]
    intro h0
    have := hentry a (row k)
    rw [h0, mul_zero] at this
    exact h.ne_zero _ _ this
  have hprop : ∀ a a', a ≠ a' → α' a * β' a' ≠ α' a' * β' a := by
    intro a a' haa' heq
    have hne' : (e.symm a : ZMod 7) ≠ e.symm a' := by
      intro h'
      exact haa' (e.symm.injective (Subtype.ext h'))
    apply hdist _ (hST (e.symm a).2) _ (hST (e.symm a').2) hne'
    funext i
    have hz0 : z 0 = 1 := by simp [hz, h.row0]
    have hs1 : α' a + β' a = 1 := by
      have := hentry a 0
      rw [h.row0, h.row0, hz0] at this
      linear_combination -this
    have hs2 : α' a' + β' a' = 1 := by
      have := hentry a' 0
      rw [h.row0, h.row0, hz0] at this
      linear_combination -this
    have hα : α' a = α' a' := by linear_combination heq - α' a * hs2 + α' a' * hs1
    have hβ : β' a = β' a' := by linear_combination hs1 - hs2 - hα
    show M i (e.symm a) = M i (e.symm a')
    rw [hentry a i, hentry a' i, hα, hβ]
  have hdet := det_inv_affine_ne_zero α' β' ν hν hL hprop
  -- linear independence
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hvec : (fun a => g (e.symm a)) ᵥ* (Matrix.of fun a k => (α' a + β' a * ν k)⁻¹) = 0 := by
    funext k
    have := congrFun hg (row k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, icolv, Pi.zero_apply] at this
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← Equiv.sum_comp e.symm] at this
    have hne : M (row k) j1 ≠ 0 := h.ne_zero _ _
    have hrw : ∀ a, g (e.symm a) * (M (row k) (e.symm a))⁻¹ =
        (M (row k) j1)⁻¹ * (g (e.symm a) * (α' a + β' a * ν k)⁻¹) := by
      intro a
      rw [hentry a (row k), hrow k, mul_inv]
      ring
    simp only [hrw] at this
    rw [← Finset.mul_sum] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hne)
  have hzero := Matrix.eq_zero_of_vecMul_eq_zero hdet hvec
  intro j
  have := congrFun hzero (e j)
  simpa using this

/-- If the columns span a 2-dimensional space, the inverse columns have rank at least
`min |T| 4` (local form of §1), forcing the rank sum to exceed `|T|`. -/
private lemma rank_sum_gt_of_rank_two [CharP K 7] (h : ResHad M) (T : Finset (ZMod 7))
    (hdist : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv M j ≠ colv M j')
    (hcard : 2 ≤ T.card) (hcard5 : T.card ≤ 5)
    (hrk : (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank = 2) :
    T.card < (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank +
      (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank := by
  classical
  have hY2 := rank_icols_ge_two h T hcard hdist
  by_cases hc : T.card ≤ 3
  · omega
  · obtain ⟨S, hST, hS4⟩ := Finset.exists_subset_card_eq (show 4 ≤ T.card by omega)
    have hli := inv_cols_indep_local h T hdist hrk S hST (by omega)
    have hY4 : 4 ≤ (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank := by
      rw [← Matrix.finrank_span_range_col]
      have hle : Submodule.span K (Set.range (fun j : S => icolv M j)) ≤
          Submodule.span K
            (Set.range (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).col) := by
        apply Submodule.span_mono
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨j, hST j.2⟩, rfl⟩
      have h4 := finrank_span_eq_card hli
      rw [Fintype.card_coe, hS4] at h4
      calc 4 = _ := h4.symm
        _ ≤ _ := Submodule.finrank_mono hle
    omega

/-- Symmetric local form: if the inverse columns span a 2-dimensional space, the columns
have rank at least `min |T| 4`, forcing the rank sum to exceed `|T|`. -/
private lemma rank_sum_gt_of_icols_rank_two [CharP K 7] (h : ResHad M) (T : Finset (ZMod 7))
    (hdist : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv M j ≠ colv M j')
    (hcard : 2 ≤ T.card) (hcard5 : T.card ≤ 5)
    (hrk : (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank = 2) :
    T.card < (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank +
      (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank := by
  classical
  have h' := h.toEinv
  have hdist' : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv (einv M) j ≠ colv (einv M) j' := by
    intro j hj j' hj' hne heq
    apply hdist j hj j' hj' hne
    funext i
    have := congrFun heq i
    simp only [colv, einv, Matrix.of_apply] at this
    exact inv_injective this
  have e1 : (Matrix.of fun (i : ZMod 7) (j : T) => einv M i j) =
      Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹ := by
    ext i j; simp [einv]
  have e2 : (Matrix.of fun (i : ZMod 7) (j : T) => (einv M i j)⁻¹) =
      Matrix.of fun (i : ZMod 7) (j : T) => M i j := by
    ext i j; simp [einv]
  have hrk' : (Matrix.of fun (i : ZMod 7) (j : T) => einv M i j).rank = 2 := by
    rw [e1]; exact hrk
  have key := rank_sum_gt_of_rank_two h' T hdist' hcard hcard5 hrk'
  rw [e1, e2] at key
  omega

/-- A tensor relation supported on a nonzero set of size between two and five is impossible. -/
private lemma ptens_relation_ne_zero_of_nonzero_support [CharP K 7] (h : ResHad M)
    (T : Finset (ZMod 7)) (a : ZMod 7 → K)
    (hcard : 2 ≤ T.card) (hcard5 : T.card ≤ 5)
    (hdist : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv M j ≠ colv M j')
    (hanz : ∀ j ∈ T, a j ≠ 0) :
    (∑ j ∈ T, a j • ptens M j) ≠ 0 := by
  classical
  intro hrel
  let X : Matrix (ZMod 7) T K := Matrix.of fun i j => M i j
  let Y : Matrix (ZMod 7) T K := Matrix.of fun i j => (M i j)⁻¹
  have hle : X.rank + Y.rank ≤ T.card := by
    have h := rank_add_rank_le_of_ptens_relation T a hrel hanz
    simpa [X, Y] using h
  have hXge2 : 2 ≤ X.rank := by
    have h := rank_cols_ge_two h T hcard hdist
    simpa [X] using h
  have hYge2 : 2 ≤ Y.rank := by
    have h := rank_icols_ge_two h T hcard hdist
    simpa [Y] using h
  by_cases hX2 : X.rank = 2
  · have hgt : T.card < X.rank + Y.rank := by
        have h := rank_sum_gt_of_rank_two h T hdist hcard hcard5 (by simpa [X] using hX2)
        simpa [X, Y] using h
    omega
  · by_cases hY2 : Y.rank = 2
    · have hgt : T.card < X.rank + Y.rank := by
          have h := rank_sum_gt_of_icols_rank_two h T hdist hcard hcard5 (by simpa [Y] using hY2)
          simpa [X, Y] using h
      omega
    · have hXge3 : 3 ≤ X.rank := by omega
      have hYge3 : 3 ≤ Y.rank := by omega
      omega

/-- Core of §3 (the case of at least two supports): any at most five distinct `p_j` are linearly
independent. -/
private theorem ptens_indep_of_card_le_five_large [CharP K 7] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) (S : Finset (ZMod 7))
    (hS : ∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → colv M j ≠ colv M j') (hcard : 2 ≤ S.card)
    (hcard5 : S.card ≤ 5) (a : ZMod 7 → K)
    (ha : ∑ j ∈ S, a j • ptens M j = 0) : ∀ j ∈ S, a j = 0 := by
  classical
  have _h3 : M.rank = 3 := h3
  have _h3' : (einv M).rank = 3 := h3'
  let T : Finset (ZMod 7) := S.filter (fun j => a j ≠ 0)
  have hTsub : T ⊆ S := by intro j hj; exact (Finset.mem_filter.mp hj).1
  have hrelT : (∑ j ∈ T, a j • ptens M j) = 0 := by
    have hsub : (∑ j ∈ T, a j • ptens M j) = ∑ j ∈ S, a j • ptens M j := by
      refine Finset.sum_subset hTsub ?_
      intro j hjS hjT
      have haj : a j = 0 := by
        by_contra h
        exact hjT (Finset.mem_filter.mpr ⟨hjS, h⟩)
      simp [haj]
    exact hsub.trans ha
  have hanz : ∀ j ∈ T, a j ≠ 0 := by intro j hj; exact (Finset.mem_filter.mp hj).2
  have hcardT_le_one : T.card ≤ 1 := by
    by_contra hnot
    have hge : 2 ≤ T.card := by omega
    have hdistT : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv M j ≠ colv M j' := by
      intro j hj j' hj' hne
      exact hS j (Finset.mem_filter.mp hj).1 j' (Finset.mem_filter.mp hj').1 hne
    have hcard5T : T.card ≤ 5 := by
      exact (Finset.card_le_card hTsub).trans hcard5
    have hrel_ne : (∑ j ∈ T, a j • ptens M j) ≠ 0 :=
      ptens_relation_ne_zero_of_nonzero_support h T a hge hcard5T hdistT hanz
    exact hrel_ne hrelT
  intro j hj
  by_cases haj : a j = 0
  · exact haj
  · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, haj⟩
    have hTj : T = {j} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · exact hjT
      · intro k hk
        by_contra hne
        have htwo : ({j, k} : Finset (ZMod 7)) ⊆ T := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hjT
          · exact hk
        have hcardtwo : 2 ≤ T.card := by
          have hc : ({j, k} : Finset (ZMod 7)).card = 2 := by simp [Ne.symm hne]
          rw [← hc]
          exact Finset.card_le_card htwo
        omega
    have hsingle : a j • ptens M j = 0 := by
      rw [hTj] at hrelT
      simpa using hrelT
    exact absurd (ptens_coeff_ne_zero h j (a j) hsingle) haj

/-- §3: any at most five distinct `p_j` are linearly independent. -/
theorem ResHad.ptens_indep_of_card_le_five [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) (S : Finset (ZMod 7))
    (hS : ∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → colv M j ≠ colv M j') (hcard : S.card ≤ 5)
    (a : ZMod 7 → K) (ha : ∑ j ∈ S, a j • ptens M j = 0) : ∀ j ∈ S, a j = 0 := by
  by_cases hsmall : S.card ≤ 1
  · exact ptens_indep_of_card_le_one h S hsmall a ha
  · have hge : 2 ≤ S.card := by omega
    exact ptens_indep_of_card_le_five_large h h3 h3' S hS hge hcard a ha

/-- If a finite set has at least `n` distinct images under `f`, we can choose `n`
preimages on which `f` is injective. -/
private lemma exists_subset_of_image_card {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) {n : ℕ} (hn : n ≤ (Finset.univ.image f).card) :
    ∃ S : Finset α, S.card = n ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x ≠ f y := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hn
  let g : {t // t ∈ T} → α := fun t => Classical.choose (Finset.mem_image.mp (hTsub t.2))
  have hg : ∀ t : {t // t ∈ T}, f (g t) = t.1 := by
    intro t
    simpa [g] using (Classical.choose_spec (Finset.mem_image.mp (hTsub t.2))).2
  have hg_inj : Function.Injective g := by
    intro t t' h
    apply Subtype.ext
    rw [← hg t, ← hg t', h]
  let S : Finset α := T.attach.image g
  refine ⟨S, ?_, ?_⟩
  · dsimp [S]
    calc
      (T.attach.image g).card = T.attach.card := Finset.card_image_of_injective T.attach hg_inj
      _ = T.card := Finset.card_attach
      _ = n := hTcard
  · intro x hx y hy hne hfxy
    rcases Finset.mem_image.mp hx with ⟨tx, htx, hgx⟩
    rcases Finset.mem_image.mp hy with ⟨ty, hty, hgy⟩
    subst x
    subst y
    apply hne
    apply congrArg g
    apply Subtype.ext
    rw [← hg tx, ← hg ty]
    exact hfxy

/-- Five distinct columns can be chosen because `rank M + rank M⁻ = 6 ≤ numCols M`. -/
private lemma exists_five_distinct_cols [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) :
    ∃ S : Finset (ZMod 7), S.card = 5 ∧
      (∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → colv M j ≠ colv M j') := by
  classical
  have hJ : M ≠ allOnes := by
    intro hEq
    have hle : M.rank ≤ 1 := (h.rank_le_one_iff).mpr hEq
    rw [h3] at hle
    omega
  have hle6 : 6 ≤ numCols M := by
    have hle : M.rank + (einv M).rank ≤ numCols M := h.rank_add_le_numCols hJ
    rw [h3, h3'] at hle
    norm_num at hle
    exact hle
  have h6card : 6 ≤ (Finset.univ.image (fun j : ZMod 7 => colv M j)).card := by
    unfold numCols at hle6
    unfold colv
    exact hle6
  have h5card : 5 ≤ (Finset.univ.image (fun j : ZMod 7 => colv M j)).card := by omega
  exact exists_subset_of_image_card (f := fun j : ZMod 7 => colv M j) h5card

/-- A pure linear-algebra fact: if five tensors indexed by a 5-element finset are
linearly independent in the sense that every supported relation has zero coefficients,
then the span of the whole range has finrank at least five. -/
private lemma finrank_ge_of_independent_ptens (M : Matrix (ZMod 7) (ZMod 7) K)
    (S : Finset (ZMod 7)) (hcard : S.card = 5)
    (hind : ∀ a : ZMod 7 → K, (∑ j ∈ S, a j • ptens M j = 0) → ∀ j ∈ S, a j = 0) :
    5 ≤ Module.finrank K (Submodule.span K (Set.range (ptens M))) := by
  classical
  let b : {j : ZMod 7 // j ∈ S} → Matrix (ZMod 7) (ZMod 7) K := fun t => ptens M t.1
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    intro t
    let a0 : ZMod 7 → K := fun j => if hj : j ∈ S then a ⟨j, hj⟩ else 0
    have ha0 : ∀ t : {j : ZMod 7 // j ∈ S}, a0 t.1 = a t := by
      intro t
      simp [a0, t.2]
    have hsum : (∑ t : {j : ZMod 7 // j ∈ S}, a t • b t) = ∑ j ∈ S, a0 j • ptens M j := by
      refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
      · intro t _
        exact t.2
      · intro t₁ _ t₂ _ h
        exact Subtype.ext h
      · intro j hj
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
      · intro t _
        dsimp [b]
        exact congrArg (fun c => c • ptens M t.1) (ha0 t).symm
    have hsum0 : (∑ j ∈ S, a0 j • ptens M j) = 0 := hsum.symm.trans ha
    have hall := hind a0 hsum0
    rw [← ha0 t]
    exact hall t.1 t.2
  have hcardι : Fintype.card {j : ZMod 7 // j ∈ S} = 5 := by
    rw [Fintype.card_subtype]
    have hfilter : (Finset.univ.filter fun j : ZMod 7 => j ∈ S) = S := by
      ext j
      simp
    rw [hfilter]
    exact hcard
  have hle : Fintype.card {j : ZMod 7 // j ∈ S} ≤
      Module.finrank K (Submodule.span K (Set.range b)) :=
    linearIndependent_iff_card_le_finrank_span.mp hli
  have hmono : Module.finrank K (Submodule.span K (Set.range b)) ≤
      Module.finrank K (Submodule.span K (Set.range (ptens M))) := by
    refine Submodule.finrank_mono ?_
    refine Submodule.span_mono ?_
    intro x hx
    rcases hx with ⟨t, rfl⟩
    exact ⟨t.1, rfl⟩
  calc
    5 = Fintype.card {j : ZMod 7 // j ∈ S} := hcardι.symm
    _ ≤ Module.finrank K (Submodule.span K (Set.range b)) := hle
    _ ≤ Module.finrank K (Submodule.span K (Set.range (ptens M))) := hmono

/-- Five independent `p_j` inside the range force the span to be at least five-dimensional. -/
private lemma finrank_span_ptens_ge_of_S [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) (S : Finset (ZMod 7))
    (hS : ∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → colv M j ≠ colv M j') (hcard : S.card = 5) :
    5 ≤ Module.finrank K (Submodule.span K (Set.range (ptens M))) := by
  refine finrank_ge_of_independent_ptens M S hcard ?_
  intro a ha
  have hcardle : S.card ≤ 5 := by omega
  exact h.ptens_indep_of_card_le_five h3 h3' S hS hcardle a ha

/-- At least five are independent (the lower bound of §3 (A)). -/
private theorem finrank_span_ptens_ge [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) :
    5 ≤ Module.finrank K (Submodule.span K (Set.range (ptens M))) := by
  rcases exists_five_distinct_cols h h3 h3' with ⟨S, hcard, hS⟩
  exact finrank_span_ptens_ge_of_S h h3 h3' S hS hcard

/-- Each tensor `p_j` lies in the tangent space `W` (`tangSpace`). -/
private lemma ptens_mem_tangSpace (h : ResHad M) (j : ZMod 7) :
    ptens M j ∈ tangSpace M := by
  constructor
  · intro i
    have hx : colv M j ∈ colSpace M := Submodule.subset_span ⟨j, rfl⟩
    have hcol : colv (ptens M j) i = (icolv M j i) • colv M j := by
      ext k
      simp [ptens, colv, icolv, Matrix.vecMulVec_apply, smul_eq_mul, mul_comm]
    rw [hcol]
    exact (colSpace M).smul_mem (icolv M j i) hx
  · intro i
    have hy : icolv M j ∈ icolSpace M := Submodule.subset_span ⟨j, rfl⟩
    have hrow : (fun k => (ptens M j) i k) = (colv M j i) • icolv M j := by
      ext k
      simp [ptens, colv, icolv, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [hrow]
    exact (icolSpace M).smul_mem (colv M j i) hy

/-- The diagonal-difference functional on matrices. -/
private def diagDiffMatrix : Matrix (ZMod 7) (ZMod 7) K →ₗ[K] (ZMod 7 → K) :=
{ toFun := fun T => fun i => T i i - T 0 0,
  map_add' := by
    intro T U
    ext i
    simp [Pi.add_apply]
    ring
  map_smul' := by
    intro c T
    ext i
    simp [Pi.smul_apply, smul_eq_mul]
    ring }

/-- The diagonal-difference functional restricted to the tangent space `tangSpace`. -/
private def diagDiff (M : Matrix (ZMod 7) (ZMod 7) K) :
    tangSpace M →ₗ[K] (ZMod 7 → K) :=
  diagDiffMatrix.comp (Submodule.subtype (tangSpace M))

/-- The diagonal-difference functional vanishes on each tensor `p_j`. -/
private lemma diagDiff_kills_ptens (h : ResHad M) (j : ZMod 7) :
    diagDiff M ⟨ptens M j, ptens_mem_tangSpace h j⟩ = 0 := by
  ext i
  change (ptens M j) i i - (ptens M j) 0 0 = 0
  rw [ptens_diag h j i, ptens_diag h j 0]
  simp

/-- The span of the tensors lies in the tangent space `tangSpace`. -/
private lemma span_ptens_le_tangSpace (h : ResHad M) :
    Submodule.span K (Set.range (ptens M)) ≤ tangSpace M := by
  refine Submodule.span_le.mpr ?_
  rintro T ⟨j, rfl⟩
  exact ptens_mem_tangSpace h j

/-- Rank-nullity packaged as an annihilator bound: if a surjective map kills `P`,
then `finrank P + finrank (codomain) ≤ finrank (domain)`. -/
private lemma finrank_le_of_surj_ker {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [Module.Finite K E] [Module.Finite K F]
    (P : Submodule K E) (φ : E →ₗ[K] F) (hφ : Function.Surjective φ)
    (hP : P ≤ LinearMap.ker φ) :
    Module.finrank K P + Module.finrank K F ≤ Module.finrank K E := by
  have h := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank K (LinearMap.range φ) = Module.finrank K F := by
    rw [LinearMap.range_eq_top.mpr hφ]
    exact (Submodule.topEquiv : (⊤ : Submodule K F) ≃ₗ[K] F).finrank_eq
  rw [hrange] at h
  have hle : Module.finrank K P ≤ Module.finrank K (LinearMap.ker φ) :=
    Submodule.finrank_mono hP
  omega

/-- Lifting generators from `E` into a submodule `W` preserves the finrank of their span. -/
private lemma finrank_span_lift_subtype {ι E : Type*} [AddCommGroup E] [Module K E]
    [Module.Finite K E] (W : Submodule K E) (g : ι → E) (hg : ∀ i, g i ∈ W) :
    Module.finrank K (Submodule.span K (Set.range (fun i : ι => (⟨g i, hg i⟩ : W)))) =
      Module.finrank K (Submodule.span K (Set.range g)) := by
  classical
  let gl : ι → W := fun i => ⟨g i, hg i⟩
  let P : Submodule K W := Submodule.span K (Set.range gl)
  let Q : Submodule K E := Submodule.span K (Set.range g)
  have hinj : Function.Injective (Submodule.subtype W) := by
    intro x y hxy
    apply Subtype.ext
    simpa using hxy
  have hmap : Submodule.map (Submodule.subtype W) P = Q := by
    dsimp [P, Q, gl]
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨g i, hg i⟩, ⟨i, rfl⟩, rfl⟩
  have hfin : Module.finrank K P = Module.finrank K (Submodule.map (Submodule.subtype W) P) :=
    (Submodule.equivMapOfInjective (Submodule.subtype W) hinj P).finrank_eq
  rw [hmap] at hfin
  simpa [P, Q, gl] using hfin

/-- A matrix of rank at most three has at most three rows such that `N c` vanishes everywhere as
soon as it vanishes on these rows. -/
private lemma exists_basis_rows (N : Matrix (ZMod 7) (ZMod 7) K) (hN : N.rank ≤ 3) :
    ∃ I : Finset (ZMod 7), I.card ≤ 3 ∧
      ∀ c : ZMod 7 → K, (∀ i ∈ I, (N *ᵥ c) i = 0) → N *ᵥ c = 0 := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K (Set.range N)
  have hbfin : b.Finite := (Set.finite_range N).subset hbsub
  haveI : Fintype b := hbfin.fintype
  have hcard : b.toFinset.card ≤ 3 := by
    have h1 : Module.finrank K (Submodule.span K b) = b.toFinset.card :=
      finrank_span_set_eq_card hbli
    have h2 : Module.finrank K (Submodule.span K (Set.range N)) = N.rank :=
      Matrix.finrank_span_range_row N
    rw [hbspan] at h1
    omega
  have hpre : ∀ r ∈ b.toFinset, ∃ i, N i = r := by
    intro r hr
    exact hbsub (Set.mem_toFinset.1 hr)
  choose! idx hidx using hpre
  refine ⟨b.toFinset.image idx, Finset.card_image_le.trans hcard, ?_⟩
  intro c hc
  have hb0 : ∀ r ∈ b, r ⬝ᵥ c = 0 := by
    intro r hr
    have hr' : r ∈ b.toFinset := Set.mem_toFinset.2 hr
    have h' : N (idx r) ⬝ᵥ c = 0 := hc (idx r) (Finset.mem_image_of_mem idx hr')
    rwa [hidx r hr'] at h'
  have hspan0 : ∀ r ∈ Submodule.span K b, r ⬝ᵥ c = 0 := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx => exact hb0 x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  funext i
  have : N i ∈ Submodule.span K b := by
    rw [hbspan]; exact Submodule.subset_span ⟨i, rfl⟩
  exact hspan0 _ this

/-- Vectors in the column space have the form `M c`. -/
private lemma exists_mulVec_of_mem_colSpace {N : Matrix (ZMod 7) (ZMod 7) K}
    {x : ZMod 7 → K} (hx : x ∈ colSpace N) : ∃ c, x = N *ᵥ c := by
  have : x ∈ LinearMap.range N.mulVecLin := by
    rw [Matrix.range_mulVecLin]; exact hx
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

/-- The tangent space `W = L ⊗ L'` has dimension at most nine: restricting `T` to a `3 × 3`
block on three rows and three columns is injective. -/
private lemma finrank_tangSpace_eq_nine [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) :
    Module.finrank K (tangSpace M) ≤ 9 := by
  classical
  obtain ⟨I, hI, hIrow⟩ := exists_basis_rows M (by omega)
  obtain ⟨J, hJ, hJrow⟩ := exists_basis_rows (einv M) (by omega)
  let Ψ : tangSpace M →ₗ[K] (I × J → K) :=
    { toFun := fun T p => (T : Matrix (ZMod 7) (ZMod 7) K) p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro T hT
    obtain ⟨hcol, hrow⟩ := T.2
    -- every column in `J` vanishes
    have hcolJ : ∀ j ∈ J, ∀ i, (T : Matrix (ZMod 7) (ZMod 7) K) i j = 0 := by
      intro j hj
      obtain ⟨c, hc⟩ := exists_mulVec_of_mem_colSpace (hcol j)
      have hzero : M *ᵥ c = 0 := by
        apply hIrow c
        intro i hi
        rw [← hc]
        exact congrFun hT (⟨i, hi⟩, ⟨j, hj⟩)
      intro i
      have := congrFun hc i
      rw [hzero] at this
      simpa [colv] using this
    -- every row vanishes
    apply Subtype.ext
    funext i j
    have hri := hrow i
    rw [icolSpace_eq_colSpace_einv] at hri
    obtain ⟨c, hc⟩ := exists_mulVec_of_mem_colSpace hri
    have hzero : einv M *ᵥ c = 0 := by
      apply hJrow c
      intro j' hj'
      rw [← hc]
      exact hcolJ j' hj' i
    have := congrFun hc j
    rw [hzero] at this
    simpa using this
  calc Module.finrank K (tangSpace M) ≤ Module.finrank K (I × J → K) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = I.card * J.card := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
          Fintype.card_coe]
    _ ≤ 3 * 3 := Nat.mul_le_mul hI hJ
    _ = 9 := by norm_num

/-- Transposed version of (A): four independent diagonal-difference functionals on `W`
annihilate every tensor `p_j`. -/
private lemma exists_surj_diag_diff [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) :
    ∃ f : (ZMod 7 → K) →ₗ[K] (Fin 4 → K), Function.Surjective (f.comp (diagDiff M)) := by
  classical
  set rowf : ZMod 7 → (ZMod 7 → K) := fun i j => M i j with hrowf
  have hJ : M ≠ allOnes := by
    intro hJ
    have := (h.rank_le_one_iff).2 hJ
    omega
  have hrows : 6 ≤ numRows M := by
    have := h.rank_add_le_numRows hJ
    omega
  have himg : 6 ≤ (Finset.univ.image rowf).card := by
    unfold numRows at hrows
    convert hrows using 2
  set R' := (Finset.univ.image rowf).erase (rowf 0) with hR'def
  have hR' : 4 ≤ R'.card := by
    have := Finset.card_erase_of_mem (Finset.mem_image_of_mem rowf (Finset.mem_univ 0))
    rw [← hR'def] at this
    omega
  obtain ⟨R4, hR4sub, hR4card⟩ := Finset.exists_subset_card_eq hR'
  have hpre : ∀ r ∈ R4, ∃ i, rowf i = r := by
    intro r hr
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (hR4sub hr))
    exact ⟨i, hi⟩
  choose! pre hpre' using hpre
  let e4 : R4 ≃ Fin 4 := R4.equivFin.trans (finCongr hR4card)
  let σ : Fin 4 → ZMod 7 := fun k => pre (e4.symm k)
  have hσrow : ∀ k, rowf (σ k) = (e4.symm k : ZMod 7 → K) := fun k => hpre' _ (e4.symm k).2
  have hσne0 : ∀ k, rowf (σ k) ≠ rowf 0 := by
    intro k
    have hm : (e4.symm k : ZMod 7 → K) ∈ R' := hR4sub (e4.symm k).2
    rw [← hσrow k] at hm
    exact (Finset.mem_erase.1 hm).1
  have hσinj : ∀ k k', rowf (σ k) = rowf (σ k') → k = k' := by
    intro k k' hkk
    rw [hσrow, hσrow] at hkk
    exact e4.symm.injective (Subtype.ext hkk)
  let ρ : Fin 5 → ZMod 7 := Fin.cons 0 σ
  have hρrow : ∀ k k', k ≠ k' → rowf (ρ k) ≠ rowf (ρ k') := by
    intro k k' hkk
    induction k using Fin.cases with
    | zero =>
      induction k' using Fin.cases with
      | zero => exact absurd rfl hkk
      | succ k' => simpa [ρ] using (hσne0 k').symm
    | succ k =>
      induction k' using Fin.cases with
      | zero => simpa [ρ] using hσne0 k
      | succ k' =>
        simp only [ρ, Fin.cons_succ]
        intro h'
        exact hkk (by rw [hσinj _ _ h'])
  have hρinj : Function.Injective ρ := fun k k' hkk => by
    by_contra hne
    exact hρrow k k' hne (by rw [hkk])
  let Q : tangSpace M →ₗ[K] (Fin 5 → K) :=
    { toFun := fun T k => (T : Matrix (ZMod 7) (ZMod 7) K) (ρ k) (ρ k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpab : ∀ a b, vecMulVec (colv M a) (icolv M b) ∈ tangSpace M := by
    intro a b
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have : colv (vecMulVec (colv M a) (icolv M b)) j = (icolv M b j) • colv M a := by
        ext i
        simp [colv, vecMulVec_apply, mul_comm]
      rw [this]
      exact (colSpace M).smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
    · have : (fun j => vecMulVec (colv M a) (icolv M b) i j) = (colv M a i) • icolv M b := by
        ext j
        simp [colv, vecMulVec_apply]
      rw [this]
      exact (icolSpace M).smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)
  have hQsurj : Function.Surjective Q := by
    by_contra hns
    rw [← LinearMap.range_eq_top, ← Ne, ← lt_top_iff_ne_top] at hns
    obtain ⟨φ, hφ0, hφ⟩ := (LinearMap.range Q).exists_le_ker_of_lt_top hns
    set c : Fin 5 → K := fun k => φ (fun j => if k = j then 1 else 0) with hc
    have hφc : ∀ v, φ v = ∑ k, v k * c k := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      simp [hc, smul_eq_mul]
    let a' : ZMod 7 → K := fun i => ∑ k, if ρ k = i then c k else 0
    have ha' : ∀ k, a' (ρ k) = c k := by
      intro k
      simp only [a']
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [hρinj.ne hk']
      · simp
    have hrel : ∑ i ∈ Finset.univ.image ρ, a' i • ptens Mᵀ i = 0 := by
      ext a b
      have hz := hφ (LinearMap.mem_range_self Q ⟨_, hpab a b⟩)
      rw [LinearMap.mem_ker, hφc] at hz
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ptens, vecMulVec_apply,
        colv, icolv, Matrix.transpose_apply, Matrix.zero_apply]
      rw [Finset.sum_image (fun k _ k' _ hk => hρinj hk)]
      simp only [ha']
      have hz' : ∑ x, (M (ρ x) a * (M (ρ x) b)⁻¹) * c x = 0 := hz
      rw [← hz']
      exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    have hT := h.transpose
    have h3T : Mᵀ.rank = 3 := by rw [Matrix.rank_transpose]; exact h3
    have h3T' : (einv Mᵀ).rank = 3 := by
      rw [einv_transpose, Matrix.rank_transpose]; exact h3'
    have hdistT : ∀ j ∈ Finset.univ.image ρ, ∀ j' ∈ Finset.univ.image ρ, j ≠ j' →
        colv Mᵀ j ≠ colv Mᵀ j' := by
      intro j hj j' hj' hne
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp hj'
      have := hρrow k k' (fun hk => hne (by rw [hk]))
      intro heq
      apply this
      funext x
      have := congrFun heq x
      simpa [colv, rowf] using this
    have hcard : (Finset.univ.image ρ).card ≤ 5 := Finset.card_image_le.trans (by simp)
    have hall := hT.ptens_indep_of_card_le_five h3T h3T' _ hdistT hcard a' hrel
    apply hφ0
    refine LinearMap.ext fun v => ?_
    rw [hφc v, LinearMap.zero_apply]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [← ha' k, hall _ (Finset.mem_image_of_mem ρ (Finset.mem_univ k)), mul_zero]
  let f : (ZMod 7 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun v k => v (σ k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, fun t => ?_⟩
  obtain ⟨T, hT⟩ := hQsurj (Fin.cons 0 t)
  refine ⟨T, ?_⟩
  funext k
  have h0 : (T : Matrix (ZMod 7) (ZMod 7) K) 0 0 = 0 := by
    exact congrFun hT 0
  have hk : (T : Matrix (ZMod 7) (ZMod 7) K) (σ k) (σ k) = t k := by
    exact congrFun hT k.succ
  show (T : Matrix (ZMod 7) (ZMod 7) K) (σ k) (σ k) - (T : Matrix (ZMod 7) (ZMod 7) K) 0 0 = t k
  rw [h0, hk, sub_zero]

/-- At most five-dimensional (the upper bound of §3 (B)). -/
private theorem finrank_span_ptens_le [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) :
    Module.finrank K (Submodule.span K (Set.range (ptens M))) ≤ 5 := by
  rcases exists_surj_diag_diff h h3 h3' with ⟨f, hfsurj⟩
  let φ : tangSpace M →ₗ[K] (Fin 4 → K) := f.comp (diagDiff M)
  have hφsurj : Function.Surjective φ := by
    dsimp [φ]
    exact hfsurj
  have hφkill : ∀ j : ZMod 7, φ ⟨ptens M j, ptens_mem_tangSpace h j⟩ = 0 := by
    intro j
    dsimp [φ]
    rw [diagDiff_kills_ptens h j]
    exact map_zero f
  let genW : Set (tangSpace M) :=
    Set.range (fun j : ZMod 7 => (⟨ptens M j, ptens_mem_tangSpace h j⟩ : tangSpace M))
  have hgenle : Submodule.span K genW ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro w ⟨j, rfl⟩
    exact hφkill j
  have hbound := finrank_le_of_surj_ker (P := Submodule.span K genW) (φ := φ) hφsurj hgenle
  have hfin4 : Module.finrank K (Fin 4 → K) = 4 := by
    rw [Module.finrank_pi]
    simp [Fintype.card_fin]
  have hW9 : Module.finrank K (tangSpace M) ≤ 9 := finrank_tangSpace_eq_nine h h3 h3'
  have htrans : Module.finrank K (Submodule.span K genW) =
      Module.finrank K (Submodule.span K (Set.range (ptens M))) := by
    dsimp [genW]
    exact finrank_span_lift_subtype (W := tangSpace M) (g := ptens M)
      (hg := fun j => ptens_mem_tangSpace h j)
  rw [htrans, hfin4] at hbound
  omega

/-- `span{p_j}` is exactly five-dimensional. -/
theorem ResHad.finrank_span_ptens [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) :
    Module.finrank K (Submodule.span K (Set.range (ptens M))) = 5 := by
  exact le_antisymm (finrank_span_ptens_le h h3 h3') (finrank_span_ptens_ge h h3 h3')

/-- The kernel of the diagonal-difference functional on `W` has dimension at most five. -/
private lemma finrank_diagDiff_kernel_le_five [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) :
    Module.finrank K (LinearMap.ker (diagDiff M)) ≤ 5 := by
  rcases exists_surj_diag_diff h h3 h3' with ⟨f, hfsurj⟩
  let ψ : tangSpace M →ₗ[K] (Fin 4 → K) := f.comp (diagDiff M)
  have hψsurj : Function.Surjective ψ := by
    dsimp [ψ]
    exact hfsurj
  have hker_le : LinearMap.ker (diagDiff M) ≤ LinearMap.ker ψ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    dsimp [ψ]
    rw [hx]
    exact map_zero f
  have hmono : Module.finrank K (LinearMap.ker (diagDiff M)) ≤
      Module.finrank K (LinearMap.ker ψ) := Submodule.finrank_mono hker_le
  have hrnk := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange : Module.finrank K (LinearMap.range ψ) = 4 := by
    rw [LinearMap.range_eq_top.mpr hψsurj]
    rw [(Submodule.topEquiv : (⊤ : Submodule K (Fin 4 → K)) ≃ₗ[K] (Fin 4 → K)).finrank_eq]
    rw [Module.finrank_pi]
    simp [Fintype.card_fin]
  have hdom : Module.finrank K (tangSpace M) ≤ 9 := finrank_tangSpace_eq_nine h h3 h3'
  rw [hrange] at hrnk
  omega

/-- Every matrix in `W` with constant diagonal lies in `span{p_j}` (the conclusion of the
dimension count). -/
private theorem mem_span_ptens_of_mem_tang [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) (T : Matrix (ZMod 7) (ZMod 7) K)
    (hT : T ∈ tangSpace M) (hdiag : ∀ i, T i i = T 0 0) :
    T ∈ Submodule.span K (Set.range (ptens M)) := by
  classical
  let Pw : Submodule K (tangSpace M) :=
    Submodule.span K (Set.range (fun j : ZMod 7 =>
      (⟨ptens M j, ptens_mem_tangSpace h j⟩ : tangSpace M)))
  let Kker : Submodule K (tangSpace M) := LinearMap.ker (diagDiff M)
  have hPw_le : Pw ≤ Kker := by
    dsimp [Kker]
    refine Submodule.span_le.mpr ?_
    rintro w ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (diagDiff_kills_ptens h j)
  have hfinPw : Module.finrank K Pw = 5 := by
    have hlift := finrank_span_lift_subtype (W := tangSpace M) (g := ptens M)
      (hg := fun j => ptens_mem_tangSpace h j)
    have hP := h.finrank_span_ptens h3 h3'
    dsimp [Pw]
    rw [hlift]
    exact hP
  have hfinKer : Module.finrank K Kker ≤ 5 := by
    dsimp [Kker]
    exact finrank_diagDiff_kernel_le_five h h3 h3'
  have hfinKer_eq : Module.finrank K Kker = 5 := by
    have hmono : Module.finrank K Pw ≤ Module.finrank K Kker :=
      Submodule.finrank_mono hPw_le
    omega
  have hfin_eq : Module.finrank K Pw = Module.finrank K Kker := by
    rw [hfinPw, hfinKer_eq]
  have hPw_eq : Pw = Kker := Submodule.eq_of_le_of_finrank_eq hPw_le hfin_eq
  have hmemW : (⟨T, hT⟩ : tangSpace M) ∈ Kker := by
    dsimp [Kker]
    rw [LinearMap.mem_ker]
    ext i
    change T i i - T 0 0 = 0
    rw [hdiag i]
    simp
  have hmemPw : (⟨T, hT⟩ : tangSpace M) ∈ Pw := by
    rw [hPw_eq]
    exact hmemW
  have hmemPmap : T ∈ Submodule.map (Submodule.subtype (tangSpace M)) Pw :=
    Submodule.mem_map.mpr ⟨⟨T, hT⟩, hmemPw, rfl⟩
  have hmap : Submodule.map (Submodule.subtype (tangSpace M)) Pw =
      Submodule.span K (Set.range (ptens M)) := by
    dsimp [Pw]
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨j, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨ptens M j, ptens_mem_tangSpace h j⟩, ⟨j, rfl⟩, rfl⟩
  simpa [hmap] using hmemPmap

/-- Equation (4): every matrix with column space in `L`, row space in `L'` and constant diagonal
lies in `span{p_j}`. -/
theorem ResHad.mem_span_ptens [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) (T : Matrix (ZMod 7) (ZMod 7) K)
    (hcol : ∀ j, (fun i => T i j) ∈ colSpace M) (hrow : ∀ i, (fun j => T i j) ∈ icolSpace M)
    (hdiag : ∀ i, T i i = T 0 0) :
    T ∈ Submodule.span K (Set.range (ptens M)) := by
  apply mem_span_ptens_of_mem_tang h h3 h3'
  · exact ⟨hcol, hrow⟩
  · exact hdiag

/-- The tangent tensor `u ⊗ y_c + x_c ⊗ v` lies in `span{p_j}`. -/
theorem ResHad.tangent_mem_span [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) {c : ZMod 7} {u v : ZMod 7 → K} (ht : IsTangent M c u v) :
    vecMulVec u (icolv M c) + vecMulVec (colv M c) v ∈
      Submodule.span K (Set.range (ptens M)) := by
  apply h.mem_span_ptens h3 h3'
  · intro j
    have hu : u ∈ colSpace M := ht.1
    have hx : colv M c ∈ colSpace M :=
      Submodule.subset_span ⟨c, rfl⟩
    have hu' : (icolv M c j) • u ∈ colSpace M := (colSpace M).smul_mem _ hu
    have hx' : (v j) • colv M c ∈ colSpace M := (colSpace M).smul_mem _ hx
    have heq : (fun i => (vecMulVec u (icolv M c) +
        vecMulVec (colv M c) v) i j) =
        (icolv M c j) • u + (v j) • colv M c := by
      ext i
      simp [Matrix.vecMulVec_apply, Pi.add_apply, smul_eq_mul, mul_comm]
    rw [heq]
    exact (colSpace M).add_mem hu' hx'
  · intro i
    have hy : icolv M c ∈ icolSpace M :=
      Submodule.subset_span ⟨c, rfl⟩
    have hv : v ∈ icolSpace M := ht.2.1
    have hy' : (u i) • icolv M c ∈ icolSpace M := (icolSpace M).smul_mem _ hy
    have hv' : (colv M c i) • v ∈ icolSpace M := (icolSpace M).smul_mem _ hv
    have heq : (fun j => (vecMulVec u (icolv M c) +
        vecMulVec (colv M c) v) i j) =
        (u i) • icolv M c + (colv M c i) • v := by
      ext j
      simp [Matrix.vecMulVec_apply, Pi.add_apply, smul_eq_mul]
    rw [heq]
    exact (icolSpace M).add_mem hy' hv'
  · intro i
    have hi := ht.2.2 i
    have h0 := ht.2.2 0
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, colv, icolv] at *
    exact hi.trans h0.symm

end MUB7
