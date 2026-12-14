import MUB7LinAlg

set_option maxHeartbeats 16000000

/-!
# §1 of the unit-pair theorem: the ranks in the two directions

§1 of `notes/unit-pair.md`. Over an arbitrary field `K`, let `M` be a `7 × 7` matrix with nonzero
entries, first row and first column equal to one, such that the rows of `M` and of its entrywise
inverse are pairwise orthogonal, and likewise the columns (this arises as the reduction of a
complex Hadamard matrix to the 7-adic residue field, where `7 = 0`). `M⁻` denotes the entrywise
inverse.
-/

open Matrix

namespace MUB7

variable {K : Type*} [Field K]

/-- The entrywise inverse `M⁻`. -/
def einv (M : Matrix (ZMod 7) (ZMod 7) K) : Matrix (ZMod 7) (ZMod 7) K :=
  Matrix.of fun i j => (M i j)⁻¹

/-- The all-ones matrix `J`. -/
def allOnes : Matrix (ZMod 7) (ZMod 7) K := Matrix.of fun _ _ => 1

/-- The unit Hadamard structure at the residue layer. -/
structure ResHad (M : Matrix (ZMod 7) (ZMod 7) K) : Prop where
  ne_zero : ∀ i j, M i j ≠ 0
  row0 : ∀ j, M 0 j = 1
  col0 : ∀ i, M i 0 = 1
  row_orth : ∀ i i', ∑ j, M i j * (M i' j)⁻¹ = 0
  col_orth : ∀ j j', ∑ i, M i j * (M i j')⁻¹ = 0

open Classical in
/-- The number of distinct columns (after dephasing, the projective direction of a column is the
column itself). -/
noncomputable def numCols (M : Matrix (ZMod 7) (ZMod 7) K) : ℕ :=
  (Finset.univ.image fun j => fun i => M i j).card

open Classical in
/-- The number of distinct rows. -/
noncomputable def numRows (M : Matrix (ZMod 7) (ZMod 7) K) : ℕ :=
  (Finset.univ.image fun i => fun j => M i j).card

variable {M : Matrix (ZMod 7) (ZMod 7) K}

theorem ResHad.transpose (h : ResHad M) : ResHad Mᵀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact h.ne_zero j i
  · intro j
    exact h.col0 j
  · intro i
    exact h.row0 i
  · intro i i'
    have hh := h.col_orth i i'
    simpa only [Matrix.transpose_apply] using hh
  · intro j j'
    have hh := h.row_orth j j'
    simpa only [Matrix.transpose_apply] using hh

theorem ResHad.toEinv (h : ResHad M) : ResHad (einv M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [einv, Matrix.of_apply]
    exact inv_ne_zero (h.ne_zero i j)
  · intro j
    simp only [einv, Matrix.of_apply, h.row0 j, inv_one]
  · intro i
    simp only [einv, Matrix.of_apply, h.col0 i, inv_one]
  · intro i i'
    have hh := h.row_orth i' i
    simp only [einv, Matrix.of_apply, inv_inv] at hh ⊢
    rw [← hh]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_comm]
  · intro j j'
    have hh := h.col_orth j' j
    simp only [einv, Matrix.of_apply, inv_inv] at hh ⊢
    rw [← hh]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_comm]

theorem einv_einv (h : ResHad M) : einv (einv M) = M := by
  ext i j
  simp [einv]

theorem numCols_transpose : numCols Mᵀ = numRows M := by
  rfl

theorem numCols_einv (h : ResHad M) : numCols (einv M) = numCols M := by
  classical
  have hinj : Function.Injective (fun f : ZMod 7 → K => fun i => (f i)⁻¹) := by
    intro f g hfg
    funext i
    exact inv_inj.mp (congrFun hfg i)
  have h1 : (Finset.univ.image fun j => fun i => einv M i j)
      = (Finset.univ.image fun j => fun i => M i j).image
          (fun f : ZMod 7 → K => fun i => (f i)⁻¹) := by
    rw [Finset.image_image]
    rfl
  unfold numCols
  rw [h1]
  rw [Finset.card_image_of_injective _ hinj]

theorem transpose_einv (M : Matrix (ZMod 7) (ZMod 7) K) : (einv M)ᵀ = einv Mᵀ := by
  ext i j
  simp [einv, Matrix.transpose_apply]

/-- The entrywise inverse commutes with transposition (fixing a direction for use in other
files). -/
theorem einv_transpose (M : Matrix (ZMod 7) (ZMod 7) K) : einv Mᵀ = (einv M)ᵀ :=
  (transpose_einv M).symm

theorem numRows_einv (h : ResHad M) : numRows (einv M) = numRows M := by
  rw [← numCols_transpose (M := einv M), ← numCols_transpose (M := M), transpose_einv]
  exact numCols_einv h.transpose

/-- The `row` of a matrix written as an explicit function. -/
private lemma row_eta (A : Matrix (ZMod 7) (ZMod 7) K) :
    (fun i => fun j => A i j) = A.row := by
  funext i j
  rfl

/-- The dimension of the row space is the rank of the explicit family of rows. -/
private lemma finrank_span_range_eq_rank (A : Matrix (ZMod 7) (ZMod 7) K) :
    Module.finrank K (Submodule.span K (Set.range (fun i => fun j => A i j))) = A.rank := by
  rw [row_eta A]
  exact Matrix.finrank_span_range_row A

/-- The dimension of the column space is the rank of the matrix (general shape). -/
private lemma finrank_span_range_col_eq_rank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n K) :
    Module.finrank K (Submodule.span K (Set.range A.col)) = A.rank := by
  have hrow : Set.range A.col = Set.range Aᵀ.row := by
    have hc : A.col = Aᵀ.row := by
      funext j i
      simp [Matrix.col, Matrix.row, Matrix.transpose_apply]
    rw [hc]
  calc
    Module.finrank K (Submodule.span K (Set.range A.col))
        = Module.finrank K (Submodule.span K (Set.range Aᵀ.row)) := by rw [hrow]
    _ = Aᵀ.rank := Matrix.finrank_span_range_row Aᵀ
    _ = A.rank := Matrix.rank_transpose A

/-- The all-ones matrix has rank at most one. -/
private lemma allOnes_rank_le_one :
    (allOnes : Matrix (ZMod 7) (ZMod 7) K).rank ≤ 1 := by
  classical
  let row : ZMod 7 → (ZMod 7 → K) := fun i => fun j => allOnes i j
  have hrows : ∀ i, row i = row 0 := by
    intro i
    funext j
    simp [row, allOnes]
  have hrange : Set.range row = {row 0} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact Set.mem_singleton_iff.mpr (hrows i)
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨0, hx.symm⟩
  have hfin : Module.finrank K (Submodule.span K (Set.range row)) = 1 := by
    rw [hrange]
    apply finrank_span_singleton
    intro hzero
    have h0 := congrFun hzero 0
    have h1 : (1 : K) = 0 := by simpa [row, allOnes] using h0
    exact one_ne_zero h1
  have hrowrank : Module.finrank K (Submodule.span K (Set.range row)) =
      (allOnes : Matrix (ZMod 7) (ZMod 7) K).rank := by
    change Module.finrank K (Submodule.span K (Set.range (fun i => fun j => allOnes i j)))
      = allOnes.rank
    exact finrank_span_range_eq_rank allOnes
  calc
    (allOnes : Matrix (ZMod 7) (ZMod 7) K).rank
        = Module.finrank K (Submodule.span K (Set.range row)) := hrowrank.symm
    _ = 1 := hfin
    _ ≤ 1 := le_rfl

/-- If the rank is at most one, then `M` is the all-ones matrix. -/
private lemma eq_allOnes_of_rank_le_one (h : ResHad M) (hr : M.rank ≤ 1) :
    M = allOnes := by
  classical
  let row : ZMod 7 → (ZMod 7 → K) := fun i => fun j => M i j
  have hrowrank : Module.finrank K (Submodule.span K (Set.range row)) = M.rank := by
    change Module.finrank K (Submodule.span K (Set.range (fun i => fun j => M i j))) = M.rank
    exact finrank_span_range_eq_rank M
  have hWle1 : Module.finrank K (Submodule.span K (Set.range row)) ≤ 1 := by
    rw [hrowrank]
    exact hr
  let V : Submodule K (ZMod 7 → K) := Submodule.span K {row 0}
  have hVle : V ≤ Submodule.span K (Set.range row) := by
    dsimp [V]
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hVrank : Module.finrank K V = 1 := by
    dsimp [V]
    apply finrank_span_singleton
    intro hzero
    have h0 := congrFun hzero 0
    have h1 : (1 : K) = 0 := by simpa [row, h.row0 0] using h0
    exact one_ne_zero h1
  have hWrank : Module.finrank K (Submodule.span K (Set.range row)) = 1 := by
    have hmono : Module.finrank K V ≤
        Module.finrank K (Submodule.span K (Set.range row)) :=
      Submodule.finrank_mono hVle
    rw [hVrank] at hmono
    omega
  have hVeq : V = Submodule.span K (Set.range row) := by
    exact Submodule.eq_of_le_of_finrank_eq hVle (hVrank.trans hWrank.symm)
  ext i j
  have hrowmem : row i ∈ V := by
    rw [hVeq]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hrowmem
  have hc0 : c = 1 := by
    have hval := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul, row] at hval
    rw [h.col0 i, h.row0 0] at hval
    simpa using hval
  have hval := congrFun hc j
  simp only [Pi.smul_apply, smul_eq_mul, row] at hval
  rw [h.row0 j] at hval
  rw [hc0] at hval
  simpa [allOnes] using hval.symm

/-- The rank is at most one if and only if `M = J`. -/
theorem ResHad.rank_le_one_iff (h : ResHad M) : M.rank ≤ 1 ↔ M = allOnes := by
  constructor
  · intro hr
    exact eq_allOnes_of_rank_le_one h hr
  · intro hM
    rw [hM]
    exact allOnes_rank_le_one

/-- An identity for summation over fibres. -/
private theorem fiber_sum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : β → α) (f : α → K) :
    (∑ a : α, ((Finset.univ.filter fun b => φ b = a).card : K) * f a) = ∑ b, f (φ b) := by
  classical
  calc
    (∑ a : α, ((Finset.univ.filter fun b => φ b = a).card : K) * f a)
        = ∑ a : α, ∑ b : β, if φ b = a then f a else 0 := by
          refine Finset.sum_congr rfl ?_
          intro a _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ b : β, ∑ a : α, if φ b = a then f a else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ b : β, f (φ b) := by
          refine Finset.sum_congr rfl ?_
          intro b _
          rw [Finset.sum_eq_single (φ b)]
          · simp
          · intro a _ ha
            rw [if_neg]
            exact fun h => ha h.symm
          · intro hv
            simp at hv

/-- Summation over the fibres of a given finite set of values `S` (`K` need not be finite). -/
private lemma sum_fiber {α β : Type*} [Fintype α] [DecidableEq β]
    (φ : α → β) (S : Finset β) (hS : ∀ a, φ a ∈ S) (f : β → K) :
    S.sum (fun b => ((Finset.univ.filter fun a => φ a = b).card : K) * f b)
      = Finset.univ.sum (fun a => f (φ a)) := by
  classical
  have h1 : ∀ b ∈ S, ((Finset.univ.filter fun a => φ a = b).card : K) * f b
      = (Finset.univ.filter (fun a => φ a = b)).sum (fun _ => f b) := by
    intro b _
    rw [Finset.sum_const, nsmul_eq_mul]
  calc
    S.sum (fun b => ((Finset.univ.filter fun a => φ a = b).card : K) * f b)
        = S.sum (fun b => (Finset.univ.filter (fun a => φ a = b)).sum
            (fun _ => f b)) := Finset.sum_congr rfl h1
    _ = S.sum (fun b => (Finset.univ.filter (fun a => φ a = b)).sum
            (fun a => f (φ a))) := by
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro a ha
          rw [(Finset.mem_filter.mp ha).2]
    _ = S.sum (fun b => Finset.univ.sum
            (fun a => if φ a = b then f (φ a) else 0)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_filter]
    _ = Finset.univ.sum (fun a => S.sum
            (fun b => if φ a = b then f (φ a) else 0)) := by
          rw [Finset.sum_comm]
    _ = Finset.univ.sum (fun a => f (φ a)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_eq_single (φ a)]
          · simp
          · intro b _ hb
            exact if_neg (fun h => hb h.symm)
          · intro hnot
            exact absurd (hS a) hnot

/-- A square matrix with nonzero determinant has full rank. -/
private lemma rank_eq_card_of_det_ne_zero {q : ℕ} (B : Matrix (Fin q) (Fin q) K)
    (hB : B.det ≠ 0) : B.rank = q := by
  have hunit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)
  have h := Matrix.rank_of_isUnit B hunit
  simpa using h

private lemma two_moment_zero {a b ca cb : K} (hab : a ≠ b)
    (h0 : ca + cb = 0) (h1 : ca * a + cb * b = 0) :
    ca = 0 ∧ cb = 0 := by
  have h : ca * (a - b) = 0 := by
    calc
      ca * (a - b) = (ca * a + cb * b) - b * (ca + cb) := by ring_nf
      _ = 0 := by rw [h1, h0]; ring_nf
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hca : ca = 0 := (mul_eq_zero.mp h).resolve_right hne
  have hcb : cb = 0 := by
    have := h0
    rw [hca] at this
    simpa using this
  exact ⟨hca, hcb⟩

private lemma three_moment_zero {a b c ca cb cc : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : ca + cb + cc = 0)
    (h1 : ca * a + cb * b + cc * c = 0)
    (hm1 : ca / a + cb / b + cc / c = 0) :
    ca = 0 ∧ cb = 0 ∧ cc = 0 := by
  have h2 : ca * (b * c) + cb * (a * c) + cc * (a * b) = 0 := by
    have h := congrArg (fun x : K => x * (a * b * c)) hm1
    field_simp [ha, hb, hc] at h
    ring_nf at h ⊢
    exact h
  have hD : (a - b) * (b - c) * (c - a) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact sub_ne_zero.mpr hab
    · exact sub_ne_zero.mpr hbc
    · exact sub_ne_zero.mpr hac.symm
  have hcaD : ca * ((a - b) * (b - c) * (c - a)) = 0 := by
    linear_combination
      (a * (b - c) * (b + c)) * h0
        - (a * (b - c)) * h1
        + (c - b) * h2
  have hca : ca = 0 := (mul_eq_zero.mp hcaD).resolve_right hD
  have h0' : cb + cc = 0 := by simpa [hca] using h0
  have h1' : cb * b + cc * c = 0 := by simpa [hca] using h1
  have hbc' : cb * (b - c) = 0 := by
    calc
      cb * (b - c) = (cb * b + cc * c) - c * (cb + cc) := by ring_nf
      _ = 0 := by rw [h1', h0']; ring_nf
  have hcb : cb = 0 := (mul_eq_zero.mp hbc').resolve_right (sub_ne_zero.mpr hbc)
  have hcc : cc = 0 := by
    have := h0'
    rw [hcb] at this
    simpa using this
  exact ⟨hca, hcb, hcc⟩

/-- In rank two every row can be written as `1 + β_i (z_j - 1)`, where `z` is a certain row. -/
private lemma affine_of_rank_two (h : ResHad M) (hM : M.rank = 2) (hJ : M ≠ allOnes) :
    ∃ (r : ZMod 7) (β : ZMod 7 → K),
      (∀ i j, M i j = 1 + β i * (M r j - 1)) ∧
      (∀ i i', β i = β i' → (fun j => M i j) = fun j => M i' j) ∧
      (∀ i i', (fun j => M i j) = (fun j => M i' j) → β i = β i') ∧
      (∃ j, M r j ≠ 1) := by
  classical
  let row : ZMod 7 → (ZMod 7 → K) := fun i => fun j => M i j
  have hrowrank : Module.finrank K (Submodule.span K (Set.range row)) = M.rank := by
    change Module.finrank K (Submodule.span K (Set.range (fun i => fun j => M i j))) = M.rank
    exact finrank_span_range_eq_rank M
  have hspanrank : Module.finrank K (Submodule.span K (Set.range row)) = 2 := by
    rw [hrowrank, hM]
  have hex : ∃ r, row r ∉ Submodule.span K {row 0} := by
    by_contra hcon
    push_neg at hcon
    have hfin : Module.finrank K (Submodule.span K (Set.range row)) ≤ 1 := by
      have hle : Submodule.span K (Set.range row) ≤ Submodule.span K {row 0} := by
        rw [Submodule.span_le]
        rintro x ⟨i, rfl⟩
        exact hcon i
      have hspan1 : Module.finrank K (Submodule.span K {row 0}) = 1 := by
        apply finrank_span_singleton
        intro hzero
        have h0 := congrFun hzero 0
        have h1 : (1 : K) = 0 := by simpa [row, h.row0 0] using h0
        exact one_ne_zero h1
      calc
        Module.finrank K (Submodule.span K (Set.range row))
            ≤ Module.finrank K (Submodule.span K {row 0}) := Submodule.finrank_mono hle
        _ = 1 := hspan1
    have hrank1 : M.rank ≤ 1 := by
      rw [← hrowrank]
      exact hfin
    exact hJ (eq_allOnes_of_rank_le_one h hrank1)
  obtain ⟨r, hr⟩ := hex
  let W : Submodule K (ZMod 7 → K) := Submodule.span K {row 0, row r}
  have hWle : W ≤ Submodule.span K (Set.range row) := by
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨r, rfl⟩
  have hLI : LinearIndependent K (fun k : Fin 2 => ![row 0, row r] k) := by
    rw [linearIndependent_fin2]
    constructor
    · intro hzero
      have hzero' : row r = 0 := by simpa using hzero
      have h1 : M r 0 = 0 := by
        have := congrFun hzero' 0
        simpa [row] using this
      have h2 : M r 0 = 1 := h.col0 r
      rw [h1] at h2
      exact zero_ne_one h2
    · intro c hc
      have hc' : c • row r = row 0 := by simpa using hc
      have hrow0ne : row 0 ≠ 0 := by
        intro hzero
        have h0 := congrFun hzero 0
        have h1 : (1 : K) = 0 := by simpa [row, h.row0 0] using h0
        exact one_ne_zero h1
      have hcne : c ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hc'
        exact hrow0ne hc'.symm
      have hrowr : row r = c⁻¹ • row 0 := by
        have := congrArg (fun x => c⁻¹ • x) hc'
        rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
      exact hr (by
        rw [hrowr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  have hrange : Set.range (fun k : Fin 2 => ![row 0, row r] k)
      = ({row 0, row r} : Set (ZMod 7 → K)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hWrank : Module.finrank K W = 2 := by
    rw [show W = Submodule.span K (Set.range (fun k : Fin 2 => ![row 0, row r] k)) by
      rw [hrange]]
    rw [finrank_span_eq_card hLI]
    simp
  have hWeq : W = Submodule.span K (Set.range row) := by
    exact Submodule.eq_of_le_of_finrank_eq hWle (by rw [hWrank, hspanrank])
  have hcoeff : ∀ i, ∃ a b : K, a • row 0 + b • row r = row i := by
    intro i
    have hi : row i ∈ W := by
      rw [hWeq]
      exact Submodule.subset_span ⟨i, rfl⟩
    simpa [W] using (Submodule.mem_span_pair.mp hi)
  let α : ZMod 7 → K := fun i => Classical.choose (hcoeff i)
  let β : ZMod 7 → K := fun i => Classical.choose (Classical.choose_spec (hcoeff i))
  have hcoeff_spec : ∀ i, α i • row 0 + β i • row r = row i := fun i =>
    Classical.choose_spec (Classical.choose_spec (hcoeff i))
  have hform0 : ∀ i j, M i j = α i + β i * M r j := by
    intro i j
    have hval := congrFun (hcoeff_spec i) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, row] at hval
    rw [h.row0 j] at hval
    simpa using hval.symm
  have hα : ∀ i, α i = 1 - β i := by
    intro i
    have h0eq : (1 : K) = α i + β i := by
      have hval := hform0 i 0
      rw [h.col0 i, h.col0 r] at hval
      simpa using hval
    rw [eq_sub_iff_add_eq]
    exact h0eq.symm
  have hform : ∀ i j, M i j = 1 + β i * (M r j - 1) := by
    intro i j
    rw [hform0 i j, hα i]
    ring_nf
  have hβrow : ∀ i i', β i = β i' → (fun j => M i j) = fun j => M i' j := by
    intro i i' hb
    funext j
    rw [hform i j, hform i' j, hb]
  have hexz : ∃ j, M r j ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    have hr0 : row r = row 0 := by
      funext j
      simp [row, hcon j, h.row0 j]
    exact hr (by rw [hr0]; exact Submodule.subset_span (Set.mem_singleton _))
  have hrowβ : ∀ i i', (fun j => M i j) = (fun j => M i' j) → β i = β i' := by
    intro i i' hrow
    obtain ⟨j0, hj0⟩ := hexz
    have hd : M r j0 - 1 ≠ 0 := sub_ne_zero.mpr hj0
    have h := congrFun hrow j0
    rw [hform i j0, hform i' j0] at h
    have h' : β i * (M r j0 - 1) = β i' * (M r j0 - 1) := add_left_cancel h
    exact mul_right_cancel₀ hd h'
  exact ⟨r, β, hform, hβrow, hrowβ, hexz⟩

/-- If `M ≠ J`, every column class contains at most six columns, so its multiplicity is nonzero
in characteristic seven. Merging equal columns gives `X D Yᵀ = 0`, hence
`rank M + rank M⁻ ≤` the number of distinct columns. -/
theorem ResHad.rank_add_le_numCols [CharP K 7] (h : ResHad M) (hJ : M ≠ allOnes) :
    M.rank + (einv M).rank ≤ numCols M := by
  classical
  -- the finite set of distinct columns
  let C : Finset (ZMod 7 → K) :=
    Finset.univ.image (fun j : ZMod 7 => fun i : ZMod 7 => M i j)
  have hCcard : C.card = numCols M := rfl
  have hmem : ∀ j : ZMod 7, (fun i : ZMod 7 => M i j) ∈ C := by
    intro j
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  -- map each column to its class
  let φ : ZMod 7 → ↥C := fun j => ⟨fun i => M i j, hmem j⟩
  -- the multiplicity of each column
  let mult : ↥C → ℕ := fun x => (Finset.univ.filter fun j => φ j = x).card
  have hmult_pos : ∀ x : ↥C, 0 < mult x := by
    intro x
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp x.2
    have hφj : φ j = x := Subtype.ext hj
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hφj⟩⟩
  have hmult_le : ∀ x : ↥C, mult x ≤ 7 := by
    intro x
    have h := Finset.card_filter_le (Finset.univ : Finset (ZMod 7))
      (fun j => φ j = x)
    change (Finset.univ.filter (fun j : ZMod 7 => φ j = x)).card ≤ 7
    simpa [ZMod.card] using h
  -- multiplicities are nonzero in characteristic seven: if one were seven, all columns would
  -- be equal and hence `M = J`
  have hmult_ne : ∀ x : ↥C, (mult x : K) ≠ 0 := by
    intro x hx
    have hdvd : 7 ∣ mult x := (CharP.cast_eq_zero_iff K 7 (mult x)).mp hx
    have hpos : 0 < mult x := hmult_pos x
    have hle : mult x ≤ 7 := hmult_le x
    have h7 : mult x = 7 := by
      rcases hdvd with ⟨t, ht⟩
      omega
    have hall : ∀ j : ZMod 7, φ j = x := by
      intro j
      by_contra hj
      have hsub : (Finset.univ.filter (fun k : ZMod 7 => φ k = x)) ⊆
          Finset.univ.erase j := by
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_erase]
        exact ⟨fun hkj => hj (hkj ▸ hk.2), Finset.mem_univ k⟩
      have hcardle : (Finset.univ.filter (fun k : ZMod 7 => φ k = x)).card ≤ 6 := by
        calc
          (Finset.univ.filter (fun k : ZMod 7 => φ k = x)).card
              ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
          _ = 6 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
            simp [ZMod.card]
      have h6 : mult x ≤ 6 := hcardle
      omega
    have hM : M = allOnes := by
      ext i j
      have h1 : M i 0 = x.val i := congrFun (congrArg Subtype.val (hall 0)) i
      have h0 : (1 : K) = x.val i := by
        rw [← h.col0 i]
        exact h1
      have h2 : M i j = x.val i := congrFun (congrArg Subtype.val (hall j)) i
      rw [h2, ← h0]
      simp [allOnes]
    exact hJ hM
  -- the deduplicated matrix and its entrywise inverse
  let X : Matrix (ZMod 7) ↥C K := fun i x => x.val i
  let Y : Matrix (ZMod 7) ↥C K := fun i x => (x.val i)⁻¹
  let D : Matrix ↥C ↥C K := Matrix.diagonal (fun x => (mult x : K))
  let E : Matrix ↥C ↥C K := Matrix.diagonal (fun x => ((mult x : K))⁻¹)
  -- same column space, hence same rank
  have hXrange : Set.range X.col = Set.range M.col := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp x.2
      exact ⟨j, by funext i; exact congrFun hj i⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨fun i => M i j, hmem j⟩, ?_⟩
      funext i
      rfl
  have hYrange : Set.range Y.col = Set.range (einv M).col := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp x.2
      refine ⟨j, ?_⟩
      funext i
      change (M i j)⁻¹ = (x.val i)⁻¹
      rw [congrFun hj i]
    · rintro ⟨j, rfl⟩
      refine ⟨⟨fun i => M i j, hmem j⟩, ?_⟩
      funext i
      rfl
  have hXrank : X.rank = M.rank := by
    calc
      X.rank = Module.finrank K (Submodule.span K (Set.range X.col)) :=
        (finrank_span_range_col_eq_rank X).symm
      _ = Module.finrank K (Submodule.span K (Set.range M.col)) := by rw [hXrange]
      _ = M.rank := finrank_span_range_col_eq_rank M
  have hYrank : Y.rank = (einv M).rank := by
    calc
      Y.rank = Module.finrank K (Submodule.span K (Set.range Y.col)) :=
        (finrank_span_range_col_eq_rank Y).symm
      _ = Module.finrank K (Submodule.span K (Set.range (einv M).col)) := by rw [hYrange]
      _ = (einv M).rank := finrank_span_range_col_eq_rank (einv M)
  -- explicit formula for `X D`
  have hXD : ∀ (i : ZMod 7) (x : ↥C),
      (X * D) i x = x.val i * (mult x : K) := by
    intro i x
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [X, D, Matrix.diagonal]
    · intro y _ hyx
      simp [D, Matrix.diagonal, hyx]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  -- `X * D * Yᵀ = 0` follows from row orthogonality
  have hmul : X * D * Yᵀ = 0 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hstep : ∀ x : ↥C,
        (X * D) i x * Yᵀ x i' = (mult x : K) * (x.val i * (x.val i')⁻¹) := by
      intro x
      have hYx : Yᵀ x i' = (x.val i')⁻¹ := by
        change Y i' x = (x.val i')⁻¹
        rfl
      rw [hXD i x, hYx]
      ring_nf
    rw [Finset.sum_congr rfl (fun x _ => hstep x)]
    change (∑ x : ↥C,
      ((Finset.univ.filter fun j => φ j = x).card : K) *
        (x.val i * (x.val i')⁻¹)) = 0
    have hsum := sum_fiber φ (Finset.univ : Finset ↥C)
      (fun j => Finset.mem_univ (φ j)) (fun x : ↥C => x.val i * (x.val i')⁻¹)
    rw [hsum]
    simpa [φ] using h.row_orth i i'
  -- `D` is invertible (nonzero diagonal entries)
  have hDE : D * E = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · rw [← hkl]
      rw [if_pos rfl, Finset.sum_eq_single k]
      · simp [D, E, Matrix.diagonal, hmult_ne k]
      · intro m _ hmk
        have hkm : k ≠ m := fun h => hmk h.symm
        simp [D, E, Matrix.diagonal, hkm]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · rw [if_neg hkl, Finset.sum_eq_zero]
      intro m _
      by_cases hmk : k = m
      · subst hmk
        simp [D, E, Matrix.diagonal, hkl]
      · simp [D, E, Matrix.diagonal, hmk]
  -- `X = (X * D) * E` gives `rank X ≤ rank (X * D)`
  have hXeq : X = (X * D) * E := by
    rw [Matrix.mul_assoc, hDE, Matrix.mul_one]
  have hXtrans : Xᵀ = Eᵀ * (X * D)ᵀ := by
    calc
      Xᵀ = ((X * D) * E)ᵀ := congrArg Matrix.transpose hXeq
      _ = Eᵀ * (X * D)ᵀ := by rw [Matrix.transpose_mul]
  have hXD_ge : M.rank ≤ (X * D).rank := by
    rw [← hXrank]
    calc
      X.rank = Xᵀ.rank := (Matrix.rank_transpose X).symm
      _ = (Eᵀ * (X * D)ᵀ).rank := by rw [hXtrans]
      _ ≤ ((X * D)ᵀ).rank := Matrix.rank_mul_le_right Eᵀ ((X * D)ᵀ)
      _ = (X * D).rank := Matrix.rank_transpose (X * D)
  have hYt_rank : Yᵀ.rank = (einv M).rank := by
    rw [Matrix.rank_transpose, hYrank]
  have hmain := rank_add_rank_le_of_mul_eq_zero (X * D) Yᵀ hmul
  have hcard : Fintype.card ↥C = numCols M := by
    rw [Fintype.card_coe]
    exact hCcard
  calc
    M.rank + (einv M).rank ≤ (X * D).rank + Yᵀ.rank :=
      add_le_add hXD_ge (le_of_eq hYt_rank.symm)
    _ ≤ Fintype.card ↥C := hmain
    _ = numCols M := hcard

theorem ResHad.rank_add_le_numRows [CharP K 7] (h : ResHad M) (hJ : M ≠ allOnes) :
    M.rank + (einv M).rank ≤ numRows M := by
  have hJ' : Mᵀ ≠ allOnes := by
    intro hh
    apply hJ
    have h1 : M = (Mᵀ)ᵀ := (Matrix.transpose_transpose M).symm
    rw [h1, hh]
    ext i j
    simp [allOnes]
  have hmain := h.transpose.rank_add_le_numCols hJ'
  rw [Matrix.rank_transpose, ← transpose_einv M, Matrix.rank_transpose, numCols_transpose] at hmain
  exact hmain

/-- The rank cannot be two: otherwise the rows are `α_i + β_i z`; choosing `min(#rows, #columns)`
distinct rows and distinct nodes, the corresponding block of the inverse matrix is invertible
(`det_inv_affine_ne_zero`), contradicting the previous inequality. -/
theorem ResHad.rank_ne_two [CharP K 7] (h : ResHad M) (hJ : M ≠ allOnes) : M.rank ≠ 2 := by
  classical
  intro h2
  have hsumC := h.rank_add_le_numCols hJ
  have hsumR := h.rank_add_le_numRows hJ
  obtain ⟨r, β, hform, hβrow, hrowβ, hexz⟩ := affine_of_rank_two h h2 hJ
  let Rset : Finset (ZMod 7 → K) := Finset.univ.image (fun i => fun j => M i j)
  let Cset : Finset (ZMod 7 → K) := Finset.univ.image (fun j => fun i => M i j)
  have hRset_card : Rset.card = numRows M := rfl
  have hCset_card : Cset.card = numCols M := rfl
  set q : ℕ := min (numCols M) (numRows M) with hq
  have hle : 2 + (einv M).rank ≤ q := by
    have h2' : M.rank + (einv M).rank ≤ q := by
      rw [hq]
      exact le_min hsumC hsumR
    rwa [h2] at h2'
  have hqR : q ≤ Rset.card := by
    rw [hq, hRset_card]
    exact min_le_right _ _
  have hqC : q ≤ Cset.card := by
    rw [hq, hCset_card]
    exact min_le_left _ _
  obtain ⟨Rsub, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hqR
  obtain ⟨Csub, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hqC
  have hRcardq : Fintype.card ↥Rsub = q := by
    rw [Fintype.card_coe, hRcard]
  have hCcardq : Fintype.card ↥Csub = q := by
    rw [Fintype.card_coe, hCcard]
  let eR : ↥Rsub ≃ Fin q := (Fintype.equivFin ↥Rsub).trans (finCongr hRcardq)
  let eC : ↥Csub ≃ Fin q := (Fintype.equivFin ↥Csub).trans (finCongr hCcardq)
  have hRsub' : ∀ k : Fin q, ((eR.symm k : ↥Rsub) : ZMod 7 → K) ∈
      (Finset.univ.image (fun i => fun j => M i j)) := by
    intro k
    have hh := hRsub (eR.symm k).2
    simpa only [Rset] using hh
  have hCsub' : ∀ k : Fin q, ((eC.symm k : ↥Csub) : ZMod 7 → K) ∈
      (Finset.univ.image (fun j => fun i => M i j)) := by
    intro k
    have hh := hCsub (eC.symm k).2
    simpa only [Cset] using hh
  let I : Fin q → ZMod 7 := fun k => Classical.choose (Finset.mem_image.mp (hRsub' k))
  have hIrow : ∀ k, (fun j => M (I k) j) = ((eR.symm k : ↥Rsub) : ZMod 7 → K) := by
    intro k
    exact (Classical.choose_spec (Finset.mem_image.mp (hRsub' k))).2
  let J : Fin q → ZMod 7 := fun k => Classical.choose (Finset.mem_image.mp (hCsub' k))
  have hJcol : ∀ k, (fun i => M i (J k)) = ((eC.symm k : ↥Csub) : ZMod 7 → K) := by
    intro k
    exact (Classical.choose_spec (Finset.mem_image.mp (hCsub' k))).2
  let Z : Fin q → K := fun k => M r (J k)
  let βq : Fin q → K := fun k => β (I k)
  have hZinj : Function.Injective Z := by
    intro k l hkl
    have hcol : (fun i => M i (J k)) = (fun i => M i (J l)) := by
      funext i
      rw [hform i (J k), hform i (J l)]
      rw [show M r (J k) = M r (J l) from hkl]
    have hval : ((eC.symm k : ↥Csub) : ZMod 7 → K) = ((eC.symm l : ↥Csub) : ZMod 7 → K) := by
      rw [← hJcol k, ← hJcol l]
      exact hcol
    exact eC.symm.injective (Subtype.ext hval)
  have hβqinj : Function.Injective βq := by
    intro k l hkl
    apply eR.symm.injective
    apply Subtype.ext
    rw [← hIrow k, ← hIrow l]
    exact hβrow (I k) (I l) hkl
  let α : Fin q → K := fun k => 1 - βq k
  have hprop : ∀ k l, k ≠ l → α k * βq l ≠ α l * βq k := by
    intro k l hkl heq
    have heq' : (1 - βq k) * βq l = (1 - βq l) * βq k := by
      simpa only [α] using heq
    have hdiff : βq l - βq k = 0 := by
      have h3 : (1 - βq k) * βq l - (1 - βq l) * βq k = 0 := by
        rw [heq']
        ring_nf
      have h4 : (1 - βq k) * βq l - (1 - βq l) * βq k = βq l - βq k := by
        ring_nf
      rw [← h4]
      exact h3
    have hb : βq k = βq l := (sub_eq_zero.mp hdiff).symm
    exact hkl (hβqinj hb)
  have hval : ∀ k l, α k + βq k * Z l = M (I k) (J l) := by
    intro k l
    have hβq : βq k = β (I k) := rfl
    have hZ : Z l = M r (J l) := rfl
    have hα : α k = 1 - β (I k) := rfl
    rw [hα, hβq, hZ, hform (I k) (J l)]
    ring
  have hL : ∀ k l, α k + βq k * Z l ≠ 0 := by
    intro k l
    rw [hval k l]
    exact h.ne_zero (I k) (J l)
  let B : Matrix (Fin q) (Fin q) K := Matrix.of fun k l => (α k + βq k * Z l)⁻¹
  have hBdet : B.det ≠ 0 := by
    have hh := det_inv_affine_ne_zero α βq Z hZinj hL hprop
    simpa [B] using hh
  have hBsub : B = (einv M).submatrix I J := by
    ext k l
    simp only [B, Matrix.of_apply, Matrix.submatrix_apply, einv]
    rw [hval k l]
  have hBrank : B.rank = q := rank_eq_card_of_det_ne_zero B hBdet
  have hBle : B.rank ≤ (einv M).rank := by
    rw [hBsub]
    exact Matrix.rank_submatrix_le (einv M) I J
  have hqle : q ≤ (einv M).rank := by
    rw [← hBrank]
    exact hBle
  omega

open Classical in
/-- The entrywise ratio of any two distinct columns takes at least four values: the ratio `z`
satisfies `∑ z = ∑ 1 = ∑ z⁻¹ = 0`, and if it took at most three values, a Vandermonde argument
would force all multiplicities to vanish in characteristic seven, so all values coincide. -/
theorem ResHad.four_le_card_ratio [CharP K 7] (h : ResHad M) {j j' : ZMod 7}
    (hjj' : (fun i => M i j) ≠ (fun i => M i j')) :
    4 ≤ (Finset.univ.image fun i => M i j / M i j').card := by
  classical
  set z : ZMod 7 → K := fun i => M i j / M i j' with hz
  set S : Finset K := Finset.univ.image z with hS
  set m : K → ℕ := fun a => (Finset.univ.filter fun i => z i = a).card with hm
  have hz_ne : ∀ i, z i ≠ 0 := by
    intro i
    simp only [z, div_eq_mul_inv]
    exact mul_ne_zero (h.ne_zero i j) (inv_ne_zero (h.ne_zero i j'))
  have hzsum : (∑ i, z i) = 0 := by
    simpa [z, div_eq_mul_inv] using h.col_orth j j'
  have hzisum : (∑ i, (z i)⁻¹) = 0 := by
    have hc := h.col_orth j' j
    rw [← hc]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [z, div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
  have hsum1 : (∑ _i : ZMod 7, (1 : K)) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    exact CharP.cast_eq_zero K 7
  have hS_mem : ∀ i, z i ∈ S := by
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have h0S : S.sum (fun a => (m a : K)) = 0 := by
    have hh := sum_fiber z S hS_mem (fun _ : K => (1 : K))
    simpa [m, hsum1] using hh
  have h1S : S.sum (fun a => (m a : K) * a) = 0 := by
    have hh := sum_fiber z S hS_mem (fun a : K => a)
    simpa [m, hzsum] using hh
  have hm1S : S.sum (fun a => (m a : K) * a⁻¹) = 0 := by
    have hh := sum_fiber z S hS_mem (fun a : K => a⁻¹)
    simpa [m, hzisum] using hh
  by_contra hlt
  push_neg at hlt
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨z 0, hS_mem 0⟩
  have hs_cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  have hmem_nonzero : ∀ {a : K}, a ∈ S → a ≠ 0 := by
    intro a ha
    rw [hS] at ha
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ha
    rw [← hi]
    exact hz_ne i
  have hm_pos : ∀ a ∈ S, 0 < m a := by
    intro a ha
    rw [hS] at ha
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ha
    refine Finset.card_pos.mpr ⟨i, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hm_le : ∀ a, m a ≤ 7 := by
    intro a
    have hh := Finset.card_filter_le (Finset.univ : Finset (ZMod 7)) (fun i => z i = a)
    simpa [m, Finset.card_univ, ZMod.card] using hh
  have hm_eq_seven : ∀ a ∈ S, (m a : K) = 0 → m a = 7 := by
    intro a ha hzero
    have hdvd : 7 ∣ m a := (CharP.cast_eq_zero_iff K 7 (m a)).mp hzero
    have hpos := hm_pos a ha
    have hle := hm_le a
    omega
  have hcard_nat : S.sum m = 7 := by
    have hh := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (ZMod 7))) (t := S) (f := z) (fun i _ => hS_mem i)
    rw [Finset.card_univ, ZMod.card] at hh
    simpa [m] using hh.symm
  rcases hs_cases with h1 | h2 | h3
  · obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp h1
    have hzconst : ∀ i, z i = a := by
      intro i
      have hmem : z i ∈ S := hS_mem i
      rw [hSa] at hmem
      simpa using hmem
    have hz0 : z 0 = 1 := by
      simp [z, h.row0 j, h.row0 j']
    have ha1 : a = 1 := by rw [← hzconst 0, hz0]
    have hcol : (fun i => M i j) = (fun i => M i j') := by
      funext i
      have hzi : z i = 1 := by rw [hzconst i, ha1]
      have h1' : M i j * (M i j')⁻¹ = 1 := by
        simpa [z, div_eq_mul_inv] using hzi
      have hden : M i j' ≠ 0 := h.ne_zero i j'
      have key : M i j * (M i j')⁻¹ * M i j' = M i j := by
        rw [mul_assoc, inv_mul_cancel₀ hden, mul_one]
      rw [← key, h1', one_mul]
    exact hjj' hcol
  · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
    have h0ab : (m a : K) + (m b : K) = 0 := by
      have hh := h0S
      rw [hSab] at hh
      rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton] at hh
      exact hh
    have h1ab : (m a : K) * a + (m b : K) * b = 0 := by
      have hh := h1S
      rw [hSab] at hh
      rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton] at hh
      exact hh
    obtain ⟨hma0, hmb0⟩ := two_moment_zero hab h0ab h1ab
    have hma : m a = 7 := hm_eq_seven a (by rw [hSab]; simp) hma0
    have hmb : m b = 7 := hm_eq_seven b (by rw [hSab]; simp) hmb0
    have hsum : m a + m b = 7 := by
      have hh := hcard_nat
      rw [hSab] at hh
      rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton] at hh
      exact hh
    omega
  · obtain ⟨a, b, c, hab, hac, hbc, hSabc⟩ := Finset.card_eq_three.mp h3
    have h0abc : (m a : K) + (m b : K) + (m c : K) = 0 := by
      have hh := h0S
      rw [hSabc] at hh
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton] at hh
      rw [← add_assoc] at hh
      exact hh
    have h1abc : (m a : K) * a + (m b : K) * b + (m c : K) * c = 0 := by
      have hh := h1S
      rw [hSabc] at hh
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton] at hh
      rw [← add_assoc] at hh
      exact hh
    have hm1abc : (m a : K) / a + (m b : K) / b + (m c : K) / c = 0 := by
      have hh := hm1S
      rw [hSabc] at hh
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton] at hh
      rw [← add_assoc] at hh
      simpa [div_eq_mul_inv] using hh
    have hane : a ≠ 0 := hmem_nonzero (by rw [hSabc]; simp)
    have hbne : b ≠ 0 := hmem_nonzero (by rw [hSabc]; simp)
    have hcne : c ≠ 0 := hmem_nonzero (by rw [hSabc]; simp)
    obtain ⟨hma0, hmb0, hmc0⟩ :=
      three_moment_zero hane hbne hcne hab hac hbc h0abc h1abc hm1abc
    have hma : m a = 7 := hm_eq_seven a (by rw [hSabc]; simp) hma0
    have hmb : m b = 7 := hm_eq_seven b (by rw [hSabc]; simp) hmb0
    have hmc : m c = 7 := hm_eq_seven c (by rw [hSabc]; simp) hmc0
    have hsum : m a + (m b + m c) = 7 := by
      have hh := hcard_nat
      rw [hSabc] at hh
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton] at hh
      exact hh
    rw [hma, hmb, hmc] at hsum
    exact absurd hsum (by norm_num)

/-- Summary of §1: either `M = J`, or the two ranks are one of `{3,3}`, `{3,4}`, `{4,3}`; in the
last two cases the seven rows are pairwise distinct and so are the seven columns. -/
theorem ResHad.rank_cases [CharP K 7] (h : ResHad M) :
    M = allOnes ∨
    (M.rank = 3 ∧ (einv M).rank = 3) ∨
    (M.rank = 3 ∧ (einv M).rank = 4 ∧ numRows M = 7 ∧ numCols M = 7) ∨
    (M.rank = 4 ∧ (einv M).rank = 3 ∧ numRows M = 7 ∧ numCols M = 7) := by
  classical
  by_cases hJ : M = allOnes
  · exact Or.inl hJ
  · right
    have hJ' : einv M ≠ allOnes := by
      intro hh
      apply hJ
      have h1 : M = einv (einv M) := (einv_einv h).symm
      rw [h1, hh]
      ext i j
      simp [einv, allOnes]
    have hr2 : M.rank ≠ 2 := h.rank_ne_two hJ
    have hr'2 : (einv M).rank ≠ 2 := h.toEinv.rank_ne_two hJ'
    have hrge : 2 ≤ M.rank := by
      by_contra hlt
      push_neg at hlt
      have : M.rank ≤ 1 := by omega
      exact hJ (h.rank_le_one_iff.mp this)
    have hr'ge : 2 ≤ (einv M).rank := by
      by_contra hlt
      push_neg at hlt
      have : (einv M).rank ≤ 1 := by omega
      exact hJ' (h.toEinv.rank_le_one_iff.mp this)
    have hr3 : 3 ≤ M.rank := by omega
    have hr'3 : 3 ≤ (einv M).rank := by omega
    have hsumC := h.rank_add_le_numCols hJ
    have hsumR := h.rank_add_le_numRows hJ
    have hnumC : numCols M ≤ 7 := by
      unfold numCols
      calc
        (Finset.univ.image fun j => fun i => M i j).card
            ≤ (Finset.univ : Finset (ZMod 7)).card := Finset.card_image_le
        _ = 7 := by simp
    have hnumR : numRows M ≤ 7 := by
      unfold numRows
      calc
        (Finset.univ.image fun i => fun j => M i j).card
            ≤ (Finset.univ : Finset (ZMod 7)).card := Finset.card_image_le
        _ = 7 := by simp
    have hsum7 : M.rank + (einv M).rank ≤ 7 := le_trans hsumC hnumC
    have hrc : M.rank = 3 ∨ M.rank = 4 := by
      have hle4 : M.rank ≤ 4 := by omega
      omega
    rcases hrc with hr | hr
    · have hr'le : (einv M).rank ≤ 4 := by omega
      have hr'c : (einv M).rank = 3 ∨ (einv M).rank = 4 := by omega
      rcases hr'c with hr' | hr'
      · exact Or.inl ⟨hr, hr'⟩
      · have hsum7' : M.rank + (einv M).rank = 7 := by omega
        have hC7 : numCols M = 7 := by omega
        have hR7 : numRows M = 7 := by omega
        exact Or.inr (Or.inl ⟨hr, hr', hR7, hC7⟩)
    · have hr'eq : (einv M).rank = 3 := by omega
      have hsum7' : M.rank + (einv M).rank = 7 := by omega
      have hC7 : numCols M = 7 := by omega
      have hR7 : numRows M = 7 := by omega
      exact Or.inr (Or.inr ⟨hr, hr'eq, hR7, hC7⟩)

end MUB7
