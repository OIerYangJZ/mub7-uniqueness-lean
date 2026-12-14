import MUB7Unit4
import MUB7TriRank

/-!
# §6 of the unit-pair theorem: the projection bound for ranks three and four

§6 of `notes/unit-pair.md`. Assume `rank M = 4`, `rank M⁻ = 3`, and that the seven rows and the
seven columns are pairwise distinct.

* `u43_four_rows_einv`: on the rank-three side (`M⁻`) any four rows span. If four rows are
  collinear, rescale the columns by one of them, `r`; the four rows become `r · ℓᵢ(z)` with
  `ℓᵢ` linear. By the local form of §1 (`inv_cols_indep_local`) the four corresponding inverse
  rows are independent and span the rank-four row space, so `z` is injective. Choose `c`
  orthogonal to `1, z, …, z⁵` (`c` nowhere zero); then the rank-three row space is
  `r D(z) c · ⟨1, z, z²⟩` and the rank-four row space lies in
  `(r D(z))⁻¹ · {g(z) : deg g ≤ 3}`, and `poly_obstruction` of §2 gives a contradiction.
* `u43_ker_line`, `u43_einv_ker_line`: the vectors of the left kernel supported on prescribed
  positions form a space of dimension at most one (a dimension count).
-/

open Matrix Polynomial
open scoped BigOperators

namespace MUB7

section helpers

variable {K : Type*} [Field K]

private lemma u43_einv_apply (M : Matrix (ZMod 7) (ZMod 7) K) (i j : ZMod 7) :
    einv M i j = (M i j)⁻¹ := rfl

omit [Field K] in
private lemma u43_rows_inj {M : Matrix (ZMod 7) (ZMod 7) K} (hrows : numRows M = 7) :
    Function.Injective (fun i => fun j => M i j) := by
  classical
  unfold numRows at hrows
  have h1 : (Finset.univ.image fun i => fun j => M i j).card =
      (Finset.univ : Finset (ZMod 7)).card := by
    rw [Finset.card_univ, ZMod.card]; convert hrows
  rw [Finset.card_image_iff] at h1
  intro a b hab
  exact h1 (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab

omit [Field K] in
private lemma u43_cols_inj {M : Matrix (ZMod 7) (ZMod 7) K} (hcols : numCols M = 7) :
    Function.Injective (fun j => fun i => M i j) := by
  classical
  unfold numCols at hcols
  have h1 : (Finset.univ.image fun j => fun i => M i j).card =
      (Finset.univ : Finset (ZMod 7)).card := by
    rw [Finset.card_univ, ZMod.card]; convert hcols
  rw [Finset.card_image_iff] at h1
  intro a b hab
  exact h1 (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab

private lemma u43_finrank_leftker (A : Matrix (ZMod 7) (ZMod 7) K) :
    Module.finrank K (LinearMap.ker A.vecMulLinear) + A.rank = 7 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
  rw [_root_.range_vecMulLinear, Matrix.finrank_span_range_row, Module.finrank_fintype_fun_eq_card,
    ZMod.card] at h1
  omega

/-- Dimension bound: `m` independent vectors of the left kernel vanishing on `S`, plus the rank of
the columns of `B` restricted to `S`, is at most the dimension `7 - rank A` of the left kernel. -/
private lemma u43_indep_bound (A B : Matrix (ZMod 7) (ZMod 7) K) (hBA : Bᵀ * A = 0)
    (S : Finset (ZMod 7)) {m : ℕ} (x : Fin m → ZMod 7 → K)
    (hx0 : ∀ k, Matrix.vecMul (x k) A = 0) (hxS : ∀ k, ∀ i ∈ S, x k i = 0)
    (hxli : LinearIndependent K x) :
    m + (B.submatrix (fun i : S => (i : ZMod 7)) id).rank + A.rank ≤ 7 := by
  classical
  set BS := B.submatrix (fun i : S => (i : ZMod 7)) id with hBS
  set R := LinearMap.range BS.mulVecLin with hR
  have hRr : Module.finrank K R = BS.rank := Matrix.finrank_range_mulVecLin BS
  set r := Module.finrank K R with hr
  let b := Module.finBasis K R
  have hpre : ∀ k, ∃ a : ZMod 7 → K, BS *ᵥ a = (b k : S → K) := by
    intro k
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (b k).2
    exact ⟨a, ha⟩
  choose a ha using hpre
  let u : Fin r → ZMod 7 → K := fun k => B *ᵥ a k
  have hu0 : ∀ k, Matrix.vecMul (u k) A = 0 := by
    intro k
    simp only [u]
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hBA, Matrix.vecMul_zero]
  have huS : ∀ k (i : S), u k i = (b k : S → K) i := by
    intro k i
    rw [← ha k]
    rfl
  have hbli : LinearIndependent K (fun k => (b k : S → K)) :=
    b.linearIndependent.map' R.subtype (Submodule.ker_subtype R)
  let f : Fin m ⊕ Fin r → ZMod 7 → K := Sum.elim x u
  have hf : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [f, Sum.elim_inl, Sum.elim_inr] at hg
    have hres : ∑ k, g (Sum.inr k) • (b k : S → K) = 0 := by
      funext i
      have := congrFun hg (i : ZMod 7)
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        hxS _ _ i.2, mul_zero, Finset.sum_const_zero, zero_add, huS] at this
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    have hinr : ∀ k, g (Sum.inr k) = 0 := Fintype.linearIndependent_iff.mp hbli _ hres
    have hx : ∑ k, g (Sum.inl k) • x k = 0 := by
      simpa [hinr] using hg
    have hinl : ∀ k, g (Sum.inl k) = 0 := Fintype.linearIndependent_iff.mp hxli _ hx
    rintro (k | k)
    · exact hinl k
    · exact hinr k
  have hcard := finrank_span_eq_card hf
  have hle : Submodule.span K (Set.range f) ≤ LinearMap.ker A.vecMulLinear := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with k | k
    · simp only [f, Sum.elim_inl, SetLike.mem_coe, LinearMap.mem_ker, Matrix.vecMulLinear_apply]
      exact hx0 k
    · simp only [f, Sum.elim_inr, SetLike.mem_coe, LinearMap.mem_ker, Matrix.vecMulLinear_apply]
      exact hu0 k
  have hmono := Submodule.finrank_mono hle
  have hL := u43_finrank_leftker A
  rw [hcard, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hmono
  omega

private lemma u43_zero_of_bound (A B : Matrix (ZMod 7) (ZMod 7) K) (hBA : Bᵀ * A = 0)
    (S : Finset (ZMod 7))
    (hrk : 7 < 1 + (B.submatrix (fun i : S => (i : ZMod 7)) id).rank + A.rank)
    {y : ZMod 7 → K} (hy0 : Matrix.vecMul y A = 0) (hyS : ∀ i ∈ S, y i = 0) : y = 0 := by
  by_contra hy
  have hli : LinearIndependent K ![y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    simp only [Matrix.cons_val_zero] at hg
    rw [Subsingleton.elim i 0]
    exact (smul_eq_zero.mp hg).resolve_right hy
  have := u43_indep_bound A B hBA S ![y] (fun k => by fin_cases k; simpa using hy0)
    (fun k => by fin_cases k; simpa using hyS) hli
  omega

private lemma u43_line_of_bound (A B : Matrix (ZMod 7) (ZMod 7) K) (hBA : Bᵀ * A = 0)
    (S : Finset (ZMod 7))
    (hrk : 7 < 2 + (B.submatrix (fun i : S => (i : ZMod 7)) id).rank + A.rank)
    {v w : ZMod 7 → K} (hv0 : Matrix.vecMul v A = 0) (hw0 : Matrix.vecMul w A = 0)
    (hvS : ∀ i ∈ S, v i = 0) (hwS : ∀ i ∈ S, w i = 0) (hv : v ≠ 0) :
    ∃ c : K, w = c • v := by
  by_contra hno
  push Not at hno
  have hli : LinearIndependent K ![v, w] :=
    (LinearIndependent.pair_iff' hv).mpr (fun a ha => hno a ha.symm)
  have := u43_indep_bound A B hBA S ![v, w]
    (fun k => by fin_cases k <;> simpa) (fun k => by fin_cases k <;> simpa) hli
  omega

open Classical in
private lemma u43_vanish {v : ZMod 7 → K} {T S : Finset (ZMod 7)}
    (hvT : (Finset.univ.filter fun k => v k ≠ 0) ⊆ T) (hS : S ⊆ Tᶜ) : ∀ i ∈ S, v i = 0 := by
  intro i hi
  by_contra hne
  have h1 : i ∈ T := hvT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have h2 := hS hi
  rw [Finset.mem_compl] at h2
  exact h2 h1

private lemma u43_BA (M : Matrix (ZMod 7) (ZMod 7) K) (h : ResHad M) : (einv M)ᵀ * M = 0 := by
  ext j' j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, u43_einv_apply]
  rw [← h.col_orth j j']
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private lemma u43_BA' (M : Matrix (ZMod 7) (ZMod 7) K) (h : ResHad M) : Mᵀ * einv M = 0 := by
  ext j' j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, u43_einv_apply]
  exact h.col_orth j' j

/-- If the row rank of a submatrix is at least the rank of the whole matrix, every row lies in
the span of the rows of the submatrix. -/
private lemma u43_mem_span_rows (A : Matrix (ZMod 7) (ZMod 7) K) (I : Finset (ZMod 7))
    (hr : A.rank ≤ (A.submatrix (fun i : I => (i : ZMod 7)) id).rank) (k : ZMod 7) :
    (fun j => A k j) ∈ Submodule.span K (Set.range fun i : I => fun j => A i j) := by
  have hle : Submodule.span K (Set.range fun i : I => fun j => A i j) ≤
      Submodule.span K (Set.range A.row) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have heq : Submodule.span K (Set.range fun i : I => fun j => A i j) =
      Submodule.span K (Set.range A.row) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [Matrix.finrank_span_range_row]
    exact hr.trans (Matrix.finrank_span_range_row (A.submatrix (fun i : I => (i : ZMod 7)) id)).ge
  rw [heq]
  exact Submodule.subset_span ⟨k, rfl⟩

private lemma u43_aeval_apply (z : ZMod 7 → K) (p : K[X]) (j : ZMod 7) :
    (aeval z p) j = p.eval (z j) := by
  rw [Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval]

/-- There is a nowhere-zero `c` orthogonal to `1, z, …, z⁵` (`z` injective). -/
private lemma u43_exists_c (z : ZMod 7 → K) (hz : Function.Injective z) :
    ∃ c : ZMod 7 → K, (∀ j, c j ≠ 0) ∧
      ∀ Q : K[X], Q.natDegree ≤ 5 → ∑ j, c j * Q.eval (z j) = 0 := by
  classical
  let V : Matrix (Fin 6) (ZMod 7) K := Matrix.of fun n j => z j ^ (n : ℕ)
  have hker : LinearMap.ker V.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_fintype_fun_eq_card, ZMod.card])
  obtain ⟨c, hcker, hc⟩ := (Submodule.ne_bot_iff _).mp hker
  have hmom0 : ∀ n : Fin 6, ∑ j, z j ^ (n : ℕ) * c j = 0 := by
    intro n
    have := congrFun (LinearMap.mem_ker.mp hcker) n
    simpa [V, Matrix.mulVec, dotProduct] using this
  have hmom : ∀ Q : K[X], Q.natDegree ≤ 5 → ∑ j, c j * Q.eval (z j) = 0 := by
    intro Q hQ
    have hQ' : Q.natDegree < 6 := by omega
    simp_rw [eval_eq_sum_range' hQ', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun n hn => ?_)
    have hn6 : n < 6 := Finset.mem_range.mp hn
    calc ∑ j, c j * (Q.coeff n * z j ^ n) = Q.coeff n * ∑ j, z j ^ n * c j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by
          have := hmom0 ⟨n, hn6⟩
          simp only at this
          rw [this, mul_zero]
  refine ⟨c, ?_, hmom⟩
  intro j0 hj0
  apply hc
  funext j
  by_cases hj : j = j0
  · rw [hj, hj0]; rfl
  · let s := (Finset.univ.erase j).erase j0
    let Q : K[X] := ∏ l ∈ s, (X - C (z l))
    have hQdeg : Q.natDegree ≤ 5 := by
      calc Q.natDegree ≤ ∑ l ∈ s, (X - C (z l)).natDegree := natDegree_prod_le _ _
        _ = ∑ l ∈ s, 1 := Finset.sum_congr rfl (fun l _ => natDegree_X_sub_C _)
        _ = 5 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          rw [Finset.card_erase_of_mem (by simp [Ne.symm hj] : j0 ∈ Finset.univ.erase j),
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, ZMod.card]
    have h1 := hmom Q hQdeg
    rw [Finset.sum_eq_single j] at h1
    · have hQj : Q.eval (z j) ≠ 0 := by
        rw [eval_prod, Finset.prod_ne_zero_iff]
        intro l hl
        rw [eval_sub, eval_X, eval_C, sub_ne_zero]
        intro hjl
        have := hz hjl
        subst this
        simp [s] at hl
      simpa using (mul_eq_zero.mp h1).resolve_right hQj
    · intro l _ hlj
      by_cases hl0 : l = j0
      · rw [hl0, hj0, zero_mul]
      · have hls : l ∈ s := by simp [s, hlj, hl0]
        rw [eval_prod, Finset.prod_eq_zero hls (by simp), mul_zero]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'

/-- The ratio `z` is injective: if `z j = z j'`, the four inverse rows are proportional on the
columns `j, j'` and span the rank-four row space, so columns `j, j'` of `M` coincide. -/
private lemma u43_z_inj {M : Matrix (ZMod 7) (ZMod 7) K} (h : ResHad M)
    (hcinj : Function.Injective (fun j => fun i => M i j))
    (I : Finset (ZMod 7))
    (hMspan : ∀ k, (fun j => M k j) ∈ Submodule.span K (Set.range fun i : I => fun j => M i j))
    (r z α β : ZMod 7 → K) (hr0 : ∀ j, r j ≠ 0)
    (hrep : ∀ i ∈ I, ∀ j, einv M i j = r j * (β i * z j + α i)) : Function.Injective z := by
  intro j j' hjj
  by_contra hne
  let φ : (ZMod 7 → K) →ₗ[K] K :=
    { toFun := fun v => v j * r j - v j' * r j'
      map_add' := by intro a b; simp only [Pi.add_apply]; ring
      map_smul' := by intro a b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hle : Submodule.span K (Set.range fun i : I => fun j => M i j) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    show M i j * r j - M i j' * r j' = 0
    have h1 := hrep i i.2 j
    have h2 := hrep i i.2 j'
    rw [u43_einv_apply] at h1 h2
    have hm1 : M i j = (r j * (β i * z j + α i))⁻¹ := by rw [← h1, inv_inv]
    have hm2 : M i j' = (r j' * (β i * z j + α i))⁻¹ := by rw [hjj, ← h2, inv_inv]
    rw [hm1, hm2, mul_inv, mul_inv, mul_comm (r j)⁻¹, mul_assoc, inv_mul_cancel₀ (hr0 j),
      mul_comm (r j')⁻¹, mul_assoc, inv_mul_cancel₀ (hr0 j'), sub_self]
  have hall : ∀ k, M k j * r j = M k j' * r j' := by
    intro k
    have h1 := hle (hMspan k)
    rw [LinearMap.mem_ker] at h1
    have h2 : M k j * r j - M k j' * r j' = 0 := h1
    exact sub_eq_zero.mp h2
  have hrr : r j = r j' := by simpa [h.row0] using hall 0
  apply hne
  apply hcinj
  funext k
  have := hall k
  rw [hrr] at this
  exact mul_right_cancel₀ (hr0 j') this

end helpers

section core

variable {K : Type*} [Field K] [CharP K 7] [IsAlgClosed K]

/-- The core contradiction: the data of four collinear rows satisfy all hypotheses of the
polynomial obstruction of §2. -/
private lemma u43_core {M : Matrix (ZMod 7) (ZMod 7) K} (h : ResHad M)
    (hrinj : Function.Injective (fun i => fun j => M i j))
    (I : Finset (ZMod 7)) (hI : I.card = 4)
    (hMli : LinearIndependent K (fun i : I => fun j => M i j))
    (hMspan : ∀ k, (fun j => M k j) ∈ Submodule.span K (Set.range fun i : I => fun j => M i j))
    (r z α β : ZMod 7 → K) (hr0 : ∀ j, r j ≠ 0) (hz : Function.Injective z)
    (hrep : ∀ i ∈ I, ∀ j, einv M i j = r j * (β i * z j + α i)) : False := by
  classical
  have hE := h.toEinv
  have hℓ0 : ∀ i ∈ I, ∀ j, β i * z j + α i ≠ 0 := by
    intro i hi j h0
    have := hrep i hi j
    rw [h0, mul_zero] at this
    exact hE.ne_zero i j this
  -- the polynomials
  let ℓ : ZMod 7 → K[X] := fun i => C (β i) * X + C (α i)
  have hℓeval : ∀ i x, (ℓ i).eval x = β i * x + α i := by
    intro i x; simp [ℓ]
  have hℓdeg : ∀ i, (ℓ i).natDegree ≤ 1 := fun i => natDegree_linear_le
  let D : K[X] := ∏ l ∈ I, ℓ l
  let G : ZMod 7 → K[X] := fun i => ∏ l ∈ I.erase i, ℓ l
  have hDG : ∀ i ∈ I, D = ℓ i * G i := fun i hi => (Finset.mul_prod_erase I ℓ hi).symm
  have hGdeg : ∀ i ∈ I, (G i).natDegree ≤ 3 := by
    intro i hi
    calc (G i).natDegree ≤ ∑ l ∈ I.erase i, (ℓ l).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ l ∈ I.erase i, 1 := Finset.sum_le_sum (fun l _ => hℓdeg l)
      _ = 3 := by rw [Finset.sum_const, Finset.card_erase_of_mem hi, hI]; rfl
  have hDeval : ∀ j, D.eval (z j) ≠ 0 := by
    intro j
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro l hl
    rw [hℓeval]
    exact hℓ0 l hl j
  -- the vector `c` and the monomial basis
  obtain ⟨c, hc0, hcmom⟩ := u43_exists_c z hz
  have hb := monomial_basis_of_injective z hz
  let w : ZMod 7 → K := fun j => r j * D.eval (z j) * c j
  have hw : IsUnit w := Pi.isUnit_iff.mpr
    (fun j => (mul_ne_zero (mul_ne_zero (hr0 j) (hDeval j)) (hc0 j)).isUnit)
  let w' : ZMod 7 → K := fun j => (r j * D.eval (z j))⁻¹
  have hw' : IsUnit w' := Pi.isUnit_iff.mpr
    (fun j => (inv_ne_zero (mul_ne_zero (hr0 j) (hDeval j))).isUnit)
  have hkey : ∀ i ∈ I, ∀ j, M i j * (r j * D.eval (z j)) = (G i).eval (z j) := by
    intro i hi j
    have h1 : M i j * (r j * (β i * z j + α i)) = 1 := by
      rw [← hrep i hi j, u43_einv_apply]
      exact mul_inv_cancel₀ (h.ne_zero i j)
    rw [hDG i hi, eval_mul, hℓeval]
    linear_combination (G i).eval (z j) * h1
  -- the kernel of the submatrix on the rank-four side
  let N : Matrix I (ZMod 7) K := M.submatrix (fun i : I => (i : ZMod 7)) id
  have hNrank : N.rank = 4 := by
    rw [LinearIndependent.rank_matrix (M := N) hMli, Fintype.card_coe, hI]
  have hker3 : Module.finrank K (LinearMap.ker N.mulVecLin) = 3 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hNrank, Module.finrank_fintype_fun_eq_card,
      ZMod.card] at h1
    omega
  let W : Submodule K (ZMod 7 → K) := Submodule.span K (Set.range fun n : Fin 3 => w * z ^ (n : ℕ))
  have hWle : W ≤ LinearMap.ker N.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    simp only [Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply, id, Pi.mul_apply,
      Pi.pow_apply, Pi.zero_apply]
    have hj : ∀ j, M i j * (w j * z j ^ (n : ℕ)) = c j * (G i * X ^ (n : ℕ)).eval (z j) := by
      intro j
      simp only [w, eval_mul, eval_pow, eval_X]
      rw [← hkey i i.2 j]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hj j)]
    apply hcmom
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := hGdeg i i.2
    have := n.2
    omega
  have hWli : LinearIndependent K (fun n : Fin 3 => w * z ^ (n : ℕ)) := by
    have h1 : LinearIndependent K (fun n : Fin 3 => z ^ (n : ℕ)) := by
      have := hb.1.comp (Fin.castLE (by norm_num : 3 ≤ 7)) (Fin.castLE_injective _)
      simpa [Function.comp_def] using this
    have hinj : LinearMap.ker (LinearMap.mulLeft K w) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro a b hab
      exact hw.mul_left_cancel hab
    have := h1.map' _ hinj
    simpa [Function.comp_def] using this
  have hW3 : Module.finrank K W = 3 := by rw [finrank_span_eq_card hWli, Fintype.card_fin]
  have hWeq : W = LinearMap.ker N.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hWle (by rw [hW3, hker3])
  have hEW : ∀ k, (fun j => einv M k j) ∈ W := by
    intro k
    rw [hWeq, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    simp only [Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply, id, Pi.zero_apply,
      u43_einv_apply]
    exact h.row_orth i k
  -- explicit polynomial representation
  have hXf : ∀ k, ∃ f : K[X], f.natDegree ≤ 2 ∧ (fun j => einv M k j) = w * aeval z f := by
    intro k
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hEW k)
    refine ⟨∑ n : Fin 3, C (a n) * X ^ (n : ℕ), ?_, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ (fun n _ => ?_)
      exact (natDegree_C_mul_X_pow_le (a n) n).trans (by have := n.2; omega)
    · rw [← ha]
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul,
        u43_aeval_apply, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => by ring)
  have hYg : ∀ k, ∃ g : K[X], g.natDegree ≤ 3 ∧ (fun j => M k j) = w' * aeval z g := by
    intro k
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hMspan k)
    refine ⟨∑ i : I, C (a i) * G i, ?_, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
      exact (natDegree_C_mul_le (a i) (G i)).trans (hGdeg i i.2)
    · rw [← ha]
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, u43_aeval_apply,
        eval_finsetSum, eval_mul, eval_C, w']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hkey i i.2 j]
      have hne : r j * D.eval (z j) ≠ 0 := mul_ne_zero (hr0 j) (hDeval j)
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hne]
      ring
  choose f hfdeg hfeq using hXf
  choose g hgdeg hgeq using hYg
  let e : ZMod 7 ≃ Fin 7 := Fintype.equivFinOfCardEq (ZMod.card 7)
  let Xf : Fin 7 → ZMod 7 → K := fun i => fun j => einv M (e.symm i) j
  let Yf : Fin 7 → ZMod 7 → K := fun i => fun j => (einv M (e.symm i) j)⁻¹
  refine poly_obstruction (k := K) (A := ZMod 7 → K) z hb.1 hb.2 Xf Yf ?_ ?_ ?_ w w' hw hw'
    (fun i => f (e.symm i)) (fun i => g (e.symm i)) (fun i => hfdeg _) (fun i => hgdeg _) ?_ ?_
  · intro i
    funext j
    show einv M (e.symm i) j * (einv M (e.symm i) j)⁻¹ = 1
    exact mul_inv_cancel₀ (hE.ne_zero _ j)
  · intro φ ψ
    exact tensor_vanishes hE e φ ψ
  · refine ⟨{0, 1, 2, 3}, by decide, ?_⟩
    intro a _ b _ hab c hc
    have h0 := congrFun hc 0
    simp only [Xf, Pi.smul_apply, smul_eq_mul, hE.col0, mul_one] at h0
    rw [← h0, one_smul] at hc
    apply hab
    apply e.symm.injective
    apply hrinj
    funext j
    have := congrFun hc j
    simpa [Xf, u43_einv_apply] using this
  · intro i
    exact hfeq (e.symm i)
  · intro i
    rw [← hgeq (e.symm i)]
    funext j
    simp [Yf, u43_einv_apply]

end core

variable {K : Type*} [Field K] [CharP K 7] [IsAlgClosed K] {M : Matrix (ZMod 7) (ZMod 7) K}

/-- §6 of `notes/unit-pair.md`: on the rank-3 side any four rows span. -/
theorem u43_four_rows_einv (h : ResHad M) (h4 : M.rank = 4) (h3 : (einv M).rank = 3)
    (hrows : numRows M = 7) (hcols : numCols M = 7) (I : Finset (ZMod 7)) (hI : I.card = 4) :
    ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).rank = 3 := by
  classical
  have hE := h.toEinv
  have hrinj := u43_rows_inj hrows
  have hcinj := u43_cols_inj hcols
  have hErinj : Function.Injective (fun i => fun j => einv M i j) := by
    intro a b hab
    apply hrinj
    funext j
    have := congrFun hab j
    simpa [u43_einv_apply] using this
  apply le_antisymm
  · exact (Matrix.rank_submatrix_le (einv M) _ id).trans h3.le
  by_contra hlt
  push Not at hlt
  obtain ⟨i1, hi1, i2, hi2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hEIT : ((einv M).submatrix (fun i : I => (i : ZMod 7)) id)ᵀ =
      Matrix.of fun (i : ZMod 7) (j : I) => (einv M)ᵀ i j := by
    ext i j; rfl
  have hge2 : 2 ≤ ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).rank := by
    rw [← Matrix.rank_transpose, hEIT]
    refine two_le_rank_of_two_cols _ ⟨i1, hi1⟩ ⟨i2, hi2⟩ ?_ ?_ ?_
    · simp [u43_einv_apply, h.col0]
    · simp [u43_einv_apply, h.col0]
    · intro heq
      apply h12
      apply hErinj
      funext j
      exact congrFun heq j
  have hrk2 : ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).rank = 2 := by omega
  -- local form of §1: the four inverse rows are independent
  have hMli : LinearIndependent K (fun i : I => fun j => M i j) := by
    have hdist : ∀ j ∈ I, ∀ j' ∈ I, j ≠ j' → colv (einv M)ᵀ j ≠ colv (einv M)ᵀ j' := by
      intro j _ j' _ hne heq
      apply hne
      apply hErinj
      funext i
      exact congrFun heq i
    have := inv_cols_indep_local hE.transpose I hdist
      (by rw [← hEIT, Matrix.rank_transpose]; exact hrk2) I (subset_refl _) (by omega)
    convert this using 1
    funext i j
    simp [icolv, u43_einv_apply]
  have hNrank : (M.submatrix (fun i : I => (i : ZMod 7)) id).rank = 4 := by
    rw [LinearIndependent.rank_matrix (M := M.submatrix (fun i : I => (i : ZMod 7)) id) hMli,
      Fintype.card_coe, hI]
  have hMspan : ∀ k, (fun j => M k j) ∈
      Submodule.span K (Set.range fun i : I => fun j => M i j) :=
    fun k => u43_mem_span_rows M I (by rw [hNrank, h4]) k
  -- four collinear rows: write them as combinations of `r` and `s`
  let r : ZMod 7 → K := fun j => (M i1 j)⁻¹
  let s : ZMod 7 → K := fun j => (M i2 j)⁻¹
  have hrs : LinearIndependent K ![r, s] :=
    pair_indep_of_row0 r s (by simp [r, h.col0]) (by simp [s, h.col0])
      (fun heq => h12 (hErinj heq))
  have hspan : Submodule.span K (Set.range ![r, s]) =
      Submodule.span K (Set.range ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).row) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact ⟨⟨i1, hi1⟩, rfl⟩
      · exact ⟨⟨i2, hi2⟩, rfl⟩
    · rw [finrank_span_eq_card hrs, Fintype.card_fin, Matrix.finrank_span_range_row, hrk2]
  have hmem : ∀ i ∈ I, ∃ a b : K, (fun j => einv M i j) = a • r + b • s := by
    intro i hi
    have : (fun j => einv M i j) ∈
        Submodule.span K (Set.range ((einv M).submatrix (fun i : I => (i : ZMod 7)) id).row) :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    rw [← hspan, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      ← Set.insert_eq, Submodule.mem_span_pair] at this
    obtain ⟨a, b, hab⟩ := this
    exact ⟨a, b, hab.symm⟩
  choose! α β hαβ using hmem
  let z : ZMod 7 → K := fun j => s j * M i1 j
  have hr0 : ∀ j, r j ≠ 0 := fun j => inv_ne_zero (h.ne_zero i1 j)
  have hrep : ∀ i ∈ I, ∀ j, einv M i j = r j * (β i * z j + α i) := by
    intro i hi j
    have h1 := congrFun (hαβ i hi) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    have hm : (M i1 j)⁻¹ * M i1 j = 1 := inv_mul_cancel₀ (h.ne_zero i1 j)
    simp only [z, r]
    linear_combination (-(β i * s j)) * hm
  have hz : Function.Injective z := u43_z_inj h hcinj I hMspan r z α β hr0 hrep
  exact u43_core h hrinj I hI hMli hMspan r z α β hr0 hz hrep

open Classical in
/-- Vectors in the left kernel of M supported on ≤ 5 given points form ≤ 1-dim space. -/
theorem u43_ker_line (h : ResHad M) (h4 : M.rank = 4) (h3 : (einv M).rank = 3)
    (hrows : numRows M = 7) (hcols : numCols M = 7) {v w : ZMod 7 → K} {T : Finset (ZMod 7)}
    (hT : T.card ≤ 5) (hv0 : Matrix.vecMul v M = 0) (hw0 : Matrix.vecMul w M = 0)
    (hvT : (Finset.univ.filter fun k => v k ≠ 0) ⊆ T)
    (hwT : (Finset.univ.filter fun k => w k ≠ 0) ⊆ T) (hv : v ≠ 0) : ∃ c : K, w = c • v := by
  have hrinj := u43_rows_inj hrows
  have hTc : 2 ≤ Tᶜ.card := by rw [Finset.card_compl, ZMod.card]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hTc
  obtain ⟨t1, t2, ht12, rfl⟩ := Finset.card_eq_two.mp hScard
  have hrk : 2 ≤ ((einv M).submatrix
      (fun i : ({t1, t2} : Finset (ZMod 7)) => (i : ZMod 7)) id).rank := by
    rw [← Matrix.rank_transpose]
    refine two_le_rank_of_two_cols _ ⟨t1, by simp⟩ ⟨t2, by simp⟩ ?_ ?_ ?_
    · simp [u43_einv_apply, h.col0]
    · simp [u43_einv_apply, h.col0]
    · intro heq
      apply ht12
      apply hrinj
      funext j
      have := congrFun heq j
      simpa [u43_einv_apply] using this
  exact u43_line_of_bound M (einv M) (u43_BA M h) {t1, t2} (by omega) hv0 hw0
    (u43_vanish hvT hSsub) (u43_vanish hwT hSsub) hv

open Classical in
/-- Vectors in the left kernel of M⁻ supported on ≤ 4 given points form ≤ 1-dim space. -/
theorem u43_einv_ker_line (h : ResHad M) (h4 : M.rank = 4) (h3 : (einv M).rank = 3)
    (hrows : numRows M = 7) (hcols : numCols M = 7) {v w : ZMod 7 → K} {T : Finset (ZMod 7)}
    (hT : T.card ≤ 4) (hv0 : Matrix.vecMul v (einv M) = 0) (hw0 : Matrix.vecMul w (einv M) = 0)
    (hvT : (Finset.univ.filter fun k => v k ≠ 0) ⊆ T)
    (hwT : (Finset.univ.filter fun k => w k ≠ 0) ⊆ T) (hv : v ≠ 0) : ∃ c : K, w = c • v := by
  have hTc : 3 ≤ Tᶜ.card := by rw [Finset.card_compl, ZMod.card]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hTc
  have hrk : 3 ≤ (M.submatrix (fun i : S => (i : ZMod 7)) id).rank := by
    have hli : LinearIndependent K (M.submatrix (fun i : S => (i : ZMod 7)) id).row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let y : ZMod 7 → K := fun k => ∑ i : S, if (i : ZMod 7) = k then g i else 0
      have hy0 : Matrix.vecMul y M = 0 := by
        funext j
        have := congrFun hg j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row,
          Matrix.submatrix_apply, id, Pi.zero_apply] at this
        simp only [Matrix.vecMul, dotProduct, y, Finset.sum_mul, ite_mul, zero_mul, Pi.zero_apply]
        rw [Finset.sum_comm]
        simpa using this
      have hyS : ∀ i ∈ Sᶜ, y i = 0 := by
        intro k hk
        rw [Finset.mem_compl] at hk
        refine Finset.sum_eq_zero (fun i _ => ?_)
        split_ifs with hik
        · exact absurd (hik ▸ i.2) hk
        · rfl
      have hrkc : ((einv M).submatrix (fun i : (Sᶜ : Finset (ZMod 7)) => (i : ZMod 7)) id).rank
          = 3 :=
        u43_four_rows_einv h h4 h3 hrows hcols Sᶜ (by rw [Finset.card_compl, ZMod.card]; omega)
      have hy := u43_zero_of_bound M (einv M) (u43_BA M h) Sᶜ (by omega) hy0 hyS
      intro i
      have := congrFun hy (i : ZMod 7)
      simp only [y, Pi.zero_apply] at this
      rw [Finset.sum_eq_single i] at this
      · simpa using this
      · intro b _ hb
        split_ifs with h'
        · exact absurd (Subtype.ext h') hb
        · rfl
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hli.rank_matrix, Fintype.card_coe, hScard]
  exact u43_line_of_bound (einv M) M (u43_BA' M h) S (by omega) hv0 hw0
    (u43_vanish hvT hSsub) (u43_vanish hwT hSsub) hv

end MUB7
