import MUB7Unit33
import MUB7Span
import MUB7PolyObs

/-!
# §4 of the unit-pair theorem: excluding seven distinct columns and six columns with a tangent

§4 of `notes/unit-pair.md`. Assume `rank M = rank M⁻ = 3`.

* Seven distinct columns: take `A = K⁷` (functions on the columns), let `Xᵢ, Yᵢ` be row `i` and
  its entrywise inverse, `μ` the multiplicity relation (all ones), and `λ` another relation among
  the `p_j`. By §3 the `λⱼ/μⱼ` are pairwise distinct, so `T = (λⱼ/μⱼ)` generates `A`. `MUB7Span`
  gives `U = w⟨1,T,T²⟩` and `V = w'⟨1,T,T²⟩`, and `MUB7PolyObs` gives a contradiction.
* Six columns with a nontrivial tangent direction at column `c`: take `A = K[ε]/(ε²) × K⁵` with
  the same construction, and use the local rank estimate of §1 (the four cases `q = 0,1,2,3` of
  the table) to show that `T` generates `A`.
-/

open Matrix
open Polynomial
open scoped BigOperators

namespace MUB7

variable {K : Type*} [Field K] {M : Matrix (ZMod 7) (ZMod 7) K}

/-- The all-ones vector `(fun _ => 1)` is a relation among the `p_j`: `∑_j p_j = 0`.
This follows directly from `row_orth` (for all `i i'`, `∑_j M i j * (M i' j)⁻¹ = 0`). -/
lemma ResHad.rel_all_ones (h : ResHad M) :
    (∑ j : ZMod 7, (1 : ZMod 7 → K) j • ptens M j) = 0 := by
  ext i i'
  simpa [ptens, vecMulVec_apply, colv, icolv] using h.row_orth i i'

/-- If `a` and `b` are relations, so is `a - t * b` (pointwise). -/
lemma rel_sub_smul {a b : ZMod 7 → K} (t : K)
    (ha : (∑ j : ZMod 7, a j • ptens M j) = 0)
    (hb : (∑ j : ZMod 7, b j • ptens M j) = 0) :
    (∑ j : ZMod 7, (a j - t * b j) • ptens M j) = 0 := by
  have htb : (∑ j : ZMod 7, (t * b j) • ptens M j) = 0 := by
    calc
      (∑ j : ZMod 7, (t * b j) • ptens M j)
          = ∑ j : ZMod 7, t • (b j • ptens M j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            exact mul_smul t (b j) (ptens M j)
      _ = t • (∑ j : ZMod 7, b j • ptens M j) := by
            rw [Finset.smul_sum]
      _ = 0 := by rw [hb, smul_zero]
  calc
    (∑ j : ZMod 7, (a j - t * b j) • ptens M j)
        = ∑ j : ZMod 7, (a j • ptens M j - (t * b j) • ptens M j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          exact sub_smul (a j) (t * b j) (ptens M j)
    _ = (∑ j : ZMod 7, a j • ptens M j) - ∑ j : ZMod 7, (t * b j) • ptens M j := by
          rw [Finset.sum_sub_distrib]
    _ = 0 := by rw [ha, htb, sub_zero]

/-- When the columns are pairwise distinct, a nonzero relation has support of size at least 6:
if the support had at most 5 elements, `ptens_indep_of_card_le_five` would force all coefficients
on the support to vanish, contradicting `a ≠ 0`. -/
lemma ResHad.ptens_rel_support_ge_six [CharP K 7] [DecidableEq K] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3)
    (hcol : Function.Injective (colv M))
    {a : ZMod 7 → K} (ha : (∑ j : ZMod 7, a j • ptens M j) = 0) (hanz : a ≠ 0) :
    6 ≤ (Finset.univ.filter (fun j : ZMod 7 => a j ≠ 0)).card := by
  classical
  let S := Finset.univ.filter (fun j : ZMod 7 => a j ≠ 0)
  change 6 ≤ S.card
  by_contra hle
  have hcard : S.card ≤ 5 := by omega
  have hsum : (∑ j : ZMod 7, a j • ptens M j) = ∑ j ∈ S, a j • ptens M j := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro j hj
      exact Finset.mem_univ j
    · intro j hj hnot
      have hz : a j = 0 := by
        by_contra hnj
        have hjS : j ∈ S := by
          dsimp [S]
          rw [Finset.mem_filter]
          exact ⟨hj, hnj⟩
        exact hnot hjS
      rw [hz, zero_smul]
  have hrelS : (∑ j ∈ S, a j • ptens M j) = 0 := by
    rw [← hsum]
    exact ha
  have hdistinct : ∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → colv M j ≠ colv M j' := by
    intro j hj j' hj' hjj' heq
    exact hjj' (hcol heq)
  have hzero : ∀ j ∈ S, a j = 0 :=
    h.ptens_indep_of_card_le_five h3 h3' S hdistinct hcard a hrelS
  have hSne : S.Nonempty := by
    by_contra hempty
    have ha0 : a = 0 := by
      funext j
      by_contra hnj
      have hjS : j ∈ S := by
        dsimp [S]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ j, hnj⟩
      exact hempty ⟨j, hjS⟩
    exact hanz ha0
  obtain ⟨j, hj⟩ := hSne
  have hz : a j = 0 := hzero j hj
  have hnz : a j ≠ 0 := by
    have hj' : j ∈ Finset.univ.filter (fun j : ZMod 7 => a j ≠ 0) := by simpa [S] using hj
    exact (Finset.mem_filter.mp hj').2
  exact hnz hz

/-- There is a relation `λ` linearly independent of the all-ones vector (i.e. `λ` is not
constant). This follows from `finrank_span_ptens = 5`: the relation space of the 7 generators is
two-dimensional, and the all-ones vector spans only one dimension. -/
lemma ResHad.exists_indep_rel [CharP K 7] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) :
    ∃ lam : ZMod 7 → K, (∀ t : K, ∃ x : ZMod 7, lam x ≠ t) ∧
      (∑ j : ZMod 7, lam j • ptens M j) = 0 := by
  classical
  let F : (ZMod 7 → K) →ₗ[K] Matrix (ZMod 7) (ZMod 7) K :=
    { toFun := fun a => ∑ j : ZMod 7, a j • ptens M j
      map_add' := by
        intro a b
        change (∑ x : ZMod 7, (a x + b x) • ptens M x)
          = (∑ x : ZMod 7, a x • ptens M x) + (∑ x : ZMod 7, b x • ptens M x)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact add_smul (a x) (b x) (ptens M x)
      map_smul' := by
        intro r a
        change (∑ x : ZMod 7, (r * a x) • ptens M x) = r • (∑ x : ZMod 7, a x • ptens M x)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact mul_smul r (a x) (ptens M x) }
  have hrange_le : LinearMap.range F ≤ Submodule.span K (Set.range (ptens M)) := by
    intro T hT
    rw [LinearMap.mem_range] at hT
    rcases hT with ⟨a, rfl⟩
    change (∑ j : ZMod 7, a j • ptens M j) ∈ Submodule.span K (Set.range (ptens M))
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ (a j) (Submodule.subset_span ⟨j, rfl⟩)
  have hrange_ge : Submodule.span K (Set.range (ptens M)) ≤ LinearMap.range F := by
    rw [Submodule.span_le]
    rintro T ⟨j, rfl⟩
    refine LinearMap.mem_range.mpr ⟨(fun x => if x = j then 1 else 0), ?_⟩
    change (∑ x : ZMod 7, (if x = j then 1 else 0) • ptens M x) = ptens M j
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hjj'
      simp [hjj']
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hrange : LinearMap.range F = Submodule.span K (Set.range (ptens M)) :=
    le_antisymm hrange_le hrange_ge
  have hfin : Module.finrank K (ZMod 7 → K) = 7 := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact ZMod.card 7
  have hfinrank_range : Module.finrank K (LinearMap.range F) = 5 := by
    rw [hrange]
    exact h.finrank_span_ptens h3 h3'
  have hker : Module.finrank K (LinearMap.ker F) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker F
    rw [hfin, hfinrank_range] at h
    omega
  let ones : ZMod 7 → K := fun _ => 1
  have hones_ker : ones ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]
    change (∑ j : ZMod 7, (ones j) • ptens M j) = 0
    simpa [ones] using h.rel_all_ones
  have hones_ne : ones ≠ 0 := by
    intro h0
    have h1 : (1 : K) = 0 := by simpa [ones] using congrFun h0 0
    exact one_ne_zero h1
  have hfinrank_ones :
      Module.finrank K (Submodule.span K ({ones} : Set (ZMod 7 → K))) = 1 := by
    simpa using (finrank_span_singleton (K := K) hones_ne)
  have hsub : Submodule.span K ({ones} : Set (ZMod 7 → K)) ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hones_ker
  have hex : ∃ lam : ZMod 7 → K, lam ∈ LinearMap.ker F ∧
      lam ∉ Submodule.span K ({ones} : Set (ZMod 7 → K)) := by
    by_contra h
    have hle2 : LinearMap.ker F ≤ Submodule.span K ({ones} : Set (ZMod 7 → K)) := by
      intro lam hlam
      by_contra hnot
      exact h ⟨lam, hlam, hnot⟩
    have heq : LinearMap.ker F = Submodule.span K ({ones} : Set (ZMod 7 → K)) :=
      le_antisymm hle2 hsub
    have hfin' : Module.finrank K (LinearMap.ker F) =
        Module.finrank K (Submodule.span K ({ones} : Set (ZMod 7 → K))) := by rw [heq]
    rw [hker, hfinrank_ones] at hfin'
    omega
  rcases hex with ⟨lam, hlam_ker, hlam_not⟩
  refine ⟨lam, ?_, ?_⟩
  · intro t
    by_contra hconst
    have hconst' : ∀ x, lam x = t := by
      intro x
      by_contra hne
      exact hconst ⟨x, hne⟩
    have hlam_span : lam ∈ Submodule.span K ({ones} : Set (ZMod 7 → K)) := by
      rw [Submodule.mem_span_singleton]
      refine ⟨t, ?_⟩
      funext x
      simpa [ones] using (hconst' x).symm
    exact hlam_not hlam_span
  · exact LinearMap.mem_ker.mp hlam_ker

/-- The summation functional `a ↦ ∑ j, a j`. -/
noncomputable def sumFun (K : Type*) [Field K] : (ZMod 7 → K) →ₗ[K] K where
  toFun a := ∑ j : ZMod 7, a j
  map_add' a b := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r a := by
    classical
    simp [Finset.mul_sum]

/-- The standard dot product `(a, b) ↦ ∑ j, a j * b j` is nondegenerate. -/
lemma dot_mul_nondeg {K : Type*} [Field K] :
    ∀ a : ZMod 7 → K, (∀ b : ZMod 7 → K, (∑ j : ZMod 7, a j * b j) = 0) → a = 0 := by
  classical
  intro a ha
  funext k
  let b : ZMod 7 → K := fun j => if j = k then 1 else 0
  have h := ha b
  have hsum : (∑ j : ZMod 7, a j * b j) = a k := by
    rw [Finset.sum_eq_single k]
    · simp [b]
    · intro j _ hjk
      simp [b, hjk]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  rw [hsum] at h
  exact h

/-- For an injective function, the seven monomials `1, t, …, t⁶` form a basis. -/
lemma monomial_basis_of_injective {K : Type*} [Field K] (t : ZMod 7 → K)
    (ht : Function.Injective t) :
    LinearIndependent K (fun n : Fin 7 => t ^ (n : ℕ)) ∧
      ⊤ ≤ Submodule.span K (Set.range (fun n : Fin 7 => t ^ (n : ℕ))) := by
  classical
  have hli : LinearIndependent K (fun n : Fin 7 => t ^ (n : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set p : Polynomial K := ∑ n : Fin 7, Polynomial.C (g n) * Polynomial.X ^ (n : ℕ) with hp
    have hdeg : p.natDegree < 7 := by
      have : p.natDegree ≤ 6 := by
        rw [hp]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun n _ => ?_)
        exact (Polynomial.natDegree_C_mul_X_pow_le (g n) n).trans (by omega)
      omega
    have heval : ∀ x : ZMod 7, p.eval (t x) = 0 := by
      intro x
      have := congrFun hg x
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
        Pi.zero_apply] at this
      rw [hp, Polynomial.eval_finsetSum]
      simpa [Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] using this
    have hp0 : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p ht heval
      (by simpa using hdeg)
    intro n
    have := congrArg (fun q : Polynomial K => q.coeff (n : ℕ)) hp0
    simpa [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this
  refine ⟨hli, ?_⟩
  rw [hli.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_fintype_fun_eq_card])]

/-- The dimension of the row space equals the rank of the matrix. -/
lemma finrank_span_rows_eq_rank [CharP K 7] (h : ResHad M) :
    Module.finrank K (Submodule.span K (Set.range (fun i => fun j : ZMod 7 => M i j))) = M.rank := by
  exact Matrix.finrank_span_range_row M

/-- The tensor relation in the case of seven distinct columns: for all functionals `φ ψ`,
`∑ i φ(X_i) ψ(Y_i) = 0`. -/
lemma tensor_vanishes [CharP K 7] (h : ResHad M) (e : ZMod 7 ≃ Fin 7) :
    ∀ φ ψ : (ZMod 7 → K) →ₗ[K] K,
      (∑ i : Fin 7, φ (fun j : ZMod 7 => M (e.symm i) j) * ψ (fun j : ZMod 7 => (M (e.symm i) j)⁻¹)) = 0 := by
  intro φ ψ
  classical
  have hφ : ∀ v, φ v = ∑ j, v j * φ (fun k => if j = k then 1 else 0) := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ φ v]; simp [smul_eq_mul]
  have hψ : ∀ v, ψ v = ∑ j, v j * ψ (fun k => if j = k then 1 else 0) := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ ψ v]; simp [smul_eq_mul]
  rw [Equiv.sum_comp e.symm (fun x => φ (fun j => M x j) * ψ (fun j => (M x j)⁻¹))]
  have hexp : ∀ x, φ (fun j => M x j) * ψ (fun j => (M x j)⁻¹) =
      (∑ j, M x j * φ (fun k => if j = k then 1 else 0)) *
        (∑ j', (M x j')⁻¹ * ψ (fun k => if j' = k then 1 else 0)) := by
    intro x
    rw [hφ (fun j => M x j), hψ (fun j => (M x j)⁻¹)]
  simp_rw [hexp, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun j' _ => ?_)
  have hc := h.col_orth j j'
  calc ∑ x, M x j * φ (fun k => if j = k then 1 else 0) *
        ((M x j')⁻¹ * ψ (fun k => if j' = k then 1 else 0))
      = (φ (fun k => if j = k then 1 else 0) * ψ (fun k => if j' = k then 1 else 0)) *
          ∑ x, M x j * (M x j')⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = 0 := by rw [hc, mul_zero]

/-- `U = span{Xᵢ}` and `V = span{Yᵢ}` are orthogonal with respect to `μ, λ`:
`μ(uv) = μ(λ·uv) = 0`. -/
lemma uv_killed [CharP K 7] (h : ResHad M) (lam : ZMod 7 → K)
    (hlamrel : (∑ j : ZMod 7, lam j • ptens M j) = 0) :
    ∀ u ∈ (Submodule.span K (Set.range (fun i => fun j : ZMod 7 => M i j))),
    ∀ v ∈ (Submodule.span K (Set.range (fun i => fun j : ZMod 7 => (M i j)⁻¹))),
      (sumFun K) (u * v) = 0 ∧ (sumFun K) (lam * (u * v)) = 0 := by
  classical
  have hlamentry : ∀ i i', ∑ j, lam j * (M i j * (M i' j)⁻¹) = 0 := by
    intro i i'
    have := congrFun (congrFun hlamrel i) i'
    simpa [Matrix.sum_apply, Matrix.smul_apply, ptens, vecMulVec_apply, colv, icolv] using this
  -- first for the generators
  have hgen : ∀ i i', (sumFun K) ((fun j => M i j) * (fun j => (M i' j)⁻¹)) = 0 ∧
      (sumFun K) (lam * ((fun j => M i j) * (fun j => (M i' j)⁻¹))) = 0 := by
    intro i i'
    refine ⟨?_, ?_⟩
    · simpa [sumFun, Pi.mul_apply] using h.row_orth i i'
    · simpa [sumFun, Pi.mul_apply] using hlamentry i i'
  -- induction on `v` (with `u` a generator)
  have hu_gen : ∀ i, ∀ v ∈ Submodule.span K (Set.range (fun i => fun j : ZMod 7 => (M i j)⁻¹)),
      (sumFun K) ((fun j => M i j) * v) = 0 ∧ (sumFun K) (lam * ((fun j => M i j) * v)) = 0 := by
    intro i v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i', rfl⟩ := hx
      exact hgen i i'
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, ?_⟩
      · rw [mul_add, map_add, hx.1, hy.1, add_zero]
      · rw [mul_add, mul_add, map_add, hx.2, hy.2, add_zero]
    | smul a x _ hx =>
      refine ⟨?_, ?_⟩
      · rw [mul_smul_comm, map_smul, hx.1, smul_zero]
      · rw [mul_smul_comm, mul_smul_comm, map_smul, hx.2, smul_zero]
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hu_gen i v hv
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨?_, ?_⟩
    · rw [add_mul, map_add, hx.1, hy.1, add_zero]
    · rw [add_mul, mul_add, map_add, hx.2, hy.2, add_zero]
  | smul a x _ hx =>
    refine ⟨?_, ?_⟩
    · rw [smul_mul_assoc, map_smul, hx.1, smul_zero]
    · rw [smul_mul_assoc, mul_smul_comm, map_smul, hx.2, smul_zero]

/-- There are four pairwise non-proportional rows (reindexed by `e` as `Fin 7`). -/
lemma exists_four_nonproportional_rows [CharP K 7] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) (e : ZMod 7 ≃ Fin 7) :
    ∃ s : Finset (Fin 7), s.card = 4 ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c : K,
        (fun j => M (e.symm a) j) ≠ c • (fun j => M (e.symm b) j) := by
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
  obtain ⟨R4, hR4sub, hR4card⟩ := Finset.exists_subset_card_eq (show 4 ≤ _ from le_trans
    (by norm_num) himg)
  have hpre : ∀ r ∈ R4, ∃ i, rowf i = r := by
    intro r hr
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hR4sub hr)
    exact ⟨i, hi⟩
  choose! pre hpre' using hpre
  have hpreinj : Set.InjOn (fun r => e (pre r)) R4 := by
    intro r hr r' hr' hrr
    have := e.injective hrr
    rw [← hpre' r hr, ← hpre' r' hr']
    rw [this]
  refine ⟨R4.image (fun r => e (pre r)), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hpreinj, hR4card]
  · intro a ha b hb hab c hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hb
    simp only [Equiv.symm_apply_apply] at hc
    have h0 := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul, h.col0, mul_one] at h0
    rw [← h0, one_smul] at hc
    apply hab
    have : r = r' := by
      rw [← hpre' r hr, ← hpre' r' hr']
      exact hc
    rw [this]

/-- Key step two in the case of seven distinct columns: given a relation `λ` with pairwise distinct
values, construct `A = ZMod 7 → K`, `T = λ`, `μ = Σ` (sum of entries), `Xᵢ` = row `i`,
`Yᵢ` = entrywise inverse of row `i`. -/
lemma ResHad.poly_obstruction_of_injective_rel [CharP K 7] [IsAlgClosed K]
    (h : ResHad M) (h3 : M.rank = 3) (h3' : (einv M).rank = 3)
    (lam : ZMod 7 → K) (hlam : Function.Injective lam)
    (hlamrel : (∑ j : ZMod 7, lam j • ptens M j) = 0) : False := by
  classical
  let e : ZMod 7 ≃ Fin 7 := Fintype.equivFinOfCardEq (ZMod.card 7)
  let X : Fin 7 → (ZMod 7 → K) := fun i => fun j => M (e.symm i) j
  let Y : Fin 7 → (ZMod 7 → K) := fun i => fun j => (M (e.symm i) j)⁻¹
  let U : Submodule K (ZMod 7 → K) :=
    Submodule.span K (Set.range (fun i => fun j : ZMod 7 => M i j))
  let V : Submodule K (ZMod 7 → K) :=
    Submodule.span K (Set.range (fun i => fun j : ZMod 7 => (M i j)⁻¹))
  have hb := monomial_basis_of_injective lam hlam
  have hT : LinearIndependent K (fun n : Fin 7 => lam ^ (n : ℕ)) := hb.1
  have hspan : ⊤ ≤ Submodule.span K (Set.range (fun n : Fin 7 => lam ^ (n : ℕ))) := hb.2
  have hXY : ∀ i : Fin 7, X i * Y i = 1 := by
    intro i
    funext j
    change (M (e.symm i) j) * ((M (e.symm i) j)⁻¹) = (1 : K)
    exact mul_inv_cancel₀ (h.ne_zero (e.symm i) j)
  have htensor : ∀ φ ψ : (ZMod 7 → K) →ₗ[K] K, (∑ i : Fin 7, φ (X i) * ψ (Y i)) = 0 := by
    intro φ ψ
    change (∑ i : Fin 7, φ (fun j : ZMod 7 => M (e.symm i) j) *
      ψ (fun j : ZMod 7 => (M (e.symm i) j)⁻¹)) = 0
    exact tensor_vanishes h e φ ψ
  have hμnondeg : ∀ a : ZMod 7 → K, (∀ b : ZMod 7 → K, (sumFun K) (a * b) = 0) → a = 0 := by
    intro a ha
    refine dot_mul_nondeg a ?_
    intro b
    have hb := ha b
    simpa [sumFun, Pi.mul_apply] using hb
  have hU3 : Module.finrank K U = 3 := by
    change Module.finrank K (Submodule.span K (Set.range (fun i => fun j : ZMod 7 => M i j))) = 3
    exact (finrank_span_rows_eq_rank h).trans h3
  have hV3 : Module.finrank K V = 3 := by
    change Module.finrank K (Submodule.span K (Set.range (fun i => fun j : ZMod 7 => (M i j)⁻¹))) = 3
    exact (finrank_span_rows_eq_rank h.toEinv).trans h3'
  have hUV : ∀ u ∈ U, ∀ v ∈ V, (sumFun K) (u * v) = 0 ∧ (sumFun K) (lam * (u * v)) = 0 := by
    intro u hu v hv
    exact uv_killed h lam hlamrel u hu v hv
  have hunitU : ∃ u ∈ U, IsUnit u := by
    refine ⟨1, ?_, isUnit_one⟩
    change 1 ∈ Submodule.span K (Set.range (fun i => fun j : ZMod 7 => M i j))
    exact Submodule.subset_span ⟨0, by ext j; exact h.row0 j⟩
  have hunitV : ∃ v ∈ V, IsUnit v := by
    refine ⟨1, ?_, isUnit_one⟩
    change 1 ∈ Submodule.span K (Set.range (fun i => fun j : ZMod 7 => (M i j)⁻¹))
    exact Submodule.subset_span ⟨0, by ext j; simp [h.row0]⟩
  obtain ⟨w, hw, hUquad⟩ :=
    span_eq_unit_mul_quad lam hT hspan (sumFun K) hμnondeg U V hU3 hV3 hUV hunitU hunitV
  have hUV' : ∀ u ∈ V, ∀ v ∈ U, (sumFun K) (u * v) = 0 ∧ (sumFun K) (lam * (u * v)) = 0 := by
    intro u hu v hv
    have h := hUV v hv u hu
    constructor
    · rw [mul_comm u v]
      exact h.1
    · rw [mul_comm u v]
      exact h.2
  obtain ⟨w', hw', hVquad⟩ :=
    span_eq_unit_mul_quad lam hT hspan (sumFun K) hμnondeg V U hV3 hU3 hUV' hunitV hunitU
  have hXquad : ∀ i : Fin 7, ∃ f : K[X], f.natDegree ≤ 2 ∧ X i = w * aeval lam f := by
    intro i
    have hmem : X i ∈ U := by
      change (fun j => M (e.symm i) j) ∈ Submodule.span K (Set.range (fun i => fun j : ZMod 7 => M i j))
      exact Submodule.subset_span ⟨e.symm i, rfl⟩
    exact hUquad (X i) hmem
  have hYquad : ∀ i : Fin 7, ∃ g : K[X], g.natDegree ≤ 2 ∧ Y i = w' * aeval lam g := by
    intro i
    have hmem : Y i ∈ V := by
      change (fun j => (M (e.symm i) j)⁻¹) ∈
        Submodule.span K (Set.range (fun i => fun j : ZMod 7 => (M i j)⁻¹))
      exact Submodule.subset_span ⟨e.symm i, rfl⟩
    exact hVquad (Y i) hmem
  choose f hf hXf using hXquad
  choose g hg0 hYg using hYquad
  have hg : ∀ i : Fin 7, (g i).natDegree ≤ 3 := fun i => (hg0 i).trans (by omega)
  have hdir : ∃ s : Finset (Fin 7), s.card = 4 ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c : K, X a ≠ c • X b := by
    obtain ⟨s, hs4, hsdir⟩ := exists_four_nonproportional_rows h h3 h3' e
    refine ⟨s, hs4, ?_⟩
    intro a ha b hb hab c
    exact hsdir a ha b hb hab c
  exact poly_obstruction lam hT hspan X Y hXY htensor hdir w w' hw hw' f g hf hg hXf hYg

/-- Key step one in the case of seven distinct columns: there is a relation `λ` among the `p_j`
(i.e. `∑ λ_j p_j = 0`) that is linearly independent of the all-ones vector and whose seven values
are pairwise distinct. -/
lemma ResHad.exists_injective_rel [CharP K 7] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3)
    (hcol : Function.Injective (colv M)) :
    ∃ lam : ZMod 7 → K, Function.Injective lam ∧
      (∑ j : ZMod 7, lam j • ptens M j) = 0 := by
  classical
  obtain ⟨lam, hlam_indep, hlam_rel⟩ := h.exists_indep_rel h3 h3'
  refine ⟨lam, ?_, hlam_rel⟩
  intro j j' hjj
  by_contra hne
  let t : K := lam j
  let a : ZMod 7 → K := fun x => lam x - t * (1 : K)
  have ha_rel : (∑ x : ZMod 7, a x • ptens M x) = 0 := by
    simpa [a] using rel_sub_smul (M := M) t hlam_rel (h.rel_all_ones)
  have ha_ne : a ≠ 0 := by
    intro ha0
    obtain ⟨x, hx⟩ := hlam_indep t
    have hlamx : lam x - t * (1 : K) = 0 := by simpa [a] using (congrFun ha0 x)
    exact hx (by simpa using (sub_eq_zero.mp hlamx))
  have hsix : 6 ≤ (Finset.univ.filter (fun x : ZMod 7 => a x ≠ 0)).card :=
    h.ptens_rel_support_ge_six h3 h3' hcol ha_rel ha_ne
  have haz_j : a j = 0 := by simp [a, t]
  have haz_j' : a j' = 0 := by simp [a, t, hjj]
  have hsub :
      Finset.univ.filter (fun x : ZMod 7 => a x ≠ 0) ⊆ (Finset.univ.erase j).erase j' := by
    intro x hx
    have hxne : a x ≠ 0 := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, Finset.mem_univ x⟩
    · intro hxj
      exact hxne (by rw [hxj]; exact haz_j')
    · intro hxj
      exact hxne (by rw [hxj]; exact haz_j)
  have hcard_univ : (Finset.univ : Finset (ZMod 7)).card = 7 := by simp
  have hmem_j_in_univ : j ∈ (Finset.univ : Finset (ZMod 7)) := Finset.mem_univ j
  have hmem_j'_in_erase : j' ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨ne_comm.mp hne, Finset.mem_univ j'⟩
  have hcarderase : ((Finset.univ.erase j).erase j').card = 5 := by
    rw [Finset.card_erase_of_mem hmem_j'_in_erase, Finset.card_erase_of_mem hmem_j_in_univ,
      hcard_univ]
  have hcardle : (Finset.univ.filter (fun x : ZMod 7 => a x ≠ 0)).card ≤ 5 := by
    calc
      (Finset.univ.filter (fun x : ZMod 7 => a x ≠ 0)).card
          ≤ ((Finset.univ.erase j).erase j').card := Finset.card_le_card hsub
      _ = 5 := hcarderase
  omega

omit [Field K] in
theorem numCols_le_seven (M : Matrix (ZMod 7) (ZMod 7) K) : numCols M ≤ 7 := by
  classical
  unfold numCols
  calc
    (Finset.univ.image fun j : ZMod 7 => fun i => M i j).card ≤
        (Finset.univ : Finset (ZMod 7)).card := Finset.card_image_le
    _ = 7 := by simp

omit [Field K] in
theorem numRows_le_seven (M : Matrix (ZMod 7) (ZMod 7) K) : numRows M ≤ 7 := by
  classical
  unfold numRows
  calc
    (Finset.univ.image fun i : ZMod 7 => fun j => M i j).card ≤
        (Finset.univ : Finset (ZMod 7)).card := Finset.card_image_le
    _ = 7 := by simp

/-- §4, the case of seven simple points. -/
theorem ResHad.numCols_ne_seven_of_33 [CharP K 7] [IsAlgClosed K] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) : numCols M ≠ 7 := by
  classical
  intro h7
  have hcol : Function.Injective (colv M) := by
    have himg : (Finset.univ.image (colv M)).card = 7 := by
      change (Finset.univ.image (fun j : ZMod 7 => fun i => M i j)).card = 7
      exact h7
    have hcard :
        (Finset.univ.image (colv M)).card =
          (Finset.univ : Finset (ZMod 7)).card := by
      simpa using himg
    have hinj : Set.InjOn (colv M) (↑(Finset.univ : Finset (ZMod 7))) :=
      Finset.card_image_iff.mp hcard
    intro j j' heq
    exact hinj (Finset.mem_univ j) (Finset.mem_univ j') heq
  obtain ⟨lam, hlam, hlamrel⟩ := h.exists_injective_rel h3 h3' hcol
  exact h.poly_obstruction_of_injective_rel h3 h3' lam hlam hlamrel

/-! ### §4, one double point: auxiliary lemmas -/

/-- The common contradiction of §4 (abstract form): it suffices that the generators satisfy the
hypotheses. -/
private lemma obstruction_of_generators [CharP K 7] [IsAlgClosed K]
    {A : Type*} [CommRing A] [Algebra K A] (T : A)
    (hT : LinearIndependent K (fun n : Fin 7 => T ^ (n : ℕ)))
    (hspan : ⊤ ≤ Submodule.span K (Set.range (fun n : Fin 7 => T ^ (n : ℕ))))
    (μ : A →ₗ[K] K) (hμ : ∀ a : A, (∀ b : A, μ (a * b) = 0) → a = 0)
    (X Y : Fin 7 → A) (hXY : ∀ i, X i * Y i = 1)
    (htensor : ∀ φ ψ : A →ₗ[K] K, ∑ i, φ (X i) * ψ (Y i) = 0)
    (hdir : ∃ s : Finset (Fin 7), s.card = 4 ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c : K, X a ≠ c • X b)
    (hU3 : Module.finrank K (Submodule.span K (Set.range X)) = 3)
    (hV3 : Module.finrank K (Submodule.span K (Set.range Y)) = 3)
    (hgen : ∀ i i', μ (X i * Y i') = 0 ∧ μ (T * (X i * Y i')) = 0) : False := by
  classical
  set U := Submodule.span K (Set.range X) with hUdef
  set V := Submodule.span K (Set.range Y) with hVdef
  have hu_gen : ∀ i, ∀ v ∈ V, μ (X i * v) = 0 ∧ μ (T * (X i * v)) = 0 := by
    intro i v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i', rfl⟩ := hx
      exact hgen i i'
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, ?_⟩
      · rw [mul_add, map_add, hx.1, hy.1, add_zero]
      · rw [mul_add, mul_add, map_add, hx.2, hy.2, add_zero]
    | smul a x _ hx =>
      refine ⟨?_, ?_⟩
      · rw [mul_smul_comm, map_smul, hx.1, smul_zero]
      · rw [mul_smul_comm, mul_smul_comm, map_smul, hx.2, smul_zero]
  have hUV : ∀ u ∈ U, ∀ v ∈ V, μ (u * v) = 0 ∧ μ (T * (u * v)) = 0 := by
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hu_gen i v hv
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, ?_⟩
      · rw [add_mul, map_add, hx.1, hy.1, add_zero]
      · rw [add_mul, mul_add, map_add, hx.2, hy.2, add_zero]
    | smul a x _ hx =>
      refine ⟨?_, ?_⟩
      · rw [smul_mul_assoc, map_smul, hx.1, smul_zero]
      · rw [smul_mul_assoc, mul_smul_comm, map_smul, hx.2, smul_zero]
  have hUV' : ∀ u ∈ V, ∀ v ∈ U, μ (u * v) = 0 ∧ μ (T * (u * v)) = 0 := by
    intro u hu v hv
    rw [mul_comm u v]
    exact hUV v hv u hu
  have hunitU : ∃ u ∈ U, IsUnit u :=
    ⟨X 0, Submodule.subset_span ⟨0, rfl⟩, isUnit_iff_exists_inv.mpr ⟨Y 0, hXY 0⟩⟩
  have hunitV : ∃ v ∈ V, IsUnit v :=
    ⟨Y 0, Submodule.subset_span ⟨0, rfl⟩,
      isUnit_iff_exists_inv.mpr ⟨X 0, by rw [mul_comm]; exact hXY 0⟩⟩
  obtain ⟨w, hw, hUquad⟩ :=
    span_eq_unit_mul_quad T hT hspan μ hμ U V hU3 hV3 hUV hunitU hunitV
  obtain ⟨w', hw', hVquad⟩ :=
    span_eq_unit_mul_quad T hT hspan μ hμ V U hV3 hU3 hUV' hunitV hunitU
  have hXquad : ∀ i : Fin 7, ∃ f : K[X], f.natDegree ≤ 2 ∧ X i = w * aeval T f :=
    fun i => hUquad (X i) (Submodule.subset_span ⟨i, rfl⟩)
  have hYquad : ∀ i : Fin 7, ∃ g : K[X], g.natDegree ≤ 2 ∧ Y i = w' * aeval T g :=
    fun i => hVquad (Y i) (Submodule.subset_span ⟨i, rfl⟩)
  choose f hf hXf using hXquad
  choose g hg0 hYg using hYquad
  have hg : ∀ i : Fin 7, (g i).natDegree ≤ 3 := fun i => (hg0 i).trans (by omega)
  exact poly_obstruction T hT hspan X Y hXY htensor hdir w w' hw hw' f g hf hg hXf hYg



/-- Coordinates: `K[ε]/(ε²) × K^ι ≃ K^{2 ⊕ ι}`. -/
private def daCoord (K : Type*) [Field K] (ι : Type*) :
    (DualNumber K × (ι → K)) ≃ₗ[K] (Fin 2 ⊕ ι → K) where
  toFun a := Sum.elim ![TrivSqZeroExt.fst a.1, TrivSqZeroExt.snd a.1] a.2
  invFun g := (((g (Sum.inl 0), g (Sum.inl 1)) : DualNumber K), fun j => g (Sum.inr j))
  map_add' a b := by
    funext x
    rcases x with x | x
    · fin_cases x <;> simp
    · simp
  map_smul' r a := by
    funext x
    rcases x with x | x
    · fin_cases x <;> simp
    · simp
  left_inv a := by
    ext <;> simp
  right_inv g := by
    funext x
    rcases x with x | x
    · fin_cases x <;> simp
    · simp

private lemma daCoord_apply {ι : Type*} (a : DualNumber K × (ι → K)) :
    daCoord K ι a = Sum.elim ![TrivSqZeroExt.fst a.1, TrivSqZeroExt.snd a.1] a.2 := rfl

/-- `T` equals `lc · ε` at the double point and takes the values `t` at the simple points. -/
private def daT {ι : Type*} (lc : K) (t : ι → K) : DualNumber K × (ι → K) :=
  (TrivSqZeroExt.inr lc, t)

/-- The functional `μ`: `a + bε ↦ μc a + b` at the double point, weights `μs` at the simple
points. -/
private def daMu {ι : Type*} [Fintype ι] (μc : K) (μs : ι → K) :
    (DualNumber K × (ι → K)) →ₗ[K] K where
  toFun a := μc * TrivSqZeroExt.fst a.1 + TrivSqZeroExt.snd a.1 + ∑ j, μs j * a.2 j
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hs : ∑ x, μs x * (r * a.2 x) = r * ∑ j, μs j * a.2 j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hs]
    ring

private lemma daMu_apply {ι : Type*} [Fintype ι] (μc : K) (μs : ι → K)
    (a : DualNumber K × (ι → K)) :
    daMu μc μs a = μc * TrivSqZeroExt.fst a.1 + TrivSqZeroExt.snd a.1 + ∑ j, μs j * a.2 j := rfl

private lemma daMu_T_mul {ι : Type*} [Fintype ι] (μc : K) (μs : ι → K) (lc : K) (t : ι → K)
    (a : DualNumber K × (ι → K)) :
    daMu μc μs (daT lc t * a) = lc * TrivSqZeroExt.fst a.1 + ∑ j, μs j * (t j * a.2 j) := by
  simp [daMu_apply, daT, TrivSqZeroExt.snd_mul]

/-- The pairing `(a, b) ↦ μ(ab)` is nondegenerate. -/
private lemma daMu_nondeg {ι : Type*} [Fintype ι] [DecidableEq ι] (μc : K) (μs : ι → K)
    (hμs : ∀ j, μs j ≠ 0) :
    ∀ a : DualNumber K × (ι → K), (∀ b, daMu μc μs (a * b) = 0) → a = 0 := by
  intro a ha
  have h2 := ha (TrivSqZeroExt.inr 1, 0)
  simp [daMu_apply, TrivSqZeroExt.snd_mul] at h2
  have h1 := ha (1, 0)
  simp [daMu_apply, h2] at h1
  have h3 : ∀ j, a.2 j = 0 := by
    intro j
    have := ha (0, Pi.single j 1)
    simp [daMu_apply, Pi.single_apply] at this
    exact this.resolve_left (hμs j)
  ext
  · exact h2
  · exact h1
  · exact h3 _

/-- `1, T, …, T⁶` is a basis: at the double point `T` is nilpotent (of order two), and at the
simple points it takes five distinct nonzero values. -/
private lemma daT_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 5)
    (lc : K) (hlc : lc ≠ 0) (t : ι → K) (ht0 : ∀ j, t j ≠ 0) (htinj : Function.Injective t) :
    LinearIndependent K (fun n : Fin 7 => (daT lc t) ^ (n : ℕ)) ∧
      ⊤ ≤ Submodule.span K (Set.range (fun n : Fin 7 => (daT lc t) ^ (n : ℕ))) := by
  classical
  have hli : LinearIndependent K (fun n : Fin 7 => (daT lc t) ^ (n : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hpow2 : ∀ k : ℕ, (TrivSqZeroExt.inr lc : DualNumber K) ^ (k + 1 + 1) = 0 := by
      intro k
      rw [add_assoc, pow_add, one_add_one_eq_two, pow_two, TrivSqZeroExt.inr_mul_inr, mul_zero]
    have hfst : ∑ n : Fin 7, g n • (TrivSqZeroExt.inr lc : DualNumber K) ^ (n : ℕ) = 0 := by
      have := congrArg Prod.fst hg
      simpa [Prod.fst_sum, daT] using this
    have hsnd : ∀ j, ∑ n : Fin 7, g n * t j ^ (n : ℕ) = 0 := by
      intro j
      have := congrFun (congrArg Prod.snd hg) j
      simpa [Prod.snd_sum, daT, Finset.sum_apply] using this
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hfst
    simp only [Fin.val_succ, hpow2, smul_zero, Finset.sum_const_zero, add_zero] at hfst
    have hg0 : g 0 = 0 := by simpa using congrArg TrivSqZeroExt.fst hfst
    have hg1 : g 1 = 0 := by
      have := congrArg TrivSqZeroExt.snd hfst
      simp at this
      tauto
    have hq : ∀ j, ∑ m : Fin 5, g m.succ.succ * t j ^ (m : ℕ) = 0 := by
      intro j
      have h := hsnd j
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
      simp only [Fin.val_succ, Fin.val_zero, Fin.succ_zero_eq_one, hg0, hg1, zero_mul,
        zero_add] at h
      have hfac : ∑ m : Fin 5, g m.succ.succ * t j ^ ((m : ℕ) + 1 + 1) =
          t j ^ 2 * ∑ m : Fin 5, g m.succ.succ * t j ^ (m : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun m _ => by ring)
      rw [hfac] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (ht0 j))
    set q : K[X] := ∑ m : Fin 5, C (g m.succ.succ) * X ^ (m : ℕ) with hqdef
    have hqdeg : q.natDegree < Fintype.card ι := by
      have : q.natDegree ≤ 4 := by
        rw [hqdef]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m _ => ?_)
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      omega
    have hqeval : ∀ j, q.eval (t j) = 0 := by
      intro j
      rw [hqdef, Polynomial.eval_finsetSum]
      simpa [Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] using hq j
    have hq0 : q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q htinj hqeval hqdeg
    have hgm : ∀ m : Fin 5, g m.succ.succ = 0 := by
      intro m
      have := congrArg (fun p : K[X] => p.coeff (m : ℕ)) hq0
      simpa [hqdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj]
        using this
    intro n
    induction n using Fin.cases with
    | zero => exact hg0
    | succ n =>
      induction n using Fin.cases with
      | zero => simpa using hg1
      | succ m => exact hgm m
  refine ⟨hli, ?_⟩
  have : FiniteDimensional K (DualNumber K × (ι → K)) :=
    LinearEquiv.finiteDimensional (daCoord K ι).symm
  rw [hli.span_eq_top_of_card_eq_finrank']
  rw [(daCoord K ι).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, hι]
  simp



/-- The column space `L` and the inverse column space `L'` are orthogonal for the standard dot
product. -/
private lemma colSpace_dot_icolSpace (h : ResHad M) :
    ∀ w ∈ colSpace M, ∀ w' ∈ icolSpace M, ∑ i, w i * w' i = 0 := by
  have hbase : ∀ j, ∀ w' ∈ icolSpace M, ∑ i, colv M j i * w' i = 0 := by
    intro j w' hw'
    induction hw' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j', rfl⟩ := hx
      simpa [colv, icolv] using h.col_orth j j'
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show ∑ i, colv M j i * (a * x i) = a * ∑ i, colv M j i * x i from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring), hx, mul_zero]
  intro w hw w' hw'
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hbase j w' hw'
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i, a * x i * w' i = a * ∑ i, x i * w' i from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring), hx, mul_zero]

/-- If the coordinate functions of `X, Y` lie in `L, L'` respectively and `L ⊥ L'`, then
`∑ Xᵢ ⊗ Yᵢ = 0`. -/
private lemma tensor_of_coords {A ι' : Type*} [AddCommGroup A] [Module K A] [Fintype ι']
    [DecidableEq ι'] (C : A ≃ₗ[K] (ι' → K)) (X Y : ZMod 7 → A)
    (L L' : Submodule K (ZMod 7 → K))
    (hX : ∀ α, (fun i => C (X i) α) ∈ L) (hY : ∀ α, (fun i => C (Y i) α) ∈ L')
    (horth : ∀ w ∈ L, ∀ w' ∈ L', ∑ i, w i * w' i = 0) :
    ∀ φ ψ : A →ₗ[K] K, ∑ i, φ (X i) * ψ (Y i) = 0 := by
  have hmem : ∀ (Z : ZMod 7 → A) (L₀ : Submodule K (ZMod 7 → K)),
      (∀ α, (fun i => C (Z i) α) ∈ L₀) → ∀ φ : A →ₗ[K] K, (fun i => φ (Z i)) ∈ L₀ := by
    intro Z L₀ hZ φ
    have heq : (fun i => φ (Z i)) =
        ∑ α, (φ.comp C.symm.toLinearMap) (fun j => if α = j then 1 else 0) •
          (fun i => C (Z i) α) := by
      funext i
      have h1 : φ (Z i) = (φ.comp C.symm.toLinearMap) (C (Z i)) := by simp
      rw [h1, LinearMap.pi_apply_eq_sum_univ (φ.comp C.symm.toLinearMap) (C (Z i))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl (fun α _ => by ring)
    rw [heq]
    exact Submodule.sum_mem _ (fun α _ => Submodule.smul_mem _ _ (hZ α))
  intro φ ψ
  exact horth _ (hmem X L hX φ) _ (hmem Y L' hY ψ)

/-- Computing the dimension of a span via coordinates: if the coordinate functions span `L`, then
`dim span{Zᵢ} = dim L`. -/
private lemma finrank_span_eq_of_coords {A ι' : Type*} [AddCommGroup A] [Module K A]
    [Fintype ι'] (C : A ≃ₗ[K] (ι' → K)) (Z : ZMod 7 → A) (L : Submodule K (ZMod 7 → K))
    (hZ : ∀ α, (fun i => C (Z i) α) ∈ L)
    (hcov : L ≤ Submodule.span K (Set.range (fun α i => C (Z i) α))) :
    Module.finrank K (Submodule.span K (Set.range Z)) = Module.finrank K L := by
  let N : Matrix (ZMod 7) ι' K := Matrix.of fun i α => C (Z i) α
  have h1 : Module.finrank K (Submodule.span K (Set.range Z)) = N.rank := by
    rw [← LinearEquiv.finrank_map_eq C, Submodule.map_span, ← Set.range_comp,
      ← Matrix.finrank_span_range_row N]
    rfl
  have h2 : Submodule.span K (Set.range N.col) = L := by
    refine le_antisymm ?_ hcov
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact hZ α
  rw [h1, ← Matrix.finrank_span_range_col, h2]

private lemma finrank_colSpace (N : Matrix (ZMod 7) (ZMod 7) K) :
    Module.finrank K (colSpace N) = N.rank :=
  Matrix.finrank_span_range_col N

private lemma finrank_icolSpace (N : Matrix (ZMod 7) (ZMod 7) K) :
    Module.finrank K (icolSpace N) = (einv N).rank := by
  rw [icolSpace_eq_colSpace_einv]
  exact finrank_colSpace (einv N)

/-- If columns `j` and `j'` coincide, then `p_j = p_{j'}`. -/
private lemma ptens_eq_of_colv_eq {j j' : ZMod 7} (hjj : colv M j = colv M j') :
    ptens M j = ptens M j' := by
  have hi : icolv M j = icolv M j' := by
    funext i
    have := congrFun hjj i
    simp only [colv] at this
    simp [icolv, this]
  simp [ptens, hjj, hi]

omit [Field K] in
/-- Representatives of the six distinct columns, including `c`. -/
private lemma exists_reps (h6 : numCols M = 6) (c : ZMod 7) :
    ∃ D : Finset (ZMod 7), c ∈ D ∧ D.card = 6 ∧
      (∀ j ∈ D, ∀ j' ∈ D, j ≠ j' → colv M j ≠ colv M j') ∧
      (∀ k, ∃ d ∈ D, colv M d = colv M k) := by
  classical
  let I : Finset (ZMod 7 → K) := Finset.univ.image (colv M)
  have hI : I.card = 6 := by
    have h6' := h6
    unfold numCols at h6'
    convert h6' using 2
    simp only [I]
    congr 1
  let g : (ZMod 7 → K) → ZMod 7 := fun x =>
    if x = colv M c then c else if hx : ∃ k, colv M k = x then hx.choose else c
  have hg : ∀ x ∈ I, colv M (g x) = x := by
    intro x hx
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hx
    by_cases hxc : x = colv M c
    · simp only [g, hxc, ↓reduceIte]
    · have hex : ∃ k, colv M k = x := ⟨k, hk⟩
      simp only [g, hxc, ↓reduceIte, hex, ↓reduceDIte]
      exact hex.choose_spec
  have hgc : g (colv M c) = c := by simp [g]
  refine ⟨I.image g, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨colv M c, Finset.mem_image_of_mem _ (Finset.mem_univ c), hgc⟩
  · rw [Finset.card_image_of_injOn, hI]
    intro x hx y hy hxy
    rw [← hg x hx, ← hg y hy]
    exact congrArg (colv M) hxy
  · intro j hj j' hj' hne heq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj'
    rw [hg x hx, hg y hy] at heq
    exact hne (by rw [heq])
  · intro k
    refine ⟨g (colv M k), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
      hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩

/-- The tensors at the representatives span the same space as all tensors. -/
private lemma span_ptens_reps {D : Finset (ZMod 7)}
    (hcov : ∀ k, ∃ d ∈ D, colv M d = colv M k) :
    Submodule.span K (Set.range (ptens M)) =
      Submodule.span K (Set.range (fun j : D => ptens M j)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨d, hd, hdk⟩ := hcov k
    exact Submodule.subset_span ⟨⟨d, hd⟩, ptens_eq_of_colv_eq hdk⟩
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨j, rfl⟩

/-- A relation on the representatives that vanishes at one point vanishes everywhere. -/
private lemma rel_reps_zero_of_zero [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) {D : Finset (ZMod 7)} (hDcard : D.card = 6)
    (hD : ∀ j ∈ D, ∀ j' ∈ D, j ≠ j' → colv M j ≠ colv M j')
    (a : ZMod 7 → K) (ha : ∑ j ∈ D, a j • ptens M j = 0) {d : ZMod 7} (hd : d ∈ D)
    (had : a d = 0) : ∀ j ∈ D, a j = 0 := by
  classical
  have hrel : ∑ j ∈ D.erase d, a j • ptens M j = 0 := by
    rw [← Finset.add_sum_erase D _ hd, had, zero_smul, zero_add] at ha
    exact ha
  have hz := h.ptens_indep_of_card_le_five h3 h3' (D.erase d)
    (fun j hj j' hj' hne => hD j (Finset.mem_of_mem_erase hj) j' (Finset.mem_of_mem_erase hj') hne)
    (by rw [Finset.card_erase_of_mem hd, hDcard]) a hrel
  intro j hj
  by_cases hjd : j = d
  · rw [hjd]; exact had
  · exact hz j (Finset.mem_erase.mpr ⟨hjd, hj⟩)

/-- There is a nowhere-zero relation on the representatives (the multiplicity relation). -/
private lemma exists_rel_reps [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) {D : Finset (ZMod 7)} (hDcard : D.card = 6)
    (hD : ∀ j ∈ D, ∀ j' ∈ D, j ≠ j' → colv M j ≠ colv M j')
    (hcov : ∀ k, ∃ d ∈ D, colv M d = colv M k) :
    ∃ lam : ZMod 7 → K, ∑ j ∈ D, lam j • ptens M j = 0 ∧ ∀ j ∈ D, lam j ≠ 0 := by
  classical
  have hnli : ¬ LinearIndependent K (fun j : D => ptens M j) := by
    intro hli
    have h1 := finrank_span_eq_card hli
    rw [← span_ptens_reps hcov, h.finrank_span_ptens h3 h3', Fintype.card_coe, hDcard] at h1
    omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnli
  let lam : ZMod 7 → K := fun k => if hk : k ∈ D then g ⟨k, hk⟩ else 0
  have hlamrel : ∑ j ∈ D, lam j • ptens M j = 0 := by
    rw [← Finset.sum_coe_sort D]
    rw [← hg]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [lam, j.2]
  refine ⟨lam, hlamrel, ?_⟩
  intro j hj hj0
  have hall := rel_reps_zero_of_zero h h3 h3' hDcard hD lam hlamrel hj hj0
  apply hi0
  have := hall i0 i0.2
  simpa [lam, i0.2] using this

/-- Expansion of the tangent tensor on the representatives. -/
private lemma exists_tangent_rel_reps {D : Finset (ZMod 7)}
    (hcov : ∀ k, ∃ d ∈ D, colv M d = colv M k) {τ : Matrix (ZMod 7) (ZMod 7) K}
    (hτ : τ ∈ Submodule.span K (Set.range (ptens M))) :
    ∃ μ : ZMod 7 → K, τ + ∑ j ∈ D, μ j • ptens M j = 0 := by
  classical
  rw [span_ptens_reps hcov, Submodule.mem_span_range_iff_exists_fun] at hτ
  obtain ⟨g, hg⟩ := hτ
  refine ⟨fun k => if hk : k ∈ D then -g ⟨k, hk⟩ else 0, ?_⟩
  rw [← Finset.sum_coe_sort D, ← hg, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  simp [j.2]

/-- If the columns of a matrix include a given family of vectors, the span of the family has
dimension at most the rank of the matrix. -/
private lemma finrank_le_rank_of_cols {ι κ : Type*} [Fintype ι] (P : Matrix (ZMod 7) ι K)
    (f : κ → ZMod 7 → K) (hf : ∀ k, ∃ α, (fun i => P i α) = f k) :
    Module.finrank K (Submodule.span K (Set.range f)) ≤ P.rank := by
  rw [← Matrix.finrank_span_range_col]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  obtain ⟨α, hα⟩ := hf k
  exact ⟨α, hα⟩

/-- The local rank estimate of §1 (needed for the rows `q = 2, 3`): let `T` be three or four
distinct columns. Then the ranks of the submatrices on the two sides satisfy: if one side has rank
two, the other has rank `|T|`; both lie in `[2, 3]`. -/
private lemma local_ranks [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) (T : Finset (ZMod 7)) (hT2 : 2 ≤ T.card) (hT4 : T.card ≤ 4)
    (hdist : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv M j ≠ colv M j') :
    2 ≤ (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank ∧
    2 ≤ (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank ∧
    (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank ≤ 3 ∧
    (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank ≤ 3 ∧
    ((Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank = 2 →
      T.card ≤ (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank) ∧
    ((Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank = 2 →
      T.card ≤ (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank) := by
  classical
  obtain ⟨j1, hj1, j2, hj2, h12⟩ := Finset.one_lt_card.mp hT2
  have hd12 := hdist j1 hj1 j2 hj2 h12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine two_le_rank_of_two_cols _ ⟨j1, hj1⟩ ⟨j2, hj2⟩ (by simp [h.row0]) (by simp [h.row0]) ?_
    exact fun heq => hd12 heq
  · refine two_le_rank_of_two_cols _ ⟨j1, hj1⟩ ⟨j2, hj2⟩ (by simp [h.row0]) (by simp [h.row0]) ?_
    intro heq
    apply hd12
    funext i
    have := congrFun heq i
    simp only [Matrix.of_apply] at this
    simpa [colv] using inv_injective this
  · rw [← h3, ← finrank_colSpace M, ← Matrix.finrank_span_range_col]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(j : ZMod 7), rfl⟩
  · rw [← h3', ← finrank_icolSpace M, ← Matrix.finrank_span_range_col]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(j : ZMod 7), rfl⟩
  · intro hrk
    have hli := inv_cols_indep_local h T hdist hrk T (subset_refl T) hT4
    have h1 := finrank_span_eq_card hli
    rw [Fintype.card_coe] at h1
    rw [← Matrix.finrank_span_range_col]
    exact h1.symm.le
  · intro hrk
    have h' := h.toEinv
    have hdist' : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv (einv M) j ≠ colv (einv M) j' := by
      intro j hj j' hj' hne heq
      apply hdist j hj j' hj' hne
      funext i
      have := congrFun heq i
      simp only [colv, einv, Matrix.of_apply] at this
      exact inv_injective this
    have hrk' : (Matrix.of fun (i : ZMod 7) (j : T) => einv M i j).rank = 2 := by
      simpa [einv] using hrk
    have hli := inv_cols_indep_local h' T hdist' hrk' T (subset_refl T) hT4
    have heq : (fun j : T => icolv (einv M) j) = fun j : T => fun i => M i j := by
      funext j i
      simp [icolv, einv]
    rw [heq] at hli
    have h1 := finrank_span_eq_card hli
    rw [Fintype.card_coe] at h1
    rw [← Matrix.finrank_span_range_col]
    exact h1.symm.le

/-- The four cases `q = 0, 1, 2, 3` of the table: a relation
`τ + ∑_{j ∈ D} ν_j p_j = 0` involving the tangent tensor `τ = u ⊗ y_c + x_c ⊗ v` has at least four
nonzero coefficients on `D \ {c}`. -/
private lemma tangent_rel_two_zeros_false [CharP K 7] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) {D : Finset (ZMod 7)} {c : ZMod 7} (hcD : c ∈ D)
    (hD : ∀ j ∈ D, ∀ j' ∈ D, j ≠ j' → colv M j ≠ colv M j')
    {u v : ZMod 7 → K} (hpoint : ∀ i, u i * (M i c)⁻¹ + M i c * v i = 0)
    (hnt : ∀ t : K, u ≠ t • colv M c) (ν : ZMod 7 → K)
    (hν : vecMulVec u (icolv M c) + vecMulVec (colv M c) v + ∑ j ∈ D, ν j • ptens M j = 0)
    (hDcard : D.card = 6) {j₁ j₂ : ZMod 7} (hj₁ : j₁ ∈ D.erase c) (hj₂ : j₂ ∈ D.erase c)
    (h12 : j₁ ≠ j₂) (hν₁ : ν j₁ = 0) (hν₂ : ν j₂ = 0) : False := by
  classical
  set Q := (D.erase c).filter (fun j => ν j ≠ 0) with hQ
  have hlt : Q.card ≤ 3 := by
    have hsub : Q ⊆ ((D.erase c).erase j₁).erase j₂ := by
      intro l hl
      obtain ⟨hlD, hl0⟩ := Finset.mem_filter.mp hl
      refine Finset.mem_erase.mpr ⟨fun h' => hl0 (h' ▸ hν₂), Finset.mem_erase.mpr
        ⟨fun h' => hl0 (h' ▸ hν₁), hlD⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h12, hj₂⟩),
      Finset.card_erase_of_mem hj₁, Finset.card_erase_of_mem hcD, hDcard] at hc
    omega
  have hQD : Q ⊆ D := fun j hj => Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1
  have hcQ : c ∉ Q := fun hc => (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1 rfl
  have hνQ : ∀ l ∈ Q, ν l ≠ 0 := fun l hl => (Finset.mem_filter.mp hl).2
  let X' : Matrix (ZMod 7) (Fin 2 ⊕ Q) K :=
    Matrix.of fun i α => Sum.elim ![u i + ν c * M i c, M i c] (fun l : Q => M i l) α
  let Y' : Matrix (ZMod 7) (Fin 2 ⊕ Q) K :=
    Matrix.of fun i α => Sum.elim ![(M i c)⁻¹, v i] (fun l : Q => (M i l)⁻¹) α
  let w : Fin 2 ⊕ Q → K := Sum.elim (fun _ => 1) (fun l => ν l)
  have hB : Matrix.diagonal w * Y'ᵀ = Matrix.of fun α i' => w α * Y' i' α := by
    ext α i'
    rw [Matrix.diagonal_mul]
    rfl
  have hmul : X' * (Matrix.diagonal w * Y'ᵀ) = 0 := by
    rw [hB]
    ext i i'
    have hentry := congrFun (congrFun hν i) i'
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, ptens, colv, icolv, Matrix.zero_apply] at hentry
    rw [← Finset.add_sum_erase D _ hcD,
      ← Finset.sum_filter_of_ne (p := fun j => ν j ≠ 0)
        (fun j _ hj => left_ne_zero_of_mul hj), ← hQ, ← Finset.sum_coe_sort Q] at hentry
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, w, X', Y', Matrix.zero_apply]
    have hsum : ∑ l : Q, M i l * (ν l * (M i' l)⁻¹) = ∑ l : Q, ν l * (M i l * (M i' l)⁻¹) :=
      Finset.sum_congr rfl (fun l _ => by ring)
    rw [hsum]
    linear_combination hentry
  have hdet : IsUnit (Matrix.diagonal w).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro α _
    rcases α with α | l
    · simp [w]
    · simpa [w] using hνQ l l.2
  have hrk : X'.rank + Y'.rank ≤ 2 + Q.card := by
    have h1 := rank_add_rank_le_of_mul_eq_zero X' _ hmul
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet, Matrix.rank_transpose] at h1
    simpa [Fintype.card_sum] using h1
  have hc0 : M 0 c = 1 := h.row0 c
  -- `x_c` and `u + ν_c x_c` are independent
  have hX2 : 2 ≤ X'.rank := by
    have hli : LinearIndependent K ![u + ν c • colv M c, colv M c] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases hs : s = 0
      · subst hs
        refine ⟨rfl, ?_⟩
        have := congrFun hst 0
        simpa [colv, hc0] using this
      · exfalso
        apply hnt (-(s * ν c + t) / s)
        funext i
        have := congrFun hst i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, colv] at this ⊢
        rw [div_mul_eq_mul_div, eq_div_iff hs]
        linear_combination this
    have h1 := finrank_le_rank_of_cols X' ![u + ν c • colv M c, colv M c] (by
      intro k
      fin_cases k
      · exact ⟨Sum.inl 0, by funext i; simp [X', colv]⟩
      · exact ⟨Sum.inl 1, by funext i; simp [X', colv]⟩)
    rw [finrank_span_eq_card hli] at h1
    simpa using h1
  -- `y_c` and `v` are independent
  have hY2 : 2 ≤ Y'.rank := by
    have hli : LinearIndependent K ![icolv M c, v] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases ht : t = 0
      · subst ht
        refine ⟨?_, rfl⟩
        have := congrFun hst 0
        simpa [icolv, hc0] using this
      · exfalso
        apply hnt (s / t)
        funext i
        have h1 := congrFun hst i
        have h2 := hpoint i
        have hne : M i c ≠ 0 := h.ne_zero i c
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, icolv, colv] at h1 ⊢
        have hy : M i c * (M i c)⁻¹ = 1 := mul_inv_cancel₀ hne
        rw [div_mul_eq_mul_div, eq_div_iff ht]
        linear_combination M i c * t * h2 - M i c * M i c * h1 - (t * u i - s * M i c) * hy
    have h1 := finrank_le_rank_of_cols Y' ![icolv M c, v] (by
      intro k
      fin_cases k
      · exact ⟨Sum.inl 0, by funext i; simp [Y', icolv]⟩
      · exact ⟨Sum.inl 1, by funext i; simp [Y']⟩)
    rw [finrank_span_eq_card hli] at h1
    simpa using h1
  by_cases hq1 : Q.card ≤ 1
  · omega
  -- `q = 2, 3`: use `T = {c} ∪ Q`
  set T := insert c Q with hTdef
  have hTcard : T.card = Q.card + 1 := Finset.card_insert_of_notMem hcQ
  have hTD : T ⊆ D := Finset.insert_subset hcD hQD
  have hdistT : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → colv M j ≠ colv M j' :=
    fun j hj j' hj' hne => hD j (hTD hj) j' (hTD hj') hne
  obtain ⟨hPX2, hPY2, hPX3, hPY3, hPXY, hPYX⟩ :=
    local_ranks h h3 h3' T (by omega) (by omega) hdistT
  have hPX : (Matrix.of fun (i : ZMod 7) (j : T) => M i j).rank ≤ X'.rank := by
    rw [← Matrix.finrank_span_range_col]
    apply finrank_le_rank_of_cols
    intro j
    by_cases hjc : (j : ZMod 7) = c
    · exact ⟨Sum.inl 1, by funext i; simp [X', hjc]⟩
    · have hjQ : (j : ZMod 7) ∈ Q := by
        rcases Finset.mem_insert.mp j.2 with h' | h'
        · exact absurd h' hjc
        · exact h'
      exact ⟨Sum.inr ⟨j, hjQ⟩, by funext i; simp [X']⟩
  have hPY : (Matrix.of fun (i : ZMod 7) (j : T) => (M i j)⁻¹).rank ≤ Y'.rank := by
    rw [← Matrix.finrank_span_range_col]
    apply finrank_le_rank_of_cols
    intro j
    by_cases hjc : (j : ZMod 7) = c
    · exact ⟨Sum.inl 0, by funext i; simp [Y', hjc]⟩
    · have hjQ : (j : ZMod 7) ∈ Q := by
        rcases Finset.mem_insert.mp j.2 with h' | h'
        · exact absurd h' hjc
        · exact h'
      exact ⟨Sum.inr ⟨j, hjQ⟩, by funext i; simp [Y']⟩
  omega


/-- Equal columns have equal inverse columns. -/
private lemma icolv_eq_of_colv_eq {j j' : ZMod 7} (hjj : colv M j = colv M j') :
    icolv M j = icolv M j' := by
  funext i
  have := congrFun hjj i
  simp only [colv] at this
  simp [icolv, this]

/-- §4, the case of one double point: with six columns, no column has a nontrivial tangent
direction. -/
theorem ResHad.noTangent_of_33 [CharP K 7] [IsAlgClosed K] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) (h6 : numCols M = 6) (c : ZMod 7) :
    NoTangent M c := by
  classical
  intro u v ht
  have hτ := h.tangent_mem_span h3 h3' ht
  rcases ht with ⟨hu, hv, hpoint⟩
  by_contra hnt0
  have hnt : ∀ t : K, u ≠ t • colv M c := fun t ht => hnt0 ⟨t, ht⟩
  obtain ⟨D, hcD, hDcard, hD, hcov⟩ := exists_reps h6 c
  obtain ⟨lam, hlamrel, hlam0⟩ := exists_rel_reps h h3 h3' hDcard hD hcov
  obtain ⟨μ0, hμ0⟩ := exists_tangent_rel_reps hcov hτ
  set S := D.erase c with hSdef
  have hSD : ∀ j ∈ S, j ∈ D := fun j hj => Finset.mem_of_mem_erase hj
  have hScard : S.card = 5 := by rw [Finset.card_erase_of_mem hcD, hDcard]
  -- add a suitable multiple of `λ` so that `μ` is nonzero at the five simple points
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (S.image (fun j => -μ0 j / lam j))
  set μ : ZMod 7 → K := fun j => μ0 j + s * lam j with hμdef
  set τ := vecMulVec u (icolv M c) + vecMulVec (colv M c) v with hτdef
  have hμrel : τ + ∑ j ∈ D, μ j • ptens M j = 0 := by
    have hsplit : ∑ j ∈ D, μ j • ptens M j =
        ∑ j ∈ D, μ0 j • ptens M j + s • ∑ j ∈ D, lam j • ptens M j := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hμdef, add_smul, mul_smul]
    rw [hsplit, hlamrel, smul_zero, add_zero]
    exact hμ0
  have hμne : ∀ j ∈ S, μ j ≠ 0 := by
    intro j hj h0
    apply hs
    refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
    have hl := hlam0 j (hSD j hj)
    rw [div_eq_iff hl]
    have h0' : μ0 j + s * lam j = 0 := h0
    linear_combination -h0'
  -- the `λ_j / μ_j` are pairwise distinct at the five simple points (the four cases `q ≤ 3` of
  -- the table)
  have hinj : ∀ j ∈ S, ∀ k ∈ S, lam j / μ j = lam k / μ k → j = k := by
    intro j hj k hk hjk
    by_contra hne
    have hlj := hlam0 j (hSD j hj)
    have hlk := hlam0 k (hSD k hk)
    have hμj := hμne j hj
    have hμk := hμne k hk
    set t := μ j / lam j with htdef
    let ν : ZMod 7 → K := fun i => μ i - t * lam i
    have hνrel : τ + ∑ i ∈ D, ν i • ptens M i = 0 := by
      have hsplit : ∑ i ∈ D, ν i • ptens M i =
          ∑ i ∈ D, μ i • ptens M i - t • ∑ i ∈ D, lam i • ptens M i := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [ν]
        rw [sub_smul, mul_smul]
      rw [hsplit, hlamrel, smul_zero, sub_zero]
      exact hμrel
    have hνj : ν j = 0 := by
      simp only [ν, htdef]
      rw [div_mul_cancel₀ _ hlj, sub_self]
    have hνk : ν k = 0 := by
      simp only [ν, htdef]
      rw [div_eq_div_iff hμj hμk] at hjk
      rw [div_mul_eq_mul_div, sub_eq_zero, eq_div_iff hlj]
      linear_combination hjk
    exact tangent_rel_two_zeros_false h h3 h3' hcD hD hpoint hnt ν hνrel hDcard hj hk hne
      hνj hνk
  -- the algebra `A = K[ε]/(ε²) × K⁵`
  let e : ZMod 7 ≃ Fin 7 := Fintype.equivFinOfCardEq (ZMod.card 7)
  let Xz : ZMod 7 → DualNumber K × (S → K) := fun i =>
    (TrivSqZeroExt.inl (M i c) + TrivSqZeroExt.inr (u i), fun j => M i j)
  let Yz : ZMod 7 → DualNumber K × (S → K) := fun i =>
    (TrivSqZeroExt.inl (M i c)⁻¹ + TrivSqZeroExt.inr (v i), fun j => (M i j)⁻¹)
  let tS : S → K := fun j => lam j / μ j
  have hScard' : Fintype.card S = 5 := by rw [Fintype.card_coe, hScard]
  have ht0 : ∀ j : S, tS j ≠ 0 := fun j => div_ne_zero (hlam0 j (hSD j j.2)) (hμne j j.2)
  have htinj : Function.Injective tS := fun j k hjk => Subtype.ext (hinj j j.2 k k.2 hjk)
  obtain ⟨hT, hspan⟩ := daT_basis hScard' (lam c) (hlam0 c hcD) tS ht0 htinj
  have hμA := daMu_nondeg (μ c) (fun j : S => μ j) (fun j => hμne j j.2)
  -- coordinate functions
  let colsX : Fin 2 ⊕ S → ZMod 7 → K := Sum.elim ![colv M c, u] (fun j => colv M j)
  let colsY : Fin 2 ⊕ S → ZMod 7 → K := Sum.elim ![icolv M c, v] (fun j => icolv M j)
  have hXc : ∀ α, (fun i => daCoord K S (Xz i) α) = colsX α := by
    intro α
    funext i
    rcases α with α | j
    · fin_cases α <;> simp [daCoord_apply, Xz, colsX, colv]
    · simp [daCoord_apply, Xz, colsX, colv]
  have hYc : ∀ α, (fun i => daCoord K S (Yz i) α) = colsY α := by
    intro α
    funext i
    rcases α with α | j
    · fin_cases α <;> simp [daCoord_apply, Yz, colsY, icolv]
    · simp [daCoord_apply, Yz, colsY, icolv]
  have hcolsX : ∀ α, colsX α ∈ colSpace M := by
    intro α
    rcases α with α | j
    · fin_cases α
      · exact Submodule.subset_span ⟨c, rfl⟩
      · exact hu
    · exact Submodule.subset_span ⟨j, rfl⟩
  have hcolsY : ∀ α, colsY α ∈ icolSpace M := by
    intro α
    rcases α with α | j
    · fin_cases α
      · exact Submodule.subset_span ⟨c, rfl⟩
      · exact hv
    · exact Submodule.subset_span ⟨j, rfl⟩
  have hcovX : ∀ k, ∃ α, colsX α = colv M k := by
    intro k
    obtain ⟨d, hd, hdk⟩ := hcov k
    by_cases hdc : d = c
    · subst hdc
      exact ⟨Sum.inl 0, by simpa [colsX] using hdk⟩
    · exact ⟨Sum.inr ⟨d, Finset.mem_erase.mpr ⟨hdc, hd⟩⟩, by simpa [colsX] using hdk⟩
  have hcovY : ∀ k, ∃ α, colsY α = icolv M k := by
    intro k
    obtain ⟨d, hd, hdk⟩ := hcov k
    by_cases hdc : d = c
    · subst hdc
      exact ⟨Sum.inl 0, by simpa [colsY] using icolv_eq_of_colv_eq hdk⟩
    · exact ⟨Sum.inr ⟨d, Finset.mem_erase.mpr ⟨hdc, hd⟩⟩,
        by simpa [colsY] using icolv_eq_of_colv_eq hdk⟩
  let X : Fin 7 → DualNumber K × (S → K) := fun i => Xz (e.symm i)
  let Y : Fin 7 → DualNumber K × (S → K) := fun i => Yz (e.symm i)
  have hXY : ∀ i, X i * Y i = 1 := by
    intro i
    have hne : ∀ j, M (e.symm i) j ≠ 0 := fun j => h.ne_zero _ j
    refine Prod.ext (TrivSqZeroExt.ext ?_ ?_) ?_
    · simp [X, Y, Xz, Yz, hne c]
    · have := hpoint (e.symm i)
      simp [X, Y, Xz, Yz, TrivSqZeroExt.snd_mul]
      linear_combination this
    · funext j
      simp [X, Y, Xz, Yz, hne j]
  have htensor : ∀ φ ψ : (DualNumber K × (S → K)) →ₗ[K] K,
      ∑ i, φ (X i) * ψ (Y i) = 0 := by
    intro φ ψ
    rw [Equiv.sum_comp e.symm (fun i => φ (Xz i) * ψ (Yz i))]
    exact tensor_of_coords (daCoord K S) Xz Yz (colSpace M) (icolSpace M)
      (fun α => by rw [hXc]; exact hcolsX α) (fun α => by rw [hYc]; exact hcolsY α)
      (colSpace_dot_icolSpace h) φ ψ
  have hU3 : Module.finrank K (Submodule.span K (Set.range X)) = 3 := by
    rw [show Set.range X = Set.range Xz from EquivLike.range_comp Xz e.symm]
    rw [finrank_span_eq_of_coords (daCoord K S) Xz (colSpace M)
      (fun α => by rw [hXc]; exact hcolsX α), finrank_colSpace, h3]
    rw [colSpace, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨α, hα⟩ := hcovX k
    exact Submodule.subset_span ⟨α, (hXc α).trans hα⟩
  have hV3 : Module.finrank K (Submodule.span K (Set.range Y)) = 3 := by
    rw [show Set.range Y = Set.range Yz from EquivLike.range_comp Yz e.symm]
    rw [finrank_span_eq_of_coords (daCoord K S) Yz (icolSpace M)
      (fun α => by rw [hYc]; exact hcolsY α), finrank_icolSpace, h3']
    rw [icolSpace, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨α, hα⟩ := hcovY k
    exact Submodule.subset_span ⟨α, (hYc α).trans hα⟩
  have hdir : ∃ s : Finset (Fin 7), s.card = 4 ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ r : K, X a ≠ r • X b := by
    obtain ⟨s4, hs4, hsdir⟩ := exists_four_nonproportional_rows h h3 h3' e
    refine ⟨s4, hs4, fun a ha b hb hab r hr => hsdir a ha b hb hab r ?_⟩
    funext k
    obtain ⟨α, hα⟩ := hcovX k
    have h1 := congrFun (congrArg (daCoord K S) hr) α
    rw [map_smul] at h1
    have ha' := congrFun (hXc α) (e.symm a)
    have hb' := congrFun (hXc α) (e.symm b)
    simp only [X, Pi.smul_apply, smul_eq_mul] at h1 ha' hb'
    rw [ha', hb', hα] at h1
    simpa [colv] using h1
  have hgen : ∀ i i', daMu (μ c) (fun j : S => μ j) (X i * Y i') = 0 ∧
      daMu (μ c) (fun j : S => μ j) (daT (lam c) tS * (X i * Y i')) = 0 := by
    intro i i'
    set a := e.symm i
    set b := e.symm i'
    have hp1 : TrivSqZeroExt.fst (X i * Y i').1 = M a c * (M b c)⁻¹ := by simp [X, Y, Xz, Yz, a, b]
    have hp2 : TrivSqZeroExt.snd (X i * Y i').1 = M a c * v b + u a * (M b c)⁻¹ := by
      simp [X, Y, Xz, Yz, a, b, TrivSqZeroExt.snd_mul]
    have hp3 : ∀ j : S, (X i * Y i').2 j = M a j * (M b j)⁻¹ := by
      intro j
      simp [X, Y, Xz, Yz, a, b]
    constructor
    · have hentry := congrFun (congrFun hμrel a) b
      simp only [hτdef, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, ptens, colv, icolv, Matrix.zero_apply] at hentry
      rw [← Finset.add_sum_erase D _ hcD, ← hSdef, ← Finset.sum_coe_sort S] at hentry
      rw [daMu_apply, hp1, hp2]
      simp only [hp3]
      linear_combination hentry
    · have hentry := congrFun (congrFun hlamrel a) b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ptens, colv, icolv,
        Matrix.vecMulVec_apply, Matrix.zero_apply] at hentry
      rw [← Finset.add_sum_erase D _ hcD, ← hSdef, ← Finset.sum_coe_sort S] at hentry
      rw [daMu_T_mul, hp1]
      simp only [hp3]
      have hsum : ∑ j : S, μ j * (tS j * (M a j * (M b j)⁻¹)) =
          ∑ j : S, lam j * (M a j * (M b j)⁻¹) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [tS]
        field_simp [hμne j j.2]
      rw [hsum]
      linear_combination hentry
  exact obstruction_of_generators (daT (lam c) tS) hT hspan (daMu (μ c) (fun j : S => μ j)) hμA
    X Y hXY htensor hdir hU3 hV3 hgen

/-- In the case three plus three there are exactly six distinct columns. -/
theorem ResHad.numCols_eq_six_of_33 [CharP K 7] [IsAlgClosed K] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) : numCols M = 6 := by
  have hJ : M ≠ allOnes := by
    intro hJ
    have := (h.rank_le_one_iff).2 hJ
    omega
  have h1 := h.rank_add_le_numCols hJ
  have h2 := numCols_le_seven M
  have h3'' := h.numCols_ne_seven_of_33 h3 h3'
  omega

end MUB7
