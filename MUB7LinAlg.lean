import Mathlib

/-!
# General linear algebra for the unit-pair theorem (§1 of `notes/unit-pair.md`)
-/

open Matrix
open scoped BigOperators

namespace MUB7

private lemma mub7_natDegree_sum_le_of_forall_le {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) {n : ℕ}
    (h : ∀ i ∈ s, (f i).natDegree ≤ n) :
    (Finset.sum s f).natDegree ≤ n := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp
  | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      have ha_le : (f a).natDegree ≤ n := h a (Finset.mem_insert_self a s)
      have hs_le : (Finset.sum s f).natDegree ≤ n :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le ha_le hs_le)

private lemma mub7_natDegree_prod_le_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) :
    (Finset.prod s f).natDegree ≤ Finset.sum s (fun i => (f i).natDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      calc
        (f a * Finset.prod s f).natDegree
            ≤ (f a).natDegree + (Finset.prod s f).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (f a).natDegree + Finset.sum s (fun i => (f i).natDegree) := add_le_add le_rfl ih

private lemma mub7_natDegree_affine_le_one {K : Type*} [Semiring K] (a b : K) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X : Polynomial K).natDegree ≤ 1 := by
  have h1 : (Polynomial.C a : Polynomial K).natDegree ≤ 1 := by
    simp
  have h2 : (Polynomial.C b * Polynomial.X : Polynomial K).natDegree ≤ 1 := by
    calc
      (Polynomial.C b * Polynomial.X : Polynomial K).natDegree
          ≤ (Polynomial.C b : Polynomial K).natDegree +
              (Polynomial.X : Polynomial K).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := add_le_add (by simp) Polynomial.natDegree_X_le
      _ = 1 := by norm_num
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

private lemma mub7_affine_root {K : Type*} [Field K] (a b : K) (hb : b ≠ 0) :
    a + b * (-a / b) = 0 := by
  have h : b * (-a / b) = -a := by
    rw [div_eq_mul_inv, neg_mul, mul_neg, ← mul_assoc, mul_comm b a, mul_assoc,
      mul_inv_cancel₀ hb, mul_one]
  rw [h]
  ring

private lemma mub7_affine_common_root_proportional {K : Type*} [Field K]
    {a b a' b' r : K} (h1 : a + b * r = 0) (h2 : a' + b' * r = 0) :
    a * b' = a' * b := by
  have h : (a + b * r) * b' - (a' + b' * r) * b = 0 := by
    rw [h1, h2]
    ring
  have key : (a + b * r) * b' - (a' + b' * r) * b = a * b' - a' * b := by ring
  rw [key] at h
  exact sub_eq_zero.mp h

private lemma mub7_eval₂_finset_sum {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : S) (s : Finset ι) (g : ι → Polynomial R) :
    Polynomial.eval₂ f x (Finset.sum s g) =
      Finset.sum s (fun i => Polynomial.eval₂ f x (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval₂_add, ih]

private lemma mub7_eval₂_finset_prod {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : S) (s : Finset ι) (g : ι → Polynomial R) :
    Polynomial.eval₂ f x (Finset.prod s g) =
      Finset.prod s (fun i => Polynomial.eval₂ f x (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.eval₂_mul, ih]

/-- If `A * B = 0`, then `rank A + rank B ≤` the inner dimension. -/
theorem rank_add_rank_le_of_mul_eq_zero {K m n p : Type*} [Field K] [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] (A : Matrix m n K) (B : Matrix n p K) (h : A * B = 0) :
    A.rank + B.rank ≤ Fintype.card n := by
  classical
  simpa using Matrix.rank_add_rank_le_card_of_mul_eq_zero h

/-- Core of the rank-two case of §1: if the `L_i(z) = α_i + β_i z` are pairwise
non-proportional, the nodes `z_j` are distinct, and all `L_i(z_j) ≠ 0`, then the square matrix
`(1 / L_i(z_j))` is invertible. -/
theorem det_inv_affine_ne_zero {K : Type*} [Field K] {q : ℕ} (α β z : Fin q → K)
    (hz : Function.Injective z) (hL : ∀ i j, α i + β i * z j ≠ 0)
    (hprop : ∀ i i', i ≠ i' → α i * β i' ≠ α i' * β i) :
    (Matrix.of fun i j => (α i + β i * z j)⁻¹).det ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · subst q
    have hsub : (Matrix.of fun i j : Fin 0 => (α i + β i * z j)⁻¹) = 1 := by
      ext i j
      exact Fin.elim0 i
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  · intro hdet
    let M : Matrix (Fin q) (Fin q) K := Matrix.of fun i j => (α i + β i * z j)⁻¹
    have hdetM : M.det = 0 := by simpa [M] using hdet
    have hex : ∃ v : Fin q → K, v ≠ 0 ∧ v ᵥ* M = 0 :=
      Matrix.exists_vecMul_eq_zero_iff.mpr hdetM
    obtain ⟨c, hcne, hc⟩ := hex
    have hcz : ∀ j : Fin q, ∑ i, c i * (α i + β i * z j)⁻¹ = 0 := by
      intro j
      have h := congrFun hc j
      change (∑ i, c i * (α i + β i * z j)⁻¹) = 0 at h
      exact h
    let L : Fin q → Polynomial K := fun i =>
      Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X
    let P : Polynomial K :=
      ∑ i, Polynomial.C (c i) * Finset.prod (Finset.univ.erase i) (fun i' => L i')
    have hprod_erase : ∀ (i j : Fin q),
        (α i + β i * z j) *
            Finset.prod (Finset.univ.erase i) (fun i' => α i' + β i' * z j) =
          Finset.prod Finset.univ (fun i' => α i' + β i' * z j) := by
      intro i j
      calc
        (α i + β i * z j) *
            Finset.prod (Finset.univ.erase i) (fun i' => α i' + β i' * z j)
            = Finset.prod (insert i (Finset.univ.erase i))
                (fun i' => α i' + β i' * z j) := by
              rw [Finset.prod_insert (Finset.notMem_erase i Finset.univ)]
        _ = Finset.prod Finset.univ (fun i' => α i' + β i' * z j) := by
              rw [Finset.insert_erase (Finset.mem_univ i)]
    have hP_eval : ∀ x : K,
        P.eval x =
          ∑ i, c i * Finset.prod (Finset.univ.erase i) (fun i' => α i' + β i' * x) := by
      intro x
      change Polynomial.eval₂ (RingHom.id K) x
          (∑ i, Polynomial.C (c i) *
            Finset.prod (Finset.univ.erase i) (fun i' => L i')) =
          ∑ i, c i * Finset.prod (Finset.univ.erase i) (fun i' => α i' + β i' * x)
      have hsum := mub7_eval₂_finset_sum (R := K) (S := K) (f := RingHom.id K) (x := x)
        (s := (Finset.univ : Finset (Fin q)))
        (g := fun i => Polynomial.C (c i) *
          Finset.prod (Finset.univ.erase i) (fun i' => L i'))
      rw [hsum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hprod := mub7_eval₂_finset_prod (R := K) (S := K) (f := RingHom.id K) (x := x)
        (s := Finset.univ.erase i) (g := fun i' => L i')
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hprod]
      simp only [RingHom.id_apply]
      refine congrArg (fun t => c i * t) ?_
      refine Finset.prod_congr rfl ?_
      intro i' _
      simp [L, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
    have hPz : ∀ j : Fin q, P.eval (z j) = 0 := by
      intro j
      rw [hP_eval (z j)]
      have hterm : ∀ i : Fin q,
          c i * Finset.prod (Finset.univ.erase i) (fun i' => α i' + β i' * z j)
            = (c i * (α i + β i * z j)⁻¹) *
                Finset.prod Finset.univ (fun i' => α i' + β i' * z j) := by
        intro i
        have hAi : α i + β i * z j ≠ 0 := hL i j
        have hsplit : Finset.prod (Finset.univ.erase i)
              (fun i' => α i' + β i' * z j)
            = (α i + β i * z j)⁻¹ *
                Finset.prod Finset.univ (fun i' => α i' + β i' * z j) := by
          rw [← hprod_erase i j, ← mul_assoc, inv_mul_cancel₀ hAi, one_mul]
        rw [hsplit]
        ring
      calc
        (∑ i, c i * Finset.prod (Finset.univ.erase i) (fun i' => α i' + β i' * z j))
            = ∑ i, (c i * (α i + β i * z j)⁻¹) *
                Finset.prod Finset.univ (fun i' => α i' + β i' * z j) :=
              Finset.sum_congr rfl (fun i _ => hterm i)
        _ = (∑ i, c i * (α i + β i * z j)⁻¹) *
                Finset.prod Finset.univ (fun i' => α i' + β i' * z j) := by
              rw [Finset.sum_mul]
        _ = 0 := by rw [hcz j, zero_mul]
    have hdegL : ∀ i : Fin q, (L i).natDegree ≤ 1 := by
      intro i
      simpa [L] using mub7_natDegree_affine_le_one (α i) (β i)
    have hdegProd : ∀ i : Fin q,
        (Finset.prod (Finset.univ.erase i) (fun i' => L i')).natDegree ≤ q - 1 := by
      intro i
      have h1 : (Finset.prod (Finset.univ.erase i) (fun i' => L i')).natDegree
          ≤ Finset.sum (Finset.univ.erase i) (fun i' => (L i').natDegree) :=
        mub7_natDegree_prod_le_sum _ _
      have h2 : Finset.sum (Finset.univ.erase i) (fun i' => (L i').natDegree)
          ≤ Finset.sum (Finset.univ.erase i) (fun _ => 1) :=
        Finset.sum_le_sum (fun i' _ => hdegL i')
      have h3 : Finset.sum (Finset.univ.erase i) (fun _ => 1) =
          (Finset.univ.erase i).card := by simp
      have h4 : (Finset.univ.erase i).card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
      calc
        (Finset.prod (Finset.univ.erase i) (fun i' => L i')).natDegree
            ≤ Finset.sum (Finset.univ.erase i) (fun i' => (L i').natDegree) := h1
        _ ≤ Finset.sum (Finset.univ.erase i) (fun _ => 1) := h2
        _ = (Finset.univ.erase i).card := h3
        _ = q - 1 := h4
    have hdegP : P.natDegree ≤ q - 1 := by
      have hPunfold : P =
          ∑ i, Polynomial.C (c i) * Finset.prod (Finset.univ.erase i) (fun i' => L i') := rfl
      rw [hPunfold]
      refine mub7_natDegree_sum_le_of_forall_le Finset.univ
        (fun i => Polynomial.C (c i) * Finset.prod (Finset.univ.erase i) (fun i' => L i')) ?_
      intro i _
      calc
        (Polynomial.C (c i) * Finset.prod (Finset.univ.erase i) (fun i' => L i')).natDegree
            ≤ (Polynomial.C (c i)).natDegree +
                (Finset.prod (Finset.univ.erase i) (fun i' => L i')).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 0 + (q - 1) := add_le_add (by simp) (hdegProd i)
        _ = q - 1 := by simp
    have hcard : (Finset.univ.image z).card = q := by
      rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
    have hroots : ∀ x ∈ Finset.univ.image z, P.eval x = 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hPz j
    have hP0 : P = 0 := by
      by_contra hPne
      have hsub : Finset.univ.image z ⊆ P.roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        simpa [Polynomial.IsRoot] using hroots x hx
      have hle : q ≤ P.roots.card := by
        calc
          q = (Finset.univ.image z).card := hcard.symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      have hcardroots : P.roots.card ≤ P.natDegree := by
        have h := Polynomial.card_roots hPne
        rw [Polynomial.degree_eq_natDegree hPne] at h
        exact_mod_cast h
      have hdeg : P.natDegree < (Finset.univ.image z).card := by
        rw [hcard]
        omega
      omega
    have hc_beta_ne : ∀ i : Fin q, β i ≠ 0 → c i = 0 := by
      intro i hbi
      let r : K := -α i / β i
      have hroot : α i + β i * r = 0 := by
        dsimp [r]
        exact mub7_affine_root (α i) (β i) hbi
      have hPr : P.eval r = 0 := by
        rw [hP0]
        simp
      have hsingle :
          (∑ k : Fin q, c k * Finset.prod (Finset.univ.erase k)
              (fun k' => α k' + β k' * r))
            = c i * Finset.prod (Finset.univ.erase i) (fun k' => α k' + β k' * r) := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro k _ hki
          have hmem : i ∈ Finset.univ.erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩
          have hprod : Finset.prod (Finset.univ.erase k)
              (fun k' => α k' + β k' * r) = 0 :=
            Finset.prod_eq_zero hmem hroot
          simp [hprod]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hprod_ne : Finset.prod (Finset.univ.erase i)
          (fun k' => α k' + β k' * r) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        by_cases hbk : β k = 0
        · simpa [hbk] using hL k ⟨0, hq⟩
        · intro hzr
          have heq : α i * β k = α k * β i :=
            mub7_affine_common_root_proportional hroot hzr
          exact (hprop i k (Ne.symm hki)) heq
      have hmul : c i * Finset.prod (Finset.univ.erase i)
          (fun k' => α k' + β k' * r) = 0 := by
        rw [← hsingle, ← hP_eval r]
        exact hPr
      exact (mul_eq_zero.mp hmul).resolve_right hprod_ne
    by_cases hconst : ∃ i : Fin q, β i = 0
    · rcases hconst with ⟨i0, hi0⟩
      have hother : ∀ k : Fin q, k ≠ i0 → β k ≠ 0 := by
        intro k hk hbk
        have heq : α k * β i0 = α i0 * β k := by
          rw [hi0, hbk]
          ring
        exact (hprop k i0 hk) heq
      have hc_other : ∀ k : Fin q, k ≠ i0 → c k = 0 := by
        intro k hk
        exact hc_beta_ne k (hother k hk)
      let j0 : Fin q := ⟨0, hq⟩
      have hPeval0 : P.eval (z j0) =
          c i0 * Finset.prod (Finset.univ.erase i0) (fun k => α k + β k * z j0) := by
        rw [hP_eval (z j0)]
        refine Finset.sum_eq_single i0 ?_ ?_
        · intro k _ hki
          have hck : c k = 0 := hc_other k hki
          simp [hck]
        · intro hi
          exact absurd (Finset.mem_univ i0) hi
      have hprod_ne0 : Finset.prod (Finset.univ.erase i0)
          (fun k => α k + β k * z j0) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro k _
        exact hL k j0
      have hmul0 : c i0 * Finset.prod (Finset.univ.erase i0)
          (fun k => α k + β k * z j0) = 0 := by
        rw [← hPeval0]
        exact hPz j0
      have hci0 : c i0 = 0 := (mul_eq_zero.mp hmul0).resolve_right hprod_ne0
      have hc0 : c = 0 := by
        funext k
        by_cases hk : k = i0
        · rw [hk]
          exact hci0
        · exact hc_other k hk
      exact hcne hc0
    · have hc0 : c = 0 := by
        funext k
        exact hc_beta_ne k (by
          intro hbk
          exact hconst ⟨k, hbk⟩)
      exact hcne hc0

end MUB7
