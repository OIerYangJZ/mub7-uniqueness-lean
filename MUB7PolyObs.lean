import MUB7Frob

/-!
# §2 of the unit-pair theorem: a polynomial obstruction

Let `k` be an algebraically closed field of characteristic 7, `A` a `k`-algebra, and
`1, T, …, T⁶` a basis of `A` (i.e. `A ≅ k[T]/(P)` with `P` monic of degree seven, repeated roots
allowed). Suppose `Xᵢ Yᵢ = 1`, `∑ᵢ Xᵢ ⊗ Yᵢ = 0` (expressed as `∑ φ(Xᵢ) ψ(Yᵢ) = 0` for any two
linear functionals `φ, ψ`), and at least four of the `Xᵢ` are pairwise non-proportional. Then
there are no units `w, w'` with `Xᵢ = w fᵢ(T)`, `Yᵢ = w' gᵢ(T)`, `deg fᵢ ≤ 2`, `deg gᵢ ≤ 3`.

Proof: all `fᵢ gᵢ` equal the same nonzero polynomial `F`. The tensor relation gives
`∑ᵢ fᵢ(s) gᵢ(t) = 0`; differentiating in `s` and setting `s = t` gives `∑ᵢ fᵢ' gᵢ = 0`, and
multiplying by `∏ fⱼ` gives `(∏ fᵢ)' · F = 0`. By `MUB7Frob` there are then at most three
directions, a contradiction.
-/

open Polynomial

namespace MUB7

theorem poly_obstruction {k A : Type*} [Field k] [IsAlgClosed k] [CharP k 7]
    [CommRing A] [Algebra k A] (T : A)
    (hT : LinearIndependent k (fun n : Fin 7 => T ^ (n : ℕ)))
    (hspan : ⊤ ≤ Submodule.span k (Set.range (fun n : Fin 7 => T ^ (n : ℕ))))
    (X Y : Fin 7 → A) (hXY : ∀ i, X i * Y i = 1)
    (htensor : ∀ φ ψ : A →ₗ[k] k, ∑ i, φ (X i) * ψ (Y i) = 0)
    (hdir : ∃ s : Finset (Fin 7), s.card = 4 ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c : k, X a ≠ c • X b)
    (w w' : A) (hw : IsUnit w) (hw' : IsUnit w')
    (f g : Fin 7 → k[X]) (hf : ∀ i, (f i).natDegree ≤ 2) (hg : ∀ i, (g i).natDegree ≤ 3)
    (hXf : ∀ i, X i = w * aeval T (f i)) (hYg : ∀ i, Y i = w' * aeval T (g i)) : False := by
  classical
  let b : Module.Basis (Fin 7) k A := Module.Basis.mk hT hspan
  have hb : ∀ n, b n = T ^ (n : ℕ) := fun n => Module.Basis.mk_apply hT hspan n
  -- for polynomials of degree less than 7, the coordinates in the basis are the coefficients
  have repr_aeval : ∀ {p : k[X]}, p.natDegree < 7 → ∀ n : Fin 7,
      b.repr (aeval T p) n = p.coeff n := by
    intro p hp n
    rw [aeval_eq_sum_range' hp, Finset.sum_range]
    have : ∑ i : Fin 7, p.coeff i • T ^ (i : ℕ) = ∑ i : Fin 7, (fun i : Fin 7 => p.coeff i) i • b i := by
      simp [hb]
    rw [this, Module.Basis.repr_sum_self]
  -- evaluation is injective in degree less than 7
  have eval_inj : ∀ {p q : k[X]}, p.natDegree < 7 → q.natDegree < 7 →
      aeval T p = aeval T q → p = q := by
    intro p q hp hq h
    ext n
    by_cases hn : n < 7
    · have h1 := repr_aeval hp ⟨n, hn⟩
      have h2 := repr_aeval hq ⟨n, hn⟩
      simp only at h1 h2
      rw [← h1, ← h2, h]
    · push Not at hn
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  -- step 1: all fᵢ gᵢ coincide and are nonzero
  have hprod : ∀ i, aeval T (f i * g i) = ↑(hw.unit * hw'.unit)⁻¹ := by
    intro i
    have h := hXY i
    rw [hXf i, hYg i] at h
    rw [map_mul]
    apply Units.eq_inv_of_mul_eq_one_right
    simp only [Units.val_mul, IsUnit.unit_spec]
    rw [← h]
    ring
  have hdegfg : ∀ i, (f i * g i).natDegree < 7 := fun i =>
    natDegree_mul_le.trans_lt (by have := hf i; have := hg i; omega)
  have hFeq : ∀ i, f i * g i = f 0 * g 0 := fun i =>
    eval_inj (hdegfg i) (hdegfg 0) (by rw [hprod, hprod])
  have hone : (1 : A) ≠ 0 := by simpa using hT.ne_zero (0 : Fin 7)
  have : Nontrivial A := ⟨⟨1, 0, hone⟩⟩
  have hF0 : f 0 * g 0 ≠ 0 := by
    intro h0
    have h := hprod 0
    rw [h0, map_zero] at h
    exact (Units.ne_zero _) h.symm
  have hf0 : ∀ i, f i ≠ 0 := fun i h => hF0 (by rw [← hFeq i, h, zero_mul])
  -- step 2: the tensor relation gives the coefficient identity ∑ᵢ [sᵃ]fᵢ · [tᶜ]gᵢ = 0
  have hcoef : ∀ a c : ℕ, ∑ i, (f i).coeff a * (g i).coeff c = 0 := by
    intro a c
    by_cases ha : a < 7
    · by_cases hc : c < 7
      · let φ : A →ₗ[k] k := (b.coord ⟨a, ha⟩).comp (LinearMap.mulLeft k (↑hw.unit⁻¹ : A))
        let ψ : A →ₗ[k] k := (b.coord ⟨c, hc⟩).comp (LinearMap.mulLeft k (↑hw'.unit⁻¹ : A))
        have h := htensor φ ψ
        have e1 : ∀ i, φ (X i) = (f i).coeff a := by
          intro i
          simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, Module.Basis.coord_apply, hXf i]
          rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
          exact repr_aeval (by have := hf i; omega) ⟨a, ha⟩
        have e2 : ∀ i, ψ (Y i) = (g i).coeff c := by
          intro i
          simp only [ψ, LinearMap.comp_apply, LinearMap.mulLeft_apply, Module.Basis.coord_apply, hYg i]
          rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
          exact repr_aeval (by have := hg i; omega) ⟨c, hc⟩
        simpa [e1, e2] using h
      · refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [coeff_eq_zero_of_natDegree_lt (show (g i).natDegree < c by have := hg i; omega),
          mul_zero]
    · refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [coeff_eq_zero_of_natDegree_lt (show (f i).natDegree < a by have := hf i; omega),
        zero_mul]
  -- step 3: differentiate in s and set s = t, giving ∑ᵢ fᵢ' gᵢ = 0
  have hder : ∑ i, derivative (f i) * g i = 0 := by
    ext n
    rw [finsetSum_coeff, coeff_zero]
    simp_rw [coeff_mul, coeff_derivative]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    calc ∑ i, (f i).coeff (x.1 + 1) * ((x.1 : k) + 1) * (g i).coeff x.2
        = ((x.1 : k) + 1) * ∑ i, (f i).coeff (x.1 + 1) * (g i).coeff x.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [hcoef, mul_zero]
  -- step 4: (∏ fᵢ)' · F = (∏ fⱼ) · ∑ᵢ fᵢ' gᵢ = 0
  have hprodder : derivative (∏ i, f i) * (f 0 * g 0) = 0 := by
    rw [derivative_prod_finset, Finset.sum_mul]
    have e : ∀ i ∈ (Finset.univ : Finset (Fin 7)),
        (∏ j ∈ Finset.univ.erase i, f j) * derivative (f i) * (f 0 * g 0)
          = (∏ j, f j) * (derivative (f i) * g i) := by
      intro i hi
      rw [← hFeq i, ← Finset.prod_erase_mul _ _ hi]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hder, mul_zero]
  have hD : derivative (∏ i, f i) = 0 := (mul_eq_zero.mp hprodder).resolve_right hF0
  -- step 5: contradiction with the number of directions
  obtain ⟨s, hs4, hsdir⟩ := hdir
  have hs : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' → ∀ c : k, f a ≠ C c * f a' := by
    intro a ha a' ha' haa' c hc
    apply hsdir a ha a' ha' haa' c
    rw [hXf a, hXf a', hc, map_mul, aeval_C, Algebra.smul_def]
    ring
  have := card_le_three_of_derivative_prod_eq_zero f hf0 hf hD s hs
  omega

end MUB7
