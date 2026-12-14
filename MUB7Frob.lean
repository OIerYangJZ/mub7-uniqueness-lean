import Mathlib

/-!
# Quadratic polynomials with vanishing product derivative in characteristic seven

This is the core of §2 of `notes/unit-pair.md`.
Let `k` be an algebraically closed field of characteristic 7 and let `f₁,…,f₇` be nonzero
polynomials of degree at most two with `(∏ fᵢ)' = 0`. Then `∏ fᵢ = q⁷` with `q` of degree at most
two, and each `fᵢ` divides `q⁷`. Hence every `fᵢ` has the form `c·ℓ₁ᵃℓ₂ᵇ`, where `ℓ₁, ℓ₂` are the
linear factors of `q` (including a "root at infinity", i.e. a drop in degree), and at most three
of the `fᵢ` are pairwise non-proportional.
-/

open Polynomial

namespace MUB7

lemma add_pow_seven {R : Type*} [CommRing R] (h7 : (7 : R) = 0) (x y : R) :
    (x + y) ^ 7 = x ^ 7 + y ^ 7 := by
  have key : (x + y) ^ 7 = x ^ 7 + y ^ 7 +
      (7 : R) * (x ^ 6 * y + 3 * x ^ 5 * y ^ 2 + 5 * x ^ 4 * y ^ 3 +
        5 * x ^ 3 * y ^ 4 + 3 * x ^ 2 * y ^ 5 + x * y ^ 6) := by ring
  rw [key, h7, zero_mul, add_zero]

lemma exists_pow_seven_eq {k : Type*} [Field k] [IsAlgClosed k] (a : k) :
    ∃ b : k, b ^ 7 = a := by
  have hc : (X ^ 7 - C a : k[X]).coeff 7 ≠ 0 := by
    simp [coeff_X_pow]
  have hpos : 0 < (X ^ 7 - C a : k[X]).natDegree :=
    lt_of_lt_of_le (by omega : (0 : ℕ) < 7) (le_natDegree_of_ne_zero hc)
  have hdeg : (X ^ 7 - C a : k[X]).degree ≠ 0 :=
    ne_of_gt (natDegree_pos_iff_degree_pos.mp hpos)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (X ^ 7 - C a) hdeg
  refine ⟨b, ?_⟩
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hb
  exact hb

lemma exists_pow_seven_of_derivative_eq_zero {k : Type*} [Field k] [IsAlgClosed k]
    [CharP k 7] (P : k[X]) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ 14)
    (hder : derivative P = 0) :
    ∃ q : k[X], q ≠ 0 ∧ q.natDegree ≤ 2 ∧ P = q ^ 7 := by
  have h7k : (7 : k) = 0 := by
    simpa using (CharP.cast_eq_zero k 7)
  have h7X : (7 : k[X]) = 0 := by
    have h1 : (7 : k[X]) = C (1 : k) + C 1 + C 1 + C 1 + C 1 + C 1 + C 1 := by
      simp only [map_one]; ring
    have h2 : C (1 : k) + C 1 + C 1 + C 1 + C 1 + C 1 + C 1 = C (7 : k) := by
      have : (7 : k) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
      rw [this]; simp only [map_add]
    rw [h1, h2, h7k, map_zero]
  have hcoeff_zero : ∀ m : ℕ, m ≠ 0 → m ≠ 7 → m ≠ 14 → P.coeff m = 0 := by
    intro m hm0 hm7 hm14
    by_cases hgt : 14 < m
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg hgt)
    · cases m with
      | zero => exact absurd rfl hm0
      | succ n =>
        have hcd : P.coeff (n + 1) * ((n + 1 : ℕ) : k) = 0 := by
          have h0 : (derivative P).coeff n = 0 := by rw [hder, coeff_zero]
          simpa [coeff_derivative] using h0
        rcases mul_eq_zero.mp hcd with hpm | hcast
        · exact hpm
        · exfalso
          have hdvd : 7 ∣ (n + 1) := (CharP.cast_eq_zero_iff k 7 (n + 1)).mp hcast
          rcases hdvd with ⟨d, hd⟩
          omega
  have hP_eq : P = C (P.coeff 0) + C (P.coeff 7) * X ^ 7 + C (P.coeff 14) * X ^ 14 := by
    ext m
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
    by_cases h0 : m = 0
    · subst h0; simp
    by_cases h7 : m = 7
    · subst h7; simp
    by_cases h14 : m = 14
    · subst h14; simp
    rw [hcoeff_zero m h0 h7 h14]
    simp [h0, h7, h14]
  obtain ⟨b₀, hb₀⟩ := exists_pow_seven_eq (P.coeff 0)
  obtain ⟨b₁, hb₁⟩ := exists_pow_seven_eq (P.coeff 7)
  obtain ⟨b₂, hb₂⟩ := exists_pow_seven_eq (P.coeff 14)
  let q : k[X] := C b₀ + C b₁ * X + C b₂ * X ^ 2
  have hq_deg : q.natDegree ≤ 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h2 : n ≠ 2 := by omega
    simp [q, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, h0, h1, h2]
  have hPq : P = q ^ 7 := by
    have step1 : q ^ 7 = (C b₀ + C b₁ * X) ^ 7 + (C b₂ * X ^ 2) ^ 7 :=
      add_pow_seven h7X (C b₀ + C b₁ * X) (C b₂ * X ^ 2)
    have step2 : (C b₀ + C b₁ * X) ^ 7 = (C b₀) ^ 7 + (C b₁ * X) ^ 7 :=
      add_pow_seven h7X (C b₀) (C b₁ * X)
    have term0 : (C b₀ : k[X]) ^ 7 = C (P.coeff 0) := by
      rw [← map_pow, hb₀]
    have term1 : (C b₁ * X : k[X]) ^ 7 = C (P.coeff 7) * X ^ 7 := by
      rw [mul_pow, ← map_pow, hb₁]
    have term2 : (C b₂ * X ^ 2 : k[X]) ^ 7 = C (P.coeff 14) * X ^ 14 := by
      have hX : ((X : k[X]) ^ 2) ^ 7 = X ^ 14 := by ring
      rw [mul_pow, ← map_pow, hb₂, hX]
    rw [hP_eq, step1, step2, term0, term1, term2]
  have hq0 : q ≠ 0 := by
    intro hq0
    apply hP0
    have hz : (0 : k[X]) ^ 7 = 0 := by ring
    rw [hPq, hq0, hz]
  exact ⟨q, hq0, hq_deg, hPq⟩

lemma factor_natDegree_zero {k : Type*} [Field k] {p : k[X]}
    (hp0 : p ≠ 0) (hd : p.natDegree = 0) :
    ∃ c : k, c ≠ 0 ∧ p = C c := by
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
  refine ⟨p.coeff 0, ?_, hC⟩
  intro hc0
  apply hp0
  rw [hC, hc0, map_zero]

lemma factor_natDegree_one {k : Type*} [Field k] [IsAlgClosed k] {p : k[X]}
    (hp0 : p ≠ 0) (hd : p.natDegree = 1) :
    ∃ (c r : k), c ≠ 0 ∧ p = C c * (X - C r) := by
  have hpos : 0 < p.natDegree := by omega
  have hdeg : p.degree ≠ 0 := ne_of_gt (natDegree_pos_iff_degree_pos.mp hpos)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr hr
  have hXr0 : (X - C r : k[X]) ≠ 0 := by
    intro h; apply hp0; rw [hu, h, zero_mul]
  have hu0 : u ≠ 0 := by
    intro h; apply hp0; rw [hu, h, mul_zero]
  have hmul_deg : p.natDegree = (X - C r).natDegree + u.natDegree := by
    rw [hu, natDegree_mul hXr0 hu0]
  rw [hd, natDegree_X_sub_C] at hmul_deg
  have hud : u.natDegree = 0 := by omega
  obtain ⟨c, hc0, huc⟩ := factor_natDegree_zero hu0 hud
  refine ⟨c, r, hc0, ?_⟩
  rw [hu, huc, mul_comm]

lemma factor_natDegree_two {k : Type*} [Field k] [IsAlgClosed k] {p : k[X]}
    (hp0 : p ≠ 0) (hd : p.natDegree = 2) :
    ∃ (c r₁ r₂ : k), c ≠ 0 ∧ p = C c * ((X - C r₁) * (X - C r₂)) := by
  have hpos : 0 < p.natDegree := by omega
  have hdeg : p.degree ≠ 0 := ne_of_gt (natDegree_pos_iff_degree_pos.mp hpos)
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root p hdeg
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr hr₁
  have hXr0 : (X - C r₁ : k[X]) ≠ 0 := by
    intro h; apply hp0; rw [hu, h, zero_mul]
  have hu0 : u ≠ 0 := by
    intro h; apply hp0; rw [hu, h, mul_zero]
  have hmul_deg : p.natDegree = (X - C r₁).natDegree + u.natDegree := by
    rw [hu, natDegree_mul hXr0 hu0]
  rw [hd, natDegree_X_sub_C] at hmul_deg
  have hud : u.natDegree = 1 := by omega
  obtain ⟨c, r₂, hc0, huc⟩ := factor_natDegree_one hu0 hud
  refine ⟨c, r₁, r₂, hc0, ?_⟩
  rw [hu, huc]
  ring

lemma root_of_dvd_pow_seven {k : Type*} [Field k] {p q : k[X]} {x : k}
    (hdvd : p ∣ q ^ 7) (hx : p.eval x = 0) : q.eval x = 0 := by
  obtain ⟨u, hu⟩ := hdvd
  have h1 : (q ^ 7).eval x = 0 := by
    rw [hu, eval_mul, hx, zero_mul]
  rw [eval_pow] at h1
  have hy :
      q.eval x * (q.eval x * (q.eval x * (q.eval x * (q.eval x * (q.eval x * q.eval x))))) = 0 := by
    calc q.eval x * (q.eval x * (q.eval x * (q.eval x * (q.eval x * (q.eval x * q.eval x)))))
        = q.eval x ^ 7 := by ring
      _ = 0 := h1
  rcases mul_eq_zero.mp hy with h | hy
  · exact h
  rcases mul_eq_zero.mp hy with h | hy
  · exact h
  rcases mul_eq_zero.mp hy with h | hy
  · exact h
  rcases mul_eq_zero.mp hy with h | hy
  · exact h
  rcases mul_eq_zero.mp hy with h | hy
  · exact h
  rcases mul_eq_zero.mp hy with h | hy
  · exact h
  · exact hy

lemma card_le_three_of_three_classes {k : Type*} [Field k]
    (f : Fin 7 → k[X]) (s : Finset (Fin 7))
    (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c : k, f a ≠ C c * f b)
    (g : Fin 3 → k[X])
    (hfg : ∀ i : Fin 7, ∃ (t : Fin 3) (c : k), c ≠ 0 ∧ f i = C c * g t) :
    s.card ≤ 3 := by
  let cls : Fin 7 → Fin 3 := fun i => (hfg i).choose
  let coef : Fin 7 → k := fun i => (hfg i).choose_spec.choose
  have hcoef_ne : ∀ i, coef i ≠ 0 := fun i => (hfg i).choose_spec.choose_spec.1
  have hcoef_eq : ∀ i, f i = C (coef i) * g (cls i) := fun i => (hfg i).choose_spec.choose_spec.2
  have hinj : Set.InjOn cls (s : Set (Fin 7)) := by
    intro a ha b hb hcls
    rw [Finset.mem_coe] at ha hb
    by_contra hab
    apply hs a ha b hb hab (coef a / coef b)
    have hcancel : (coef a / coef b) * coef b = coef a := by
      have hb0 : coef b ≠ 0 := hcoef_ne b
      simp [hb0]
    rw [hcoef_eq a, hcoef_eq b, ← hcls, ← mul_assoc, ← map_mul C, hcancel]
  have hcard_eq : (s.image cls).card = s.card := Finset.card_image_of_injOn hinj
  have hcard_le : (s.image cls).card ≤ (Finset.univ : Finset (Fin 3)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [← hcard_eq]
  simpa using hcard_le

theorem card_le_three_of_derivative_prod_eq_zero {k : Type*} [Field k] [IsAlgClosed k]
    [CharP k 7] (f : Fin 7 → k[X]) (hf0 : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ 2)
    (hder : derivative (∏ i, f i) = 0) (s : Finset (Fin 7))
    (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c : k, f a ≠ C c * f b) :
    s.card ≤ 3 := by
  let P : k[X] := ∏ i, f i
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hf0 i)
  have hP_sum : P.natDegree = ∑ i, (f i).natDegree := by
    dsimp only [P]
    rw [natDegree_prod]
    exact fun i _ => hf0 i
  have hPdeg : P.natDegree ≤ 14 := by
    rw [hP_sum]
    calc ∑ i : Fin 7, (f i).natDegree ≤ ∑ _i : Fin 7, 2 :=
          Finset.sum_le_sum (fun i _ => hdeg i)
      _ = 14 := by simp
  obtain ⟨q, hq0, hqdeg, hPq⟩ := exists_pow_seven_of_derivative_eq_zero P hP0 hPdeg hder
  have hdvd : ∀ i : Fin 7, f i ∣ q ^ 7 := by
    intro i
    rw [← hPq]
    exact ⟨∏ j ∈ Finset.univ.erase i, f j,
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm⟩
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hq_cases : q.natDegree = 0 ∨ q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hq_cases with hq0_deg | hq1_deg | hq2_deg
  · obtain ⟨cq, hcq0, hq_eq⟩ := factor_natDegree_zero hq0 hq0_deg
    refine card_le_three_of_three_classes f s hs (fun _ => 1) ?_
    intro i
    have hfi_deg : (f i).natDegree = 0 := by
      by_contra hne
      have hpos : 0 < (f i).natDegree := by omega
      have hdfi : (f i).degree ≠ 0 := ne_of_gt (natDegree_pos_iff_degree_pos.mp hpos)
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f i) hdfi
      rw [IsRoot.def] at hx
      have hqx : q.eval x = 0 := root_of_dvd_pow_seven (hdvd i) hx
      rw [hq_eq, eval_C] at hqx
      exact hcq0 hqx
    obtain ⟨c, hc0, hfi_eq⟩ := factor_natDegree_zero (hf0 i) hfi_deg
    exact ⟨0, c, hc0, by rw [hfi_eq, mul_one]⟩
  · obtain ⟨cq, r, hcq0, hq_eq⟩ := factor_natDegree_one hq0 hq1_deg
    have hq_root : ∀ x : k, q.eval x = 0 → x = r := by
      intro x hqx
      rw [hq_eq, eval_mul, eval_C, eval_sub, eval_X, eval_C] at hqx
      rcases mul_eq_zero.mp hqx with h1 | h2
      · exact absurd h1 hcq0
      · exact sub_eq_zero.mp h2
    let g : Fin 3 → k[X] := fun t =>
      if t = 0 then 1
      else if t = 1 then X - C r
      else (X - C r) * (X - C r)
    refine card_le_three_of_three_classes f s hs g ?_
    intro i
    have hfi_cases : (f i).natDegree = 0 ∨ (f i).natDegree = 1 ∨ (f i).natDegree = 2 := by
      have := hdeg i; omega
    rcases hfi_cases with hd0 | hd1 | hd2
    · obtain ⟨c, hc0, hfi_eq⟩ := factor_natDegree_zero (hf0 i) hd0
      refine ⟨0, c, hc0, ?_⟩
      have hg0 : g 0 = 1 := by simp [g]
      rw [hg0, hfi_eq, mul_one]
    · obtain ⟨c, x, hc0, hfi_eq⟩ := factor_natDegree_one (hf0 i) hd1
      have hfx : (f i).eval x = 0 := by simp [hfi_eq]
      have hxr : x = r := hq_root x (root_of_dvd_pow_seven (hdvd i) hfx)
      refine ⟨1, c, hc0, ?_⟩
      have hg1 : g 1 = X - C r := by simp [g, h10]
      rw [hg1, hfi_eq, hxr]
    · obtain ⟨c, x₁, x₂, hc0, hfi_eq⟩ := factor_natDegree_two (hf0 i) hd2
      have hfx₁ : (f i).eval x₁ = 0 := by simp [hfi_eq]
      have hfx₂ : (f i).eval x₂ = 0 := by simp [hfi_eq]
      have hx₁r : x₁ = r := hq_root x₁ (root_of_dvd_pow_seven (hdvd i) hfx₁)
      have hx₂r : x₂ = r := hq_root x₂ (root_of_dvd_pow_seven (hdvd i) hfx₂)
      refine ⟨2, c, hc0, ?_⟩
      have hg2 : g 2 = (X - C r) * (X - C r) := by simp [g, h20, h21]
      rw [hg2, hfi_eq, hx₁r, hx₂r]
  · have hsum14 : ∑ i : Fin 7, (f i).natDegree = 14 := by
      calc ∑ i : Fin 7, (f i).natDegree = P.natDegree := hP_sum.symm
        _ = (q ^ 7).natDegree := by rw [hPq]
        _ = 7 * q.natDegree := by rw [natDegree_pow]
        _ = 14 := by simp [hq2_deg]
    have hfi_deg2 : ∀ i : Fin 7, (f i).natDegree = 2 := by
      intro i
      have hsplit : (f i).natDegree + ∑ j ∈ Finset.univ.erase i, (f j).natDegree = 14 := by
        rw [Finset.add_sum_erase Finset.univ (fun j => (f j).natDegree) (Finset.mem_univ i),
          hsum14]
      have hrest : ∑ j ∈ Finset.univ.erase i, (f j).natDegree ≤ 12 := by
        calc ∑ j ∈ Finset.univ.erase i, (f j).natDegree
            ≤ ∑ _j ∈ Finset.univ.erase i, 2 := Finset.sum_le_sum (fun j _ => hdeg j)
          _ = 12 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have hi_le : (f i).natDegree ≤ 2 := hdeg i
      omega
    obtain ⟨cq, r₁, r₂, hcq0, hq_eq⟩ := factor_natDegree_two hq0 hq2_deg
    have hq_root : ∀ x : k, q.eval x = 0 → x = r₁ ∨ x = r₂ := by
      intro x hqx
      simp only [hq_eq, eval_mul, eval_sub, eval_X, eval_C] at hqx
      rcases mul_eq_zero.mp hqx with h1 | h2
      · exact absurd h1 hcq0
      · rcases mul_eq_zero.mp h2 with h2a | h2b
        · exact Or.inl (sub_eq_zero.mp h2a)
        · exact Or.inr (sub_eq_zero.mp h2b)
    let g : Fin 3 → k[X] := fun t =>
      if t = 0 then (X - C r₁) * (X - C r₁)
      else if t = 1 then (X - C r₁) * (X - C r₂)
      else (X - C r₂) * (X - C r₂)
    refine card_le_three_of_three_classes f s hs g ?_
    intro i
    obtain ⟨c, x₁, x₂, hc0, hfi_eq⟩ := factor_natDegree_two (hf0 i) (hfi_deg2 i)
    have hfx₁ : (f i).eval x₁ = 0 := by simp [hfi_eq]
    have hfx₂ : (f i).eval x₂ = 0 := by simp [hfi_eq]
    have hx₁ : x₁ = r₁ ∨ x₁ = r₂ := hq_root x₁ (root_of_dvd_pow_seven (hdvd i) hfx₁)
    have hx₂ : x₂ = r₁ ∨ x₂ = r₂ := hq_root x₂ (root_of_dvd_pow_seven (hdvd i) hfx₂)
    rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
    · refine ⟨0, c, hc0, ?_⟩
      have hg0 : g 0 = (X - C r₁) * (X - C r₁) := by simp [g]
      rw [hg0, hfi_eq, hx₁, hx₂]
    · refine ⟨1, c, hc0, ?_⟩
      have hg1 : g 1 = (X - C r₁) * (X - C r₂) := by simp [g, h10]
      rw [hg1, hfi_eq, hx₁, hx₂]
    · refine ⟨1, c, hc0, ?_⟩
      have hg1 : g 1 = (X - C r₁) * (X - C r₂) := by simp [g, h10]
      rw [hg1, hfi_eq, hx₁, hx₂]
      ring
    · refine ⟨2, c, hc0, ?_⟩
      have hg2 : g 2 = (X - C r₂) * (X - C r₂) := by simp [g, h20, h21]
      rw [hg2, hfi_eq, hx₁, hx₂]

end MUB7
