import MUB7Defs
import MUB7Cp

/-!
# The standard set is a complete set of MUBs

This checks that the statement of the main theorem is not vacuous: `standard` satisfies all
conditions of `CompleteMUB`. The key step is the squared modulus of a quadratic Gauss sum:
`|∑ₓ ζ^{c x² + d x}|² = 7` for `c ≠ 0`.
-/

open Matrix

namespace MUB7

/-- Linear character sum: `∑ₓ ζ^{b x}` equals 7 if `b = 0` and 0 otherwise. -/
lemma sum_ω_mul (b : ZMod 7) :
    ∑ x : ZMod 7, ω (b * x) = if b = 0 then 7 else 0 := by
  have hp : AddChar.IsPrimitive ω := ZMod.isPrimitive_stdAddChar 7
  rw [show (∑ x : ZMod 7, ω (b * x)) = ∑ x : ZMod 7, ω (x * b) from
      Finset.sum_congr rfl (fun x _ => by rw [mul_comm]),
    AddChar.sum_mulShift b hp]
  simp [ZMod.card]

/-- Squared modulus of a quadratic Gauss sum: `|∑ₓ ζ^{c x² + d x}|² = 7` for `c ≠ 0`. -/
lemma normSq_quadSum (c d : ZMod 7) (hc : c ≠ 0) :
    Complex.normSq (∑ x : ZMod 7, ω (c * x ^ 2 + d * x)) = 7 := by
  have key : (∑ x : ZMod 7, ω (c * x ^ 2 + d * x)) *
      (starRingEnd ℂ) (∑ x : ZMod 7, ω (c * x ^ 2 + d * x)) = 7 := by
    rw [map_sum]
    simp_rw [← AddChar.map_neg_eq_conj]
    rw [Finset.sum_mul_sum]
    simp_rw [← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    -- for fixed `y`, substitute `x = t + y`
    have shift : ∀ y : ZMod 7,
        ∑ x : ZMod 7, ω (c * x ^ 2 + d * x + -(c * y ^ 2 + d * y)) =
          ∑ t : ZMod 7, ω (c * t ^ 2 + d * t) * ω ((2 * c * t) * y) := by
      intro y
      refine (Fintype.sum_equiv (Equiv.addRight y) _ _ (fun t => ?_)).symm
      rw [← AddChar.map_add_eq_mul, Equiv.coe_addRight]
      congr 1
      ring
    simp_rw [shift]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_ω_mul]
    have h2c : ∀ t : ZMod 7, 2 * c * t = 0 ↔ t = 0 := by
      intro t
      have h2 : (2 : ZMod 7) ≠ 0 := by decide
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' (mul_ne_zero h2 hc)
        · exact h'
      · rintro rfl
        simp
    simp_rw [h2c]
    simp
  have hm := Complex.mul_conj (∑ x : ZMod 7, ω (c * x ^ 2 + d * x))
  rw [key] at hm
  exact_mod_cast hm.symm

lemma r7_mul_r7 : r7 * r7 = 1 / 7 := by
  unfold r7
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  norm_num

lemma r7c_mul : (r7 : ℂ) * r7 = 1 / 7 := by
  rw [← Complex.ofReal_mul, r7_mul_r7]
  norm_num

/-- The Gram matrix of two quadratic-phase bases. -/
lemma gram_quad (a b j k : ZMod 7) :
    (star (quadBasis a) * quadBasis b) j k =
      (1 / 7 : ℂ) * ∑ x : ZMod 7, ω ((b - a) * x ^ 2 + (k - j) * x) := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.star_apply]
  simp only [quadBasis, Matrix.of_apply]
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    show (b - a) * x ^ 2 + (k - j) * x = -(a * x ^ 2 + j * x) + (b * x ^ 2 + k * x) by ring,
    AddChar.map_add_eq_mul ω (-(a * x ^ 2 + j * x)) (b * x ^ 2 + k * x), ← r7c_mul]
  ring

lemma quad_unitary (a : ZMod 7) : quadBasis a ∈ Matrix.unitaryGroup (ZMod 7) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j k
  rw [gram_quad, sub_self]
  simp only [zero_mul, zero_add]
  rw [sum_ω_mul, Matrix.one_apply]
  by_cases h : j = k
  · subst h
    norm_num
  · have hkj : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hkj]

lemma normSq_ω (u : ZMod 7) : Complex.normSq (ω u) = 1 := by
  rw [Complex.normSq_eq_norm_sq, AddChar.norm_apply]
  norm_num

lemma normSq_quadBasis (a x j : ZMod 7) : Complex.normSq (quadBasis a x j) = 1 / 7 := by
  simp only [quadBasis, Matrix.of_apply, Complex.normSq_mul, Complex.normSq_ofReal, normSq_ω,
    r7_mul_r7, mul_one]

lemma unbiased_one_quad (a : ZMod 7) : Unbiased 1 (quadBasis a) := by
  intro i j
  rw [star_one, one_mul]
  exact normSq_quadBasis a i j

lemma unbiased_quad_one (a : ZMod 7) : Unbiased (quadBasis a) 1 := by
  intro i j
  rw [mul_one, Matrix.star_apply, Complex.star_def, Complex.normSq_conj]
  exact normSq_quadBasis a j i

lemma unbiased_quad_quad {a b : ZMod 7} (h : a ≠ b) : Unbiased (quadBasis a) (quadBasis b) := by
  intro j k
  have h7 : Complex.normSq (1 / 7 : ℂ) = 1 / 49 := by
    rw [show (1 / 7 : ℂ) = ((1 / 7 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]
    norm_num
  rw [gram_quad, Complex.normSq_mul, normSq_quadSum (b - a) (k - j) (sub_ne_zero.mpr h.symm), h7]
  norm_num

lemma stdOpt_unitary (o : Option (ZMod 7)) : stdOpt o ∈ Matrix.unitaryGroup (ZMod 7) ℂ := by
  cases o with
  | none => exact one_mem _
  | some a => exact quad_unitary a

lemma stdOpt_unbiased {o o' : Option (ZMod 7)} (h : o ≠ o') :
    Unbiased (stdOpt o) (stdOpt o') := by
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl h
    | some b => exact unbiased_one_quad b
  | some a =>
    cases o' with
    | none => exact unbiased_quad_one a
    | some b => exact unbiased_quad_quad (fun hab => h (by rw [hab]))

/-- The standard set is a complete set of MUBs. -/
noncomputable def standard : CompleteMUB where
  B := stdB
  unitary _ := stdOpt_unitary _
  unbiased _ _ hkl := stdOpt_unbiased (fun h => hkl ((finSuccEquiv 7).injective h))

/-- Reflexivity of the equivalence (checks that the definition of `EquivalentTo` is
satisfiable). -/
lemma equivalentTo_refl (S : CompleteMUB) : EquivalentTo S S.B :=
  ⟨1, one_mem _, Equiv.refl _, fun _ =>
    ⟨Equiv.refl _, fun _ => 1, fun _ => by simp, fun _ _ => by simp⟩⟩

end MUB7
