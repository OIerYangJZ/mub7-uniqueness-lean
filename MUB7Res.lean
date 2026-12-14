import MUB7Val

open scoped Polynomial
open scoped BigOperators
open Polynomial

/-!
# The residue field of ℂ₇ and the reduction map

`k7` is the residue field of the ring of integers `𝓞_ℂ_[7]` (elements of norm at most one)
modulo its maximal ideal (elements of norm less than one). It is an algebraically closed field of
characteristic 7. `red x` is the reduction of an element of norm at most one (by convention, `0`
for all other elements).
-/

namespace MUB7

/-- The residue field of ℂ₇. -/
abbrev k7 := IsLocalRing.ResidueField 𝓞_ℂ_[7]

/-- The reduction map: the residue class if the norm is at most one, and `0` otherwise. -/
noncomputable def red (x : ℂ_[7]) : k7 :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue 𝓞_ℂ_[7] ⟨x, (mem_integers_iff x).2 h⟩ else 0

lemma red_of_norm_le_one {x : ℂ_[7]} (hx : ‖x‖ ≤ 1) :
    red x = IsLocalRing.residue 𝓞_ℂ_[7] ⟨x, (mem_integers_iff x).2 hx⟩ := by
  rw [red, dif_pos hx]

lemma red_coe (a : 𝓞_ℂ_[7]) : red (a : ℂ_[7]) = IsLocalRing.residue 𝓞_ℂ_[7] a := by
  rw [red_of_norm_le_one ((mem_integers_iff (a : ℂ_[7])).1 a.2)]

lemma isUnit_iff_norm_eq_one (x : 𝓞_ℂ_[7]) :
    IsUnit x ↔ ‖(x : ℂ_[7])‖ = 1 := by
  constructor
  · intro hxunit
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hxunit
    have hxle : ‖(x : ℂ_[7])‖ ≤ 1 := (mem_integers_iff _).1 x.2
    have hyle : ‖(y : ℂ_[7])‖ ≤ 1 := (mem_integers_iff _).1 y.2
    have hnorm : ‖(x : ℂ_[7])‖ * ‖(y : ℂ_[7])‖ = 1 := by
      have := congrArg (fun z : 𝓞_ℂ_[7] => ‖(z : ℂ_[7])‖) hy
      simpa [norm_mul] using this
    have hxnonneg : 0 ≤ ‖(x : ℂ_[7])‖ := norm_nonneg _
    have hnotlt : ¬ ‖(x : ℂ_[7])‖ < 1 := by
      intro hlt
      have hle : ‖(x : ℂ_[7])‖ * ‖(y : ℂ_[7])‖ ≤ ‖(x : ℂ_[7])‖ := by
        simpa using mul_le_of_le_one_right hxnonneg hyle
      linarith
    exact le_antisymm hxle (le_of_not_gt hnotlt)
  · intro hxnorm
    have hx0 : (x : ℂ_[7]) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hxnorm
      norm_num at hxnorm
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : ℂ_[7])⁻¹, ?_⟩, ?_⟩
    · rw [mem_integers_iff, norm_inv, hxnorm]
      norm_num
    · ext
      exact mul_inv_cancel₀ hx0

theorem red_zero : red 0 = 0 := by
  rw [red_of_norm_le_one (x := 0) (by simp)]
  exact map_zero (IsLocalRing.residue 𝓞_ℂ_[7])

theorem red_one : red 1 = 1 := by
  rw [red_of_norm_le_one (x := 1) (by simp)]
  exact map_one (IsLocalRing.residue 𝓞_ℂ_[7])

theorem red_add {x y : ℂ_[7]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : red (x + y) = red x + red y := by
  have hxy : ‖x + y‖ ≤ 1 := by
    calc
      ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y
      _ ≤ 1 := max_le hx hy
  rw [red_of_norm_le_one hx, red_of_norm_le_one hy, red_of_norm_le_one hxy]
  have h : (⟨x + y, (mem_integers_iff (x + y)).2 hxy⟩ : 𝓞_ℂ_[7])
      = ⟨x, (mem_integers_iff x).2 hx⟩ + ⟨y, (mem_integers_iff y).2 hy⟩ :=
    Subtype.ext rfl
  rw [h, map_add]

theorem red_neg {x : ℂ_[7]} (hx : ‖x‖ ≤ 1) : red (-x) = -red x := by
  have hnx : ‖-x‖ ≤ 1 := by simpa using hx
  rw [red_of_norm_le_one hnx, red_of_norm_le_one hx]
  have h : (⟨-x, (mem_integers_iff (-x)).2 hnx⟩ : 𝓞_ℂ_[7])
      = -⟨x, (mem_integers_iff x).2 hx⟩ := Subtype.ext rfl
  rw [h, map_neg]

theorem red_sub {x y : ℂ_[7]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : red (x - y) = red x - red y := by
  have hny : ‖-y‖ ≤ 1 := by simpa using hy
  rw [sub_eq_add_neg, red_add hx hny, red_neg hy]
  ring

theorem red_mul {x y : ℂ_[7]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : red (x * y) = red x * red y := by
  have hxy : ‖x * y‖ ≤ 1 := by
    rw [norm_mul]
    calc
      ‖x‖ * ‖y‖ ≤ 1 * 1 :=
        mul_le_mul hx hy (norm_nonneg y) (by norm_num)
      _ = 1 := by norm_num
  rw [red_of_norm_le_one hx, red_of_norm_le_one hy, red_of_norm_le_one hxy]
  have h : (⟨x * y, (mem_integers_iff (x * y)).2 hxy⟩ : 𝓞_ℂ_[7])
      = ⟨x, (mem_integers_iff x).2 hx⟩ * ⟨y, (mem_integers_iff y).2 hy⟩ :=
    Subtype.ext rfl
  rw [h, map_mul]

lemma red_pow {z : ℂ_[7]} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    red (z ^ n) = (red z) ^ n := by
  induction n with
  | zero => simpa using red_one
  | succ n ih =>
      have hzn : ‖z ^ n‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg z) hz
      calc
        red (z ^ (n + 1)) = red (z ^ n * z) := by rw [pow_succ]
        _ = red (z ^ n) * red z := red_mul hzn hz
        _ = (red z) ^ n * red z := by rw [ih]
        _ = (red z) ^ (n + 1) := by rw [pow_succ]

theorem red_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ_[7]) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    red (∑ i ∈ s, f i) = ∑ i ∈ s, red (f i) := by
  classical
  have hsum_norm : ∀ t : Finset ι, (∀ i ∈ t, ‖f i‖ ≤ 1) → ‖∑ i ∈ t, f i‖ ≤ 1 := by
    intro t ht
    by_cases h0 : ∑ i ∈ t, f i = 0
    · simp [h0]
    · have hle : 0 ≤ val (∑ i ∈ t, f i) := by
        refine le_val_sum t f 0 ?_ h0
        intro i hi hfi
        exact (val_nonneg_iff hfi).2 (ht i hi)
      exact (val_nonneg_iff h0).1 hle
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro hf
    simp [red_zero]
  · intro a s ha ih hf
    have ha1 : ‖f a‖ ≤ 1 := hf a (by simp)
    have hs1 : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (by simp [hi])
    have hsum : ‖∑ i ∈ s, f i‖ ≤ 1 := hsum_norm s hs1
    conv_lhs => rw [Finset.sum_insert ha]
    rw [red_add ha1 hsum, ih hs1]
    conv_rhs => rw [Finset.sum_insert ha]

theorem red_eq_zero_iff {x : ℂ_[7]} (hx : ‖x‖ ≤ 1) : red x = 0 ↔ ‖x‖ < 1 := by
  have hred : red x = IsLocalRing.residue 𝓞_ℂ_[7] ⟨x, (mem_integers_iff x).2 hx⟩ :=
    red_of_norm_le_one hx
  rw [hred, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, isUnit_iff_norm_eq_one]
  constructor
  · intro hne
    exact lt_of_le_of_ne hx hne
  · intro hlt heq
    linarith

theorem red_ne_zero_of_norm_eq_one {x : ℂ_[7]} (hx : ‖x‖ = 1) : red x ≠ 0 := by
  intro h
  have hxle : ‖x‖ ≤ 1 := le_of_eq hx
  have := (red_eq_zero_iff hxle).1 h
  linarith

theorem red_inv {x : ℂ_[7]} (hx : ‖x‖ = 1) : red x⁻¹ = (red x)⁻¹ := by
  have hxle : ‖x‖ ≤ 1 := le_of_eq hx
  have hixle : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv, hx]
    norm_num
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    norm_num at hx
  have hmul : red x * red x⁻¹ = 1 := by
    rw [← red_mul hxle hixle, mul_inv_cancel₀ hx0, red_one]
  have hxred0 : red x ≠ 0 := red_ne_zero_of_norm_eq_one hx
  calc
    red x⁻¹ = 1 * red x⁻¹ := by rw [one_mul]
    _ = ((red x)⁻¹ * red x) * red x⁻¹ := by rw [inv_mul_cancel₀ hxred0]
    _ = (red x)⁻¹ * (red x * red x⁻¹) := by ring
    _ = (red x)⁻¹ := by rw [hmul, mul_one]

theorem red_eq_red_iff {x y : ℂ_[7]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    red x = red y ↔ ‖x - y‖ < 1 := by
  have hsub : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    calc
      ‖x + -y‖ ≤ max ‖x‖ ‖(-y)‖ := IsUltrametricDist.norm_add_le_max x (-y)
      _ = max ‖x‖ ‖y‖ := by rw [norm_neg]
      _ ≤ 1 := max_le hx hy
  rw [← sub_eq_zero, ← red_sub hx hy]
  exact red_eq_zero_iff hsub

theorem red_seven : red 7 = 0 := by
  have h7 : (7 : ℂ_[7]) ≠ 0 := by norm_num
  have hlt : ‖(7 : ℂ_[7])‖ < 1 := by
    rw [← val_pos_iff h7, val_seven]
    norm_num
  exact (red_eq_zero_iff (le_of_lt hlt)).2 hlt

theorem red_surjective (a : k7) : ∃ x : ℂ_[7], ‖x‖ ≤ 1 ∧ red x = a := by
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective a
  refine ⟨(y : ℂ_[7]), (mem_integers_iff _).1 y.2, ?_⟩
  rw [red_coe, hy]

instance charP_k7 : CharP k7 7 := by
  have h7coe : ((7 : 𝓞_ℂ_[7]) : ℂ_[7]) = 7 := by
    norm_cast
  have h' : IsLocalRing.residue 𝓞_ℂ_[7] (7 : 𝓞_ℂ_[7]) = 0 := by
    rw [← red_coe (7 : 𝓞_ℂ_[7]), h7coe]
    exact red_seven
  have h7 : (7 : k7) = 0 :=
    (map_natCast (IsLocalRing.residue 𝓞_ℂ_[7]) 7).symm.trans h'
  have hdvd : ringChar k7 ∣ 7 := (ringChar.spec k7 7).mp h7
  have hne1 : ringChar k7 ≠ 1 := by
    intro h1
    have hz : ((1 : ℕ) : k7) = 0 := by
      refine (ringChar.spec k7 1).mpr ?_
      simp [h1]
    have hz' : (1 : k7) = 0 := by simpa using hz
    exact one_ne_zero hz'
  have hchar : ringChar k7 = 7 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdvd with h | h
    · exact absurd h hne1
    · exact h
  refine ⟨fun n => ?_⟩
  have hiff : (ringChar k7 ∣ n) ↔ (7 ∣ n) := by rw [hchar]
  exact (ringChar.spec k7 n).trans hiff

/-! ### Lifts and root bounds for algebraic closedness -/

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → ℂ_[7]) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp [hC]
  | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)).trans
        (max_le (h a (by simp)) (ih (fun i hi => h i (by simp [hi]))))

noncomputable def liftCoeff (a : k7) : 𝓞_ℂ_[7] := by
  classical
  exact if h0 : a = 0 then 0
    else if h1 : a = 1 then 1
    else Classical.choose (IsLocalRing.residue_surjective a)

lemma liftCoeff_zero : liftCoeff 0 = 0 := by
  classical
  rw [liftCoeff]
  exact dif_pos rfl

lemma liftCoeff_one : liftCoeff 1 = 1 := by
  classical
  rw [liftCoeff]
  rw [dif_neg (by norm_num : ¬((1 : k7) = 0)), dif_pos rfl]

lemma residue_liftCoeff (a : k7) : IsLocalRing.residue 𝓞_ℂ_[7] (liftCoeff a) = a := by
  classical
  unfold liftCoeff
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · exact Classical.choose_spec (IsLocalRing.residue_surjective a)

lemma liftCoeff_eq_zero_iff {a : k7} : liftCoeff a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hres := residue_liftCoeff a
    rw [h, map_zero] at hres
    exact hres.symm
  · intro h
    rw [h]
    exact liftCoeff_zero

noncomputable def liftPoly (p : k7[X]) : 𝓞_ℂ_[7][X] :=
  ∑ j ∈ p.support, Polynomial.monomial j (liftCoeff (p.coeff j))

/-- The `i`-th coefficient of a sum of monomials: `g i` if `i ∈ t`, and zero otherwise. -/
lemma coeff_sum_monomial (t : Finset ℕ) (g : ℕ → 𝓞_ℂ_[7]) (i : ℕ) :
    (∑ j ∈ t, Polynomial.monomial j (g j)).coeff i = if i ∈ t then g i else 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Polynomial.coeff_monomial_apply]
      by_cases h : a = i
      · rw [← h]
        rw [if_pos rfl, if_neg ha, if_pos (Finset.mem_insert_self a s), add_zero]
      · rw [if_neg h]
        by_cases h2 : i ∈ s
        · rw [if_pos h2, if_pos (Finset.mem_insert_of_mem h2), zero_add]
        · have hni : i ∉ insert a s := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with h' | h'
            · exact h h'.symm
            · exact h2 h'
          rw [if_neg h2, if_neg hni, zero_add]

lemma coeff_liftPoly (p : k7[X]) (i : ℕ) :
    (liftPoly p).coeff i = liftCoeff (p.coeff i) := by
  classical
  unfold liftPoly
  rw [coeff_sum_monomial]
  by_cases hi : i ∈ p.support
  · rw [if_pos hi]
  · rw [if_neg hi]
    have hzero : p.coeff i = 0 := by
      by_contra h
      exact hi (Polynomial.mem_support_iff.mpr h)
    rw [hzero, liftCoeff_zero]

lemma support_liftPoly (p : k7[X]) : (liftPoly p).support = p.support := by
  ext i
  simp only [Polynomial.mem_support_iff, coeff_liftPoly, ne_eq, liftCoeff_eq_zero_iff]

lemma natDegree_liftPoly (p : k7[X]) : (liftPoly p).natDegree = p.natDegree := by
  have hzero : liftPoly p = 0 ↔ p = 0 := by
    constructor
    · intro h
      have hs : (liftPoly p).support = ∅ := by
        rw [Polynomial.support_eq_empty]
        exact h
      rw [support_liftPoly] at hs
      exact Polynomial.support_eq_empty.mp hs
    · intro h
      have hs : p.support = ∅ := by
        rw [Polynomial.support_eq_empty]
        exact h
      rw [← support_liftPoly] at hs
      exact Polynomial.support_eq_empty.mp hs
  have hdeg : (liftPoly p).degree = p.degree := by
    by_cases hp : p = 0
    · rw [hp]
      simp [Polynomial.degree, support_liftPoly]
    · have hlp : liftPoly p ≠ 0 := fun h => hp (hzero.mp h)
      simp [Polynomial.degree, hp, hlp, support_liftPoly]
  simp only [Polynomial.natDegree, hdeg]

lemma monic_liftPoly {p : k7[X]} (hp : p.Monic) : (liftPoly p).Monic := by
  change (liftPoly p).leadingCoeff = 1
  rw [Polynomial.leadingCoeff, natDegree_liftPoly, coeff_liftPoly]
  have hcoeff : p.coeff p.natDegree = 1 := by
    have hmon : p.leadingCoeff = 1 := hp
    rwa [Polynomial.leadingCoeff] at hmon
  rw [hcoeff, liftCoeff_one]

lemma norm_coeff_liftPolyC (p : k7[X]) (i : ℕ) :
    ‖((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).coeff i‖ ≤ 1 := by
  rw [Polynomial.coeff_map, coeff_liftPoly]
  simpa using
    (mem_integers_iff ((liftCoeff (p.coeff i) : 𝓞_ℂ_[7]) : ℂ_[7])).1
      (liftCoeff (p.coeff i)).2

lemma norm_root_le_one {P : ℂ_[7][X]} (hmonic : P.Monic)
    (hcoeff : ∀ i, ‖P.coeff i‖ ≤ 1) (hn : 0 < P.natDegree)
    {z : ℂ_[7]} (hz : P.eval z = 0) : ‖z‖ ≤ 1 := by
  by_contra hle
  have hz1 : 1 < ‖z‖ := not_le.mp hle
  set n := P.natDegree with hn_eq
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt hn
  have hcoeffn : P.coeff n = 1 := by
    have hmon : P.leadingCoeff = 1 := hmonic
    rw [Polynomial.leadingCoeff] at hmon
    simpa [hn_eq] using hmon
  have hsum : P.eval z = ∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i := by
    have := Polynomial.eval_eq_sum_range' (p := P) (n := n + 1) (by omega) z
    simpa using this
  have hsplit :
      ∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i
        = (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + z ^ n := by
    rw [Finset.sum_range_succ, hcoeffn, one_mul]
  have hz_eq : z ^ n = - ∑ i ∈ Finset.range n, P.coeff i * z ^ i := by
    have h := hz
    rw [hsum, hsplit] at h
    linear_combination h
  have hnorm : ‖z‖ ^ n = ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ := by
    rw [← norm_pow, hz_eq, norm_neg]
  have hbound :
      ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ ‖z‖ ^ (n - 1) := by
    refine norm_sum_le_of_forall_le (Finset.range n)
      (fun i => P.coeff i * z ^ i) (‖z‖ ^ (n - 1)) (by positivity) ?_
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hile : i ≤ n - 1 := by omega
    have hzpow : ‖z ^ i‖ = ‖z‖ ^ i := norm_pow z i
    have hprod : ‖P.coeff i * z ^ i‖ = ‖P.coeff i‖ * ‖z‖ ^ i := by
      rw [norm_mul, hzpow]
    rw [hprod]
    have h1 : ‖P.coeff i‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ i :=
      mul_le_mul_of_nonneg_right (hcoeff i) (by positivity)
    have h2 : ‖z‖ ^ i ≤ ‖z‖ ^ (n - 1) :=
      pow_le_pow_right₀ (le_of_lt hz1) hile
    calc
      ‖P.coeff i‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ i := h1
      _ = ‖z‖ ^ i := by rw [one_mul]
      _ ≤ ‖z‖ ^ (n - 1) := h2
  have hlt : ‖z‖ ^ (n - 1) < ‖z‖ ^ n := by
    have hpos : 0 < ‖z‖ ^ (n - 1) := by positivity
    rw [show n = (n - 1) + 1 by omega, pow_succ]
    exact lt_mul_of_one_lt_right hpos hz1
  linarith [hnorm, hbound, hlt]

lemma red_eval_liftPoly (p : k7[X]) {z : ℂ_[7]} (hz : ‖z‖ ≤ 1) :
    red (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).eval z) = p.eval (red z) := by
  classical
  have hP_nat :
      ((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).natDegree ≤ p.natDegree := by
    calc
      ((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).natDegree
          ≤ (liftPoly p).natDegree := Polynomial.natDegree_map_le
      _ = p.natDegree := natDegree_liftPoly p
  have hP_eval :
      ((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).eval z
        = ∑ i ∈ Finset.range (p.natDegree + 1),
            ((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).coeff i * z ^ i :=
    Polynomial.eval_eq_sum_range' (p := (liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))
      (n := p.natDegree + 1) (Nat.lt_succ_of_le hP_nat) z
  have hp_eval :
      p.eval (red z)
        = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (red z) ^ i :=
    Polynomial.eval_eq_sum_range' (p := p) (n := p.natDegree + 1)
      (Nat.lt_succ_self p.natDegree) (red z)
  rw [hP_eval, hp_eval]
  have hred_sum :
      red (∑ i ∈ Finset.range (p.natDegree + 1),
          ((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).coeff i * z ^ i)
        = ∑ i ∈ Finset.range (p.natDegree + 1),
            red (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).coeff i * z ^ i) := by
    refine red_sum _ _ ?_
    intro i hi
    rw [norm_mul]
    calc
      ‖((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).coeff i‖ * ‖z ^ i‖
          ≤ 1 * 1 := by
            exact mul_le_mul (norm_coeff_liftPolyC p i)
              (by
                rw [norm_pow]
                exact pow_le_one₀ (norm_nonneg z) hz)
              (by positivity) (by norm_num)
      _ = 1 := by norm_num
  rw [hred_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : ‖((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).coeff i‖ ≤ 1 :=
    norm_coeff_liftPolyC p i
  have hzi : ‖z ^ i‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  rw [red_mul hc hzi, red_pow hz i]
  have hcoeff_red :
      red (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).coeff i) = p.coeff i := by
    rw [Polynomial.coeff_map, coeff_liftPoly]
    exact (red_coe (liftCoeff (p.coeff i))).trans (residue_liftCoeff (p.coeff i))
  rw [hcoeff_red]

/-- The residue field is algebraically closed: lift a monic polynomial to the ring of integers,
take a root in ℂ₇ (it has norm at most one), and reduce. -/
instance isAlgClosed_k7 : IsAlgClosed k7 := by
  refine IsAlgClosed.of_exists_root (k := k7) ?_
  intro p hpmon hpirr
  have hpdeg_pos : 0 < p.natDegree := by
    by_contra h
    have h0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h
    have hcoeff0 : p.coeff 0 = 1 := by
      have hmon : p.leadingCoeff = 1 := hpmon
      rw [Polynomial.leadingCoeff, h0] at hmon
      exact hmon
    have hp1 : p = 1 := by
      ext i
      by_cases hi : i = 0
      · subst hi
        rw [hcoeff0, Polynomial.coeff_one]
        simp
      · have hzero : p.coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, Polynomial.coeff_one]
        simp [hi]
    rw [hp1] at hpirr
    exact hpirr.1 isUnit_one
  have hPmonic : ((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7])).Monic :=
    (monic_liftPoly hpmon).map _
  have hPcoeff : ∀ i, ‖(((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))).coeff i‖ ≤ 1 :=
    fun i => norm_coeff_liftPolyC p i
  have hcoeff_top :
      (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))).coeff p.natDegree = 1 := by
    rw [Polynomial.coeff_map, coeff_liftPoly]
    have hp_top : p.coeff p.natDegree = 1 := by
      have hmon : p.leadingCoeff = 1 := hpmon
      rwa [Polynomial.leadingCoeff] at hmon
    rw [hp_top, liftCoeff_one]
    simp
  have hPdeg : 0 < (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))).natDegree := by
    by_contra h
    have h0 : (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))).natDegree = 0 :=
      Nat.eq_zero_of_not_pos h
    have hle : (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))).natDegree < p.natDegree := by
      omega
    have hzero :
        (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))).coeff p.natDegree = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hle
    rw [hcoeff_top] at hzero
    exact one_ne_zero hzero
  have hPdegne : (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))).degree ≠ 0 := by
    have hPne : (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))) ≠ 0 := hPmonic.ne_zero
    rw [Polynomial.degree_eq_natDegree hPne]
    have hpos : (0 : WithBot ℕ) <
        (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))).natDegree := by
      simpa using
        (WithBot.coe_lt_coe
          (a := 0)
          (b := (((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))).natDegree)).mpr hPdeg
    exact ne_of_gt hpos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root
    (p := ((liftPoly p).map (algebraMap 𝓞_ℂ_[7] ℂ_[7]))) hPdegne
  have hzle : ‖z‖ ≤ 1 := norm_root_le_one hPmonic hPcoeff hPdeg hz
  refine ⟨red z, ?_⟩
  have hroot := red_eval_liftPoly p hzle
  rw [hz, red_zero] at hroot
  exact hroot.symm

end MUB7
