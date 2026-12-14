import Mathlib

/-!
# The common contradiction of §4 of the unit-pair theorem: `U = w⟨1, T, T²⟩`

Let `A` be a seven-dimensional commutative `K`-algebra with basis `1, T, …, T⁶`, let `μ` be a
linear functional such that the pairing `(a, b) ↦ μ(ab)` is nondegenerate, and let `U, V` be
three-dimensional subspaces with `μ(uv) = μ(Tuv) = 0` for `u ∈ U, v ∈ V`, where `U` contains a
unit. Then there is a unit `w` such that every element of `U` has the form `w f(T)` with
`deg f ≤ 2`.

Proof (end of §4 of `notes/unit-pair.md`): `U + TU ⊆ V^{⊥μ}`, which is four-dimensional, so
`dim(U + TU) ≤ 4`. `U` has no nonzero `T`-invariant subspace (otherwise an element `s` of it
satisfies `As ⊆ U`, contradicting nondegeneracy, since `μ(As·v) = 0` when `V` contains a unit;
it suffices that `V ≠ 0` and that `U` contains no nonzero ideal). Hence multiplication by `T`
from `U` to `A/U` has rank one and a two-dimensional kernel `W`. Choose `w ∈ W` with `Tw ∈ W`;
then `w, Tw, T²w` is a basis of `U`, and since `U` contains a unit, `w` is a unit.
-/

open Polynomial Module

namespace MUB7

/-- Left multiplication by `a` as a `K`-linear map. -/
def leftMulBy {K A : Type*} [Field K] [CommRing A] [Algebra K A] (a : A) : A →ₗ[K] A :=
  LinearMap.mulLeft K a

/-- Join of two submodules, written without the `⊔` notation. -/
def supSubmodule {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (U V : Submodule K A) : Submodule K A :=
  Submodule.span K ((U : Set A) ∪ (V : Set A))

lemma finrank_u_tu_le_four {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (T : A) (μ : A →ₗ[K] K) (U V : Submodule K A)
    (hμ : ∀ a : A, (∀ b : A, μ (a * b) = 0) → a = 0)
    (hV : finrank K V = 3) (hA : finrank K A = 7)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, μ (u * v) = 0 ∧ μ (T * (u * v)) = 0) :
    finrank K (supSubmodule U (Submodule.map (leftMulBy T) U)) ≤ 4 := by
  classical
  haveI : FiniteDimensional K A := Module.finite_of_finrank_pos (by rw [hA]; norm_num)
  let B : LinearMap.BilinForm K A := (LinearMap.mul K A).compr₂ μ
  have hBapp : ∀ a b, B a b = μ (a * b) := fun a b => rfl
  have hnd : B.Nondegenerate :=
    ⟨fun a ha => hμ a (fun b => by rw [← hBapp]; exact ha b),
     fun a ha => hμ a (fun b => by rw [mul_comm, ← hBapp]; exact ha b)⟩
  have hle : supSubmodule U (Submodule.map (leftMulBy T) U) ≤ B.orthogonal V := by
    unfold supSubmodule
    rw [Submodule.span_le]
    rintro x (hx | hx)
    · rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
      intro v hv
      show B v x = 0
      rw [hBapp, mul_comm]
      exact (hUV x hx v hv).1
    · obtain ⟨u, hu, rfl⟩ := (Submodule.mem_map).1 hx
      rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
      intro v hv
      show B v (leftMulBy T u) = 0
      rw [hBapp]
      simp only [leftMulBy, LinearMap.mulLeft_apply]
      rw [show v * (T * u) = T * (u * v) by ring]
      exact (hUV u hu v hv).2
  calc finrank K (supSubmodule U (Submodule.map (leftMulBy T) U))
      ≤ finrank K (B.orthogonal V) := Submodule.finrank_mono hle
    _ = finrank K A - finrank K V := LinearMap.BilinForm.finrank_orthogonal hnd V
    _ = 4 := by rw [hA, hV]

/-- The rank–nullity theorem restricted to a submodule. -/
private lemma finrank_map_add_inf_ker {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (f : A →ₗ[K] A) (X : Submodule K A) :
    finrank K (X.map f) + finrank K (X ⊓ LinearMap.ker f : Submodule K A) = finrank K X := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict X)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hk : finrank K (Submodule.comap X.subtype (LinearMap.ker f)) =
      finrank K (X ⊓ LinearMap.ker f : Submodule K A) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  rw [hk] at h
  exact h

/-- The dimension of `X ⊓ f⁻¹(Y)`: its image is `f(X) ⊓ Y` and its intersection with the kernel
is `X ⊓ ker f` (when `0 ∈ Y`). -/
private lemma finrank_inf_comap {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (f : A →ₗ[K] A) (X Y : Submodule K A) :
    finrank K (X ⊓ Y.comap f : Submodule K A) =
      finrank K (X.map f ⊓ Y : Submodule K A) +
        finrank K (X ⊓ LinearMap.ker f : Submodule K A) := by
  have h := finrank_map_add_inf_ker f (X ⊓ Y.comap f)
  have hmap : (X ⊓ Y.comap f).map f = X.map f ⊓ Y := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
    constructor
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hfx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hker : (X ⊓ Y.comap f) ⊓ LinearMap.ker f = X ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hx, _⟩, h0⟩
      exact ⟨hx, h0⟩
    · rintro ⟨hx, h0⟩
      exact ⟨⟨hx, by rw [h0]; exact Y.zero_mem⟩, h0⟩
  rw [hmap, hker] at h
  omega

lemma exists_chain_element {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A]
    (T : A) (U : Submodule K A)
    (hU : finrank K U = 3)
    (hnoideal : ∀ W : Submodule K A, W ≤ U → (∀ w ∈ W, T * w ∈ W) → W = ⊥)
    (hUtu : finrank K (supSubmodule U (Submodule.map (leftMulBy T) U)) ≤ 4) :
    ∃ w : A, w ∈ U ∧ T * w ∈ U ∧ (T ^ 2) * w ∈ U ∧ w ≠ 0 := by
  classical
  set f : A →ₗ[K] A := leftMulBy T with hf
  have hfapp : ∀ x, f x = T * x := fun x => rfl
  have hsup : supSubmodule U (Submodule.map f U) = U ⊔ Submodule.map f U := by
    unfold supSubmodule
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  -- step 1: `W = U ⊓ f⁻¹(U)` has dimension at least two
  have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq U (U.map f)
  rw [← hsup] at hmod1
  have hrn1 := finrank_map_add_inf_ker f U
  have hW1 := finrank_inf_comap f U U
  rw [inf_comm (U.map f) U] at hW1
  set W : Submodule K A := U ⊓ U.comap f with hW
  have hW2 : 2 ≤ finrank K W := by omega
  -- step 2: `W ⊓ f⁻¹(W)` has dimension at least one
  have hWU : W ≤ U := inf_le_left
  have hfWU : W.map f ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_comap.1 (Submodule.mem_inf.1 hx).2
  have hsup2 : finrank K (W ⊔ W.map f : Submodule K A) ≤ 3 := by
    rw [← hU]
    exact Submodule.finrank_mono (sup_le hWU hfWU)
  have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq W (W.map f)
  have hrn2 := finrank_map_add_inf_ker f W
  have hW'1 := finrank_inf_comap f W W
  rw [inf_comm (W.map f) W] at hW'1
  have hpos : 0 < finrank K (W ⊓ W.comap f : Submodule K A) := by omega
  have hne : (W ⊓ W.comap f : Submodule K A) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hwW, hwc⟩ := Submodule.mem_inf.1 hw
  obtain ⟨hwU, hfw⟩ := Submodule.mem_inf.1 hwW
  have hTw : T * w ∈ U := by rw [← hfapp]; exact Submodule.mem_comap.1 hfw
  have hfwW : f w ∈ W := Submodule.mem_comap.1 hwc
  have hT2 : f (f w) ∈ U := Submodule.mem_comap.1 (Submodule.mem_inf.1 hfwW).2
  refine ⟨w, hwU, hTw, ?_, hw0⟩
  have : f (f w) = T ^ 2 * w := by rw [hfapp, hfapp, pow_two, mul_assoc]
  rw [← this]
  exact hT2

/-- A submodule is closed under scalar multiplication (a restatement of `Submodule.smul_mem`). -/
lemma submodule_smul_mem {K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    (p : Submodule K M) (a : K) {x : M} (hx : x ∈ p) : a • x ∈ p :=
  p.smul_mem a hx

/-- The span of `w`, `T*w`, `T²*w` is three-dimensional when `w ≠ 0`, `T*w ∉ K∙w`,
and `T²*w ∉ K∙w + K∙T*w`. -/
lemma finrank_span_three_eq_three {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (T : A) (w : A) (hw0 : w ≠ 0)
    (h1 : T * w ∉ Submodule.span K ({w} : Set A))
    (h2 : (T ^ 2) * w ∉ Submodule.span K ({w, T * w} : Set A)) :
    finrank K (Submodule.span K ({w, T * w, (T ^ 2) * w} : Set A)) = 3 := by
  classical
  set S1 := Submodule.span K ({w} : Set A)
  set S2 := Submodule.span K ({w, T * w} : Set A)
  set S3 := Submodule.span K ({w, T * w, (T ^ 2) * w} : Set A)
  have : FiniteDimensional K S2 := FiniteDimensional.span_of_finite K (Set.toFinite _)
  have : FiniteDimensional K S3 := FiniteDimensional.span_of_finite K (Set.toFinite _)
  have : FiniteDimensional K S1 := FiniteDimensional.span_of_finite K (Set.toFinite _)
  have h01 : (⊥ : Submodule K A) < S1 := by
    rw [bot_lt_iff_ne_bot]
    intro h
    exact hw0 ((Submodule.span_singleton_eq_bot).1 h)
  have h12 : S1 < S2 := by
    refine lt_of_le_of_ne (Submodule.span_mono (by simp)) (fun h => h1 ?_)
    rw [h]
    exact Submodule.subset_span (by simp)
  have h23 : S2 < S3 := by
    refine lt_of_le_of_ne (Submodule.span_mono ?_) (fun h => h2 ?_)
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · rw [h]
      exact Submodule.subset_span (by simp)
  have l1 := Submodule.finrank_lt_finrank_of_lt h01
  have l2 := Submodule.finrank_lt_finrank_of_lt h12
  have l3 := Submodule.finrank_lt_finrank_of_lt h23
  rw [finrank_bot] at l1
  have hle : finrank K S3 ≤ 3 := by
    have h := finrank_span_finset_le_card (R := K) ({w, T * w, (T ^ 2) * w} : Finset A)
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at h
    exact le_trans h Finset.card_le_three
  omega

/-- Two three-dimensional submodules with one contained in the other are equal. -/
lemma span_eq_of_le_of_finrank_eq_aux {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (S₁ S₂ : Submodule K M) (hle : S₁ ≤ S₂)
    (hS₁ : finrank K S₁ = 3) (hS₂ : finrank K S₂ = 3) : S₂ = S₁ := by
  haveI : FiniteDimensional K S₂ := Module.finite_of_finrank_pos (by rw [hS₂]; norm_num)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hS₁, hS₂])).symm

lemma u_eq_span_chain {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (T : A) (U : Submodule K A) (w : A)
    (hw : w ∈ U) (hTw : T * w ∈ U) (hT2w : (T ^ 2) * w ∈ U) (hw0 : w ≠ 0)
    (hnoideal : ∀ W : Submodule K A, W ≤ U → (∀ x ∈ W, T * x ∈ W) → W = ⊥)
    (hU : finrank K U = 3) :
    U = Submodule.span K ({w, T * w, (T ^ 2) * w} : Set A) := by
  have h1 : T * w ∉ Submodule.span K ({w} : Set A) := by
    intro h
    have hle1 : Submodule.span K ({w} : Set A) ≤ U := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      simpa [hx] using hw
    have hstable1 : ∀ x ∈ Submodule.span K ({w} : Set A),
        T * x ∈ Submodule.span K ({w} : Set A) := by
      intro x hx
      rcases (Submodule.mem_span_singleton.mp hx) with ⟨r, rfl⟩
      rw [mul_smul_comm]
      exact submodule_smul_mem (Submodule.span K ({w} : Set A)) r h
    have hbot1 : Submodule.span K ({w} : Set A) = ⊥ := hnoideal _ hle1 hstable1
    have hwmem : w ∈ Submodule.span K ({w} : Set A) :=
      Submodule.mem_span_singleton_self w
    have hwzero : w = 0 := by
      rw [hbot1] at hwmem
      simpa using hwmem
    exact hw0 hwzero
  have h2 : (T ^ 2) * w ∉ Submodule.span K ({w, T * w} : Set A) := by
    intro h
    have hle2 : Submodule.span K ({w, T * w} : Set A) ≤ U := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hw
      · exact hTw
    have hstable2 : ∀ x ∈ Submodule.span K ({w, T * w} : Set A),
        T * x ∈ Submodule.span K ({w, T * w} : Set A) := by
      intro x hx
      rw [Submodule.mem_span_insert] at hx
      rcases hx with ⟨r, y, hy, hx⟩
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨s, rfl⟩
      rw [hx, mul_add]
      apply Submodule.add_mem
      · rw [mul_smul_comm]
        exact submodule_smul_mem (Submodule.span K ({w, T * w} : Set A)) r
          (Submodule.subset_span (by simp : T * w ∈ ({w, T * w} : Set A)))
      · rw [mul_smul_comm, ← mul_assoc, ← pow_two]
        exact submodule_smul_mem (Submodule.span K ({w, T * w} : Set A)) s h
    have hbot2 : Submodule.span K ({w, T * w} : Set A) = ⊥ := hnoideal _ hle2 hstable2
    have hwmem2 : w ∈ Submodule.span K ({w, T * w} : Set A) :=
      Submodule.subset_span (by simp : w ∈ ({w, T * w} : Set A))
    have hwzero : w = 0 := by
      rw [hbot2] at hwmem2
      simpa using hwmem2
    exact hw0 hwzero
  have hspan_le : Submodule.span K ({w, T * w, (T ^ 2) * w} : Set A) ≤ U := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hw
    · exact hTw
    · exact hT2w
  have hfinrank : finrank K (Submodule.span K ({w, T * w, (T ^ 2) * w} : Set A)) = 3 :=
    finrank_span_three_eq_three T w hw0 h1 h2
  exact span_eq_of_le_of_finrank_eq_aux
    (Submodule.span K ({w, T * w, (T ^ 2) * w} : Set A)) U hspan_le hfinrank hU

/-- An element of the span of three vectors is a three-term `K`-linear combination. -/
lemma mem_span_three_iff {K M : Type*} [Field K] [AddCommMonoid M] [Module K M]
    (a b c x : M) :
    x ∈ Submodule.span K ({a, b, c} : Set M) ↔
      ∃ (r s t : K), x = r • a + s • b + t • c := by
  constructor
  · intro hx
    rw [show ({a, b, c} : Set M) = {a} ∪ ({b} ∪ {c}) by
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]] at hx
    rw [Submodule.span_union, Submodule.span_union] at hx
    rcases (Submodule.mem_sup.mp hx) with ⟨y, hy, z, hz, hyz⟩
    rcases (Submodule.mem_sup.mp hz) with ⟨y2, hy2, z2, hz2, hy2z2⟩
    rcases (Submodule.mem_span_singleton.mp hy) with ⟨r, hr⟩
    rcases (Submodule.mem_span_singleton.mp hy2) with ⟨s, hs⟩
    rcases (Submodule.mem_span_singleton.mp hz2) with ⟨t, ht⟩
    refine ⟨r, s, t, ?_⟩
    calc
      x = y + z := hyz.symm
      _ = (r • a) + (y2 + z2) := by rw [← hy2z2, ← hr]
      _ = (r • a) + ((s • b) + (t • c)) := by rw [← hs, ← ht]
      _ = (r • a) + (s • b) + (t • c) := by ac_rfl
  · rintro ⟨r, s, t, hxeq⟩
    rw [hxeq]
    have ha : a ∈ Submodule.span K ({a, b, c} : Set M) :=
      Submodule.subset_span (show a ∈ ({a, b, c} : Set M) from by simp)
    have hb : b ∈ Submodule.span K ({a, b, c} : Set M) :=
      Submodule.subset_span (show b ∈ ({a, b, c} : Set M) from by simp)
    have hc : c ∈ Submodule.span K ({a, b, c} : Set M) :=
      Submodule.subset_span (show c ∈ ({a, b, c} : Set M) from by simp)
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact submodule_smul_mem (Submodule.span K ({a, b, c} : Set M)) r ha
      · exact submodule_smul_mem (Submodule.span K ({a, b, c} : Set M)) s hb
    · exact submodule_smul_mem (Submodule.span K ({a, b, c} : Set M)) t hc

lemma mem_span_quad_repr {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (T : A) (U : Submodule K A) (w : A)
    (hUspan : U = Submodule.span K ({w, T * w, (T ^ 2) * w} : Set A)) :
    ∀ u ∈ U, ∃ f : K[X], f.natDegree ≤ 2 ∧ u = w * aeval T f := by
  intro u hu
  rw [hUspan] at hu
  rcases (mem_span_three_iff w (T * w) ((T ^ 2) * w) u).mp hu with ⟨r, s, t, hu⟩
  let f : K[X] := C r + C s * X + C t * X ^ 2
  refine ⟨f, ?_, ?_⟩
  · change (C r + C s * X + C t * X ^ 2 : K[X]).natDegree ≤ 2
    have hC : (C r : K[X]).natDegree ≤ 2 := by
      rw [natDegree_C]
      norm_num
    have hCX : (C s * X : K[X]).natDegree ≤ 2 := by
      calc
        (C s * X : K[X]).natDegree ≤ (C s : K[X]).natDegree + (X : K[X]).natDegree := by
          exact natDegree_mul_le (p := (C s : K[X])) (q := (X : K[X]))
        _ = 0 + 1 := by rw [natDegree_C, natDegree_X]
        _ ≤ 2 := by norm_num
    have hCX2 : (C t * X ^ 2 : K[X]).natDegree ≤ 2 := by
      calc
        (C t * X ^ 2 : K[X]).natDegree ≤ (C t : K[X]).natDegree + (X ^ 2 : K[X]).natDegree := by
          exact natDegree_mul_le (p := (C t : K[X])) (q := (X ^ 2 : K[X]))
        _ = 0 + 2 := by rw [natDegree_C, natDegree_X_pow]
        _ ≤ 2 := by norm_num
    have hsum1 : (C r + C s * X : K[X]).natDegree ≤ 2 := by
      calc
        (C r + C s * X : K[X]).natDegree ≤
            max (C r : K[X]).natDegree (C s * X : K[X]).natDegree := by
          exact natDegree_add_le (p := (C r : K[X])) (q := (C s * X : K[X]))
        _ ≤ 2 := max_le hC hCX
    calc
      (C r + C s * X + C t * X ^ 2 : K[X]).natDegree ≤
          max (C r + C s * X : K[X]).natDegree (C t * X ^ 2 : K[X]).natDegree := by
        exact natDegree_add_le (p := (C r + C s * X : K[X])) (q := (C t * X ^ 2 : K[X]))
      _ ≤ 2 := max_le hsum1 hCX2
  · have hf : aeval T f = r • 1 + s • T + t • (T ^ 2) := by
      simp [f, Algebra.smul_def]
    calc
      u = r • w + s • (T * w) + t • ((T ^ 2) * w) := hu
      _ = w * aeval T f := by
        rw [hf]
        simp only [Algebra.smul_def]
        ring

lemma isUnit_of_span_chain {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (T : A) (U : Submodule K A) (w : A)
    (hUspan : U = Submodule.span K ({w, T * w, (T ^ 2) * w} : Set A))
    (hunitU : ∃ u ∈ U, IsUnit u) :
    IsUnit w := by
  rcases hunitU with ⟨u, huU, hu⟩
  rcases mem_span_quad_repr T U w hUspan u huU with ⟨f, _hfdeg, huf⟩
  have huf' : IsUnit (w * aeval T f) := by
    rw [huf] at hu
    exact hu
  exact isUnit_of_mul_isUnit_left (x := w) (y := aeval T f) huf'

theorem span_eq_unit_mul_quad {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (T : A)
    (hT : LinearIndependent K (fun n : Fin 7 => T ^ (n : ℕ)))
    (hspan : ⊤ ≤ Submodule.span K (Set.range (fun n : Fin 7 => T ^ (n : ℕ))))
    (μ : A →ₗ[K] K) (hμ : ∀ a : A, (∀ b : A, μ (a * b) = 0) → a = 0)
    (U V : Submodule K A) (hU : finrank K U = 3) (hV : finrank K V = 3)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, μ (u * v) = 0 ∧ μ (T * (u * v)) = 0)
    (hunitU : ∃ u ∈ U, IsUnit u) (hunitV : ∃ v ∈ V, IsUnit v) :
    ∃ w : A, IsUnit w ∧ ∀ u ∈ U, ∃ f : K[X], f.natDegree ≤ 2 ∧ u = w * aeval T f := by
  let B : Basis (Fin 7) K A := Basis.mk hT hspan
  have hA : finrank K A = 7 := by
    simpa using (finrank_eq_card_basis B)
  have hadjoin : Algebra.adjoin K ({T} : Set A) = ⊤ := by
    apply top_unique
    change (⊤ : Submodule K A) ≤
      (Algebra.adjoin K ({T} : Set A)).toSubmodule
    calc
      (⊤ : Submodule K A) ≤
          Submodule.span K (Set.range (fun n : Fin 7 => T ^ (n : ℕ))) := hspan
      _ ≤ (Algebra.adjoin K ({T} : Set A)).toSubmodule := by
        apply Submodule.span_le.mpr
        rintro x ⟨n, rfl⟩
        exact (Algebra.adjoin K ({T} : Set A)).pow_mem
          (Algebra.subset_adjoin (Set.mem_singleton T)) (n : ℕ)
  have hpoly : ∀ a : A, ∃ p : K[X], aeval T p = a := by
    intro a
    have ha : a ∈ Algebra.adjoin K ({T} : Set A) := by
      rw [hadjoin]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    exact ha
  have hnoideal : ∀ W : Submodule K A, W ≤ U →
      (∀ w ∈ W, T * w ∈ W) → W = ⊥ := by
    intro W hWU hTW
    have hpow : ∀ (n : ℕ) (w : A), w ∈ W → T ^ n * w ∈ W := by
      intro n
      induction n with
      | zero =>
          intro w hw
          simpa using hw
      | succ n ih =>
          intro w hw
          simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
            hTW (T ^ n * w) (ih w hw)
    have hmul : ∀ (p : K[X]) (w : A), w ∈ W → aeval T p * w ∈ W := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          intro w hw
          rw [map_add, add_mul]
          exact W.add_mem (hp w hw) (hq w hw)
      | monomial n c =>
          intro w hw
          rw [aeval_monomial, mul_assoc]
          change (algebraMap K A c * (T ^ n * w)) ∈ W
          rw [← Algebra.smul_def]
          exact W.smul_mem c (hpow n w hw)
    have hAw : ∀ a : A, ∀ w ∈ W, a * w ∈ U := by
      intro a w hw
      obtain ⟨p, rfl⟩ := hpoly a
      exact hWU (hmul p w hw)
    obtain ⟨v₀, hv₀, hvunit⟩ := hunitV
    obtain ⟨v, rfl⟩ := hvunit
    have hWzero : ∀ w ∈ W, w = 0 := by
      intro w hw
      apply hμ w
      intro b
      have hb : (b * (↑v⁻¹ : A)) * w ∈ U := hAw _ w hw
      have hz := (hUV _ hb _ hv₀).1
      have heq : ((b * (↑v⁻¹ : A)) * w) * (v : A) = w * b := by
        calc
          ((b * (↑v⁻¹ : A)) * w) * (v : A) =
              (w * b) * ((↑v⁻¹ : A) * (v : A)) := by
                ac_rfl
          _ = w * b := by simp
      simpa only [heq] using hz
    exact (Submodule.eq_bot_iff W).2 hWzero
  have hUtu : finrank K (supSubmodule U (Submodule.map (leftMulBy T) U)) ≤ 4 :=
    finrank_u_tu_le_four T μ U V hμ hV hA hUV
  haveI : FiniteDimensional K A := Module.finite_of_finrank_pos (by rw [hA]; norm_num)
  obtain ⟨w, hwU, hTwU, hT2wU, hwne⟩ :=
    exists_chain_element T U hU hnoideal hUtu
  have hspanU : U = Submodule.span K ({w, T * w, (T ^ 2) * w} : Set A) :=
    u_eq_span_chain T U w hwU hTwU hT2wU hwne hnoideal hU
  have hrepr : ∀ u ∈ U, ∃ f : K[X], f.natDegree ≤ 2 ∧ u = w * aeval T f :=
    mem_span_quad_repr T U w hspanU
  have hwunit : IsUnit w :=
    isUnit_of_span_chain T U w hspanU hunitU
  exact ⟨w, hwunit, hrepr⟩

end MUB7
