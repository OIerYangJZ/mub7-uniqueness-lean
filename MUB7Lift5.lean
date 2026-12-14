import MUB7UnitLift
import MUB7Unit4

/-!
# §5 of the unit-pair theorem: excluding three plus three

§5 of `notes/unit-pair.md`. The lifted matrix `H` is kept throughout: the data at the residue
layer alone do not suffice to exclude three plus three, and the main proof uses a first-order
comparison in ℂ₇ together with complex absolute values.

* `ResHad.perp_of_33` (equation (6)): let both ranks of `M` be three, rows `r, r'` equal, columns
  `c, c'` equal, and suppose `Mᵀ` has no nontrivial tangent direction at `r`. If `v` is orthogonal
  to all `M_l / M_r` and `M_r / M_l`, then `v ∈ span{1, e_c - e_c'}`.
* `CHad.col_eq_five_false`: two columns that agree on five rows cannot be orthogonal over ℂ
  (the case `H' = H`).
* `CHad.lift_core`: if both repeated pairs avoid the index 0, comparing `H` with the matrix `H'`
  obtained by the simultaneous swap gives a contradiction.
* `CHad.not_33'`: dephase again and permute the indices to reduce to `lift_core`.
-/

open Matrix

namespace MUB7

variable {K : Type*} [Field K] {M : Matrix (ZMod 7) (ZMod 7) K}


/-- In the case three plus three there are exactly six distinct rows (apply §4 to the
transpose). -/
theorem ResHad.numRows_eq_six_of_33 [CharP K 7] [IsAlgClosed K] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) : numRows M = 6 := by
  have ht : ResHad Mᵀ := h.transpose
  have hrank : (Mᵀ).rank = 3 := by simpa [Matrix.rank_transpose] using h3
  have hrank' : (einv (Mᵀ)).rank = 3 := by
    rw [einv_transpose]
    simpa [Matrix.rank_transpose] using h3'
  have h6 : numCols Mᵀ = 6 := ht.numCols_eq_six_of_33 hrank hrank'
  simpa only [numCols_transpose] using h6

/-- In the case three plus three the transpose has no nontrivial tangent direction either. -/
theorem ResHad.noTangent_transpose_of_33 [CharP K 7] [IsAlgClosed K] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) (r : ZMod 7) : NoTangent Mᵀ r := by
  have ht : ResHad Mᵀ := h.transpose
  have hrank : (Mᵀ).rank = 3 := by simpa [Matrix.rank_transpose] using h3
  have hrank' : (einv (Mᵀ)).rank = 3 := by
    rw [einv_transpose]
    simpa [Matrix.rank_transpose] using h3'
  have h6 : numCols Mᵀ = 6 := ht.numCols_eq_six_of_33 hrank hrank'
  exact ht.noTangent_of_33 hrank hrank' h6 r

/-- If there are exactly six distinct columns, some two columns are equal. -/
theorem exists_eq_cols_of_numCols_six (h6 : numCols M = 6) :
    ∃ c c', c ≠ c' ∧ ∀ i, M i c = M i c' := by
  classical
  by_contra hcon
  push_neg at hcon
  have hinj : Function.Injective (fun j : ZMod 7 => fun i => M i j) := by
    intro c c' hcc
    by_contra hne
    obtain ⟨i, hi⟩ := hcon c c' hne
    exact hi (congrFun hcc i)
  have hinj_on : Set.InjOn (fun j : ZMod 7 => fun i => M i j)
      (↑(Finset.univ : Finset (ZMod 7))) := by
    intro a _ b _ hab
    exact hinj hab
  have hcard : (Finset.univ.image (fun j : ZMod 7 => fun i => M i j)).card
      = (Finset.univ : Finset (ZMod 7)).card :=
    Finset.card_image_iff.mpr hinj_on
  have h7 : (Finset.univ : Finset (ZMod 7)).card = 7 := by simp
  unfold numCols at h6
  rw [hcard] at h6
  omega

/-- The vector `e_c - e_c'`. -/
def deltaVec (c c' : ZMod 7) : ZMod 7 → K :=
  fun j => (if j = c then (1 : K) else 0) - (if j = c' then (1 : K) else 0)

/-! ### Bilinear auxiliary lemmas for `∑ v j * x j` -/

private lemma sum_mul_add (v x y : ZMod 7 → K) :
    (∑ j, v j * (x + y) j) = (∑ j, v j * x j) + (∑ j, v j * y j) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change v j * (x j + y j) = v j * x j + v j * y j
  ring

private lemma sum_mul_smul (v x : ZMod 7 → K) (a : K) :
    (∑ j, v j * (a • x) j) = a * (∑ j, v j * x j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change v j * (a * x j) = a * (v j * x j)
  ring

private lemma sum_add_mul (x y v : ZMod 7 → K) :
    (∑ j, (x + y) j * v j) = (∑ j, x j * v j) + (∑ j, y j * v j) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (x j + y j) * v j = x j * v j + y j * v j
  ring

private lemma sum_smul_mul (a : K) (x v : ZMod 7 → K) :
    (∑ j, (a • x) j * v j) = a * (∑ j, x j * v j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (a * x j) * v j = a * (x j * v j)
  ring

/-- The subspace of vectors entrywise orthogonal to a fixed vector `v` (`v` on the left). -/
private def orthL (v : ZMod 7 → K) : Submodule K (ZMod 7 → K) where
  carrier := {u | ∑ j, v j * u j = 0}
  zero_mem' := by
    exact Finset.sum_eq_zero (fun j _ => by simp)
  add_mem' := by
    intro x y hx hy
    change (∑ j, v j * (x + y) j) = 0
    rw [sum_mul_add, hx, hy, zero_add]
  smul_mem' := by
    intro a x hx
    change (∑ j, v j * (a • x) j) = 0
    rw [sum_mul_smul, hx, mul_zero]

/-- The subspace of vectors entrywise orthogonal to a fixed vector `v` (`v` on the right). -/
private def orthR (v : ZMod 7 → K) : Submodule K (ZMod 7 → K) where
  carrier := {u | ∑ j, u j * v j = 0}
  zero_mem' := by
    exact Finset.sum_eq_zero (fun j _ => by simp)
  add_mem' := by
    intro x y hx hy
    change (∑ j, (x + y) j * v j) = 0
    rw [sum_add_mul, hx, hy, zero_add]
  smul_mem' := by
    intro a x hx
    change (∑ j, (a • x) j * v j) = 0
    rw [sum_smul_mul, hx, mul_zero]

/-! ### Orthogonal complements for the standard dot product -/

/-- The orthogonal complement with respect to the standard dot product `∑ x j * w j`. -/
private def dotOrth (W : Submodule K (ZMod 7 → K)) : Submodule K (ZMod 7 → K) where
  carrier := {x | ∀ w ∈ W, ∑ j, x j * w j = 0}
  zero_mem' := by
    intro w hw
    exact Finset.sum_eq_zero (fun j _ => by simp)
  add_mem' := by
    intro x y hx hy w hw
    have hx' := hx w hw
    have hy' := hy w hw
    calc
      (∑ j, (x + y) j * w j)
          = ∑ j, (x j * w j + y j * w j) := by
              apply Finset.sum_congr rfl
              intro j _
              change (x j + y j) * w j = x j * w j + y j * w j
              ring
      _ = (∑ j, x j * w j) + (∑ j, y j * w j) := Finset.sum_add_distrib
      _ = 0 := by rw [hx', hy', add_zero]
  smul_mem' := by
    intro a x hx w hw
    calc
      (∑ j, (a • x) j * w j)
          = a * (∑ j, x j * w j) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              change (a * x j) * w j = a * (x j * w j)
              ring
      _ = 0 := by rw [hx w hw, mul_zero]

/-! ### Nondegeneracy of the standard dot product, concretely -/

/-- Decomposition into standard basis vectors: `v = ∑ j, v j • e j`. -/
private lemma sum_smul_single (v : ZMod 7 → K) :
    (∑ j : ZMod 7, v j • (Pi.single j (1 : K) : ZMod 7 → K)) = v := by
  funext i
  rw [Finset.sum_apply]
  have h : ∀ j : ZMod 7,
      (v j • (Pi.single j (1 : K) : ZMod 7 → K)) i = if j = i then v i else 0 := by
    intro j
    by_cases hji : j = i
    · rw [hji]
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hji, Ne.symm hji]
  calc (∑ j : ZMod 7, (v j • (Pi.single j (1 : K) : ZMod 7 → K)) i)
      = ∑ j : ZMod 7, (if j = i then v i else 0) :=
        Finset.sum_congr rfl (fun j _ => h j)
    _ = v i := by simp

/-- The vector `x` viewed as the linear functional `v ↦ ∑ j, x j * v j`. -/
private def dotFun (x : ZMod 7 → K) : Module.Dual K (ZMod 7 → K) where
  toFun v := ∑ j, x j * v j
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    change (∑ j, x j * (a • v) j) = a • (∑ j, x j * v j)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The dot product as a linear map from the vector space to its linear dual. -/
private def dotLin : (ZMod 7 → K) →ₗ[K] Module.Dual K (ZMod 7 → K) where
  toFun x := dotFun x
  map_add' x y := by
    apply LinearMap.ext
    intro v
    show (∑ j, (x + y) j * v j) = (∑ j, x j * v j) + (∑ j, y j * v j)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply, add_mul]
  map_smul' a x := by
    apply LinearMap.ext
    intro v
    show (∑ j, (a • x) j * v j) = a • (∑ j, x j * v j)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The standard dot product is nondegenerate: every linear functional is the dot product with
some vector. -/
private lemma dotLin_surjective : Function.Surjective (dotLin (K := K)) := by
  intro f
  refine ⟨fun j => f (Pi.single j (1 : K)), ?_⟩
  apply LinearMap.ext
  intro v
  have h : f v = ∑ j, v j * f (Pi.single j (1 : K)) := by
    conv_lhs => rw [← sum_smul_single (K := K) v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul]
  show (∑ j, f (Pi.single j (1 : K)) * v j) = f v
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Restriction of linear functionals to a subspace. -/
private def restrictDual (W : Submodule K (ZMod 7 → K)) :
    Module.Dual K (ZMod 7 → K) →ₗ[K] Module.Dual K W where
  toFun f := f.comp W.subtype
  map_add' f g := by
    apply LinearMap.ext
    intro w
    rfl
  map_smul' a f := by
    apply LinearMap.ext
    intro w
    rfl

/-- The kernel of the standard dot product composed with restriction is exactly the orthogonal
complement. -/
private lemma ker_restrictDual_comp (W : Submodule K (ZMod 7 → K)) :
    LinearMap.ker ((restrictDual W).comp (dotLin (K := K))) = dotOrth W := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    intro w hw
    have h := congrArg (fun f : Module.Dual K W => f ⟨w, hw⟩) hx
    simpa [restrictDual, dotLin, dotFun, LinearMap.comp_apply] using h
  · intro x hx
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro w
    simpa [restrictDual, dotLin, dotFun, LinearMap.comp_apply]
      using hx (w : ZMod 7 → K) w.2

/-- A finite-dimensional linear dual is isomorphic to its coordinate space (standard linear
algebra). -/
private lemma exists_dual_linEquiv (W : Submodule K (ZMod 7 → K)) :
    Nonempty (Module.Dual K W ≃ₗ[K] (Fin (Module.finrank K W) → K)) := by
  classical
  exact ⟨(Module.finBasis K W).dualBasis.equivFun⟩

/-- A linear functional on a subspace extends to the whole space (standard linear algebra). -/
private lemma restrictDual_surjective (W : Submodule K (ZMod 7 → K)) :
    Function.Surjective (restrictDual W) := by
  classical
  intro g
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl W
  refine ⟨g.comp (Submodule.projectionOnto W q hq), ?_⟩
  apply LinearMap.ext
  intro w
  show g (Submodule.projectionOnto W q hq (w : ZMod 7 → K)) = g w
  rw [Submodule.projectionOnto_apply_left]

/-- A coordinate model of the orthogonal complement for the standard dot product: there is a
surjective linear map to a coordinate space whose kernel is exactly `dotOrth W`. This is the
linear-algebraic content of the nondegeneracy of the standard dot product. -/
private lemma exists_dot_map_fin (W : Submodule K (ZMod 7 → K)) :
    ∃ T : (ZMod 7 → K) →ₗ[K] (Fin (Module.finrank K W) → K),
      LinearMap.ker T = dotOrth W ∧ Function.Surjective T := by
  classical
  obtain ⟨e⟩ := exists_dual_linEquiv (K := K) W
  let C : (ZMod 7 → K) →ₗ[K] Module.Dual K W :=
    (restrictDual W).comp (dotLin (K := K))
  let T : (ZMod 7 → K) →ₗ[K] (Fin (Module.finrank K W) → K) :=
    e.toLinearMap.comp C
  refine ⟨T, ?_, ?_⟩
  · have hker : LinearMap.ker T = dotOrth W := by
      calc LinearMap.ker T = LinearMap.ker C := by
            apply le_antisymm
            · intro x hx
              rw [LinearMap.mem_ker] at hx ⊢
              apply e.injective
              rw [map_zero]
              exact hx
            · intro x hx
              rw [LinearMap.mem_ker] at hx ⊢
              show e (C x) = 0
              rw [hx, map_zero]
        _ = dotOrth W := ker_restrictDual_comp W
    exact hker
  · intro y
    have hCsurj : Function.Surjective C := by
      intro z
      obtain ⟨f, hf⟩ := restrictDual_surjective (K := K) W z
      obtain ⟨x, hx⟩ := dotLin_surjective f
      refine ⟨x, ?_⟩
      show (restrictDual W) (dotLin x) = z
      rw [hx, hf]
    obtain ⟨x, hx⟩ := hCsurj (e.symm y)
    refine ⟨x, ?_⟩
    show e (C x) = y
    rw [hx, LinearEquiv.apply_symm_apply]

/-- The standard dot product is nondegenerate: `dim W + dim W^⊥ = 7`. -/
private lemma dotOrth_finrank (W : Submodule K (ZMod 7 → K)) :
    Module.finrank K (↥W) + Module.finrank K (↥(dotOrth W)) = 7 := by
  classical
  obtain ⟨T, hker, hsurj⟩ := exists_dot_map_fin W
  have hrank := LinearMap.finrank_range_add_finrank_ker T
  have hrange : Module.finrank K (↥(LinearMap.range T)) = Module.finrank K (↥W) := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    rw [Submodule.topEquiv.finrank_eq]
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  rw [hker, hrange] at hrank
  rw [Module.finrank_fintype_fun_eq_card] at hrank
  simpa using hrank

/-- The line spanned by the constant vector `1`. -/
private lemma finrank_span_one :
    Module.finrank K (↥(Submodule.span K
      ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)))) = 1 := by
  have hne : (fun _ : ZMod 7 => (1 : K)) ≠ 0 := by
    intro h
    have h0 : (1 : K) = 0 := congrFun h 0
    exact one_ne_zero h0
  have h : Module.finrank K (↥(Submodule.span K
      ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)))) = 1 :=
    finrank_span_singleton hne
  exact h

/-- If `e` is not in `⟨1⟩`, then `⟨1, e⟩` is two-dimensional. -/
private lemma finrank_span_one_e (e : ZMod 7 → K)
    (he : e ∉ Submodule.span K
      ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K))) :
    Module.finrank K (↥(Submodule.span K
      ({(fun _ : ZMod 7 => (1 : K)), e} : Set (ZMod 7 → K)))) = 2 := by
  classical
  have h1ne : (fun _ : ZMod 7 => (1 : K)) ≠ 0 := by
    intro h
    have h0 : (1 : K) = 0 := congrFun h 0
    exact one_ne_zero h0
  have hene : e ≠ 0 := by
    intro h
    apply he
    rw [h]
    exact Submodule.zero_mem _
  have hU : Module.finrank K (↥(Submodule.span K
      ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)))) = 1 :=
    finrank_span_one (K := K)
  have hV : Module.finrank K (↥(Submodule.span K ({e} : Set (ZMod 7 → K)))) = 1 :=
    finrank_span_singleton hene
  have hsup : Submodule.span K ({(fun _ : ZMod 7 => (1 : K)), e} : Set (ZMod 7 → K)) =
      Submodule.span K ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)) ⊔
        Submodule.span K ({e} : Set (ZMod 7 → K)) := by
    rw [← Submodule.span_union]
    congr 1
  have hinf : Submodule.span K ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)) ⊓
      Submodule.span K ({e} : Set (ZMod 7 → K)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hxV : x ∈ Submodule.span K ({e} : Set (ZMod 7 → K)) := hx.2
    rw [Submodule.mem_span_singleton] at hxV
    obtain ⟨c, hc⟩ := hxV
    have hxc : x = c • e := by
      rw [← hc]
    by_cases hc0 : c = 0
    · rw [hxc, hc0, zero_smul]
    · exfalso
      apply he
      have hec : e = c⁻¹ • x := by
        rw [hxc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [hec]
      exact Submodule.smul_mem _ _ hx.1
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)))
    (Submodule.span K ({e} : Set (ZMod 7 → K)))
  rw [hinf, hU, hV, finrank_bot] at h
  rw [hsup]
  omega

/-- Linear-algebraic core: if `U, V` are three-dimensional, `U ∩ V = ⟨1⟩`, `U ⊥ V`,
`e ⊥ U, V` and `e·e ≠ 0`, then `(U+V)^⊥ = ⟨1, e⟩`; hence every `v` orthogonal to both `U` and
`V` is a linear combination of `1` and `e`. -/
lemma perp_span_one_e
    (U V : Submodule K (ZMod 7 → K)) (e v : ZMod 7 → K)
    (hU : Module.finrank K (↥U) = 3) (hV : Module.finrank K (↥V) = 3)
    (hUV : U ⊓ V =
      Submodule.span K ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)))
    (hperp : ∀ u ∈ U, ∀ w ∈ V, ∑ j, u j * w j = 0)
    (h1U : (fun _ : ZMod 7 => (1 : K)) ∈ U)
    (h1V : (fun _ : ZMod 7 => (1 : K)) ∈ V)
    (heU : ∀ u ∈ U, ∑ j, e j * u j = 0)
    (heV : ∀ w ∈ V, ∑ j, e j * w j = 0)
    (hee : (∑ j, e j * e j) ≠ 0)
    (hvU : ∀ u ∈ U, ∑ j, v j * u j = 0)
    (hvV : ∀ w ∈ V, ∑ j, v j * w j = 0) :
    ∃ α β : K, ∀ j, v j = α + β * e j := by
  have hWdim : Module.finrank K (↥(U ⊔ V)) = 5 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hUV, finrank_span_one (K := K), hU, hV] at h
    omega
  have hOrthDim : Module.finrank K (↥(dotOrth (U ⊔ V))) = 2 := by
    have h := dotOrth_finrank (K := K) (U ⊔ V)
    rw [hWdim] at h
    omega
  have hmem_one : (fun _ : ZMod 7 => (1 : K)) ∈ dotOrth (U ⊔ V) := by
    intro w hw
    obtain ⟨u, hu, v', hv', rfl⟩ := Submodule.mem_sup.mp hw
    have hu0 : (∑ j, u j) = 0 := by
      have := hperp u hu (fun _ : ZMod 7 => (1 : K)) h1V
      simpa using this
    have hv0 : (∑ j, v' j) = 0 := by
      have := hperp (fun _ : ZMod 7 => (1 : K)) h1U v' hv'
      simpa using this
    have hsplit : (∑ j, (fun _ : ZMod 7 => (1 : K)) j * (u + v') j)
        = (∑ j, u j) + (∑ j, v' j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp
    rw [hsplit, hu0, hv0, add_zero]
  have hmem_e : e ∈ dotOrth (U ⊔ V) := by
    intro w hw
    obtain ⟨u, hu, v', hv', rfl⟩ := Submodule.mem_sup.mp hw
    have heu := heU u hu
    have hev := heV v' hv'
    have hsplit : (∑ j, e j * (u + v') j)
        = (∑ j, e j * u j) + (∑ j, e j * v' j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_add]
    rw [hsplit, heu, hev, add_zero]
  have hspan_le : Submodule.span K
      ({(fun _ : ZMod 7 => (1 : K)), e} : Set (ZMod 7 → K)) ≤
        dotOrth (U ⊔ V) := by
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hmem_one
    · exact hmem_e
  have he_not : e ∉ Submodule.span K
      ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)) := by
    intro he
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he
    have hc' : ∀ j, e j = c := by
      intro j
      have hthis := congrFun hc j
      simpa using hthis.symm
    have he1 : (∑ j, e j) = 0 := by
      have := heU (fun _ : ZMod 7 => (1 : K)) h1U
      simpa using this
    have hee0 : (∑ j, e j * e j) = 0 := by
      calc
        (∑ j, e j * e j) = ∑ j, c * e j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hc' j]
        _ = c * (∑ j, e j) := by rw [Finset.mul_sum]
        _ = 0 := by rw [he1, mul_zero]
    exact hee hee0
  have hspan_dim : Module.finrank K (↥(Submodule.span K
      ({(fun _ : ZMod 7 => (1 : K)), e} : Set (ZMod 7 → K)))) = 2 :=
    finrank_span_one_e e he_not
  have hEq : Submodule.span K
      ({(fun _ : ZMod 7 => (1 : K)), e} : Set (ZMod 7 → K)) =
        dotOrth (U ⊔ V) := by
    refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
    rw [hspan_dim, hOrthDim]
  have hv : v ∈ dotOrth (U ⊔ V) := by
    intro w hw
    obtain ⟨u, hu, v', hv', rfl⟩ := Submodule.mem_sup.mp hw
    have hvu := hvU u hu
    have hvv := hvV v' hv'
    have hsplit : (∑ j, v j * (u + v') j)
        = (∑ j, v j * u j) + (∑ j, v j * v' j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_add]
    rw [hsplit, hvu, hvv, add_zero]
  rw [← hEq] at hv
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hv
  refine ⟨α, β, fun j => ?_⟩
  have h := congrFun hαβ j
  simpa [Pi.smul_apply, smul_eq_mul] using h.symm

/-! ### Auxiliary steps for `ResHad.perp_of_33_data` -/

/-- The span of the vectors row `l` divided by row `r`. -/
def ratioU (A : Matrix (ZMod 7) (ZMod 7) K) (r : ZMod 7) : Submodule K (ZMod 7 → K) :=
  Submodule.span K (Set.range fun l : ZMod 7 => (fun j : ZMod 7 => A l j / A r j))

/-- The span of the vectors row `r` divided by row `l`. -/
def ratioV (A : Matrix (ZMod 7) (ZMod 7) K) (r : ZMod 7) : Submodule K (ZMod 7 → K) :=
  Submodule.span K (Set.range fun l : ZMod 7 => (fun j : ZMod 7 => A r j / A l j))

lemma one_mem_ratioU (h : ResHad M) (r : ZMod 7) :
    (fun _ : ZMod 7 => (1 : K)) ∈ ratioU M r := by
  refine Submodule.subset_span ⟨r, ?_⟩
  funext j
  exact div_self (h.ne_zero r j)

lemma one_mem_ratioV (h : ResHad M) (r : ZMod 7) :
    (fun _ : ZMod 7 => (1 : K)) ∈ ratioV M r := by
  refine Submodule.subset_span ⟨r, ?_⟩
  funext j
  exact div_self (h.ne_zero r j)

/-- The row space of the matrix. -/
private def rowSpace (A : Matrix (ZMod 7) (ZMod 7) K) : Submodule K (ZMod 7 → K) :=
  Submodule.span K (Set.range A.row)

/-- The invertible linear map given by entrywise multiplication by `(M r j)⁻¹`. -/
private def rowDivEquiv (h : ResHad M) (r : ZMod 7) :
    (ZMod 7 → K) ≃ₗ[K] (ZMod 7 → K) where
  toFun x j := x j * (M r j)⁻¹
  invFun x j := x j * M r j
  left_inv x := by
    funext j
    show x j * (M r j)⁻¹ * M r j = x j
    rw [mul_assoc, inv_mul_cancel₀ (h.ne_zero r j), mul_one]
  right_inv x := by
    funext j
    show x j * M r j * (M r j)⁻¹ = x j
    rw [mul_assoc, mul_inv_cancel₀ (h.ne_zero r j), mul_one]
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The invertible linear map given by entrywise multiplication by `M r j`. -/
private def rowMulEquiv (h : ResHad M) (r : ZMod 7) :
    (ZMod 7 → K) ≃ₗ[K] (ZMod 7 → K) where
  toFun x j := M r j * x j
  invFun x j := (M r j)⁻¹ * x j
  left_inv x := by
    funext j
    show (M r j)⁻¹ * (M r j * x j) = x j
    rw [← mul_assoc, inv_mul_cancel₀ (h.ne_zero r j), one_mul]
  right_inv x := by
    funext j
    show M r j * ((M r j)⁻¹ * x j) = x j
    rw [← mul_assoc, mul_inv_cancel₀ (h.ne_zero r j), one_mul]
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma ratioU_eq_map (h : ResHad M) (r : ZMod 7) :
    ratioU M r = (rowSpace M).map (rowDivEquiv h r).toLinearMap := by
  unfold ratioU rowSpace
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨M.row l, ⟨l, rfl⟩, by
      funext j
      simp [rowDivEquiv, Matrix.row, div_eq_mul_inv]⟩
  · rintro ⟨y, ⟨l, rfl⟩, rfl⟩
    exact ⟨l, by
      funext j
      simp [rowDivEquiv, Matrix.row, div_eq_mul_inv]⟩

private lemma ratioV_eq_map (h : ResHad M) (r : ZMod 7) :
    ratioV M r = (rowSpace (einv M)).map (rowMulEquiv h r).toLinearMap := by
  unfold ratioV rowSpace
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨(einv M).row l, ⟨l, rfl⟩, by
      funext j
      simp [rowMulEquiv, Matrix.row, einv, div_eq_mul_inv]⟩
  · rintro ⟨y, ⟨l, rfl⟩, rfl⟩
    exact ⟨l, by
      funext j
      simp [rowMulEquiv, Matrix.row, einv, div_eq_mul_inv]⟩

set_option maxHeartbeats 800000 in
/-- Linear equivalences preserve the dimension of subspaces. -/
private lemma finrank_map_linearEquiv (e : (ZMod 7 → K) ≃ₗ[K] (ZMod 7 → K))
    (p : Submodule K (ZMod 7 → K)) :
    Module.finrank K (↥(p.map e.toLinearMap)) = Module.finrank K (↥p) :=
  (Submodule.equivMapOfInjective e.toLinearMap e.injective p).finrank_eq.symm

/-- The dimension of `ratioU M r` equals the row rank (i.e. the rank of `M`). -/
lemma finrank_ratioU_eq (h : ResHad M) (h3 : M.rank = 3) (r : ZMod 7) :
    Module.finrank K (↥(ratioU M r)) = 3 := by
  rw [ratioU_eq_map h r]
  rw [finrank_map_linearEquiv (rowDivEquiv h r) (rowSpace M)]
  unfold rowSpace
  rw [Matrix.finrank_span_range_row M]
  exact h3

/-- The dimension of `ratioV M r` equals the rank of `M⁻`. -/
lemma finrank_ratioV_eq (h : ResHad M) (h3' : (einv M).rank = 3) (r : ZMod 7) :
    Module.finrank K (↥(ratioV M r)) = 3 := by
  rw [ratioV_eq_map h r]
  rw [finrank_map_linearEquiv (rowMulEquiv h r) (rowSpace (einv M))]
  unfold rowSpace
  rw [Matrix.finrank_span_range_row (einv M)]
  exact h3'

lemma finrank_ratio_UV (h : ResHad M) (h3 : M.rank = 3) (h3' : (einv M).rank = 3)
    (r : ZMod 7) :
    Module.finrank K (↥(ratioU M r)) = 3 ∧
      Module.finrank K (↥(ratioV M r)) = 3 :=
  ⟨finrank_ratioU_eq h h3 r, finrank_ratioV_eq h h3' r⟩

lemma perp_delta_ratio [CharP K 7] (h : ResHad M) {r c c' : ZMod 7}
    (hcol : ∀ i, M i c = M i c') :
    (∀ u ∈ ratioU M r, ∀ w ∈ ratioV M r, ∑ j, u j * w j = 0) ∧
      (∀ u ∈ ratioU M r, ∑ j, deltaVec c c' j * u j = 0) ∧
      (∀ w ∈ ratioV M r, ∑ j, deltaVec c c' j * w j = 0) := by
  have hgen : ∀ l l' : ZMod 7,
      (∑ j, (M l j / M r j) * (M r j / M l' j)) = 0 := by
    intro l l'
    have hpt : ∀ j : ZMod 7,
        (M l j / M r j) * (M r j / M l' j) = M l j * (M l' j)⁻¹ := by
      intro j
      have hr : M r j ≠ 0 := h.ne_zero r j
      calc (M l j / M r j) * (M r j / M l' j)
          = M l j * (M r j)⁻¹ * (M r j * (M l' j)⁻¹) := by
              simp only [div_eq_mul_inv]
        _ = M l j * ((M r j)⁻¹ * M r j) * (M l' j)⁻¹ := by ring
        _ = M l j * 1 * (M l' j)⁻¹ := by rw [inv_mul_cancel₀ hr]
        _ = M l j * (M l' j)⁻¹ := by rw [mul_one]
    calc (∑ j, (M l j / M r j) * (M r j / M l' j))
        = ∑ j, M l j * (M l' j)⁻¹ := Finset.sum_congr rfl (fun j _ => hpt j)
      _ = 0 := h.row_orth l l'
  have hsingle : ∀ (d : ZMod 7) (f : ZMod 7 → K),
      (∑ j, (if j = d then (1 : K) else 0) * f j) = f d := by
    intro d f
    have h := Finset.sum_eq_single (s := (Finset.univ : Finset (ZMod 7))) (a := d)
      (f := fun j => (if j = d then (1 : K) else 0) * f j)
      (fun b _ hb => by simp [hb])
      (fun hd => absurd (Finset.mem_univ d) hd)
    simpa using h
  have hdU : ∀ l : ZMod 7,
      (∑ j, deltaVec c c' j * (M l j / M r j)) = 0 := by
    intro l
    have hcalc : (∑ j, deltaVec c c' j * (M l j / M r j))
        = (M l c / M r c) - (M l c' / M r c') := by
      have hsplit : (∑ j, deltaVec c c' j * (M l j / M r j))
          = (∑ j, (if j = c then (1 : K) else 0) * (M l j / M r j))
            - (∑ j, (if j = c' then (1 : K) else 0) * (M l j / M r j)) := by
        simp only [deltaVec, sub_mul, Finset.sum_sub_distrib]
      rw [hsplit, hsingle c, hsingle c']
    rw [hcalc, hcol l, hcol r]
    ring
  have hdV : ∀ l : ZMod 7,
      (∑ j, deltaVec c c' j * (M r j / M l j)) = 0 := by
    intro l
    have hcalc : (∑ j, deltaVec c c' j * (M r j / M l j))
        = (M r c / M l c) - (M r c' / M l c') := by
      have hsplit : (∑ j, deltaVec c c' j * (M r j / M l j))
          = (∑ j, (if j = c then (1 : K) else 0) * (M r j / M l j))
            - (∑ j, (if j = c' then (1 : K) else 0) * (M r j / M l j)) := by
        simp only [deltaVec, sub_mul, Finset.sum_sub_distrib]
      rw [hsplit, hsingle c, hsingle c']
    rw [hcalc, hcol r, hcol l]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u hu w hw
    have hgen2 : ∀ l : ZMod 7,
        (∑ j, (M l j / M r j) * w j) = 0 := by
      intro l
      have hW2 : ratioV M r ≤ orthL (fun j : ZMod 7 => M l j / M r j) := by
        unfold ratioV
        rw [Submodule.span_le]
        rintro _ ⟨l', rfl⟩
        simpa [orthL] using hgen l l'
      simpa [orthL] using hW2 hw
    have hW : ratioU M r ≤ orthR w := by
      unfold ratioU
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      simpa [orthR] using hgen2 l
    simpa [orthR] using hW hu
  · have hW : ratioU M r ≤ orthL (deltaVec c c') := by
      unfold ratioU
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      simpa [orthL] using hdU l
    intro u hu
    simpa [orthL] using hW hu
  · have hW : ratioV M r ≤ orthL (deltaVec c c') := by
      unfold ratioV
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      simpa [orthL] using hdV l
    intro w hw
    simpa [orthL] using hW hw

/-! ### Entrywise scaling lemmas for `core_ratio_data` -/

/-- Entrywise multiplication by row `r`: `d ↦ fun j => d j * M r j`. -/
private def rowScale (M : Matrix (ZMod 7) (ZMod 7) K) (r : ZMod 7) :
    (ZMod 7 → K) →ₗ[K] (ZMod 7 → K) where
  toFun d := fun j => d j * M r j
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Entrywise division by row `r` followed by negation: `d ↦ fun j => -(d j / M r j)`. -/
private def invScale (M : Matrix (ZMod 7) (ZMod 7) K) (r : ZMod 7) :
    (ZMod 7 → K) →ₗ[K] (ZMod 7 → K) where
  toFun d := fun j => -(d j * (M r j)⁻¹)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] private lemma rowScale_apply (M : Matrix (ZMod 7) (ZMod 7) K) (r : ZMod 7)
    (d : ZMod 7 → K) (j : ZMod 7) : rowScale M r d j = d j * M r j := by
  simp [rowScale]

@[simp] private lemma invScale_apply (M : Matrix (ZMod 7) (ZMod 7) K) (r : ZMod 7)
    (d : ZMod 7 → K) (j : ZMod 7) :
    invScale M r d j = -(d j * (M r j)⁻¹) := by
  simp [invScale]

lemma core_ratio_data [CharP K 7] [IsAlgClosed K] (h : ResHad M) (h3 : M.rank = 3)
    (h3' : (einv M).rank = 3) {c c' : ZMod 7} (hcc' : c ≠ c') (r : ZMod 7) :
    ratioU M r ⊓ ratioV M r =
        Submodule.span K ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)) ∧
      (∑ j, deltaVec (K := K) c c' j * deltaVec (K := K) c c' j) ≠ 0 := by
  constructor
  · apply le_antisymm
    · intro d hd
      have hu : rowScale M r d ∈ colSpace Mᵀ := by
        have hle : ratioU M r ≤ Submodule.comap (rowScale M r) (colSpace Mᵀ) := by
          rw [ratioU, Submodule.span_le]
          rintro x ⟨l, rfl⟩
          show rowScale M r (fun j : ZMod 7 => M l j / M r j) ∈ colSpace Mᵀ
          have hgen : rowScale M r (fun j : ZMod 7 => M l j / M r j) = (fun j => M l j) := by
            funext j
            simp only [rowScale_apply]
            rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ (h.ne_zero r j), mul_one]
          rw [hgen]
          have hrow : (fun j : ZMod 7 => M l j) = colv (Mᵀ) l := by
            funext j
            simp [colv, Matrix.transpose_apply]
          rw [hrow]
          exact Submodule.subset_span ⟨l, rfl⟩
        exact hle hd.1
      have hv : invScale M r d ∈ icolSpace Mᵀ := by
        have hle : ratioV M r ≤ Submodule.comap (invScale M r) (icolSpace Mᵀ) := by
          rw [ratioV, Submodule.span_le]
          rintro x ⟨l, rfl⟩
          show invScale M r (fun j : ZMod 7 => M r j / M l j) ∈ icolSpace Mᵀ
          have hgen : invScale M r (fun j : ZMod 7 => M r j / M l j) =
              (fun j => -(M l j)⁻¹) := by
            funext j
            simp only [invScale_apply]
            have hstep : (M r j / M l j) * (M r j)⁻¹ = (M l j)⁻¹ := by
              rw [div_eq_mul_inv]
              calc M r j * (M l j)⁻¹ * (M r j)⁻¹
                  = (M l j)⁻¹ * (M r j * (M r j)⁻¹) := by ring
                _ = (M l j)⁻¹ * 1 := by rw [mul_inv_cancel₀ (h.ne_zero r j)]
                _ = (M l j)⁻¹ := by rw [mul_one]
            rw [hstep]
          rw [hgen]
          have hrow : (fun j : ZMod 7 => -(M l j)⁻¹) = -(icolv (Mᵀ) l) := by
            funext j
            simp [icolv, Matrix.transpose_apply]
          rw [hrow]
          exact Submodule.neg_mem (icolSpace Mᵀ)
            (Submodule.subset_span (s := Set.range (icolv (Mᵀ))) (Set.mem_range_self l))
        exact hle hd.2
      have hpoint : ∀ i,
          rowScale M r d i * (Mᵀ i r)⁻¹ + Mᵀ i r * invScale M r d i = 0 := by
        intro i
        simp only [Matrix.transpose_apply, rowScale_apply, invScale_apply]
        have hr : M r i ≠ 0 := h.ne_zero r i
        have h1 : (d i * M r i) * (M r i)⁻¹ = d i := by
          rw [mul_assoc, mul_inv_cancel₀ hr, mul_one]
        have h2 : M r i * (d i * (M r i)⁻¹) = d i := by
          calc M r i * (d i * (M r i)⁻¹)
              = d i * (M r i * (M r i)⁻¹) := by ring
            _ = d i * 1 := by rw [mul_inv_cancel₀ hr]
            _ = d i := by rw [mul_one]
        rw [mul_neg, h1, h2]
        exact add_neg_cancel (d i)
      have htan : IsTangent Mᵀ r (rowScale M r d) (invScale M r d) := by
        show rowScale M r d ∈ colSpace Mᵀ ∧
          invScale M r d ∈ icolSpace Mᵀ ∧
          (∀ i, rowScale M r d i * (Mᵀ i r)⁻¹ +
            Mᵀ i r * invScale M r d i = 0)
        exact ⟨hu, hv, hpoint⟩
      obtain ⟨t, ht⟩ := h.noTangent_transpose_of_33 h3 h3' r
        (rowScale M r d) (invScale M r d) htan
      have hdj : ∀ j, d j = t := by
        intro j
        have hcongr := congrFun ht j
        simp only [rowScale_apply, Pi.smul_apply, smul_eq_mul, colv,
          Matrix.transpose_apply] at hcongr
        have h' := congrArg (fun x : K => x * (M r j)⁻¹) hcongr
        simp only [mul_assoc, mul_inv_cancel₀ (h.ne_zero r j), mul_one] at h'
        exact h'
      have hmem : d ∈ Submodule.span K ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)) := by
        have hdconst : d = fun _ : ZMod 7 => t := by
          funext j
          exact hdj j
        rw [hdconst]
        have heq : (fun _ : ZMod 7 => t) = t • (fun _ : ZMod 7 => (1 : K)) := by
          funext j
          simp
        rw [heq]
        exact Submodule.smul_mem _ t (Submodule.subset_span (by simp))
      exact hmem
    · rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ⟨one_mem_ratioU h r, one_mem_ratioV h r⟩
  · have hval : ∀ j : ZMod 7,
        deltaVec (K := K) c c' j * deltaVec (K := K) c c' j =
          (if j = c then (1 : K) else 0) + (if j = c' then (1 : K) else 0) := by
      intro j
      simp only [deltaVec]
      by_cases hc : j = c
      · have hjc' : ¬ (j = c') := by
          rw [hc]
          exact hcc'
        rw [if_pos hc, if_neg hjc']
        norm_num
      · have hjc : ¬ (j = c) := hc
        rw [if_neg hjc]
        by_cases hc' : j = c'
        · rw [if_pos hc']
          norm_num
        · rw [if_neg hc']
          norm_num
    have hsum : (∑ j : ZMod 7,
        deltaVec (K := K) c c' j * deltaVec (K := K) c c' j) = ((2 : ℕ) : K) := by
      calc (∑ j : ZMod 7,
            deltaVec (K := K) c c' j * deltaVec (K := K) c c' j)
          = ∑ j : ZMod 7,
              ((if j = c then (1 : K) else 0) + (if j = c' then (1 : K) else 0)) :=
              Finset.sum_congr rfl (fun j _ => hval j)
        _ = (∑ j : ZMod 7, (if j = c then (1 : K) else 0)) +
              (∑ j : ZMod 7, (if j = c' then (1 : K) else 0)) := by
              rw [Finset.sum_add_distrib]
        _ = ((2 : ℕ) : K) := by
              have hc1 : (∑ j : ZMod 7, (if j = c then (1 : K) else 0)) = 1 := by
                simp
              have hc2 : (∑ j : ZMod 7, (if j = c' then (1 : K) else 0)) = 1 := by
                simp
              rw [hc1, hc2]
              norm_num
    rw [hsum]
    intro h2
    have hdvd : (7 : ℕ) ∣ 2 := (CharP.cast_eq_zero_iff K 7 2).mp h2
    have hle : 7 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega

lemma v_orth_ratio_UV {r : ZMod 7} {v : ZMod 7 → K}
    (h1 : ∀ l, ∑ j, v j * (M l j / M r j) = 0)
    (h2 : ∀ l, ∑ j, v j * (M r j / M l j) = 0) :
    (∀ u ∈ ratioU M r, ∑ j, v j * u j = 0) ∧
      (∀ w ∈ ratioV M r, ∑ j, v j * w j = 0) := by
  constructor
  · have hW : ratioU M r ≤ orthL v := by
      unfold ratioU
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      simpa [orthL] using h1 l
    intro u hu
    simpa [orthL] using hW hu
  · have hW : ratioV M r ≤ orthL v := by
      unfold ratioV
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      simpa [orthL] using h2 l
    intro w hw
    simpa [orthL] using hW hw

/-- The geometric data of equation (6): `NoTangent Mᵀ r` gives `U₀ ∩ V₀ = ⟨1⟩`; the equal columns
make `e_c - e_c'` orthogonal to both `U₀` and `V₀`; and `h1, h2` make `v` orthogonal to both. -/
lemma ResHad.perp_of_33_data [CharP K 7] [IsAlgClosed K] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) {r r' c c' : ZMod 7}
    (hrr' : r ≠ r') (hcc' : c ≠ c') (hrow : ∀ j, M r j = M r' j) (hcol : ∀ i, M i c = M i c')
    (v : ZMod 7 → K)
    (h1 : ∀ l, ∑ j, v j * (M l j / M r j) = 0) (h2 : ∀ l, ∑ j, v j * (M r j / M l j) = 0) :
    ∃ U : Submodule K (ZMod 7 → K), ∃ V : Submodule K (ZMod 7 → K),
      Module.finrank K (↥U) = 3 ∧ Module.finrank K (↥V) = 3 ∧
      U ⊓ V = Submodule.span K ({(fun _ : ZMod 7 => (1 : K))} : Set (ZMod 7 → K)) ∧
      (∀ u ∈ U, ∀ w ∈ V, ∑ j, u j * w j = 0) ∧
      (fun _ : ZMod 7 => (1 : K)) ∈ U ∧
      (fun _ : ZMod 7 => (1 : K)) ∈ V ∧
      (∀ u ∈ U, ∑ j, deltaVec c c' j * u j = 0) ∧
      (∀ w ∈ V, ∑ j, deltaVec c c' j * w j = 0) ∧
      (∑ j, deltaVec (K := K) c c' j * deltaVec (K := K) c c' j) ≠ 0 ∧
      (∀ u ∈ U, ∑ j, v j * u j = 0) ∧
      (∀ w ∈ V, ∑ j, v j * w j = 0) := by
  obtain ⟨hU, hV⟩ := finrank_ratio_UV h h3 h3' r
  obtain ⟨hperp, hdU, hdV⟩ := perp_delta_ratio h hcol
  obtain ⟨hinf, hee⟩ := core_ratio_data h h3 h3' hcc' r
  obtain ⟨hvU, hvV⟩ := v_orth_ratio_UV h1 h2
  exact ⟨ratioU M r, ratioV M r, hU, hV, hinf, hperp,
    one_mem_ratioU h r, one_mem_ratioV h r, hdU, hdV, hee, hvU, hvV⟩

/-- Equation (6). -/
theorem ResHad.perp_of_33 [CharP K 7] [IsAlgClosed K] (h : ResHad M)
    (h3 : M.rank = 3) (h3' : (einv M).rank = 3) {r r' c c' : ZMod 7}
    (hrr' : r ≠ r') (hcc' : c ≠ c') (hrow : ∀ j, M r j = M r' j) (hcol : ∀ i, M i c = M i c')
    (v : ZMod 7 → K)
    (h1 : ∀ l, ∑ j, v j * (M l j / M r j) = 0) (h2 : ∀ l, ∑ j, v j * (M r j / M l j) = 0) :
    ∃ α β : K, ∀ j, v j = α + β * ((if j = c then 1 else 0) - (if j = c' then 1 else 0)) := by
  obtain ⟨U, V, hU, hV, hUV, hperp, h1U, h1V, heU, heV, hee, hvU, hvV⟩ :=
    ResHad.perp_of_33_data h h3 h3' hrr' hcc' hrow hcol v h1 h2
  obtain ⟨α, β, hαβ⟩ :=
    perp_span_one_e (K := K) U V (deltaVec c c') v
      hU hV hUV hperp h1U h1V heU heV hee hvU hvV
  refine ⟨α, β, fun j => ?_⟩
  simpa only [deltaVec] using hαβ j

/-- The case `H' = H`: the two columns agree on the five rows other than `r, r'`, and complex
orthogonality would require two unimodular complex numbers to sum to `-5`. -/
theorem CHad.col_eq_five_false {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    {r r' c c' : ZMod 7} (hcc' : c ≠ c') (heq : ∀ i, i ≠ r → i ≠ r' → H i c = H i c') :
    False := by
  classical
  have hne : ∀ i j, H i j ≠ 0 := by
    intro i j h0
    have h1 := h.norm_one i j
    rw [h0, norm_zero] at h1
    norm_num at h1
  set a : ZMod 7 → ℂ := fun i => H i c / H i c' with ha
  have hnorm : ∀ i, ‖a i‖ = 1 := by
    intro i
    simp only [ha]
    rw [norm_div, h.norm_one i c, h.norm_one i c']
    norm_num
  have hone : ∀ i, H i c = H i c' → a i = 1 := by
    intro i he
    simp only [ha]
    rw [he]
    exact div_self (hne i c')
  have hsum : ∑ i, a i = 0 := by
    have hc := h.col_orth c c'
    rw [if_neg hcc'] at hc
    simpa [ha] using hc
  by_cases hrr : r = r'
  · have heq' : ∀ i, i ≠ r → H i c = H i c' := by
      intro i hi
      exact heq i hi (fun h' => hi (h'.trans hrr.symm))
    have hterm : ∀ i ∈ (Finset.univ.erase r : Finset (ZMod 7)), a i = 1 := by
      intro i hi
      exact hone i (heq' i (Finset.mem_erase.mp hi).1)
    have hcard : (Finset.univ.erase r : Finset (ZMod 7)).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r)]
      simp
    have hsum_s : ∑ i ∈ (Finset.univ.erase r), a i = 6 := by
      calc ∑ i ∈ (Finset.univ.erase r), a i
          = ∑ i ∈ (Finset.univ.erase r), (1 : ℂ) := Finset.sum_congr rfl hterm
        _ = (((Finset.univ.erase r : Finset (ZMod 7)).card : ℕ) : ℂ) := by simp
        _ = 6 := by rw [hcard]; norm_num
    have hins : (Finset.univ : Finset (ZMod 7)) = insert r (Finset.univ.erase r) := by
      ext i
      by_cases hir : i = r
      · simp [hir]
      · simp [hir]
    have hnot : r ∉ (Finset.univ.erase r : Finset (ZMod 7)) := by simp
    have hsplit : ∑ i, a i = a r + ∑ i ∈ (Finset.univ.erase r), a i := by
      conv_lhs => rw [hins]
      rw [Finset.sum_insert hnot]
    have h0 : a r + 6 = 0 := by
      rw [hsplit, hsum_s] at hsum
      exact hsum
    have har : a r = -6 := by linear_combination h0
    have hre : (a r).re = -6 := by rw [har]; norm_num
    have hbound := Complex.abs_re_le_norm (a r)
    rw [hre, hnorm r] at hbound
    norm_num at hbound
  · set s : Finset (ZMod 7) := (Finset.univ.erase r).erase r' with hs
    have hterm : ∀ i ∈ s, a i = 1 := by
      intro i hi
      rw [hs] at hi
      have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hir' : i ≠ r' := (Finset.mem_erase.mp hi).1
      exact hone i (heq i hir hir')
    have hmem_r' : r' ∈ (Finset.univ.erase r : Finset (ZMod 7)) :=
      Finset.mem_erase.mpr ⟨Ne.symm hrr, Finset.mem_univ r'⟩
    have hcard : s.card = 5 := by
      rw [hs, Finset.card_erase_of_mem hmem_r', Finset.card_erase_of_mem (Finset.mem_univ r)]
      simp
    have hsum_s : ∑ i ∈ s, a i = 5 := by
      calc ∑ i ∈ s, a i
          = ∑ i ∈ s, (1 : ℂ) := Finset.sum_congr rfl hterm
        _ = ((s.card : ℕ) : ℂ) := by simp
        _ = 5 := by rw [hcard]; norm_num
    have hins : (Finset.univ : Finset (ZMod 7)) = insert r (insert r' s) := by
      ext i
      by_cases hir : i = r
      · simp [hir]
      · by_cases hir' : i = r'
        · simp [hir, hir']
        · rw [hs]
          simp [hir, hir']
    have hnot1 : r ∉ insert r' s := by
      intro hr
      rcases Finset.mem_insert.mp hr with h' | h'
      · exact hrr h'
      · rw [hs] at h'
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp h').2).1 rfl
    have hnot2 : r' ∉ s := by
      intro h'
      rw [hs] at h'
      exact (Finset.mem_erase.mp h').1 rfl
    have hsplit : ∑ i, a i = a r + a r' + ∑ i ∈ s, a i := by
      rw [hins, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      ring
    have h0 : a r + a r' + 5 = 0 := by
      rw [hsplit, hsum_s] at hsum
      exact hsum
    have hneg : a r + a r' = -5 := by linear_combination h0
    have hre : (a r).re + (a r').re = -5 := by
      have h' := congrArg Complex.re hneg
      simpa using h'
    have h1 := Complex.abs_re_le_norm (a r)
    have h2 := Complex.abs_re_le_norm (a r')
    rw [hnorm r] at h1
    rw [hnorm r'] at h2
    have hlow : -2 ≤ (a r).re + (a r').re := by
      have e1 := (abs_le.mp h1).1
      have e2 := (abs_le.mp h2).1
      linarith
    rw [hre] at hlow
    norm_num at hlow

/-! ### Case lemmas for `lift_core` -/

/-- The matrix obtained by simultaneously swapping two rows and two columns. -/
private noncomputable def swapMat (H : Matrix (ZMod 7) (ZMod 7) ℂ)
    (r r' c c' : ZMod 7) : Matrix (ZMod 7) (ZMod 7) ℂ :=
  fun i j => H ((Equiv.swap r r') i) ((Equiv.swap c c') j)

/-- The case `H' = H`. -/
private lemma lift_core_eq_case {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    {r r' c c' : ZMod 7} (hcc' : c ≠ c')
    (hEq : swapMat H r r' c c' = H) : False := by
  apply CHad.col_eq_five_false h (r := r) (r' := r') hcc'
  intro i hir hir'
  have := congrFun (congrFun hEq i) c
  simp only [swapMat] at this
  rw [Equiv.swap_apply_of_ne_of_ne hir hir', Equiv.swap_apply_left] at this
  exact this.symm

/-- L1: simultaneously swapping two rows and two columns, none of them with index 0, preserves
`CHad`. -/
private lemma swapMat_CHad {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    {r r' c c' : ZMod 7} (hr : r ≠ 0) (hr' : r' ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0) :
    CHad (swapMat H r r' c c') := by
  set σ := Equiv.swap r r' with hσ
  set τ := Equiv.swap c c' with hτ
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hr) (Ne.symm hr')
  have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hc) (Ne.symm hc')
  have hS : ∀ i j, swapMat H r r' c c' i j = H (σ i) (τ j) := fun i j => rfl
  refine ⟨fun i j => by rw [hS]; exact h.norm_one _ _, fun j => by rw [hS, hσ0]; exact h.row0 _,
    fun i => by rw [hS, hτ0]; exact h.col0 _, fun i i' => ?_, fun j j' => ?_⟩
  · simp only [hS]
    rw [show (∑ j, H (σ i) (τ j) / H (σ i') (τ j)) = ∑ b, H (σ i) b / H (σ i') b from
      Equiv.sum_comp τ (fun b => H (σ i) b / H (σ i') b), h.row_orth]
    by_cases hii : i = i'
    · simp [hii]
    · have : σ i ≠ σ i' := fun e => hii (σ.injective e)
      simp [hii, this]
  · simp only [hS]
    rw [show (∑ i, H (σ i) (τ j) / H (σ i) (τ j')) = ∑ a, H a (τ j) / H a (τ j') from
      Equiv.sum_comp σ (fun a => H a (τ j) / H a (τ j')), h.col_orth]
    by_cases hjj : j = j'
    · simp [hjj]
    · have : τ j ≠ τ j' := fun e => hjj (τ.injective e)
      simp [hjj, this]

/-- L2: swapping two equal rows and two equal columns does not change the reduction. -/
private lemma redMat_swapMat {H : Matrix (ZMod 7) (ZMod 7) ℂ} {r r' c c' : ZMod 7}
    (hrow : ∀ j, redMat H r j = redMat H r' j) (hcol : ∀ i, redMat H i c = redMat H i c')
    (i j : ZMod 7) : red (ι (swapMat H r r' c c' i j)) = red (ι (H i j)) := by
  have hR : ∀ x y, redMat H ((Equiv.swap r r') x) y = redMat H x y := by
    intro x y
    by_cases hx : x = r
    · subst hx; rw [Equiv.swap_apply_left]; exact (hrow y).symm
    · by_cases hx' : x = r'
      · subst hx'; rw [Equiv.swap_apply_right]; exact hrow y
      · rw [Equiv.swap_apply_of_ne_of_ne hx hx']
  have hC : ∀ x y, redMat H x ((Equiv.swap c c') y) = redMat H x y := by
    intro x y
    by_cases hy : y = c
    · subst hy; rw [Equiv.swap_apply_left]; exact (hcol x).symm
    · by_cases hy' : y = c'
      · subst hy'; rw [Equiv.swap_apply_right]; exact hcol x
      · rw [Equiv.swap_apply_of_ne_of_ne hy hy']
  have := (hC ((Equiv.swap r r') i) j).trans (hR i j)
  simpa [redMat, swapMat] using this

/-- L3: the row version of the first-order comparison. -/
private lemma first_order_row {H H' : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H) (h' : CHad H')
    (hu : ∀ i j, ‖ι (H i j)‖ = 1) (hu' : ∀ i j, ‖ι (H' i j)‖ = 1)
    (hred : ∀ i j, red (ι (H' i j)) = red (ι (H i j)))
    (η : ℂ_[7]) (hη : η ≠ 0) (hle : ∀ i j, ‖ι (H' i j / H i j) - 1‖ ≤ ‖η‖) (a l : ZMod 7) :
    ∑ j, (redMat H a j / redMat H l j) *
      (red ((ι (H' a j / H a j) - 1) / η) - red ((ι (H' l j / H l j) - 1) / η)) = 0 := by
  classical
  set q : ZMod 7 → ZMod 7 → ℂ_[7] := fun i j => ι (H' i j / H i j) with hq
  set g : ZMod 7 → ZMod 7 → ℂ_[7] := fun i j => ι (H i j) with hg
  have hg1 : ∀ i j, ‖g i j‖ = 1 := hu
  have hg0 : ∀ i j, g i j ≠ 0 := fun i j e => by have := hg1 i j; rw [e, norm_zero] at this; norm_num at this
  have hq1 : ∀ i j, ‖q i j‖ = 1 := fun i j => by
    show ‖ι (H' i j / H i j)‖ = 1
    rw [map_div₀, norm_div, hu, hu', div_one]
  have hsubn : ∀ x y : ℂ_[7], ‖x - y‖ ≤ max ‖x‖ ‖y‖ := fun x y => by
    rw [sub_eq_add_neg]
    simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)
  have hq0 : ∀ i j, q i j ≠ 0 := fun i j e => by have := hq1 i j; rw [e, norm_zero] at this; norm_num at this
  have hηpos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have hH'q : ∀ i j, ι (H' i j) = q i j * g i j := by
    intro i j
    simp only [hq, hg, map_div₀]
    rw [div_mul_cancel₀ _ (show ι (H i j) ≠ 0 from hg0 i j)]
  -- exact identity
  have hsum : ∑ j, (g a j / g l j) * (((q a j - 1) / η - (q l j - 1) / η) * (q l j)⁻¹) = 0 := by
    have e1 : ∑ j, g a j / g l j = ι (if a = l then 7 else 0) := by
      rw [← h.row_orth a l, map_sum]
      simp [hg, map_div₀]
    have e2 : ∑ j, ι (H' a j) / ι (H' l j) = ι (if a = l then 7 else 0) := by
      rw [← h'.row_orth a l, map_sum]
      simp [map_div₀]
    have hterm : ∀ j, (g a j / g l j) * (((q a j - 1) / η - (q l j - 1) / η) * (q l j)⁻¹) =
        (ι (H' a j) / ι (H' l j) - g a j / g l j) / η := by
      intro j
      rw [hH'q, hH'q]
      field_simp [hg0, hq0, hη]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, e2, e1, sub_self, zero_div]
  -- reduction
  have hδ : ∀ i j, ‖(q i j - 1) / η‖ ≤ 1 := by
    intro i j
    rw [norm_div]
    exact (div_le_one hηpos).mpr (hle i j)
  have hredq : ∀ i j, red (q i j) = 1 := by
    intro i j
    simp only [hq, map_div₀]
    rw [div_eq_mul_inv, red_mul (hu' i j).le (by rw [norm_inv, hu]; norm_num), red_inv (hu i j),
      hred, mul_inv_cancel₀ (red_ne_zero_of_norm_eq_one (hu i j))]
  have hr := congrArg red hsum
  rw [red_zero, red_sum _ _ (fun j _ => by
    rw [norm_mul, norm_mul, norm_inv, hq1, norm_div, hg1, hg1]
    simpa using (hsubn _ _).trans (max_le (hδ a j) (hδ l j)))] at hr
  rw [← hr]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hga : red (g a j / g l j) = redMat H a j / redMat H l j := by
    rw [div_eq_mul_inv, red_mul (hg1 a j).le (by rw [norm_inv, hg1]; norm_num), red_inv (hg1 l j)]
    rfl
  rw [red_mul (by rw [norm_div, hg1, hg1]; norm_num)
      (by rw [norm_mul, norm_inv, hq1, inv_one, mul_one]
          exact (hsubn _ _).trans (max_le (hδ a j) (hδ l j))),
    red_mul ((hsubn _ _).trans (max_le (hδ a j) (hδ l j)))
      (by rw [norm_inv, hq1]; norm_num),
    red_inv (hq1 l j), hredq, inv_one, mul_one, red_sub (hδ a j) (hδ l j), hga]

/-- The case `H' ≠ H` (first-order comparison). -/
private lemma lift_core_neq_case {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1)
    (h3 : (redMat H).rank = 3) (h3' : (einv (redMat H)).rank = 3)
    {r r' c c' : ZMod 7} (hrr' : r ≠ r') (hcc' : c ≠ c')
    (hr : r ≠ 0) (hr' : r' ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hrow : ∀ j, redMat H r j = redMat H r' j)
    (hcol : ∀ i, redMat H i c = redMat H i c')
    (hne : swapMat H r r' c c' ≠ H) : False := by
  classical
  set σ := Equiv.swap r r' with hσ
  set τ := Equiv.swap c c' with hτ
  set H' := swapMat H r r' c c' with hH'
  have hS : ∀ i j, H' i j = H (σ i) (τ j) := fun i j => rfl
  have h' : CHad H' := swapMat_CHad h hr hr' hc hc'
  have hu' : ∀ i j, ‖ι (H' i j)‖ = 1 := fun i j => hu _ _
  have hred : ∀ i j, red (ι (H' i j)) = red (ι (H i j)) := redMat_swapMat hrow hcol
  have hH0 : ∀ i j, H i j ≠ 0 := fun i j e => by
    have := h.norm_one i j; rw [e, norm_zero] at this; norm_num at this
  have hσσ : ∀ x, σ (σ x) = x := fun x => Equiv.swap_apply_self _ _ _
  have hττ : ∀ x, τ (τ x) = x := fun x => Equiv.swap_apply_self _ _ _
  -- η: the first-order deviation of largest norm
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p : ZMod 7 × ZMod 7 =>
    ‖ι (H' p.1 p.2 / H p.1 p.2) - 1‖)
  set η := ι (H' p.1 p.2 / H p.1 p.2) - 1 with hηdef
  have hle : ∀ i j, ‖ι (H' i j / H i j) - 1‖ ≤ ‖η‖ := fun i j => hp (i, j)
  have hη : η ≠ 0 := by
    intro h0
    apply hne
    funext i j
    have h1 := hle i j
    rw [h0, norm_zero] at h1
    have hz : ι (H' i j / H i j) = 1 := sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    have : H' i j / H i j = 1 := ι.injective (by rw [hz, map_one])
    exact (div_eq_one_iff_eq (hH0 i j)).mp this
  set D : ZMod 7 → ZMod 7 → k7 := fun i j => red ((ι (H' i j / H i j) - 1) / η) with hDdef
  have hD1 : D p.1 p.2 = 1 := by
    simp only [hDdef]
    rw [← hηdef, div_self hη, red_one]
  set M := redMat H with hM
  have hrowid := first_order_row h h' hu hu' hred η hη hle
  have hcolid : ∀ a l, ∑ i, (M i a / M i l) * (D i a - D i l) = 0 := by
    intro a l
    have := first_order_row h.transpose h'.transpose (fun i j => hu j i) (fun i j => hu' j i)
      (fun i j => hred j i) η hη (fun i j => hle j i) a l
    simpa [redMat_transpose, Matrix.transpose_apply, hDdef, hM] using this
  -- antisymmetry
  have hredq : ∀ i j, red (ι (H' i j / H i j)) = 1 := by
    intro i j
    rw [map_div₀, div_eq_mul_inv, red_mul (hu' i j).le (by rw [norm_inv, hu]; norm_num),
      red_inv (hu i j), hred, mul_inv_cancel₀ (red_ne_zero_of_norm_eq_one (hu i j))]
  have hanti : ∀ i j, D (σ i) (τ j) = -D i j := by
    intro i j
    have e : H' (σ i) (τ j) / H (σ i) (τ j) = (H' i j / H i j)⁻¹ := by
      rw [hS, hσσ, hττ, inv_div]
      rfl
    simp only [hDdef]
    rw [e, map_inv₀]
    set qq := ι (H' i j / H i j) with hqq
    have hq1 : ‖qq‖ = 1 := by rw [hqq, map_div₀, norm_div, hu', hu, div_one]
    have hq0 : qq ≠ 0 := fun e0 => by rw [e0, norm_zero] at hq1; norm_num at hq1
    have hδ : ‖(qq - 1) / η‖ ≤ 1 := by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hη)).mpr (hle i j)
    rw [show (qq⁻¹ - 1) / η = -((qq - 1) / η) * qq⁻¹ by field_simp; ring,
      red_mul (by rw [norm_neg]; exact hδ) (by rw [norm_inv, hq1]; norm_num),
      red_neg hδ, red_inv hq1, hqq, hredq, inv_one, mul_one]
  -- D vanishes on row 0 and column 0
  have hDcol0 : ∀ i, D i 0 = 0 := by
    intro i
    simp only [hDdef]
    rw [hS, show τ 0 = 0 from Equiv.swap_apply_of_ne_of_ne (Ne.symm hc) (Ne.symm hc'),
      h.col0, h.col0, div_one, map_one, sub_self, zero_div, red_zero]
  have hDrow0 : ∀ j, D 0 j = 0 := by
    intro j
    simp only [hDdef]
    rw [hS, show σ 0 = 0 from Equiv.swap_apply_of_ne_of_ne (Ne.symm hr) (Ne.symm hr'),
      h.row0, h.row0, div_one, map_one, sub_self, zero_div, red_zero]
  have hRH := h.resHad hu
  have h2ne : (2 : k7) ≠ 0 := by
    intro h2
    have := (CharP.cast_eq_zero_iff k7 7 2).mp (by exact_mod_cast h2)
    omega
  -- rows: D_r = D_r'
  have hrowsD : ∀ j, D r j = D r' j := by
    set v : ZMod 7 → k7 := fun j => D r j - D r' j with hv
    have h1 : ∀ l, ∑ j, v j * (M l j / M r j) = 0 := by
      intro l
      calc ∑ j, v j * (M l j / M r j)
          = ∑ j, ((M l j / M r' j) * (D l j - D r' j) - (M l j / M r j) * (D l j - D r j)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← hrow j]; simp only [hv]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib, hrowid l r', hrowid l r, sub_zero]
    have h2 : ∀ l, ∑ j, v j * (M r j / M l j) = 0 := by
      intro l
      calc ∑ j, v j * (M r j / M l j)
          = ∑ j, ((M r j / M l j) * (D r j - D l j) - (M r' j / M l j) * (D r' j - D l j)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← hrow j]; simp only [hv]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib, hrowid r l, hrowid r' l, sub_zero]
    obtain ⟨α, β, hαβ⟩ := hRH.perp_of_33 h3 h3' hrr' hcc' hrow hcol v h1 h2
    have hvτ : ∀ j, v (τ j) = v j := by
      intro j
      have a1 := hanti r' j
      have a2 := hanti r j
      rw [show σ r' = r from Equiv.swap_apply_right _ _] at a1
      rw [show σ r = r' from Equiv.swap_apply_left _ _] at a2
      simp only [hv]
      rw [a1, a2]; ring
    have hc1 := hαβ c
    have hc2 := hαβ c'
    have hcc := hvτ c
    rw [show τ c = c' from Equiv.swap_apply_left _ _] at hcc
    simp only [if_pos rfl, ite_true, ite_false, if_neg hcc', if_neg (Ne.symm hcc')] at hc1 hc2
    have hβ : β = 0 := by
      have : (2 : k7) * β = 0 := by linear_combination hc2 - hc1 - hcc
      exact (mul_eq_zero.mp this).resolve_left h2ne
    have h0 := hαβ 0
    simp only [if_neg (Ne.symm hc), if_neg (Ne.symm hc'), sub_self, mul_zero, add_zero] at h0
    have hv0 : v 0 = 0 := by simp only [hv, hDcol0, sub_self]
    have hα : α = 0 := by rw [← h0, hv0]
    intro j
    have := hαβ j
    rw [hα, hβ, zero_mul, add_zero] at this
    exact sub_eq_zero.mp this
  -- columns: D_·c = D_·c'
  have hcolsD : ∀ i, D i c = D i c' := by
    set w : ZMod 7 → k7 := fun i => D i c - D i c' with hw
    have hRT := hRH.transpose
    have h3T : Mᵀ.rank = 3 := by rw [Matrix.rank_transpose]; exact h3
    have h3T' : (einv Mᵀ).rank = 3 := by rw [einv_transpose, Matrix.rank_transpose]; exact h3'
    have h1 : ∀ l, ∑ i, w i * (Mᵀ l i / Mᵀ c i) = 0 := by
      intro l
      calc ∑ i, w i * (Mᵀ l i / Mᵀ c i)
          = ∑ i, ((M i l / M i c') * (D i l - D i c') - (M i l / M i c) * (D i l - D i c)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp only [Matrix.transpose_apply]
            rw [← hcol i]; simp only [hw]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib, hcolid l c', hcolid l c, sub_zero]
    have h2 : ∀ l, ∑ i, w i * (Mᵀ c i / Mᵀ l i) = 0 := by
      intro l
      calc ∑ i, w i * (Mᵀ c i / Mᵀ l i)
          = ∑ i, ((M i c / M i l) * (D i c - D i l) - (M i c' / M i l) * (D i c' - D i l)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp only [Matrix.transpose_apply]
            rw [← hcol i]; simp only [hw]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib, hcolid c l, hcolid c' l, sub_zero]
    obtain ⟨α, β, hαβ⟩ := hRT.perp_of_33 h3T h3T' hcc' hrr' (fun j => hcol j) (fun i => hrow i)
      w h1 h2
    have hwσ : ∀ i, w (σ i) = w i := by
      intro i
      have a1 := hanti i c'
      have a2 := hanti i c
      rw [show τ c' = c from Equiv.swap_apply_right _ _] at a1
      rw [show τ c = c' from Equiv.swap_apply_left _ _] at a2
      simp only [hw]
      rw [a1, a2]; ring
    have hr1 := hαβ r
    have hr2 := hαβ r'
    have hrr := hwσ r
    rw [show σ r = r' from Equiv.swap_apply_left _ _] at hrr
    simp only [if_pos rfl, ite_true, ite_false, if_neg hrr', if_neg (Ne.symm hrr')] at hr1 hr2
    have hβ : β = 0 := by
      have : (2 : k7) * β = 0 := by linear_combination hr2 - hr1 - hrr
      exact (mul_eq_zero.mp this).resolve_left h2ne
    have h0 := hαβ 0
    simp only [if_neg (Ne.symm hr), if_neg (Ne.symm hr'), sub_self, mul_zero, add_zero] at h0
    have hw0 : w 0 = 0 := by simp only [hw, hDrow0, sub_self]
    have hα : α = 0 := by rw [← h0, hw0]
    intro i
    have := hαβ i
    rw [hα, hβ, zero_mul, add_zero] at this
    exact sub_eq_zero.mp this
  -- D is invariant under the swap and antisymmetric, hence zero
  have hRσ : ∀ x y, D (σ x) y = D x y := by
    intro x y
    by_cases hx : x = r
    · subst hx; rw [Equiv.swap_apply_left]; exact (hrowsD y).symm
    · by_cases hx' : x = r'
      · subst hx'; rw [Equiv.swap_apply_right]; exact hrowsD y
      · rw [Equiv.swap_apply_of_ne_of_ne hx hx']
  have hCτ : ∀ x y, D x (τ y) = D x y := by
    intro x y
    by_cases hy : y = c
    · subst hy; rw [Equiv.swap_apply_left]; exact (hcolsD x).symm
    · by_cases hy' : y = c'
      · subst hy'; rw [Equiv.swap_apply_right]; exact hcolsD x
      · rw [Equiv.swap_apply_of_ne_of_ne hy hy']
  have hz : D p.1 p.2 = 0 := by
    have := hanti p.1 p.2
    rw [hRσ, hCτ] at this
    have h2D : (2 : k7) * D p.1 p.2 = 0 := by linear_combination this
    exact (mul_eq_zero.mp h2D).resolve_left h2ne
  rw [hD1] at hz
  exact one_ne_zero hz

/-- Core of the lifting argument: a contradiction when the repeated pairs avoid the index 0. -/
theorem CHad.lift_core {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1)
    (h3 : (redMat H).rank = 3) (h3' : (einv (redMat H)).rank = 3)
    {r r' c c' : ZMod 7} (hrr' : r ≠ r') (hcc' : c ≠ c')
    (hr : r ≠ 0) (hr' : r' ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hrow : ∀ j, redMat H r j = redMat H r' j) (hcol : ∀ i, redMat H i c = redMat H i c') :
    False := by
  classical
  by_cases hEq : swapMat H r r' c c' = H
  · exact lift_core_eq_case h hcc' hEq
  · exact lift_core_neq_case h hu h3 h3' hrr' hcc' hr hr' hc hc' hrow hcol hEq

/-! ### Dephasing and reindexing lemmas for `exists_33_reduction` -/

/-- Dephase again and swap indices: move row/column 0 to `i0`/`j0`. -/
private noncomputable def rephase (H : Matrix (ZMod 7) (ZMod 7) ℂ) (i0 j0 : ZMod 7) :
    Matrix (ZMod 7) (ZMod 7) ℂ :=
  fun i j =>
    H ((Equiv.swap (0 : ZMod 7) i0) i) ((Equiv.swap (0 : ZMod 7) j0) j) * H i0 j0 /
      (H ((Equiv.swap (0 : ZMod 7) i0) i) j0 *
        H i0 ((Equiv.swap (0 : ZMod 7) j0) j))

/-- Besides two indices there is always a third one. -/
private lemma exists_fresh_index (a b : ZMod 7) :
    ∃ i : ZMod 7, i ≠ a ∧ i ≠ b := by
  revert a b
  decide

/-- If there are exactly six distinct rows, some two rows are equal. -/
private lemma exists_eq_rows_of_numRows_six {M : Matrix (ZMod 7) (ZMod 7) K}
    (h6 : numRows M = 6) :
    ∃ r r', r ≠ r' ∧ ∀ j, M r j = M r' j := by
  classical
  by_contra hcon
  push_neg at hcon
  have hinj : Function.Injective (fun i : ZMod 7 => fun j => M i j) := by
    intro r r' hrr
    by_contra hne
    obtain ⟨j, hj⟩ := hcon r r' hne
    exact hj (congrFun hrr j)
  have hinj_on : Set.InjOn (fun i : ZMod 7 => fun j => M i j)
      (↑(Finset.univ : Finset (ZMod 7))) := by
    intro a _ b _ hab
    exact hinj hab
  have hcard : (Finset.univ.image (fun i : ZMod 7 => fun j => M i j)).card
      = (Finset.univ : Finset (ZMod 7)).card :=
    Finset.card_image_iff.mpr hinj_on
  have h7 : (Finset.univ : Finset (ZMod 7)).card = 7 := by simp
  unfold numRows at h6
  rw [hcard] at h6
  omega

/-- Dephasing again preserves `CHad`. -/
private lemma rephase_CHad {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (i0 j0 : ZMod 7) : CHad (rephase H i0 j0) := by
  have hne : ∀ i j, H i j ≠ 0 := fun i j h0 => by
    have := h.norm_one i j
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  set σ := Equiv.swap (0 : ZMod 7) i0 with hσ
  set τ := Equiv.swap (0 : ZMod 7) j0 with hτ
  have hG : ∀ i j, rephase H i0 j0 i j =
      H (σ i) (τ j) * H i0 j0 / (H (σ i) j0 * H i0 (τ j)) := fun i j => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hG, norm_div, norm_mul, norm_mul, h.norm_one, h.norm_one, h.norm_one, h.norm_one]
    norm_num
  · intro j
    rw [hG, show σ 0 = i0 from Equiv.swap_apply_left _ _, mul_comm (H i0 j0)]
    exact div_self (mul_ne_zero (hne _ _) (hne _ _))
  · intro i
    rw [hG, show τ 0 = j0 from Equiv.swap_apply_left _ _]
    exact div_self (mul_ne_zero (hne _ _) (hne _ _))
  · intro i i'
    have key : ∀ j, rephase H i0 j0 i j / rephase H i0 j0 i' j =
        (H (σ i') j0 / H (σ i) j0) * (H (σ i) (τ j) / H (σ i') (τ j)) := by
      intro j
      rw [hG, hG]
      field_simp [hne]
    simp_rw [key]
    rw [← Finset.mul_sum, show (∑ j, H (σ i) (τ j) / H (σ i') (τ j)) =
      ∑ b, H (σ i) b / H (σ i') b from Equiv.sum_comp τ (fun b => H (σ i) b / H (σ i') b),
      h.row_orth]
    by_cases hii : i = i'
    · subst hii
      simp [div_self (hne _ _)]
    · have hσne : σ i ≠ σ i' := fun e => hii (σ.injective e)
      simp [hii, hσne]
  · intro j j'
    have key : ∀ i, rephase H i0 j0 i j / rephase H i0 j0 i j' =
        (H i0 (τ j') / H i0 (τ j)) * (H (σ i) (τ j) / H (σ i) (τ j')) := by
      intro i
      rw [hG, hG]
      field_simp [hne]
    simp_rw [key]
    rw [← Finset.mul_sum, show (∑ i, H (σ i) (τ j) / H (σ i) (τ j')) =
      ∑ a, H a (τ j) / H a (τ j') from Equiv.sum_comp σ (fun a => H a (τ j) / H a (τ j')),
      h.col_orth]
    by_cases hjj : j = j'
    · subst hjj
      simp [div_self (hne _ _)]
    · have hτne : τ j ≠ τ j' := fun e => hjj (τ.injective e)
      simp [hjj, hτne]

/-- After dephasing again, every entry is still a unit in ℂ₇. -/
private lemma rephase_units {H : Matrix (ZMod 7) (ZMod 7) ℂ}
    (hu : ∀ i j, ‖ι (H i j)‖ = 1) (i0 j0 : ZMod 7) :
    ∀ i j, ‖ι (rephase H i0 j0 i j)‖ = 1 := by
  intro i j
  simp only [rephase, map_div₀, map_mul, norm_div, norm_mul, hu, mul_one, div_one]

/-- The reduction of the re-dephased matrix: row scaling × permuted reduction × column
scaling. -/
private lemma redMat_rephase_apply {H : Matrix (ZMod 7) (ZMod 7) ℂ}
    (hu : ∀ i j, ‖ι (H i j)‖ = 1) (i0 j0 i j : ZMod 7) :
    redMat (rephase H i0 j0) i j =
      (red (ι (H i0 j0)) * (red (ι (H ((Equiv.swap (0 : ZMod 7) i0) i) j0)))⁻¹) *
        redMat H ((Equiv.swap (0 : ZMod 7) i0) i) ((Equiv.swap (0 : ZMod 7) j0) j) *
        (red (ι (H i0 ((Equiv.swap (0 : ZMod 7) j0) j))))⁻¹ := by
  have hA := hu ((Equiv.swap (0 : ZMod 7) i0) i) ((Equiv.swap (0 : ZMod 7) j0) j)
  have hB := hu i0 j0
  have hC := hu ((Equiv.swap (0 : ZMod 7) i0) i) j0
  have hD := hu i0 ((Equiv.swap (0 : ZMod 7) j0) j)
  simp only [redMat, Matrix.of_apply, rephase]
  rw [map_div₀, map_mul, map_mul, div_eq_mul_inv, mul_inv]
  rw [red_mul (by rw [norm_mul, hA, hB]; norm_num)
      (by rw [norm_mul, norm_inv, norm_inv, hC, hD]; norm_num),
    red_mul hA.le hB.le, red_mul (by rw [norm_inv, hC]; norm_num) (by rw [norm_inv, hD]; norm_num),
    red_inv hC, red_inv hD]
  ring

/-- Dephasing again does not change the rank of `M`. -/
private lemma rephase_rank {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1) (i0 j0 : ZMod 7) :
    (redMat (rephase H i0 j0)).rank = (redMat H).rank := by
  classical
  set σ := Equiv.swap (0 : ZMod 7) i0 with hσ
  set τ := Equiv.swap (0 : ZMod 7) j0 with hτ
  set N := redMat H with hN
  have hr0 : ∀ x y, red (ι (H x y)) ≠ 0 := fun x y => red_ne_zero_of_norm_eq_one (hu x y)
  set s : ZMod 7 → k7 := fun i => red (ι (H i0 j0)) * (red (ι (H (σ i) j0)))⁻¹ with hs
  set t : ZMod 7 → k7 := fun j => (red (ι (H i0 (τ j))))⁻¹ with ht
  have hdecomp : redMat (rephase H i0 j0) =
      Matrix.diagonal s * N.submatrix σ τ * Matrix.diagonal t := by
    ext i j
    rw [redMat_rephase_apply hu, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
  have hsu : IsUnit (Matrix.diagonal s).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact mul_ne_zero (hr0 _ _) (inv_ne_zero (hr0 _ _))
  have htu : IsUnit (Matrix.diagonal t).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    exact inv_ne_zero (hr0 _ _)
  rw [hdecomp, Matrix.rank_mul_eq_left_of_isUnit_det _ _ htu,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hsu, Matrix.rank_submatrix]

/-- Dephasing again does not change the rank of `M⁻`. -/
private lemma rephase_einv_rank {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1) (i0 j0 : ZMod 7) :
    (einv (redMat (rephase H i0 j0))).rank = (einv (redMat H)).rank := by
  classical
  set σ := Equiv.swap (0 : ZMod 7) i0 with hσ
  set τ := Equiv.swap (0 : ZMod 7) j0 with hτ
  set N := redMat H with hN
  have hr0 : ∀ x y, red (ι (H x y)) ≠ 0 := fun x y => red_ne_zero_of_norm_eq_one (hu x y)
  set s : ZMod 7 → k7 := fun i => (red (ι (H i0 j0)) * (red (ι (H (σ i) j0)))⁻¹)⁻¹ with hs
  set t : ZMod 7 → k7 := fun j => red (ι (H i0 (τ j))) with ht
  have hdecomp : einv (redMat (rephase H i0 j0)) =
      Matrix.diagonal s * (einv N).submatrix σ τ * Matrix.diagonal t := by
    ext i j
    simp only [einv, Matrix.of_apply]
    rw [redMat_rephase_apply hu, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
    simp only [einv, Matrix.of_apply, mul_inv, inv_inv, hs, ht]
    ring
  have hsu : IsUnit (Matrix.diagonal s).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact inv_ne_zero (mul_ne_zero (hr0 _ _) (inv_ne_zero (hr0 _ _)))
  have htu : IsUnit (Matrix.diagonal t).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    exact hr0 _ _
  rw [hdecomp, Matrix.rank_mul_eq_left_of_isUnit_det _ _ htu,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hsu, Matrix.rank_submatrix]

/-- Equal rows remain equal after dephasing again, and the new indices are nonzero. -/
private lemma rephase_repeated_rows {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1)
    (i0 j0 : ZMod 7) {r r' : ZMod 7} (hrr' : r ≠ r')
    (hi0r : i0 ≠ r) (hi0r' : i0 ≠ r')
    (hrow : ∀ j, redMat H r j = redMat H r' j) :
    (Equiv.swap (0 : ZMod 7) i0) r ≠ (Equiv.swap (0 : ZMod 7) i0) r' ∧
    (Equiv.swap (0 : ZMod 7) i0) r ≠ 0 ∧
    (Equiv.swap (0 : ZMod 7) i0) r' ≠ 0 ∧
    (∀ j, redMat (rephase H i0 j0) ((Equiv.swap (0 : ZMod 7) i0) r) j =
          redMat (rephase H i0 j0) ((Equiv.swap (0 : ZMod 7) i0) r') j) := by
  set σ := Equiv.swap (0 : ZMod 7) i0 with hσ
  have hσσ : ∀ x, σ (σ x) = x := fun x => Equiv.swap_apply_self _ _ _
  refine ⟨fun e => hrr' (σ.injective e), ?_, ?_, ?_⟩
  · intro e
    apply hi0r
    rw [show r = σ 0 by rw [← e, hσσ], hσ, Equiv.swap_apply_left]
  · intro e
    apply hi0r'
    rw [show r' = σ 0 by rw [← e, hσσ], hσ, Equiv.swap_apply_left]
  · intro j
    rw [redMat_rephase_apply hu, redMat_rephase_apply hu, hσσ, hσσ, hrow]
    have e2 := hrow j0
    simp only [redMat, Matrix.of_apply] at e2
    rw [e2]

/-- Equal columns remain equal after dephasing again, and the new indices are nonzero. -/
private lemma rephase_repeated_cols {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1)
    (i0 j0 : ZMod 7) {c c' : ZMod 7} (hcc' : c ≠ c')
    (hj0c : j0 ≠ c) (hj0c' : j0 ≠ c')
    (hcol : ∀ i, redMat H i c = redMat H i c') :
    (Equiv.swap (0 : ZMod 7) j0) c ≠ (Equiv.swap (0 : ZMod 7) j0) c' ∧
    (Equiv.swap (0 : ZMod 7) j0) c ≠ 0 ∧
    (Equiv.swap (0 : ZMod 7) j0) c' ≠ 0 ∧
    (∀ i, redMat (rephase H i0 j0) i ((Equiv.swap (0 : ZMod 7) j0) c) =
          redMat (rephase H i0 j0) i ((Equiv.swap (0 : ZMod 7) j0) c')) := by
  set τ := Equiv.swap (0 : ZMod 7) j0 with hτ
  have hττ : ∀ x, τ (τ x) = x := fun x => Equiv.swap_apply_self _ _ _
  refine ⟨fun e => hcc' (τ.injective e), ?_, ?_, ?_⟩
  · intro e
    apply hj0c
    rw [show c = τ 0 by rw [← e, hττ], hτ, Equiv.swap_apply_left]
  · intro e
    apply hj0c'
    rw [show c' = τ 0 by rw [← e, hττ], hτ, Equiv.swap_apply_left]
  · intro i
    rw [redMat_rephase_apply hu, redMat_rephase_apply hu, hττ, hττ, hcol]
    have e2 := hcol i0
    simp only [redMat, Matrix.of_apply] at e2
    rw [e2]

/-- The WLOG reduction for `not_33'`: when `rank = 3`, one can simultaneously permute and dephase
again so that the repeated rows and the repeated columns avoid the index 0; the reduced matrix
still satisfies `CHad`, the unit condition, and has both ranks equal to three. -/
private lemma CHad.exists_33_reduction {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1)
    (h3 : (redMat H).rank = 3) (h3' : (einv (redMat H)).rank = 3) :
    ∃ G : Matrix (ZMod 7) (ZMod 7) ℂ,
      CHad G ∧ (∀ i j, ‖ι (G i j)‖ = 1) ∧
      (redMat G).rank = 3 ∧ (einv (redMat G)).rank = 3 ∧
      ∃ (r r' c c' : ZMod 7), r ≠ r' ∧ c ≠ c' ∧
        r ≠ 0 ∧ r' ≠ 0 ∧ c ≠ 0 ∧ c' ≠ 0 ∧
        (∀ j, redMat G r j = redMat G r' j) ∧
        (∀ i, redMat G i c = redMat G i c') := by
  classical
  have hres : ResHad (redMat H) := h.resHad hu
  have h6r : numRows (redMat H) = 6 := hres.numRows_eq_six_of_33 h3 h3'
  have h6c : numCols (redMat H) = 6 := hres.numCols_eq_six_of_33 h3 h3'
  obtain ⟨r, r', hrr', hrow⟩ :=
    exists_eq_rows_of_numRows_six (M := redMat H) h6r
  obtain ⟨c, c', hcc', hcol⟩ :=
    exists_eq_cols_of_numCols_six (M := redMat H) h6c
  obtain ⟨i0, hi0r, hi0r'⟩ := exists_fresh_index r r'
  obtain ⟨j0, hj0c, hj0c'⟩ := exists_fresh_index c c'
  have hG : CHad (rephase H i0 j0) := rephase_CHad h i0 j0
  have huG : ∀ i j, ‖ι (rephase H i0 j0 i j)‖ = 1 :=
    rephase_units hu i0 j0
  have hG3 : (redMat (rephase H i0 j0)).rank = 3 := by
    rw [rephase_rank h hu i0 j0]
    exact h3
  have hG3' : (einv (redMat (rephase H i0 j0))).rank = 3 := by
    rw [rephase_einv_rank h hu i0 j0]
    exact h3'
  obtain ⟨hrr1, hr1, hr1', hrow1⟩ :=
    rephase_repeated_rows h hu i0 j0 hrr' hi0r hi0r' hrow
  obtain ⟨hcc1, hc1, hc1', hcol1⟩ :=
    rephase_repeated_cols h hu i0 j0 hcc' hj0c hj0c' hcol
  refine ⟨rephase H i0 j0, hG, huG, hG3, hG3', ?_⟩
  exact ⟨(Equiv.swap (0 : ZMod 7) i0) r, (Equiv.swap (0 : ZMod 7) i0) r',
    (Equiv.swap (0 : ZMod 7) j0) c, (Equiv.swap (0 : ZMod 7) j0) c',
    hrr1, hcc1, hr1, hr1', hc1, hc1', hrow1, hcol1⟩

/-- §5: three plus three is impossible (dephase again and reduce to `lift_core`). -/
theorem CHad.not_33' {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1) :
    ¬ ((redMat H).rank = 3 ∧ (einv (redMat H)).rank = 3) := by
  rintro ⟨h3, h3'⟩
  obtain ⟨G, hG, huG, hG3, hG3', r, r', c, c', hrr', hcc',
      hr, hr', hc, hc', hrow, hcol⟩ :=
    CHad.exists_33_reduction h hu h3 h3'
  exact hG.lift_core huG hG3 hG3' hrr' hcc' hr hr' hc hc' hrow hcol

/-- **Unit-pair theorem**: either the reduction is all ones, or the two ranks are `{3,4}` and the
seven rows are pairwise distinct, as are the seven columns. -/
theorem CHad.unit_pair' {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hu : ∀ i j, ‖ι (H i j)‖ = 1) :
    redMat H = allOnes ∨
    (((redMat H).rank = 3 ∧ (einv (redMat H)).rank = 4) ∨
      ((redMat H).rank = 4 ∧ (einv (redMat H)).rank = 3)) ∧
      numRows (redMat H) = 7 ∧ numCols (redMat H) = 7 := by
  rcases (h.resHad hu).rank_cases with hJ | h33 | h34 | h43
  · exact Or.inl hJ
  · exact absurd h33 (h.not_33' hu)
  · exact Or.inr ⟨Or.inl ⟨h34.1, h34.2.1⟩, h34.2.2⟩
  · exact Or.inr ⟨Or.inr ⟨h43.1, h43.2.1⟩, h43.2.2⟩

end MUB7
